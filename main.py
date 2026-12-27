import os
import sys

# Exact Takuzu (Binairo) solver (Python 3.13, stdlib only).
#
# Line solver: for every row/column, the set of legal fillings (exactly
# N/2 ones, no three equal neighbours) is tiny (518 at N=14), so we keep
# the patterns consistent with the known cells; a cell on which every
# candidate agrees is forced. Propagation also enforces distinctness:
# a completed line rules out the same pattern in every other line of the
# same orientation. When propagation stalls, branch on the line with the
# fewest candidates (>= 2) and try each whole filling.

sys.setrecursionlimit(10000)


def _patterns(n):
    """All binary masks of length n (bit i = cell i) with exactly n/2
    ones and no three equal neighbours."""
    res = []
    half = n // 2

    def rec(pos, ones, run_val, run_len, mask):
        if pos == n:
            if ones == half:
                res.append(mask)
            return
        for v in (0, 1):
            if v == 1 and ones >= half:
                continue
            if v == 0 and n - pos - 1 < half - ones:
                continue
            if v == run_val and run_len == 2:
                continue
            rec(pos + 1, ones + v, v, run_len + 1 if v == run_val else 1,
                mask | (v << pos))

    rec(0, 0, -1, 0, 0)
    return res


class _Solver:
    def __init__(self, n):
        self.n = n
        self.full = (1 << n) - 1
        self.patterns = _patterns(n)
        self._pattern_set = set(self.patterns)
        self._cand_cache = {}

    def _candidates(self, ones_mask, known_mask):
        """Patterns consistent with known cells (known_mask marks filled
        cells, ones_mask marks the filled cells holding a 1)."""
        key = (ones_mask, known_mask)
        _cc = self._cand_cache
        hit = _cc.get(key)
        if hit is None:
            hit = [p for p in self.patterns
                   if (p & known_mask) == ones_mask]
            _cc[key] = hit
        return hit

    @staticmethod
    def _line_masks(cells):
        ones = 0
        known = 0
        for i, v in enumerate(cells):
            if v != -1:
                known |= 1 << i
                if v:
                    ones |= 1 << i
        return ones, known

    def _propagate(self, grid):
        """Fill forced cells in place; return False, None on contradiction."""
        n = self.n
        full = self.full
        _cand = self._candidates
        _pset = self._pattern_set
        # Maintain row/col (ones, known) masks incrementally.
        row_ones = [0] * n
        row_known = [0] * n
        col_ones = [0] * n
        col_known = [0] * n
        _BIT = [1 << i for i in range(n)]
        for r in range(n):
            o = 0; k = 0
            rb = _BIT[r]
            for i, v in enumerate(grid[r]):
                if v != -1:
                    k |= _BIT[i]
                    col_known[i] |= rb
                    if v:
                        o |= _BIT[i]
                        col_ones[i] |= rb
            row_ones[r] = o
            row_known[r] = k
        done_rows = {}
        done_cols = {}
        seen_r = {}
        seen_c = {}
        cand_r = [None] * n
        cand_c = [None] * n
        changed = True
        while changed:
            changed = False
            row_done_changed = False
            for r in range(n):
                ones = row_ones[r]
                known = row_known[r]
                if seen_r.get(r) == (ones | (known << n)) and not row_done_changed:
                    continue
                row = grid[r]
                if known == full:
                    if ones not in _pset:
                        return False, None
                    prev = done_rows.get(ones)
                    if prev is not None and prev != r:
                        return False, None
                    if done_rows.get(ones) is None:
                        row_done_changed = True
                    done_rows[ones] = r
                    seen_r[r] = ones | (known << n)
                    continue
                _cs = cand_r[r]
                if _cs is not None and (_cs[1] | known) == known and (ones & _cs[1]) == _cs[0]:
                    cands = [p for p in _cs[2] if (p & known) == ones]
                else:
                    cands = _cand(ones, known)
                cand_r[r] = (ones, known, cands)
                if done_rows:
                    first = None
                    and_m = or_m = 0
                    for p in cands:
                        if p in done_rows:
                            continue
                        if first is None:
                            first = p; and_m = or_m = p
                        else:
                            and_m &= p; or_m |= p
                    if first is None:
                        return False, None
                else:
                    if not cands:
                        return False, None
                    and_m = or_m = cands[0]
                    for p in cands[1:]:
                        and_m &= p
                        or_m |= p
                unknown = full ^ known
                forced1 = and_m & unknown
                forced0 = unknown & ~or_m
                if forced1 or forced0:
                    f1 = forced1; f0 = forced0
                    while f1:
                        b = f1 & -f1; f1 ^= b
                        i = b.bit_length() - 1
                        row[i] = 1
                        row_ones[r] |= b
                        row_known[r] |= b
                        col_ones[i] |= 1 << r
                        col_known[i] |= 1 << r
                        changed = True
                    while f0:
                        b = f0 & -f0; f0 ^= b
                        i = b.bit_length() - 1
                        row[i] = 0
                        row_known[r] |= b
                        col_known[i] |= 1 << r
                        changed = True
                seen_r[r] = ones | (known << n)
            col_done_changed = False
            for c in range(n):
                ones = col_ones[c]
                known = col_known[c]
                if seen_c.get(c) == (ones | (known << n)) and not col_done_changed:
                    continue
                if known == full:
                    if ones not in _pset:
                        return False, None
                    prev = done_cols.get(ones)
                    if prev is not None and prev != c:
                        return False, None
                    if done_cols.get(ones) is None:
                        col_done_changed = True
                    done_cols[ones] = c
                    seen_c[c] = ones | (known << n)
                    continue
                _cs = cand_c[c]
                if _cs is not None and (_cs[1] | known) == known and (ones & _cs[1]) == _cs[0]:
                    cands = [p for p in _cs[2] if (p & known) == ones]
                else:
                    cands = _cand(ones, known)
                cand_c[c] = (ones, known, cands)
                if done_cols:
                    first = None
                    and_m = or_m = 0
                    for p in cands:
                        if p in done_cols:
                            continue
                        if first is None:
                            first = p; and_m = or_m = p
                        else:
                            and_m &= p; or_m |= p
                    if first is None:
                        return False, None
                else:
                    if not cands:
                        return False, None
                    and_m = or_m = cands[0]
                    for p in cands[1:]:
                        and_m &= p
                        or_m |= p
                unknown = full ^ known
                forced1 = and_m & unknown
                forced0 = unknown & ~or_m
                if forced1 or forced0:
                    f1 = forced1; f0 = forced0
                    while f1:
                        b = f1 & -f1; f1 ^= b
                        i = b.bit_length() - 1
                        grid[i][c] = 1
                        col_ones[c] |= b
                        col_known[c] |= b
                        row_ones[i] |= 1 << c
                        row_known[i] |= 1 << c
                        changed = True
                    while f0:
                        b = f0 & -f0; f0 ^= b
                        i = b.bit_length() - 1
                        grid[i][c] = 0
                        col_known[c] |= b
                        row_known[i] |= 1 << c
                        changed = True
                seen_c[c] = ones | (known << n)
        return True, (row_ones, row_known, col_ones, col_known)

    def _branch_line(self, grid, masks=None):
        """Return (is_row, index, candidates) for the incomplete line
        with the fewest candidates (>= 2), or None if all lines are full."""
        n = self.n
        best = None
        if masks is not None:
            row_ones, row_known, col_ones, col_known = masks
            for r in range(n):
                ones, known = row_ones[r], row_known[r]
                if known != self.full:
                    cands = self._candidates(ones, known)
                    if best is None or len(cands) < len(best[2]):
                        best = (True, r, cands)
                        if len(cands) <= 2: return best
            for c in range(n):
                ones, known = col_ones[c], col_known[c]
                if known != self.full:
                    cands = self._candidates(ones, known)
                    if best is None or len(cands) < len(best[2]):
                        best = (False, c, cands)
                        if len(cands) <= 2: return best
            return best
        for r in range(n):
            ones, known = self._line_masks(grid[r])
            if known != self.full:
                cands = self._candidates(ones, known)
                if best is None or len(cands) < len(best[2]):
                    best = (True, r, cands)
                    if len(cands) <= 2: return best
        for c in range(n):
            col = [grid[r][c] for r in range(n)]
            ones, known = self._line_masks(col)
            if known != self.full:
                cands = self._candidates(ones, known)
                if best is None or len(cands) < len(best[2]):
                    best = (False, c, cands)
                    if len(cands) <= 2: return best
        return best

    def solve(self, grid):
        """grid: list of rows of -1/0/1. Return solved grid or None."""
        ok, masks = self._propagate(grid)
        if not ok:
            return None
        branch = self._branch_line(grid, masks)
        if branch is None:
            return grid
        is_row, idx, cands = branch
        for p in cands:
            trial = [row[:] for row in grid]
            for i in range(self.n):
                v = (p >> i) & 1
                if is_row:
                    trial[idx][i] = v
                else:
                    trial[i][idx] = v
            solved = self.solve(trial)
            if solved is not None:
                return solved
        return None


def _parse_and_solve(data):
    tokens = data.split()
    pos = 0
    t = int(tokens[pos])
    pos += 1
    out_lines = []
    solvers = {}
    for _ in range(t):
        n = int(tokens[pos])
        pos += 1
        grid = []
        for _ in range(n):
            row = tokens[pos]
            pos += 1
            grid.append([1 if ch == 49 else 0 if ch == 48 else -1
                         for ch in row])
        solver = solvers.get(n)
        if solver is None:
            solver = solvers[n] = _Solver(n)
        solved = solver.solve(grid)
        for row in solved:
            out_lines.append("".join(str(v) for v in row))
    return "\n".join(out_lines) + "\n"


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = [name for name in os.listdir(in_dir) if name.endswith(".in")]
    if len(names) != 1:
        return
    name = names[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read()
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
        fh.write(_parse_and_solve(data))


if __name__ == "__main__":
    main()
