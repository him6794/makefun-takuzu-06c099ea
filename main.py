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
        hit = self._cand_cache.get(key)
        if hit is None:
            hit = [p for p in self.patterns
                   if (p & known_mask) == ones_mask]
            self._cand_cache[key] = hit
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
        """Fill forced cells in place; return False on contradiction."""
        n = self.n
        done_rows = {}
        done_cols = {}
        changed = True
        while changed:
            changed = False
            # Rows.
            for r in range(n):
                row = grid[r]
                ones, known = self._line_masks(row)
                if known == self.full:
                    if ones not in self._pattern_set:
                        return False
                    prev = done_rows.get(ones)
                    if prev is not None and prev != r:
                        return False
                    done_rows[ones] = r
                    continue
                cands = [p for p in self._candidates(ones, known)
                         if p not in done_rows]
                if not cands:
                    return False
                and_m = cands[0]
                or_m = cands[0]
                for p in cands[1:]:
                    and_m &= p
                    or_m |= p
                unknown = self.full ^ known
                forced1 = and_m & unknown
                forced0 = unknown & ~or_m
                if forced1 or forced0:
                    for i in range(n):
                        bit = 1 << i
                        if forced1 & bit:
                            row[i] = 1
                            changed = True
                        elif forced0 & bit:
                            row[i] = 0
                            changed = True
            # Columns.
            for c in range(n):
                col = [grid[r][c] for r in range(n)]
                ones, known = self._line_masks(col)
                if known == self.full:
                    if ones not in self._pattern_set:
                        return False
                    prev = done_cols.get(ones)
                    if prev is not None and prev != c:
                        return False
                    done_cols[ones] = c
                    continue
                cands = [p for p in self._candidates(ones, known)
                         if p not in done_cols]
                if not cands:
                    return False
                and_m = cands[0]
                or_m = cands[0]
                for p in cands[1:]:
                    and_m &= p
                    or_m |= p
                unknown = self.full ^ known
                forced1 = and_m & unknown
                forced0 = unknown & ~or_m
                if forced1 or forced0:
                    for i in range(n):
                        bit = 1 << i
                        if forced1 & bit:
                            grid[i][c] = 1
                            changed = True
                        elif forced0 & bit:
                            grid[i][c] = 0
                            changed = True
        return True

    def _branch_line(self, grid):
        """Return (is_row, index, candidates) for the incomplete line
        with the fewest candidates (>= 2), or None if all lines are full."""
        n = self.n
        best = None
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
        if not self._propagate(grid):
            return None
        branch = self._branch_line(grid)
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
            row = tokens[pos].decode()
            pos += 1
            grid.append([1 if ch == "1" else 0 if ch == "0" else -1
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
