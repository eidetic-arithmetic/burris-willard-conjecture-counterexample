"""Independent pair model, grid witnesses, and comparison with Lean's tables."""
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run the checks with Python optimizations disabled.")

BOTTOM, STAR = -2, -1
BASE = ("Z", BOTTOM)


class Model:
    def __init__(self, m, n):
        self.sizes = m, n
        self.grid = tuple(product(range(m), range(n)))
        letters = [set(range(k)) | {BOTTOM, STAR} for k in self.sizes]
        L, R = letters
        self.boxes = {
            "Z": ({BOTTOM, STAR}, {BOTTOM}),
            "Y": ({BOTTOM}, {BOTTOM, STAR}),
            "T": ({STAR}, {STAR}),
            "P": (set(range(m)), R - {0}),
            "Q": (L - {0}, set(range(n))),
        }
        rows = {(a, b, self.top(w)) for w, (left, right) in self.boxes.items()
                for a in left for b in right}
        assert rows == {(a, b, self.test(a, b)) for a in L for b in R if (a, b) != (0, 0)}
        self.sides = []
        self.numbers = []
        self.active = []
        offset = 0
        for s, k in enumerate(self.sizes):
            order = [BASE, ("Y", BOTTOM), ("ZY"[s], STAR), ("T", STAR)]
            order += [("PQ"[s], x) for x in range(k)]
            order += [("QP"[s], x) for x in sorted(letters[s] - {0})]
            assert len(order) == len(set(order)) == 2*k + 5
            assert set(order) == {(w, x) for w, pair in self.boxes.items() for x in pair[s]}
            numbers = {e: offset + j if j else 0 for j, e in enumerate(order)}
            self.numbers.append(numbers)
            self.sides.append({v: e for e, v in numbers.items()})
            offset += len(order)-1
            self.active.append({tuple((z[s]+d) % k for z in self.grid) for d in range(k)})
        self.K = range(offset + 1)
        assert len(self.K) == 2*(m+n) + 9
        assert set(self.sides[0]) & set(self.sides[1]) == {0}
        assert set(self.sides[0]) | set(self.sides[1]) == set(self.K)
        self.operations = {}
        for s, k in enumerate(self.sizes):
            side = "LR"[s]
            self.operations[side + "_retract"] = tuple(
                self.numbers[s][self.read(s, z)] for z in self.K)
            self.operations[side + "_box"] = tuple(self.name(self.read(s, z)[0]) for z in self.K)
            for d in range(k):
                def shift(x):
                    return (x + d) % k if x >= 0 else x
                self.operations[side + "_shift" + str(d)] = tuple(
                    self.letter(s, shift(self.read(s, z)[1])) for z in self.K)
        self.operations["top"] = tuple(self.letter(0, self.top(self.read(0, z)[0])) for z in self.K)

    @staticmethod
    def test(x, y):
        return STAR if x == y == STAR else BOTTOM

    @staticmethod
    def top(w):
        return STAR if w == "T" else BOTTOM

    def read(self, s, z):
        return self.sides[s].get(z, BASE)

    def letter(self, s, x):
        return self.numbers[s][("PQ"[s] if x >= 0 else "ZY"[s], x)]

    def name(self, w):
        return self.numbers[0][(w, {"T": STAR, "P": 0}.get(w, BOTTOM))]

    def binary(self, a, b):
        return self.letter(0, self.test(self.read(0, a)[1], self.read(1, b)[1]))

    def combine(self, col):
        assert len(col) == len(self.grid)
        for s in (0, 1):
            if all(z in self.sides[s] for z in col):
                names, values = zip(*(self.read(s, z) for z in col))
                can_left = any(all(x in self.boxes[w][0] for x, w in zip(xs, names))
                               for xs in self.active[0])
                label = "Z" if "Z" in names or can_left else "Y"
                answer = STAR if values in self.active[s] else BOTTOM
                return self.numbers[s][(label, answer)]
        return 0

    def check_grid(self):
        count = 0
        for a, b in product(*self.active):
            x, y = ([self.letter(s, v) for v in vs] for s, vs in enumerate((a, b)))
            assert set(zip(a, b)) == set(self.grid)
            rows = tuple(map(self.binary, x, y))
            assert self.combine(rows) == self.letter(0, BOTTOM)
            assert self.binary(self.combine(x), self.combine(y)) == self.letter(0, STAR)
            for col in (x, y, rows):
                for op in self.operations.values():
                    assert self.combine(tuple(op[t] for t in col)) == op[self.combine(col)]
            count += 1
        print(f"{self.sizes}: {len(self.K)} states, {count} translated grids fail the test.")

    def exhaust(self):
        H = {x: self.combine(x) for x in product(self.K, repeat=len(self.grid))}
        for op in self.operations.values():
            for x, ans in H.items():
                assert H[tuple(op[z] for z in x)] == op[ans]
        print(f"All {len(H)} input lists commute with all {len(self.operations)} unary tables.")

    def compare(self, path):
        our = self.operations.copy()
        for i in self.K:
            our["g" + str(i)] = tuple(self.binary(i, j) for j in self.K)
        tables = {}
        for line in Path(path).read_text().splitlines():
            k, *vals = line.split(",")
            assert k not in tables
            tables[k] = tuple(map(int, vals))
        assert our == tables
        assert len(set(self.operations.values())) == len(self.operations)
        print(f"Lean and pair model agree on all {sum(map(len, our.values()))} entries.")


if __name__ == "__main__":
    small = Model(2, 2)
    small.exhaust()
    for sizes in [(2, 2), (2, 3), (5, 7), (6, 6), (6, 7), (7, 6)]:
        Model(*sizes).check_grid()
    if len(sys.argv) == 2:
        Model(6, 6).compare(sys.argv[1])
    elif len(sys.argv) != 1:
        raise SystemExit("Usage: python3 checks/incidences.py [tables.csv]")
