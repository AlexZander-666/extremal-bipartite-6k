"""Read certificate.json. Use literal incidence rows and an independent subset DP."""
import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("run without -O")

rows = {
    "cycle14": ("2345678", "2345678", "0123", "0134", "0145", "0156", "0167", "0178", "0128"),
    "cycle6+cycle8": ("2345678", "2345678", "0123", "0134", "0124", "0156", "0167", "0178", "0158"),
    "figure1": ("345678", "345678", "345678", "0123", "0124", "0125", "0126", "0127", "0128"),
}
full = 511


def count_on(mat):
    @cache
    def count(left, right):
        if not left:
            return int(not right)
        low = left & -left
        v = mat[low.bit_length()-1] & right
        total = 0
        while v:
            bit = v & -v
            v -= bit
            total += count(left-low, right-bit)
        return total
    return count


def masks(matching, mat):
    assert len(matching) == 3
    x = y = 0
    for i, j in matching:
        assert 0 <= i < 9 and 0 <= j < 9 and mat[i] >> j & 1
        x |= 1 << i
        y |= 1 << j
    assert x.bit_count() == y.bit_count() == 3
    return full-x, full-y


def replay(data):
    name = data["graph"]
    R = [tuple(map(int, s)) for s in rows[name]]
    mat = [sum(1 << j for j in row) for row in R]
    edges = [(i, j) for i in range(9) for j in R[i]]
    assert data["edges"] == list(map(list, edges))
    assert data["degrees"] == list(map(len, R)) + [sum(j in row for row in R) for j in range(9)]
    assert data['high_high'] == 0 and data['low_low'] == (6 if name == "figure1" else 14)
    assert all(set(row).intersection(R[2]) for row in R) and set.union(*map(set, R)) == set(range(9))
    count = count_on(mat)
    assert count(full, full) == data["perfect"]
    histogram = Counter()
    for ix in combinations(range(9), 3):
        for js in product(*(R[i] for i in ix)):
            if len(set(js)) == 3:
                histogram[count(*masks(list(zip(ix, js)), mat))] += 1
    assert sorted(histogram.items()) == list(map(tuple, data["extensions"]))
    assert sum(histogram.values()) == data["n3"] and histogram[0] == data["missing"]
    if data["first_failure"] is not None:
        assert not count(*masks(data["first_failure"], mat))
    else:
        assert not histogram[0]
    # Test the expansion inequality on every nonempty subset of one shore, then transpose.
    defects = []
    for matrix in [mat, [sum(1 << i for i in range(9) if j in R[i]) for j in range(9)]]:
        bad = []
        for s in range(1, full+1):
            n = 0
            for i in range(9):
                if s >> i & 1:
                    n |= matrix[i]
            if n.bit_count() < min(9, s.bit_count()+3):
                bad.append((s, n))
        defects.append(bad)
    assert bool(defects[0]) == bool(defects[1]) == bool(histogram[0]) == (name=="cycle6+cycle8")
    assert [tuple(pair[0]) for pair in data["delete_witnesses"]] == edges
    blocking = 0
    for (i, j), t in data["delete_witnesses"]:
        new = list(mat)
        new[i] -= 1 << j
        rem = masks(t, new)
        assert count(*rem) > 0 and count_on(new)(*rem) == 0
        blocking += 1
    print(name, "triples", sum(histogram.values()), "PM", count(full, full),
          "extension failures", histogram[0], "single-edge failures", blocking,
          "expansion defects A,B", defects)


if __name__ == "__main__":
    records = json.loads(Path(sys.argv[1] if len(sys.argv) > 1 else "certificate.json").read_text())
    assert len(records) == 3 and {r["graph"] for r in records} == rows.keys()
    for record in records:
        replay(record)
    print("PASS")
