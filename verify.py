"""Exact checks for the single (k,m)=(3,9) witness, the published example and a split cycle."""
from collections import Counter
from itertools import combinations, permutations
import json
import sys

A = range(9)
if not __debug__:
    raise SystemExit("run without -O")


def graph(t, split=False):
    # Independent from the row lists used by replay.py. The low indices are t,...,8.
    edges = {(i, j) for i in A for j in A if (i < t) != (j < t)}
    start = t
    for size in ([3, 4] if split else [9-t]):
        for i in range(size):
            for d in range(4-t):
                edges.add((start+i, start+(i+d) % size))
        start += size
    assert start == 9 and len(edges) == 42
    return sorted(edges)


def check(name, t, split=False):
    edges = graph(t, split)
    E = set(edges)
    nbr = [set() for _ in range(18)]
    for i, j in edges:
        nbr[i].add(j+9)
        nbr[j+9].add(i)
    seen = {0}
    for _ in range(17):
        seen |= set.union(*(nbr[v] for v in seen))
    assert len(seen) == 18
    deg = [len(n) for n in nbr]
    assert all((d >= 5) == (i % 9 < t) for i, d in enumerate(deg))
    lo = sum(d == 4 for d in deg)
    ll = sum(min(i, j) >= t for i, j in edges)
    hh = sum(max(i, j) < t for i, j in edges)
    assert 4*lo + hh - ll == len(E) == (2*3+1)*(9-3)
    if t == 3:
        assert 4*lo + hh + ll == 54 != len(E)
    # All C(42,3) triples, rejecting repeated ends on either shore.
    triples = {s for s in combinations(edges, 3)
               if len({i for i, j in s}) == len({j for i, j in s}) == 3}
    # A perfect matching is exactly one permutation with all nine pairs in E.
    full = [tuple(enumerate(p)) for p in permutations(A)
            if all(e in E for e in enumerate(p))]
    multiplicity, forced = Counter(), {}
    for p in full:
        for s in combinations(p, 3):
            assert s in triples
            multiplicity[s] += 1
            if s not in forced:
                forced[s] = set(p).difference(s)
            else:
                forced[s].intersection_update(p)
    assert sum(multiplicity.values()) == 84*len(full)
    missing = sorted(triples.difference(forced))
    witnesses = {}
    for s in sorted(forced):
        for edge in sorted(forced[s]):
            assert edge not in s
            witnesses.setdefault(edge, s)
    if split:
        assert missing and full
    else:
        assert triples and not missing and witnesses.keys() == E
        assert (len(triples), len(full)) == ((5930, 720) if t == 3 else (5782, 784))
    record = dict(graph=name, edges=edges, degrees=deg, low_low=ll, high_high=hh,
                  n3=len(triples), perfect=len(full), missing=len(missing),
                  first_failure=missing[0] if missing else None,
                  extensions=sorted(Counter(multiplicity[s] for s in triples).items()),
                  delete_witnesses=[[e, witnesses[e]] for e in sorted(witnesses)])
    print(name, 'degree counts', dict(sorted(Counter(deg).items())), 'edges', len(E),
          'triples', len(triples), 'perfect', len(full), 'uncovered', len(missing),
          'forced edges', len(witnesses), 'example failure', record['first_failure'],
          file=sys.stderr)
    return record


if __name__ == "__main__":
    canonical = check("figure1", 3)
    ring = check("cycle14", 2)
    split = check("cycle6+cycle8", 2, True)
    assert canonical["degrees"] != ring["degrees"] == split["degrees"]
    assert sorted(canonical["degrees"]) != sorted(ring["degrees"])
    print(json.dumps([canonical, ring, split], separators=(",", ":"), sort_keys=True))
