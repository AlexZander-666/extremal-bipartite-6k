# Two extremal minimal k-extendable bipartite graphs at order 6k

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

For every integer k ≥ 3, two nonisomorphic minimal k-extendable bipartite graphs on 6k vertices have 2k(2k+1) edges. One has maximum degree 2k and the other 2k+1. This answers a uniqueness question at the threshold of [He's bound](https://arxiv.org/abs/2611.29504v1), motivated by the discussion after [Theorem 8.25](https://arxiv.org/abs/2404.06445v3). No classification above that threshold is asserted.

Read [the three-page note](paper/note.pdf) or its [LaTeX source](paper/note.tex). The proof adapts the two-block pattern in He, Section 4. It keeps the small parts of size k−1 at the next even order. The old strict edge excess vanishes. The neighborhood and deletion proofs are given in full.

## Formal scope

* Section 1 uses matrices of natural multiplicities on two labeled shores. Numbering vertices identifies any finite bipartition of equal size with this model. Parallel copies are numbered independently at each pair. Relabeling the remaining copies after one deletion preserves extendability. See [Multi45](formal/Multi45.lean), especially Match, Completion, Good, EdgeMinimal, Iso, Claim, good_iff and simple. Iso quantifies over all vertex permutations.
* Section 2 uses [Graph45](formal/Graph45.lean) for the matching and connectivity predicates, [Blocks45](formal/Blocks45.lean) for deletion, [Standard45](formal/Standard45.lean) for all m ≥ 3k and [Family45](formal/Family45.lean) for the single successor orbit. Its exampleGraph uses the last 2k+1 indices on each shore. Theorems multigraph_boundary and multigraph_standard give the two conclusions. Theorem every_k refutes uniqueness for each k separately. Cycle45 and Delete45 give a separate fixed example. Family.agrees identifies the two labelings at k = 3.
* [Problem45.checked](formal/Contract45.lean) proves Problem45.Contract, including the negation of Multi.Claim. The existing upper bound and the discussion of attribution in Section 3 are external context. Neither is needed in Lean. The illustrative finite counts below are independent computational checks, never hypotheses of the theorem.

## Reproduction

On Linux with Python 3.10 or later, Git, Lean 4.33.1 and its leanchecker, use a fresh copy. Install the dependencies pinned by formal/lake-manifest.json. With the Lean toolchain and Lake on PATH one way to prepare that cache is to run the following in a separate copy.

```sh
cd formal
lake exe cache get
```

Point PACKAGES to the absolute path of the resulting .lake/packages directory with its Git checkouts and built dependencies. TOOLBIN defaults to the elan directory for Lean 4.33.1. PACKAGES defaults to ~/lean-workspace/jsp-lean/.lake/packages on the verification machine. From the root of the fresh copy run

```sh
python3 -IB check.py
```

No network is used by this check. It compares the enumerated certificate byte for byte, replays it, checks dependency revisions, builds all seven original theorem modules from scratch using the offline Lake descriptor, compiles the contract and audit, checks axiom reports and replays all nine modules individually. The accepted axiom set is a subset of propext, Classical.choice and Quot.sound. The certificate is independent of the Lean proofs. Negative tests deliberately produce error diagnostics. The final line must begin with VERIFIED and the command must exit successfully. Logs are under formal/clean-* and formal/control-*.

For the exact small examples alone run

```sh
python3 -IB verify.py > recomputed.json
cmp certificate.json recomputed.json
python3 -IB replay.py certificate.json
```

| Graph at k = 3, m = 9 | Three-edge matchings | Perfect matchings | Three-edge matchings without extension |
| --- | ---: | ---: | ---: |
| Standard | 5930 | 720 | 0 |
| One cycle | 5782 | 784 | 0 |
| Split into cycles of lengths 6 and 8 | 5782 | 784 | 240 |

To typeset, run pdflatex twice on note.tex in paper. The source code and scripts are released under Apache-2.0 as reproduced in LICENSE. The paper remains copyright of its authors. Mathlib is an external dependency. Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and related work, including proof development and formal verification. Xiaojuan Luo oversaw the research direction.
