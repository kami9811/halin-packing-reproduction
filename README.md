# Packing colorings of Halin graphs

Verification materials for the two questions in Section 4 of [Zhang and Zou](https://doi.org/10.1016/j.dam.2026.02.031), with [numbering in arXiv v1](https://arxiv.org/html/2512.22809v1#S4).

A Halin graph is the union of a plane tree with no vertex of degree two and its cycle of leaves. The distance is always measured in the whole graph.

* Q4.1. Maximum degree at most five admits the distance requirements 2,2,3,3,4. No restriction on the colors at internal vertices is assumed.
* Q4.2. With internal vertices restricted to the first two (ordinary) colors, the minimum number of distance-three colors sufficient at maximum degree D is ceil(D/2), for every D ≥ 3. A wheel attains the bound. The upper bound for D ≥ 5 is proved on paper.

## Replaying the checks

Use a POSIX shell, Python 3.9+ (standard library), a C++17 compiler, and Lean 4.32.2 with its bundled leanchecker. With elan the lean-toolchain file selects the version; alternatively add its bin directory to PATH or set LEAN_BIN_DIR. Set CXX to the compiler executable if desired. No solver, private input or external data download is used in a full replay with these dependencies installed.

    ./replay.sh q41
    ./replay.sh q42
    ./replay.sh all

Each selected run regenerates a certificate with C++, compares its bytes to the tracked file, runs the finite checks and graph-distance tests, compiles the relevant Lean module and replays its compiled declarations with leanchecker. Builds use a new temporary directory. For a quick verification using the tracked certificates and Python alone, run:

    python3 -B q41/verify.py
    python3 -B q42/check_history.py

## Interpretation

| Question | Finite verification | Other evidence |
| --- | --- | --- |
| Q4.1 | 273 relations on 48 states. 411,724 grouped branch tests and 819 root tests. | A graph-distance spot check through 16 vertices. Lean checks the short path classification, the guard arithmetic, and the abstract induction and root step. |
| Q4.2, degrees 3 and 4 | 63 history relations, 266,240 branch tests and 128 root tests. A second boundary representation checks 203 relations, 8,531,280 branch tests and 408 root tests. Its minimal projected relations coincide with the 63 history relations. | Checks on 2,139 small rooted representations. Lean checks gluing and cyclic closure for the boundary word, a monotone induction and an interval-block extension. |

The mathematical proofs identify actual ordered branches and colorings with these transitions. The Lean modules cover their stated bridge lemmas; the numeric closure checks are executed in Python and C++. Counts of small test trees refer to rooted plane representations. Optional additional tests of unrestricted colorings use CaDiCaL: `python3 -B q41/spotcheck.py /path/to/cadical 13`. This SAT experiment is independent of the proof and is not required by the replay.

The paired manuscript cites an immutable commit of this repository.
