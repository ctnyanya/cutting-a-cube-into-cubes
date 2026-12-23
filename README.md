# Cutting a cube into the fewest smaller cubes

[中文说明](README.zh.md)

**Problem.** Cut an n×n×n cube into smaller cubes with integer sides whose greatest common divisor is 1. What is the smallest number of cubes?

**Answer for n ≤ 13:**

| side n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| fewest cubes a(n) | 8 | 20 | 15 | 50 | 27 | **66** | 22 | 39 | 57 | **81** | 34 | **110** |

All values are exact, and all of them are proved in Lean 4.

![A 13×13×13 cube cut into 110 cubes](images/side-13.png)

The condition on the common divisor rules out scaled copies, such as a 6×6×6 cube cut into eight 3×3×3 cubes. If n is prime, it holds automatically.

The problem is from Erich Friedman's Math Magic, [July 2014](https://erich-friedman.github.io/mathmagic/0714.html), where the smallest number without the divisor condition is called g(n). For prime n both numbers are the same. The page lists the best known values g(7) = 66, g(11) = 81 and g(13) = 159. The version with the divisor condition is OEIS [A128909](https://oeis.org/A128909), which lists 71 for side 7 and 125 for side 11 and says that, as far as its author knows, no term except trivial cases has been proved optimal.

## What is new

- **New:** a cutting for side 13 with **110 cubes**. The previous record was 159, by Maurizio Morandi.
- **New:** proofs that the numbers for sides 7 to 13 are minimal. For side 7 there is a written proof that does not need a computer.
- **Not new:** the cuttings for side 7 (66 cubes) and side 11 (81 cubes), which George Sicherman found in 2014, and the numbers for sides 8, 9, 10 and 12, which were already listed in A128909 as the best known.
- **Not claimed as new:** sides up to 6. These cases are small enough for exhaustive enumeration, and related counts are in OEIS [A228202](https://oeis.org/A228202) and [A228267](https://oeis.org/A228267).

Two consequences for composite sides:

- A128909 asks for a composite number mk with a(mk) < a(m) + a(k) − 1. **There is none up to 12.** For 4, 6, 8, 9, 10 and 12, equality holds.
- Math Magic asks for a composite n with g(n) ≠ g(p), where p is the smallest prime factor of n. There is none up to 12 either. For even n, g(n) = 8. For n = 9, a cutting with a common divisor is a scaled cutting of side 3 and has at least 20 cubes, and any other has at least 39, so g(9) = g(3) = 20.

## Status

- The cutting for side 13, the proofs, the Lean formalization and the programs were produced by Claude, an AI model made by Anthropic, at the request of the repository owner.
- **No human mathematician has reviewed this work yet.** Corrections are welcome; please open an issue.
- The Lean statements allow the small cubes to be rotated and placed at any real position.
- A search on 23 December 2026 (Math Magic, OEIS, arXiv, GitHub, web) found no earlier proof for sides 7 to 13 and no better cutting for side 13. That does not rule out unpublished or unindexed work.

## Why side 7 needs 66 cubes

![The red cells](images/red-cells.png)

1. Push every cube that is exactly 1 away from a wall to that wall. The number of cubes stays the same.
2. Paint the 27 cells red whose coordinates are all 2, 4 or 6. Now every cube of side 2 or 3 covers exactly one red cell.
3. A cube of side 4 covers 8 red cells, including the central one. So there is at most one, and it leaves 19 red cells.
4. Five cubes of side 3 leave 14 red cells. At least two of these are squeezed between them (black in the picture) and cannot be used, so there are at most 12 cubes of side 2.
5. That is 1 + 5 + 12 = 18 cubes and 48 unit cubes, 66 in total. Every other combination gives at least 66 as well.

Step 4 is the key. The 27 red cells correspond to the 8 corners, 12 edges, 6 faces and the body of a cube. The full proof is in [`PROOF.md`](PROOF.md), Section 5. Section 8 explains why 71, the value in A128909 and in a published contest solution, is not the minimum.

For the larger sides the lower bounds are computer-assisted: integer weights on the cells limit how much the large cubes can save. Checking the weights needs only additions and comparisons.

## Contents

| Path | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | Written proofs and explanation of the certificates ([Chinese version](PROOF.zh.md)) |
| [`lean/`](lean/) | Lean 4 formalization for sides 2 to 13 |
| [`demo/index.html`](demo/index.html) | Interactive 3D page. Download it and open it in a browser; it works offline ([Chinese version](demo/index.zh.html)) |
| [`data/cuts/`](data/cuts/) | Coordinates of all cuttings, as lists of [side, x, y, z] starting at 0 |
| [`data/certs/`](data/certs/) | Weight certificates for the lower bounds |
| [`data/cpsat/`](data/cpsat/) | Logs of the second method for sides 12 and 13 |
| [`prove/`](prove/) | Programs that find the certificates, and the second method |
| [`verify/`](verify/) | Independent checks |

## Checking it yourself

**Lean** (Lean 4.36.0, Mathlib v4.36.0). In `lean/`:

```bash
lake exe cache get
```

```bash
lake build
```

The build ends by printing the axioms used by the main theorems. They are `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. There is no `sorry` and no `native_decide`. See [`lean/README.md`](lean/README.md) for the exact statements.

**Cuttings.** Two programs that share no code:

```bash
python3 verify/check_cuts.py
```

```bash
g++ -O2 -o check_cuts verify/check_cuts.cpp && for n in 2 3 4 5 6 7 8 9 10 11 12 13; do ./check_cuts $n data/cuts/n$n.json; done
```

**Lower bounds.** The certificates, checked with integer arithmetic only:

```bash
g++ -O2 -o check_cert verify/check_cert.cpp && for n in 2 3 4 5 6 7 8 9 10 11 12 13; do ./check_cert data/certs/n$n.txt; done
```

The written proof for side 7, checked on actual cells for all placements of the cubes of side 3:

```bash
python3 verify/hand7_corners.py
```

**Second method.** It uses the solver CP-SAT without the weights and gives the same lower bound for every side. The programs need two packages:

```bash
pip install ortools highspy
```

Side 7 takes about a minute:

```bash
python3 prove/cpsat.py 7 300 4 raw
```

Sides 12 and 13 are split into cases. These commands run them from scratch. Side 13 takes about half an hour on 4 cores:

```bash
python3 prove/cpsat_split.py 12 33 200 4 my-n12.txt
```

```bash
python3 prove/cpsat_order.py 13 109 25 4 data/cpsat/order13.txt my-n13.txt
```

A spot check of the case distinction for side 13, which follows actual cuttings through the cases:

```bash
python3 verify/walk13.py
```

## License

[Apache License 2.0](LICENSE). The pages in `demo/` include [three.js](https://threejs.org), which is under the MIT license.
