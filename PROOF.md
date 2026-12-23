# Proofs

[中文版](PROOF.zh.md)

**Problem.** Cut an $n\times n\times n$ cube into smaller cubes with integer sides whose greatest common divisor is 1. Let $a(n)$ be the smallest possible number of cubes.

An *s-cube* is a small cube of side $s$, and a *cutting* is a way to cut the big cube as in the problem. The big cube is divided into unit cells $(x,y,z)$ with coordinates from 1 to $n$.

**Counting savings.** Unit cubes alone need $n^3$ cubes. Each $s$-cube replaces $s^3$ unit cubes, so it **saves** $s^3-1$: a 2-cube saves 7, a 3-cube 26, a 4-cube 63 and a 5-cube 124. Therefore

$$\text{number of cubes}=n^3-\text{total savings}.$$

"At least 66 cubes for side 7" means "savings of at most $343-66=277$".

---

## 1. Only integer positions matter

The small cubes may be placed anywhere, even rotated. This gives nothing new.

**No cube is tilted.** Suppose some cubes are not parallel to the big cube, and let $v$ be a vertex of the convex hull of the union of all tilted cubes.

- Near $v$, the big cube and each cube that is not tilted are unions of octants cut out by the three planes through $v$ parallel to the faces of the big cube. So near $v$ the part left for the tilted cubes is also a union of whole octants.
- Since $v$ is a vertex of the hull, no segment inside the hull has $v$ in its interior. Two different octants point in opposite directions along some axis, so together they would give such a segment. Hence the part left for the tilted cubes is exactly one octant.
- Every tilted cube containing $v$ has $v$ as a vertex and fills exactly one eighth of a small ball around $v$. So there is only one such cube, and it fills the octant. Then it is parallel to the big cube, a contradiction.

**All coordinates are integers.** If some cube has a non-integer left coordinate, choose one with the smallest such coordinate $t>0$. Another cube touches its left face, with right coordinate $t$ and left coordinate $t$ minus an integer. That is a smaller non-integer coordinate, a contradiction. The other two directions are the same.

So every cube consists of whole cells.

---

## 2. Pushing cubes to the walls

**Pushing lemma.** Every cutting can be replaced by one with the same number of cubes of each side in which no $s$-cube with $2\le s\le n-2$ is at distance exactly 1 from a wall.

*Proof.* If there is an $(n-1)$-cube, all other cubes are unit cubes and there is nothing to do. Otherwise take all cubes of side at least 2. If a cube is at distance exactly 1 from a wall, push it to that wall (if this holds for both opposite walls, choose the lower one). Do this in all three directions.

No two cubes overlap afterwards. Two disjoint cubes $A$ and $B$ are separated in some direction, with $A$ before $B$, say. The cube $B$ moves back only if it is at distance 1 from the lower wall, but $A$ has side at least 2 and lies between them. For the same reason $A$ does not move forward. So $A$ is still before $B$. Finally, fill the remaining cells with unit cubes. The volume is unchanged, so their number is unchanged. ∎

A cutting as in the lemma is called *pushed*. For $n=7$, a 2-cube then has only four possible intervals in each direction (1–2, 3–4, 4–5, 6–7), a 3-cube has three (1–3, 3–5, 5–7) and a 4-cube has two (1–4, 4–7).

If a cutting contains an $(n-1)$-cube, all other cubes are unit cubes and there are $n^3-(n-1)^3+1$ cubes. For $n\ge4$ this is more than the numbers below, so from Section 5 on this case is left out.

---

## 3. Side 5: 50 cubes

In a pushed cutting a 2-cube occupies 1–2 or 4–5 in each direction, and a 3-cube 1–3 or 3–5. So **every cube of side 2 or 3 sits in a corner of the big cube**.

- There are 8 corners, so there are at most 8 such cubes.
- Every 3-cube covers the central cell, so there is at most one.

The savings are at most $26+7\cdot7=75$, and $125-75=50$. This is attained by one 3-cube and seven 2-cubes in the corners, and 42 unit cubes. ∎

## 4. Sides 2, 3 and 4

- $n=2$: only unit cubes are allowed, so 8 cubes.
- $n=3$: every 2-cube covers the central cell, so there is at most one, and $27-7=20$.
- $n=4$: with a 3-cube there are 38 cubes. Otherwise the 2-cubes of a pushed cutting sit in the 8 corners. If all 8 were used, every side would be 2. So there are at most seven, and $64-49=15$.

---

## 5. Side 7: 66 cubes

### 5.1 Red cells

Paint the $3\times3\times3=27$ cells red whose coordinates are all 2, 4 or 6. In a pushed cutting:

| cube | intervals in each direction | red cells covered |
|---|---|---|
| 2-cube | 1–2, 3–4, 4–5, 6–7 | exactly 1 |
| 3-cube | 1–3, 3–5, 5–7 | exactly 1 |
| 4-cube | 1–4, 4–7 | exactly 8, including the central cell |

- **With a 5-cube:** it sits in a corner, and what is left has thickness 2, so all other cubes have side 1 or 2. The 5-cube covers 8 red cells, so there are at most 19 2-cubes. The savings are at most $124+133=257$, which means at least 86 cubes.
- **There is at most one 4-cube**, since each covers the central cell.

What remains are 2-, 3- and 4-cubes. There are 27 red cells, so the number of 2-cubes and 3-cubes together is at most 27. This is not enough. The next step is the key.

### 5.2 Red cells and faces

A cube has 8 corners, 12 edges, 6 square faces and 1 body. These are also **27 parts**, called *faces* from now on. Match them with the red cells: coordinate 2 means "low end", 6 means "high end", and 4 means "middle", which includes both ends. For example, $(2,2,2)$ is a corner, $(4,2,2)$ an edge, $(4,4,2)$ a square and $(4,4,4)$ the whole cube.

In this way every 3-cube and every 2-cube corresponds to one face, given by the red cell that it covers.

**Fact 1.** The faces of two disjoint 3-cubes have no common corner.

*Proof.* Suppose they have one. In each direction, the two 3-cubes are then at the same end or at least one of them is in the middle. In both cases their intervals overlap (1–3 and 3–5 share 3, and 3–5 and 5–7 share 5). So the cubes overlap. ∎

Call a face **tiled** if its corners are partitioned by the faces of some of the 3-cubes that lie inside it.

**Fact 2.** If the face $R$ is tiled, no 2-cube covers the red cell of $R$.

*Proof.* Suppose a 2-cube does. In each direction where $R$ is in the middle, the 2-cube occupies 3–4 or 4–5, so it leans to the low or to the high end. Choose the corner $e$ of $R$ to which it leans in all these directions. This $e$ belongs to the face $Q$ of some 3-cube, with $Q$ inside $R$. In each direction:

- $R$ is at one end: then $Q$ is at the same end, and the intervals overlap.
- $R$ and $Q$ are both in the middle: the 3-cube occupies 3–5, which meets both 3–4 and 4–5.
- $R$ is in the middle and $Q$ is at an end: it is the end to which the 2-cube leans. The intervals are 1–3 and 3–4, or 5–7 and 4–5, and they overlap.

So the 2-cube and the 3-cube overlap, a contradiction. ∎

Let $k$ be the number of 3-cubes and $t$ the number of tiled faces. The face of each 3-cube is itself tiled, so $t\ge k$. By Fact 2, **there are at most $27-t$ 2-cubes**.

### 5.3 No 4-cube

The savings are at most $26k+7(27-t)$. We need this to be at most 277, that is $7t\ge26k-88$. By Fact 1 the faces of the 3-cubes use different corners, so $k\le8$.

- **$k\le3$:** $26k\le78\lt88$.
- **$k=4$:** $t\ge4$, and $28\ge16$.
- **$k=5$:** we need $t\ge6$, one tiled face besides the five faces themselves.
  - If all 8 corners are used, the whole cube is tiled.
  - Otherwise at most 7 corners are used. None of the five faces is a square, since a square uses 4 corners and leaves at most 3 for the other four faces. So the faces are single corners and edges, with at most two edges. If two single corners are adjacent, the edge between them is tiled. Colour the corners black and white like a chessboard, 4 of each. Adjacent corners have different colours, and each black corner is adjacent to all white corners except the opposite one.
    - No edge, 5 single corners: both colours occur, and one colour occurs at least 3 times. So there is an adjacent pair.
    - One edge, 4 single corners: without an adjacent pair they would be all 4 corners of one colour, but the edge already uses one of these.
    - Two edges, 3 single corners: the edges use 2 black and 2 white corners. The single corners are two of one colour and one of the other, and this one is adjacent to at least one of the two.
- **$k=6$:** we need $t\ge10$. Again there is no square. A face that is not tiled either contains an unused corner or cuts an edge (contains exactly one of the two corners of an edge that is the face of a 3-cube). A given corner lies in 8 faces. A given edge is cut by $2\cdot2\cdot2=8$ faces. The number of unused corners plus the number of edges is $8-6=2$. So at most 16 faces are not tiled, and $t\ge11$.
- **$k=7$:** in the same way at most 8 faces are not tiled, so $t\ge19\ge14$.
- **$k=8$:** every corner is the face of a 3-cube, all faces are tiled, and $t=27$.

### 5.4 One 4-cube

Let it occupy 1–4 in each direction, at the corner $O$. Any 2-cube or 3-cube disjoint from it must be entirely at the high end in some direction, so **its face does not contain $O$**. Of the 27 faces, 8 contain $O$, and 19 are left.

From now on $t$ counts only tiled faces that do not contain $O$. The savings are at most $63+26k+7(19-t)$, and we need $7t\ge26k-81$. Seven corners are available, so $k\le7$.

- **$k\le3$:** clear.
- **$k=4$:** $t\ge4$, and $28\ge23$.
- **$k=5$:** we need $t\ge7$, two tiled faces besides the five. There is no square, since only 3 corners would be left for four faces. Let $O$ be black. Then 3 black and 4 white corners are available.
  - 5 single corners: there are 3+2, 2+3 or 1+4 black and white ones. Each black one is non-adjacent to at most one white one, so there are at least $3\cdot1$, $2\cdot2$ or $1\cdot3$ adjacent pairs.
  - One edge, 4 single corners: the edge uses one corner of each colour, leaving 2 black and 3 white. The single corners are 2+2 or 1+3, with at least $2\cdot1$ or $1\cdot2$ adjacent pairs.
  - Two edges, 3 single corners: all 7 corners are used. One black and two white corners are single, so there is an adjacent pair and hence a tiled edge. Of the three squares that do not contain $O$, each of the two edges cuts only the one perpendicular to it. So at least one of these squares is tiled. Together there are two.
- **$k=6$:** we need $t\ge11$. Either one corner is unused, or exactly one 3-cube has an edge as its face. There are 8 faces that contain this corner or cut this edge, and at least one of them contains $O$: in the first case the whole cube, in the second case the smallest face containing $O$ and the end of the edge nearer to $O$. So at most 7 of the 19 faces are not tiled, and $t\ge12$.
- **$k=7$:** all 19 faces are tiled, and $t=19\ge15$.

So every cutting has at least 66 cubes. ∎

### 5.5 A cutting into 66 cubes

![A 7×7×7 cube cut into 66 cubes, pulled apart](images/side-7.png)

One 4-cube, five 3-cubes, twelve 2-cubes and 48 unit cubes: $1+5+12+48=66$. Here $k=5$ and $t=7$, and there are exactly $19-7=12$ 2-cubes. The coordinates are in [`data/cuts/n7.json`](data/cuts/n7.json). George Sicherman found a cutting with these numbers in 2014.

[`verify/hand7_corners.py`](verify/hand7_corners.py) checks the facts above on actual cells and enumerates all placements of the 3-cubes.

---

## 6. Sides 6 and 8 to 13: weights

For these sides the lower bounds are computer-assisted. A program finds integer weights, and checking them needs only additions and comparisons.

### 6.1 The eight-cube lemma

**Lemma.** Let $p$ divide $n$. If a cutting contains a cube whose side is not divisible by $p$, it contains at least 8 such cubes.

*Proof.* Call these cubes *special*. The sides of the cubes met by a line parallel to an edge add up to $n$. If the line met exactly one special cube, the sum would not be divisible by $p$. So every such line meets either no special cube or at least two.

Take the leftmost and the rightmost layer of cells that meet special cubes. No special cube meets both: it would reach from the first of these layers to the last, but a line through it meets another special cube, which would have to lie outside this range. In each of the two layers take, in the same way, the first and the last row that meet special cubes. Each of these rows meets at least two special cubes. This gives at least $2\cdot2\cdot2=8$. ∎

Since the greatest common divisor is 1, the lemma applies to every prime divisor $p$ of $n$.

### 6.2 Why weights prove a lower bound

Give every cell an integer weight such that **every admissible $s$-cube covers a total weight of at least $D(s^3-1)$**, where $D$ is a fixed positive integer. The total weight $W$ of all cells is fixed, so the savings are at most $W/D$. If $W\lt D(n^3-m+1)$, every cutting has at least $m$ cubes.

The condition includes unit cubes, which save 0, so a cell that may be a unit cube cannot have negative weight. Negative weights occur only on cells for which an earlier lemma has excluded a unit cube.

The proof in Section 3 has this form: weight 7 on each corner cell and 19 on the central cell, 75 in total.

One table of weights is usually not enough, so a certificate is a list of lemmas:

- Each lemma says "a pushed cutting that contains these particular cubes has at least $m$ cubes" and is proved by weights on the remaining cells.
- Afterwards these cubes, and their images under the 48 symmetries, need not be considered together in later lemmas.
- The last lemma fixes no cubes and is the statement we want.

For composite $n$ the eight-cube lemma gives extra weight: for a prime $p$ dividing $n$, count $s^3$ for each cube, or $s^3-1$ if $p$ does not divide $s$. The sum is at most $n^3-8$.

| side | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| number of lemmas | 1 | 1 | 1 | 14 | 15 | 41 | 62 | 87 | 49 | 149 | 493 |

All certificates are in [`data/certs/`](data/certs/). They are checked by a C++ program and by a checker written in Lean, whose correctness is proved in Lean.

---

## 7. The second method

Every lower bound was also obtained in a second way, with the constraint solver CP-SAT and without the weights. Here one has to trust the solver.

| side | what was used |
|---|---|
| 2 to 9 | only the conditions of the problem ([`cpsat.py`](prove/cpsat.py)) |
| 10 | pushing and the eight-cube lemma |
| 11 | pushing |
| 12 | pushing, the eight-cube lemma and symmetry, split into cases by the largest cube and then by the cubes in the corners ([`cpsat_split.py`](prove/cpsat_split.py)) |
| 13 | pushing and symmetry, split into 52 cases by the first class of placements that occurs, then further where necessary ([`cpsat_order.py`](prove/cpsat_order.py)) |

For side 13, 49 of the 52 cases were excluded directly. The other three were split repeatedly by "contains this cube" and "does not contain it", up to 31 levels deep. Counting all subcases, there are 264 cases, and all of them are impossible. The order of the classes was taken from the first method. It affects the speed but not correctness, since the solver decides every case again.

The logs for sides 12 and 13 are in [`data/cpsat/`](data/cpsat/). A case that ran out of time was split further and never counted as excluded.

---

## 8. Why 71 is not the minimum for side 7

A [published contest solution](https://www.chiuchang.org.tw/download/iwymic/777.pdf) (in Chinese) gives 71 as the minimum for side 7, and OEIS [A128909](https://oeis.org/A128909) lists 71 as well. The solution also distinguishes cases by the numbers of 4-cubes and 3-cubes. The gap is in step (iii), one 4-cube and five 3-cubes. It starts from the arrangement with one 4-cube and seven 3-cubes in the eight corners, replaces two of the 3-cubes by 2-cubes, and concludes that there are at most eleven 2-cubes.

This assumes that the remaining 3-cubes stay in the corners. They can also move to the middle of an edge (interval 3–5), and then twelve 2-cubes fit. Step (viii), without a 4-cube, has the same gap.

| case | 2-cubes, claimed | 2-cubes, actual | total, claimed | total, actual |
|---|---|---|---|---|
| (iii) one 4-cube, five 3-cubes | 11 | **12** | 73 | **66** |
| (viii) no 4-cube, five 3-cubes | 18 | **21** | 87 | **66** |
