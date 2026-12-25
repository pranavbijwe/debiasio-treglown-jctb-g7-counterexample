# Disproof of DeBiasio–Treglown Problem 4.3 at $`n = 7`$

**Primary source.** Louis DeBiasio and Andrew Treglown, *Arbitrary orientations of Hamilton cycles in directed graphs of large minimum degree*, *Journal of Combinatorial Theory, Series B*, Vol. 183 (October 2026), `DOI: 10.1016/j.jctb.2026.10.004`, `arXiv:2505.09793v2`, **Section 4 ("Concluding remarks"), Problem 4.3** (pp. 18–19), and **Proposition 4.2** for the exceptional family $`F_{2m+1}`$.

**Verbatim Problem 4.3.** *Is the following true? For all $`n \geq 2`$, every $`n`$-vertex digraph $`G`$ with $`\delta(G) \geq n - 1`$ contains every orientation of a Hamilton path unless the path is anti-directed and $`G`$ is isomorphic to the digraph $`F_{2m+1}`$ in Proposition 4.2, or one of Grünbaum's three exceptional tournaments on $`3, 5, 7`$ vertices respectively. In particular, if $`n`$ is even, then every $`n`$-vertex digraph $`G`$ with $`\delta(G) \geq n - 1`$ contains every orientation of a Hamilton path.*

---

## 1. The counterexample $`G_7`$

Let $`H := C_3[\overline{K}_2, \overline{K}_2, \overline{K}_2]`$ be the cyclic blow-up of the directed 3-cycle on three independent parts of size 2, and let

```math
A = \{1,2\}, \qquad B = \{3,5\}, \qquad C = \{0,6\}, \qquad z = 4.
```

The arcs of $`H`$ are all arcs from $`C`$ to $`B`$, from $`B`$ to $`A`$, and from $`A`$ to $`C`$ (12 arcs). The digraph $`G_7`$ is obtained from $`H`$ by adding the universal **bidirectional** vertex $`z = 4`$: all 12 arcs $`zu`$ and $`uz`$ for $`u \in A \cup B \cup C`$. Equivalently,

```math
G_7 := C_3[\overline{K}_2, \overline{K}_2, \overline{K}_2] + z,
\qquad |E(G_7)| = 12 + 12 = 24.
```

The $`7 \times 7`$ adjacency matrix (entry 1 at $`(i,j)`$ means $`i \to j`$; rows and columns indexed by $`0,1,2,3,4,5,6`$):

```text
     0 1 2 3 4 5 6
0:   0 0 0 1 1 1 0
1:   1 0 0 0 1 0 1
2:   1 0 0 0 1 0 1
3:   0 1 1 0 1 0 0
4:   1 1 1 1 0 1 1
5:   0 1 1 0 1 0 0
6:   0 0 0 1 1 1 0
```

Row strings: `0001110`, `1000101`, `1000101`, `0110100`, `1111011`, `0110100`, `0001110`.

The 24 arcs are $`C \to B \to A \to C`$ (12 arcs) together with $`4 \leftrightarrow u`$ for every $`u \neq 4`$ (12 arcs). The 18 non-arcs are the six ordered pairs inside a part ($`0 \leftrightarrow 6`$, $`3 \leftrightarrow 5`$, $`1 \leftrightarrow 2`$) and the 12 reverse inter-part arcs.

## 2. Theorem (Disproof of Problem 4.3 at $`n = 7`$)

$`G_7`$ is a loopless 7-vertex digraph satisfying:

1. $`\delta^0(G_7) = 3 = \frac{n-1}{2}`$ and $`\delta(G_7) = 6 = n - 1`$;
2. $`G_7`$ contains **no anti-directed Hamilton path** (it misses both anti-directed orientations of $`P_7`$, and indeed no other orientation);
3. $`G_7`$ is isomorphic neither to $`F_7`$ (or its converse), nor to $`QR_7`$ (or its converse), nor to any tournament.

Consequently the universal statement *"For all $`n \geq 2`$ ..."* of Problem 4.3 is **false**, with $`n = 7`$ as an explicit counterexample.

## 3. Proof

### 3.1 Degrees and non-isomorphism (computer-free)

Every $`u \in A \cup B \cup C`$ has 2 out-neighbours in the next part plus $`z`$ ($`d^+(u) = 3`$), and 2 in-neighbours in the preceding part plus $`z`$ ($`d^-(u) = 3`$), so $`d(u) = 6`$. Vertex $`z = 4`$ satisfies $`d^+(z) = d^-(z) = 6`$ and $`d(z) = 12`$. Hence $`\delta^0(G_7) = 3 = (n-1)/2`$ and $`\delta(G_7) = 6 = n - 1`$.

For non-isomorphism, compare exact invariants:

- **Arc counts.** $`|E(G_7)| = 24`$; $`|E(F_7)| = 12 + 3 + 3 + 2 + 2 + 1 = 23`$; every 7-vertex tournament has $`\binom{7}{2} = 21`$ arcs. An isomorphism preserves the arc count.
- **Universal bidirectional vertex.** $`z = 4`$ has total degree 12 (equivalently, $`4 \leftrightarrow u`$ for all six other vertices). Every vertex of $`F_7`$ has total degree at most 8 (the degree multiset is $`\{8,8,6,6,6,6,6\}`$), so $`F_7`$ has no universal bidirectional vertex. Every vertex of a 7-vertex tournament has total degree 6.
- **Mutual pair.** $`(0,4)`$ is a bidirectional pair ($`0 \to 4`$ and $`4 \to 0 \in E(G_7)`$), whereas a tournament has at most one arc between any two distinct vertices.

Thus $`G_7`$ is isomorphic to none of the exceptions listed in Problem 4.3.

### 3.2 No anti-directed Hamilton path: 10-line computer-free structural proof

Recall that $`G_7`$ is self-converse: the permutation swapping the parts $`B = \{3,5\}`$ and $`A = \{1,2\}`$ (e.g. $`3 \leftrightarrow 1`$, $`5 \leftrightarrow 2`$, fixing $`C`$ and $`z`$) reverses every arc. Hence it suffices to rule out the anti-directed orientation

```math
P = (v_1 \to v_2 \leftarrow v_3 \to v_4 \leftarrow v_5 \to v_6 \leftarrow v_7),
```

which has 4 sources $`v_1,v_3,v_5,v_7`$ and 3 sinks $`v_2,v_4,v_6`$; the reverse orientation is then excluded by applying the self-converse symmetry.

1. **Part lemma (key structural claim).** For any directed arc $`u \to w`$ in $`H = G_7 - z`$, if $`u \in X`$ then $`w`$ lies in the unique out-neighbour part $`Y`$ of $`X`$; conversely any arc entering $`w`$ starts in the unique in-neighbour part $`X`$ of $`Y`$, and any arc leaving $`u`$ ends in $`Y`$.
2. **Consequence (localization).** Hence every anti-directed path $`Q`$ in $`H`$ with $`\lvert V(Q) \rvert \geq 2`$ alternates between two consecutive parts $`(X, Y)`$ with $`X \to Y`$, sources in $`X`$ and sinks in $`Y`$; since $`\lvert X \rvert = \lvert Y \rvert = 2`$, we get $`\lvert V(Q) \rvert \leq 4`$.
3. **Deleting $`z`$.** If $`P`$ existed, $`P - z`$ would be a spanning linear forest of $`H`$ consisting of one or two anti-directed path components whose vertex sets sum to 6.
4. **Positions $`z \in \{v_1, v_7\}`$.** Then $`P - z`$ contains an anti-directed path component on 6 vertices, contradicting $`\lvert V(Q) \rvert \leq 4`$.
5. **Positions $`z \in \{v_2, v_6\}`$.** Then $`P - z`$ has a component on 5 vertices (and an isolated vertex), again contradicting $`\lvert V(Q) \rvert \leq 4`$.
6. **Positions $`z \in \{v_3, v_5\}`$.** Then $`P - z`$ has components of sizes 4 and 2. By step 2 the 4-vertex component exhausts two entire parts of $`H`$ (two vertices in each), so both vertices of the 2-vertex component lie in the third part.
7. **Independent parts.** Each part of $`H`$ is an independent set (no arcs inside a part), so those two vertices of the third part induce no edge — contradiction.
8. **Position $`z = v_4`$.** Then $`P - z`$ consists of two 3-vertex paths $`Q_1 = (v_1 \to v_2 \leftarrow v_3)`$ and $`Q_2 = (v_5 \to v_6 \leftarrow v_7)`$, each having two sources and one sink.
9. **Structure of $`Q_1`$.** By step 2, the two sources $`v_1, v_3`$ exhaust a part $`X_1`$ and the sink $`v_2`$ lies in $`X_2`$ with $`X_1 \to X_2`$; the three unused vertices of $`H`$ consist of one vertex of $`X_2`$ and both vertices of the third part $`X_3`$, where $`X_2 \to X_3`$.
10. **Contradiction from $`Q_2`$.** For $`Q_2`$ to have two sources in one part and its sink in the out-neighbour part, its two sources must be the two remaining vertices of $`X_3`$, forcing its sink to lie in $`X_1`$; but $`X_1`$ was already exhausted by $`v_1, v_3`$ (equivalently, $`Q_2`$'s sink sits in $`X_2`$ while the arcs go $`X_2 \to X_3`$, not $`X_3 \to X_2`$). Contradiction. $`\blacksquare`$

### 3.3 Independent machine verification

The absence of anti-directed Hamilton paths was also verified by brute force over all $`7! \times 2^6 = 5040 \times 64`$ vertex orders and orientations: exactly **62 of 64** orientations of $`P_7`$ occur in $`G_7`$, and the two missing ones are precisely

```math
(+, -, +, -, +, -) \quad\text{and}\quad (-, +, -, +, -, +).
```

The Lean 4 formalization proves the part-transition obstruction directly for every pair of bijective path maps $`p : \mathrm{Fin}\,7 \to \mathrm{Fin}\,7`$, covering both orientations.

## 4. Stronger properties and complete classification at $`n = 7`$

### 4.1 Extremal and symmetry properties

- **Stronger semi-degree:** $`G_7`$ satisfies $`\delta^0(G_7) = 3 = (n-1)/2`$, not merely the total-degree condition $`\delta(G_7) = 6 = n - 1`$.
- **Self-converse and automorphisms:** $`G_7 \cong G_7^{\mathrm{op}}`$ and $`\lvert \mathrm{Aut}(G_7) \rvert = 24`$ (isomorphic to $`C_3 \ltimes C_2^3`$, with element orders $`1, 7, 8, 8`$).
- **Edge-minimal for $`\delta \geq 6`$:** deleting any of the 24 arcs of $`G_7`$ produces a vertex of total degree at most 5. (If the deleted arc avoids $`z`$, both endpoints drop from 6 to 5; if it is $`z \to u`$ or $`u \to z`$, then $`u`$ drops from 6 to 5.)
- **Edge-maximal for avoiding anti-directed Hamilton paths:** adding any of the 18 non-arcs of $`G_7`$ creates **both** anti-directed Hamilton paths. Explicit witnesses for all 18 non-arcs are kernel-checked in the Lean file (for example, adding $`1 \to 2`$ gives witnesses $`(0,3,4,6,1,2,5)`$ for $`(+,-,+,-,+,-)`$ and $`(0,1,2,3,4,6,5)`$ for $`(-,+,-,+,-,+)`$; adding $`3 \to 0`$ gives $`(1,0,3,2,4,5,6)`$ and $`(0,3,1,5,2,4,6)`$).

### 4.2 Exact classification of $`n = 7`$, $`\delta \geq 6`$ anti-directed avoiders

Solving the exact SAT instance for 7-vertex digraphs with $`\delta \geq 6`$ avoiding the 4-source orientation $`(+,-,+,-,+,-)`$, with full isomorphism-class blocking, terminates UNSAT after exactly **three** isomorphism classes (`verify/classify7_anti.py`, log in `verify/classify7_anti.log`):

| Class | Arcs | Total-degree multiset | Automorphisms | Self-converse |
| --- | ---: | --- | ---: | --- |
| $`F_7`$ (Proposition 4.2) | 23 | $`\{8,8,6,6,6,6,6\}`$ | 12 | yes |
| $`G_7`$ (new) | 24 | $`\{12,6,6,6,6,6,6\}`$ | 24 | yes |
| $`QR_7`$ (Grünbaum's Paley tournament) | 21 | $`\{6,6,6,6,6,6,6\}`$ | 21 | yes |

All three classes are self-converse, so they also avoid the reversed anti-directed orientation. Since every anti-directed-Hamilton-path avoider avoids $`(+,-,+,-,+,-)`$, the list is complete: **the only $`n = 7`$, $`\delta \geq 6`$ digraphs without an anti-directed Hamilton path, up to isomorphism, are $`F_7`$, $`G_7`$, and $`QR_7`$.** In particular $`G_7`$ is the unique additional 7-vertex exception beyond the families already listed in Problem 4.3.

### 4.3 Sharpness of $`k = 2`$ in the family $`C_3[\overline{K}_k, \overline{K}_k, \overline{K}_k] + z`$

For the family $`C_3[\overline{K}_k, \overline{K}_k, \overline{K}_k] + z`$ ($`n = 3k + 1`$), every non-$`z`$ vertex has degree $`2k + 2`$, while $`n - 1 = 3k`$. Hence $`\delta \geq n - 1`$ holds exactly when $`2k + 2 \geq 3k`$, i.e. $`k \leq 2`$. For $`k = 1`$ ($`n = 4`$) the digraph contains all $`2^3 = 8`$ orientations of $`P_4`$; for $`k \geq 3`$ the degree condition fails. Thus $`k = 2`$ is the unique member of this family giving a counterexample.

## 5. Scope: what remains open

The counterexample refutes the universal statement *"For all $`n \geq 2`$"* of Problem 4.3. Two weakened questions are **not** settled here and remain open:

- the **even-$`n`$ sub-question** (*"In particular, if $`n`$ is even, then every $`n`$-vertex digraph $`G`$ with $`\delta(G) \geq n - 1`$ contains every orientation of a Hamilton path"*);
- the **sufficiently-large-$`n`$** variant, i.e. whether $`G_7`$ is a sporadic small-order exception at $`n = 7`$ analogous to Grünbaum's $`T_3, T_5, T_7`$.

## 6. Verification summary

| Gate | Exact check | Result |
| --- | --- | --- |
| Lean 4 formalization | Standalone zero-Mathlib `lean/DeBiasioG7Counterexample.lean` (Lean 4.37.1, `set_option autoImplicit false`); exhaustive `#print axioms` on every public theorem | **PASS**: 42 theorems checked, 0 warnings, 0 sorrys, 0 custom axioms, 0 `native_decide`, 1 inhabited structure `Path7`, compiles in about 1 second |
| Lean content | Matrix equivalence, no loops, semi-degree 3, total degree at least 6, arcs 24; no anti-directed plus or minus Hamilton path (structural 7-position proof plus self-converse symmetry); non-isomorphism to $`F_7`$ and every tournament; edge-minimality and edge-maximality with explicit witnesses; $`K_7`$ and directed-path positive controls | **PASS** |
| Exact Python verifier | `verify/verify_g7.py` (pure standard library): all $`7! \times 2^6`$ orientation checks; $`7!`$ isomorphism checks against $`F_7, F_7^{\mathrm{op}}, QR_7, QR_7^{\mathrm{op}}`$; $`\lvert \mathrm{Aut}(G_7) \rvert = 24`$; self-converse; all 24 arc deletions and 18 non-arc additions; 9 Red-Beam positive and planted-error controls | **PASS** in under 1 second |
| Classification (optional) | `verify/classify7_anti.py` (requires `python-sat`); log in `verify/classify7_anti.log` | **UNSAT after 3 classes** ($`F_7, G_7, QR_7`$) |
| One-command replay | `bash verify/replay.sh` runs the exact Python verifier and the Lean compile and strict audit | **exit 0 iff all checks pass** |

## 7. Reproduce

```bash
bash verify/replay.sh
```

Requirements: `lean` (Lean 4.37.1, zero Mathlib) and `python3` (standard library only). The optional classification script additionally needs `python-sat`.

## 8. Files

- `PROOF.md` — this complete proof and classification summary.
- `lean/DeBiasioG7Counterexample.lean` — standalone Lean 4 formalization of the structural obstruction, extremality, and non-isomorphism pillars.
- `verify/verify_g7.py` — exact Python verifier (full $`7! \times 2^6`$ enumeration, isomorphism classes, extremality, 9 Red-Beam controls).
- `verify/audit_lean.py` — deterministic Lean 4 audit gate (forbidden tokens, `autoImplicit`, exhaustive `#print axioms`, anti-vacuity).
- `verify/replay.sh` — one-command replay.
- `verify/classify7_anti.py` and `verify/classify7_anti.log` — optional 3-class $`n = 7`$ SAT classification.
- `SPEC.lock.md`, `DECISION_CARD.md` — frozen primary-source definitions and convention decisions.
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.
