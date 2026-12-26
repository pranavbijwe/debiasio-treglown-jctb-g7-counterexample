# Disproof of DeBiasio–Treglown Problem 4.3 at $`n = 7`$

**Disproof of Problem 4.3 (Section 4) of Louis DeBiasio and Andrew Treglown, *Arbitrary orientations of Hamilton cycles in directed graphs of large minimum degree*, *J. Combin. Theory Ser. B*, Vol. 183 (October 2026), `DOI: 10.1016/j.jctb.2026.10.004`, `arXiv:2505.09793v2` — via the extremal 7-vertex digraph $`G_7 = C_3[\overline{K}_2, \overline{K}_2, \overline{K}_2] + z`$.**

Problem 4.3 asks whether every $`n`$-vertex digraph $`G`$ with $`\delta(G) \geq n - 1`$ contains every orientation of a Hamilton path unless the path is anti-directed and $`G`$ is isomorphic to $`F_{2m+1}`$ (Proposition 4.2) or to one of Grünbaum's three exceptional tournaments. The answer is **no at $`n = 7`$**: $`G_7`$ has $`\delta(G_7) = 6 = n - 1`$ (and even $`\delta^0(G_7) = 3 = (n-1)/2`$), contains **no anti-directed Hamilton path**, yet is isomorphic to none of those exceptions.

## The counterexample

Let $`A = \{1,2\}`$, $`B = \{3,5\}`$, $`C = \{0,6\}`$, $`z = 4`$. Start with the cyclic blow-up $`H = C_3[\overline{K}_2, \overline{K}_2, \overline{K}_2]`$ whose 12 arcs are all arcs $`C \to B \to A \to C`$, and add the universal bidirectional vertex $`z = 4`$ (all 12 arcs $`4 \leftrightarrow u`$, $`u \neq 4`$). Total: 24 arcs.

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

## Main results

- **Degrees:** $`d^+(u) = d^-(u) = 3`$ for $`u \neq 4`$, $`d^+(4) = d^-(4) = 6`$; hence $`\delta^0(G_7) = 3 = \frac{n-1}{2}`$ and $`\delta(G_7) = 6 = n - 1`$.
- **No anti-directed Hamilton path (both orientations):** only 62 of the 64 orientations of $`P_7`$ occur in $`G_7`$; the two missing orientations are exactly $`(+,-,+,-,+,-)`$ and $`(-,+,-,+,-,+)`$. A 10-line computer-free structural proof is in `PROOF.md`: every anti-directed path in $`H = G_7 - z`$ lies in two consecutive 2-vertex parts (so has at most 4 vertices); deleting $`z`$ from a 7-vertex anti-directed Hamilton path leaves components summing to 6, and the possible size splits $`(6)`$, $`(5,1)`$, $`(4,2)`$, $`(3,3)`$ all fail, with $`(3,3)`$ forcing $`z = v_4`$ and an impossible reversed part transition.
- **Non-isomorphism:** $`G_7`$ has 24 arcs while $`F_7`$ has 23 and every 7-vertex tournament has 21; $`G_7`$ has a universal bidirectional vertex (degree 12), while $`F_7`$ has maximum total degree 8 and every 7-vertex tournament has total degree 6 at every vertex; and $`G_7`$ has a mutual pair $`(0,4)`$, absent from every tournament.
- **Symmetry and extremality:** $`G_7`$ is self-converse with $`\lvert \mathrm{Aut}(G_7) \rvert = 24`$. It is **edge-minimal** for $`\delta \geq 6`$ (deleting any of its 24 arcs creates degree at most 5) and **edge-maximal** for avoiding anti-directed Hamilton paths (adding any of the 18 missing arcs creates **both** anti-directed Hamilton paths).
- **Complete $`n = 7`$ classification:** up to isomorphism, the only 7-vertex digraphs with $`\delta \geq 6`$ avoiding the anti-directed Hamilton path are $`F_7`$ (23 arcs, degree multiset $`\{8,8,6,6,6,6,6\}`$, 12 automorphisms), $`G_7`$ (24 arcs, $`\{12,6,6,6,6,6,6\}`$, 24 automorphisms), and Grünbaum's Paley tournament $`QR_7`$ (21 arcs, $`\{6,6,6,6,6,6,6\}`$, 21 automorphisms). All three are self-converse.
- **Open scope:** the disproof refutes the universal statement *"For all $`n \geq 2`$"* of Problem 4.3. The even-$`n`$ sub-question (*"In particular, if $`n`$ is even..."*) and the sufficiently-large-$`n`$ variant remain open.

## Verification

| Gate | Exact check | Result |
| --- | --- | --- |
| Lean 4 formalization | Standalone zero-Mathlib `lean/DeBiasioG7Counterexample.lean` (Lean 4.37.1, `set_option autoImplicit false`), exhaustive `#print axioms` audit | **PASS**: 42 theorems, 0 warnings, 0 sorrys, 0 custom axioms, 0 `native_decide`, compiles in about 1 second |
| Exact Python verifier | `verify/verify_g7.py`: exhaustive $`7! \times 2^6 = 5040 \times 64`$ orientation check, $`7!`$ isomorphism checks against $`F_7, F_7^{\mathrm{op}}, QR_7, QR_7^{\mathrm{op}}`$, extremality, and 9 Red-Beam positive and planted-error controls | **PASS** in under 1 second |
| Classification (optional) | `verify/classify7_anti.py` (requires `python-sat`); saved output `verify/classify7_anti.log` | **UNSAT after 3 classes** |
| One-command replay | `bash verify/replay.sh` runs the exact verifier and Lean compile and strict audit | **exit 0 iff all checks pass** |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/DeBiasioG7Counterexample.lean`, zero Mathlib, 42 theorems):** For the concrete 7-vertex digraph $`G_7`$ on `Fin 7`, the Lean file gives an end-to-end kernel proof of the $`n = 7`$ counterexample properties: equivalence of the part-map and explicit adjacency-matrix definitions (`g7`, `g7Mat`, `g7_eq_matrix`), looplessness, exact semidegree/total-degree/arc-count theorems (`g7_semiDegree`, `g7_delta`, `g7_totalDeg_values`, `g7_arcCount`, `g7_universal`, `g7_mutual_pair`), self-converse anti-automorphism (`conj`, `g7_anti_auto`), non-existence of both anti-directed Hamilton paths over all bijections `Fin 7 -> Fin 7` via the part-transition obstruction (`part3_arc_compat`, `part3_fiber_le2`, `three_part_eq_false`, `no_antiPlus`, `no_antiMinus`, `g7_no_antiDirected_hamilton_path`), non-isomorphism to the explicit $`F_7`$ digraph and to every 7-vertex tournament (`f7`, `qr7`, `Iso`, `IsTournament`, `g7_not_iso_f7`, `g7_not_iso_tournament`, `tournament_totalDeg_le_six`), edge-minimality for $`\delta \geq 6`$ (`g7_edge_minimal`), edge-maximality via explicit 18-pair witnesses (`g7_edge_maximal`), and positive controls (`k7_has_both_antiDirected`, `g7_has_directed_hamilton_path`, `g7_has_mixed_hamilton_path`).
- **Proved in prose / verified computationally outside Lean 4:** The exhaustive 64-orientation sweep of all $`7! \times 2^6`$ path orientations (showing 62/64 occur in $`G_7`$), the automorphism count $`\lvert \mathrm{Aut}(G_7) \rvert = 24`$, and the 9 Red-Beam controls are verified in `verify/verify_g7.py`. The exhaustive 3-class classification of all 7-vertex digraphs with $`\delta \geq 6`$ avoiding anti-directed Hamilton paths ($`F_7`$, $`G_7`$, $`QR_7`$) is established via SAT in `verify/classify7_anti.py` (`verify/classify7_anti.log`), not inside Lean 4. General-$`n`$ definitions of $`F_{2m+1}`$ (Proposition 4.2), Grünbaum's exceptional tournaments for $`n \in \{3, 5, 7\}`$, and the source-paper framing remain in prose (`PROOF.md`, `SPEC.lock.md`).

```bash
bash verify/replay.sh
```

Requirements: `lean` (Lean 4.37.1, zero Mathlib) and `python3` (standard library only). The optional classification script additionally needs `python-sat`.

## Repository layout

- `PROOF.md` — complete proof: definitions, computer-free 10-line structural argument, machine verification, stronger properties, complete $`n = 7`$ classification, and open scope.
- `lean/DeBiasioG7Counterexample.lean` — standalone Lean 4 formalization (part-map definition of $`G_7`$, degree and arc-count theorems, structural obstruction for both anti-directed orientations, non-isomorphism to $`F_7`$ and every tournament, edge-minimality and edge-maximality witnesses, $`K_7`$ and directed-path positive controls).
- `verify/verify_g7.py` — exact Python verifier (standard library only, 9 Red-Beam controls).
- `verify/audit_lean.py` — deterministic Lean 4 audit gate (forbidden tokens, `autoImplicit`, exhaustive `#print axioms`, anti-vacuity).
- `verify/replay.sh` — one-command replay of all checks.
- `verify/classify7_anti.py`, `verify/classify7_anti.log` — optional $`n = 7`$ 3-class SAT classification.
- `SPEC.lock.md`, `DECISION_CARD.md` — primary-source frozen definitions and convention decisions (digraphs allow double edges; total degree is in-degree plus out-degree; primary-source numbering is Section 4, Proposition 4.2, Problem 4.3).
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.

## Transparent AI Disclosure

Sole human author: **Pranav Bijwe** (MIT License). This repository was produced with AI systems under his direction:

- **Gemini 4 Neon**: orchestration, the 10-line computer-free structural proof, extremality analysis, and isolated 5-Gate Blind Skeptical Referee verification.
- **DeepSeek**: counterexample discovery, complete $`n = 7`$ 3-class classification, standalone Lean 4 verification core, and exact verification packaging.
