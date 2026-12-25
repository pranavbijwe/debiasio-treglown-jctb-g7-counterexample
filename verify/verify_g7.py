#!/usr/bin/env python3
"""
Standalone exact verifier for the disproof of DeBiasio & Treglown, Problem 4.3
(Section 4, arXiv:2505.09793v2; J. Combin. Theory Ser. B, Vol. 183, 2026,
DOI: 10.1016/j.jctb.2026.10.004).

Counterexample: the 7-vertex digraph G_7 = C_3[Kbar_2, Kbar_2, Kbar_2] + z,
where z = 4 is joined bidirectionally to all six vertices of the cyclic blow-up.

Pure Python 3 standard library; no third-party dependencies; exact n! x 2^(n-1)
enumeration plus 9 Red-Beam positive/planted-error controls.
"""

import itertools

# 1. Define G7 verbatim from PROOF.md (Section 1)
G7_ROWS = [
    "0001110",
    "1000101",
    "1000101",
    "0110100",
    "1111011",
    "0110100",
    "0001110",
]
G7 = [[int(c) for c in row] for row in G7_ROWS]


def check_valid_digraph(A):
    n = len(A)
    for i in range(n):
        if len(A[i]) != n:
            return False, f"Row {i} has wrong length {len(A[i])}"
        if A[i][i] != 0:
            return False, f"Self-loop at vertex {i}"
        for j in range(n):
            if A[i][j] not in (0, 1):
                return False, f"Invalid entry {A[i][j]} at ({i},{j})"
    return True, "OK"


def degree_stats(A):
    n = len(A)
    d_out = [sum(A[i][j] for j in range(n)) for i in range(n)]
    d_in = [sum(A[j][i] for j in range(n)) for i in range(n)]
    d_tot = [d_out[i] + d_in[i] for i in range(n)]
    arcs = sum(d_out)
    return {
        "n": n,
        "arcs": arcs,
        "d_out": d_out,
        "d_in": d_in,
        "d_tot": d_tot,
        "delta": min(d_tot),
        "delta0": min(min(d_out), min(d_in)),
    }


def converse(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def is_tournament(A):
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if A[i][j] + A[j][i] != 1:
                return False
    return True


def is_isomorphic(A, B):
    n = len(A)
    if len(B) != n:
        return False, None
    sa = sorted(zip(degree_stats(A)["d_out"], degree_stats(A)["d_in"]))
    sb = sorted(zip(degree_stats(B)["d_out"], degree_stats(B)["d_in"]))
    if sa != sb:
        return False, None
    for perm in itertools.permutations(range(n)):
        ok = True
        for i in range(n):
            pi = perm[i]
            rowA = A[i]
            rowB = B[pi]
            for j in range(n):
                if rowA[j] != rowB[perm[j]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True, perm
    return False, None


def count_automorphisms(A):
    n = len(A)
    cnt = 0
    for perm in itertools.permutations(range(n)):
        ok = True
        for i in range(n):
            pi = perm[i]
            for j in range(n):
                if A[i][j] != A[pi][perm[j]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def verify_path_witness(A, pat, witness):
    n = len(A)
    if len(witness) != n or len(set(witness)) != n:
        return False
    for k, sgn in enumerate(pat):
        u, v = witness[k], witness[k + 1]
        if sgn == 1:
            if A[u][v] != 1:
                return False
        elif sgn == -1:
            if A[v][u] != 1:
                return False
        else:
            return False
    return True


def find_hp_exhaustive(A, pat):
    """Brute-force check over all n! vertex permutations."""
    n = len(A)
    for perm in itertools.permutations(range(n)):
        ok = True
        for k, sgn in enumerate(pat):
            u, v = perm[k], perm[k + 1]
            if sgn == 1:
                if not A[u][v]:
                    ok = False
                    break
            else:
                if not A[v][u]:
                    ok = False
                    break
        if ok:
            return perm
    return None


def check_all_orientations(A):
    """Check all 2^(n-1) orientations of P_n by full n! enumeration."""
    n = len(A)
    missing = []
    witnesses = {}
    for bits in itertools.product((1, -1), repeat=n - 1):
        wit = find_hp_exhaustive(A, bits)
        if wit is None:
            missing.append(bits)
        else:
            assert verify_path_witness(A, bits, wit), f"Invalid witness {wit} for {bits}"
            witnesses[bits] = wit
    return missing, witnesses


def build_G7_structural():
    """Independently construct C_3[Kbar_2, Kbar_2, Kbar_2] + universal bidir z."""
    n = 7
    A = [[0] * n for _ in range(n)]
    C, B, A_part, z = [0, 6], [3, 5], [1, 2], 4
    # Cyclic arcs C -> B -> A -> C
    for u in C:
        for v in B:
            A[u][v] = 1
    for u in B:
        for v in A_part:
            A[u][v] = 1
    for u in A_part:
        for v in C:
            A[u][v] = 1
    # Universal bidirectional vertex z
    for u in range(n):
        if u != z:
            A[z][u] = 1
            A[u][z] = 1
    return A


def build_F2m1(m):
    """Proposition 4.2 (newestprop) from finaljctbversion.tex lines 941-944."""
    n = 2 * m + 1
    A = [[0] * n for _ in range(n)]
    X1 = list(range(0, m))
    X2 = list(range(m, 2 * m - 1))
    y1, y2 = 2 * m - 1, 2 * m
    # All possible edges in both directions between X1 and X2
    for u in X1:
        for v in X2:
            A[u][v] = 1
            A[v][u] = 1
    # All possible edges from y1 to X1, X1 to y2, y2 to X2, X2 to y1
    for u in X1:
        A[y1][u] = 1
        A[u][y2] = 1
    for v in X2:
        A[y2][v] = 1
        A[v][y1] = 1
    # Edge from y2 to y1
    A[y2][y1] = 1
    return A


def build_paley7():
    """Grunbaum's exceptional 7-vertex tournament QR_7 (quadratic residues mod 7: {1,2,4})."""
    n = 7
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for r in (1, 2, 4):
            A[i][(i + r) % n] = 1
    return A


def build_complete_digraph(n):
    return [[0 if i == j else 1 for j in range(n)] for i in range(n)]


def build_C3_k_plus_z(k):
    """Cyclic blow-up C_3[Kbar_k, Kbar_k, Kbar_k] + universal bidir vertex z."""
    n = 3 * k + 1
    A = [[0] * n for _ in range(n)]
    parts = [list(range(p * k, (p + 1) * k)) for p in range(3)]
    z = 3 * k
    for p in range(3):
        nxt = (p + 1) % 3
        for u in parts[p]:
            for v in parts[nxt]:
                A[u][v] = 1
    for u in range(n):
        if u != z:
            A[z][u] = 1
            A[u][z] = 1
    return A


def main():
    print("=" * 72)
    print("EXACT VERIFICATION OF THE 7-VERTEX COUNTEREXAMPLE G_7")
    print("=" * 72)

    # 1. Validity & Structural identity
    valid, msg = check_valid_digraph(G7)
    print(f"[1] G_7 valid simple digraph (no loops, 0/1 entries): {valid} ({msg})")
    assert valid

    G7_struct = build_G7_structural()
    assert G7 == G7_struct, "Matrix does not match structural definition!"
    print("[2] G_7 matrix matches C_3[Kbar_2, Kbar_2, Kbar_2] + universal bidir z: EXACT MATCH")

    # 2. Degree audit
    st = degree_stats(G7)
    print(f"[3] G_7 degree audit:")
    print(f"    n={st['n']}, arcs={st['arcs']}")
    print(f"    d_out  = {st['d_out']}")
    print(f"    d_in   = {st['d_in']}")
    print(f"    d_tot  = {st['d_tot']}")
    print(f"    delta(G_7)  = {st['delta']} (required >= {st['n']-1}) -> {st['delta'] >= st['n']-1}")
    print(f"    delta0(G_7) = {st['delta0']} (semi-degree >= {(st['n']-1)/2}) -> {st['delta0'] >= (st['n']-1)/2}")
    assert st["delta"] == 6 and st["delta0"] == 3 and st["arcs"] == 24

    # 3. Exhaustive check over ALL 7! x 2^6 = 5040 x 64
    missing, witnesses = check_all_orientations(G7)
    anti_1 = (1, -1, 1, -1, 1, -1)
    anti_2 = (-1, 1, -1, 1, -1, 1)
    print(f"[4] Exhaustive 7! x 2^6 = 5040 x 64 Hamilton path check on G_7:")
    print(f"    Present orientations: {len(witnesses)} / 64")
    print(f"    Missing orientations ({len(missing)}): {missing}")
    assert set(missing) == {anti_1, anti_2}, f"Unexpected missing set: {missing}"
    print("    CONFIRMED: Missing set is EXACTLY the two anti-directed orientations!")

    # 4. Isomorphism & Automorphism checks
    F7 = build_F2m1(3)
    F7_op = converse(F7)
    QR7 = build_paley7()
    QR7_op = converse(QR7)
    G7_op = converse(G7)

    iso_F7, _ = is_isomorphic(G7, F7)
    iso_F7_op, _ = is_isomorphic(G7, F7_op)
    iso_QR7, _ = is_isomorphic(G7, QR7)
    iso_QR7_op, _ = is_isomorphic(G7, QR7_op)
    iso_self_op, perm_op = is_isomorphic(G7, G7_op)
    aut_G7 = count_automorphisms(G7)

    print(f"[5] Isomorphism & structural distinctness audit:")
    print(f"    G_7 iso F_7       : {iso_F7} (F_7 arcs={degree_stats(F7)['arcs']}, degs={sorted(degree_stats(F7)['d_tot'])})")
    print(f"    G_7 iso F_7^op    : {iso_F7_op}")
    print(f"    G_7 iso QR_7      : {iso_QR7} (QR_7 arcs={degree_stats(QR7)['arcs']}, degs={sorted(degree_stats(QR7)['d_tot'])})")
    print(f"    G_7 iso QR_7^op   : {iso_QR7_op}")
    print(f"    G_7 is tournament : {is_tournament(G7)}")
    print(f"    G_7 iso G_7^op    : {iso_self_op} (self-converse, witness perm={perm_op})")
    print(f"    |Aut(G_7)|        : {aut_G7}")
    assert not any([iso_F7, iso_F7_op, iso_QR7, iso_QR7_op, is_tournament(G7)])
    assert iso_self_op and aut_G7 == 24

    # 4b. Invariants of the three n = 7, delta >= 6 anti-directed-path avoiders
    cls_rows = []
    for name, M in [("F_7", F7), ("G_7", G7), ("QR_7", QR7)]:
        stM = degree_stats(M)
        autM = count_automorphisms(M)
        self_conv, _ = is_isomorphic(M, converse(M))
        cls_rows.append((name, stM["arcs"], stM["delta"], stM["delta0"], sorted(stM["d_tot"]), autM, self_conv))
    print("[5b] n = 7, delta >= 6 classification invariants (3 iso classes: F_7, G_7, QR_7):")
    for row in cls_rows:
        print(f"    {row[0]}: arcs={row[1]}, delta={row[2]}, delta0={row[3]}, degs={row[4]}, |Aut|={row[5]}, self-converse={row[6]}")
    assert cls_rows[0][1:6] == (23, 6, 3, [6, 6, 6, 6, 6, 8, 8], 12) and cls_rows[0][6]
    assert cls_rows[1][1:6] == (24, 6, 3, [6, 6, 6, 6, 6, 6, 12], 24) and cls_rows[1][6]
    assert cls_rows[2][1:6] == (21, 6, 3, [6, 6, 6, 6, 6, 6, 6], 21) and cls_rows[2][6]

    # 5. Edge-minimality (w.r.t. delta >= 6) & Edge-maximality (w.r.t. avoiding anti-directed HP)
    min_ok = True
    for i in range(7):
        for j in range(7):
            if G7[i][j] == 1:
                H = [row[:] for row in G7]
                H[i][j] = 0
                if degree_stats(H)["delta"] >= 6:
                    min_ok = False
    still_avoiding_after_add = []
    for i in range(7):
        for j in range(7):
            if i != j and G7[i][j] == 0:
                H = [row[:] for row in G7]
                H[i][j] = 1
                w1 = find_hp_exhaustive(H, anti_1)
                w2 = find_hp_exhaustive(H, anti_2)
                if w1 is None or w2 is None:
                    still_avoiding_after_add.append(((i, j), w1 is None, w2 is None))
    print(f"[6] Edge-minimality & edge-maximality of G_7:")
    n_arcs = sum(sum(r) for r in G7)
    n_nonarcs = sum(1 for i in range(7) for j in range(7) if i != j and G7[i][j] == 0)
    print(f"    Deleting ANY of the {n_arcs} arcs drops delta < 6: {min_ok}")
    print(f"    Non-arcs tested: {n_nonarcs}; adding ANY of them that still avoids either anti-directed HP: {still_avoiding_after_add}")
    assert n_arcs == 24 and n_nonarcs == 18 and min_ok and not still_avoiding_after_add

    # 6. Red-Beam Planted-Error & Positive Controls (>= 7 controls)
    print(f"[7] Red-Beam Controls (Positive + Known Exceptions + Planted Errors):")

    # Control 1: Positive control K_7
    K7 = build_complete_digraph(7)
    miss_K7, _ = check_all_orientations(K7)
    print(f"    C1 (Positive K_7): missing orientations = {len(miss_K7)} (expected 0)")
    assert len(miss_K7) == 0

    # Control 2: Known exception F_7
    st_F7 = degree_stats(F7)
    miss_F7, _ = check_all_orientations(F7)
    iso_F7_self, _ = is_isomorphic(F7, F7)
    print(f"    C2 (Known F_7): delta={st_F7['delta']}, delta0={st_F7['delta0']}, missing={len(miss_F7)} (both anti={set(miss_F7)=={anti_1,anti_2}}), self-iso={iso_F7_self}")
    assert st_F7["delta"] == 6 and st_F7["delta0"] == 3 and set(miss_F7) == {anti_1, anti_2} and iso_F7_self

    # Control 3: Known exception QR_7 (Grunbaum T_7)
    st_QR7 = degree_stats(QR7)
    miss_QR7, _ = check_all_orientations(QR7)
    iso_QR7_self, _ = is_isomorphic(QR7, QR7)
    print(f"    C3 (Known QR_7): tournament={is_tournament(QR7)}, delta={st_QR7['delta']}, delta0={st_QR7['delta0']}, missing={len(miss_QR7)} (both anti={set(miss_QR7)=={anti_1,anti_2}}), self-iso={iso_QR7_self}")
    assert is_tournament(QR7) and st_QR7["delta"] == 6 and st_QR7["delta0"] == 3 and set(miss_QR7) == {anti_1, anti_2} and iso_QR7_self

    # Control 4: Planted error — delete arc 0 -> 3 drops delta to 5
    G_del = [row[:] for row in G7]
    G_del[0][3] = 0
    st_del = degree_stats(G_del)
    print(f"    C4 (Planted error: delete 0->3): delta={st_del['delta']} < 6 rejected={st_del['delta'] < 6}")
    assert st_del["delta"] == 5

    # Control 5: Planted error — add self-loop 0 -> 0
    G_loop = [row[:] for row in G7]
    G_loop[0][0] = 1
    v_loop, m_loop = check_valid_digraph(G_loop)
    print(f"    C5 (Planted error: add loop 0->0): valid={v_loop} ({m_loop})")
    assert not v_loop

    # Control 6: Planted error — add 1 intra-part arc 1 -> 2 (inside A={1,2})
    G_intra = [row[:] for row in G7]
    G_intra[1][2] = 1
    w_intra_1 = find_hp_exhaustive(G_intra, anti_1)
    w_intra_2 = find_hp_exhaustive(G_intra, anti_2)
    print(f"    C6 (Planted error: add intra-part 1->2): anti_1 witness={w_intra_1}, anti_2 witness={w_intra_2}")
    assert w_intra_1 is not None and w_intra_2 is not None
    assert verify_path_witness(G_intra, anti_1, w_intra_1)
    assert verify_path_witness(G_intra, anti_2, w_intra_2)

    # Control 7: Planted error — add 1 reverse inter-part arc 3 -> 0 (B -> C)
    G_rev = [row[:] for row in G7]
    G_rev[3][0] = 1
    w_rev_1 = find_hp_exhaustive(G_rev, anti_1)
    w_rev_2 = find_hp_exhaustive(G_rev, anti_2)
    print(f"    C7 (Planted error: add reverse inter-part 3->0): anti_1 witness={w_rev_1}, anti_2 witness={w_rev_2}")
    assert w_rev_1 is not None and w_rev_2 is not None
    assert verify_path_witness(G_rev, anti_1, w_rev_1)
    assert verify_path_witness(G_rev, anti_2, w_rev_2)

    # Control 8: Smaller analog k=1 (n=4): C_3[1,1,1] + z
    G4 = build_C3_k_plus_z(1)
    miss_G4, _ = check_all_orientations(G4)
    print(f"    C8 (k=1 analog n=4): delta={degree_stats(G4)['delta']}, missing orientations={len(miss_G4)} (expected 0)")
    assert len(miss_G4) == 0

    # Control 9: Check worker's claimed witness (0,3,4,6,1,2,5) in PROOF_G7_counterexample.md
    G_add3 = [row[:] for row in G7]
    for u, v in [(0, 6), (1, 2), (3, 5)]:
        G_add3[u][v] = G_add3[v][u] = 1
    assert verify_path_witness(G_add3, anti_1, (0, 3, 4, 6, 1, 2, 5))
    print("    C9 (Verify worker's witness (0,3,4,6,1,2,5) with added intra-part arcs): VALID")

    print("=" * 72)
    print("ALL INDEPENDENT VERIFICATION CHECKS AND CONTROLS PASSED.")
    print("=" * 72)


if __name__ == "__main__":
    main()
