/-
  Standalone, zero-Mathlib Lean 4 formalization of the disproof of
  DeBiasio & Treglown, Problem 4.3 (Section 4), arXiv:2505.09793v2 /
  J. Combin. Theory Ser. B, Vol. 183 (2026), DOI 10.1016/j.jctb.2026.10.004.
  The 7-vertex digraph G_7 = C_3[Kbar_2, Kbar_2, Kbar_2] + z has:
    * no loops, 24 arcs, delta(G_7) = 6 = n - 1 and delta^0(G_7) = 3 = (n-1)/2;
    * NO anti-directed Hamilton path (neither of the two orientations);
    * no isomorphism to F_7 (23 arcs) or to any tournament (mutual pair);
    * edge-minimality for delta >= 6 and edge-maximality for avoiding
      anti-directed Hamilton paths.
  All proofs use kernel reduction (`decide`) / `omega`; there is no
  `native_decide`, no `sorry`, and no custom axiom.
-/
set_option autoImplicit false
namespace DeBiasioG7
abbrev V := Fin 7

/-! ## The digraph G_7 through its part map -/
/-- Parts: 0 = C = {0,6}, 1 = B = {3,5}, 2 = A = {1,2}, 3 = {z = 4}.
    Arcs of the cyclic blow-up go C -> B -> A -> C, i.e. p -> nxt4 p. -/
def part (v : V) : Fin 4 :=
  if v = 0 then 0
  else if v = 1 then 2
  else if v = 2 then 2
  else if v = 3 then 1
  else if v = 4 then 3
  else if v = 5 then 1
  else 0
/-- Part with values in Fin 3 (for the six vertices of H = G_7 - z; 4 is mapped to 0 as a dummy). -/
def part3 (v : V) : Fin 3 :=
  if v = 1 then 2
  else if v = 2 then 2
  else if v = 3 then 1
  else if v = 5 then 1
  else 0
def nxt4 (p : Fin 4) : Fin 4 :=
  if p = 0 then 1 else if p = 1 then 2 else if p = 2 then 0 else 3
/-- Adjacency of G_7: z = 4 is universal bidirectional; on H = G_7 - z the
    arcs go from each part to its successor part in the 3-cycle 0 -> 1 -> 2 -> 0. -/
def g7 (u v : V) : Bool :=
  if u = v then false
  else if part u = 3 then true
  else if part v = 3 then true
  else if part v = nxt4 (part u) then true
  else false
/-- Explicit 7 x 7 adjacency table (row i lists out-neighbours of i). -/
def row : Nat -> List Bool
  | 0 => [false,false,false,true,true,true,false]
  | 1 => [true,false,false,false,true,false,true]
  | 2 => [true,false,false,false,true,false,true]
  | 3 => [false,true,true,false,true,false,false]
  | 4 => [true,true,true,true,false,true,true]
  | 5 => [false,true,true,false,true,false,false]
  | _ => [false,false,false,true,true,true,false]
def g7Mat (u v : V) : Bool := (row u.val).getD v.val false
theorem g7_eq_matrix : ∀ u v : V, g7 u v = g7Mat u v := by decide
theorem g7_no_self_loops : ∀ v : V, g7 v v = false := by decide

/-! ## Degrees and arc counts -/
def bit (b : Bool) : Nat := if b then 1 else 0
def outDeg (A : V -> V -> Bool) (v : V) : Nat :=
  bit (A v 0) + bit (A v 1) + bit (A v 2) + bit (A v 3) + bit (A v 4) + bit (A v 5) + bit (A v 6)
def inDeg (A : V -> V -> Bool) (v : V) : Nat :=
  bit (A 0 v) + bit (A 1 v) + bit (A 2 v) + bit (A 3 v) + bit (A 4 v) + bit (A 5 v) + bit (A 6 v)
def totalDeg (A : V -> V -> Bool) (v : V) : Nat := outDeg A v + inDeg A v
def arcCount (A : V -> V -> Bool) : Nat :=
  outDeg A 0 + outDeg A 1 + outDeg A 2 + outDeg A 3 + outDeg A 4 + outDeg A 5 + outDeg A 6
theorem g7_semiDegree : ∀ v : V, outDeg g7 v ≥ 3 ∧ inDeg g7 v ≥ 3 := by decide
theorem g7_delta : ∀ v : V, totalDeg g7 v ≥ 6 := by decide
theorem g7_totalDeg_values : ∀ v : V, totalDeg g7 v = if v = 4 then 12 else 6 := by decide
theorem g7_arcCount : arcCount g7 = 24 := by decide
theorem g7_universal : ∀ u : V, u ≠ 4 -> g7 4 u = true ∧ g7 u 4 = true := by decide
theorem g7_mutual_pair : g7 0 4 = true ∧ g7 4 0 = true := by decide

/-! ## Part transition obstruction in H = G_7 - z -/
def nxt3 (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else if x = 1 then 2 else 0
def compat3 (x y : Fin 3) : Bool := decide (y = nxt3 x)
theorem part3_arc_compat : ∀ u v : V, u ≠ 4 -> v ≠ 4 -> g7 u v = true ->
    compat3 (part3 u) (part3 v) = true := by decide
theorem compat3_left : ∀ x x' y : Fin 3, compat3 x y = true -> compat3 x' y = true -> x = x' := by decide
theorem compat3_right : ∀ x y y' : Fin 3, compat3 x y = true -> compat3 x y' = true -> y = y' := by decide
theorem compat3_ne : ∀ x y : Fin 3, compat3 x y = true -> x ≠ y := by decide
theorem compat3_eq : ∀ x y : Fin 3, compat3 x y = true -> y = nxt3 x := by decide
theorem nxt3_cycle : ∀ x : Fin 3, nxt3 (nxt3 (nxt3 x)) = x := by decide
theorem fin3_cases_nxt : ∀ x y : Fin 3, x ≠ y -> y = nxt3 x ∨ y = nxt3 (nxt3 x) := by decide
theorem fin3_exhaust : ∀ a x : Fin 3, a ≠ x -> a ≠ nxt3 x -> a = nxt3 (nxt3 x) := by decide
/-- Each part of H has exactly two vertices. -/
theorem part3_fiber_le2 : ∀ u v w : V, u ≠ 4 -> v ≠ 4 -> w ≠ 4 ->
    part3 u = part3 v -> part3 v = part3 w -> u = v ∨ u = w ∨ v = w := by decide
/-- Three distinct vertices of H = G_7 - z cannot lie in the same part. -/
theorem three_part_eq_false (p : V -> V) (hp : Function.Injective p)
    (j : V) (hj : p j = 4) (i k l : V)
    (hne : i ≠ k ∧ i ≠ l ∧ k ≠ l ∧ i ≠ j ∧ k ≠ j ∧ l ≠ j)
    (h1 : part3 (p i) = part3 (p k)) (h2 : part3 (p k) = part3 (p l)) : False := by
  obtain ⟨hik, hil, hkl, hij, hkj, hlj⟩ := hne
  have n4 : ∀ a : V, a ≠ j -> p a ≠ 4 := by
    intro a ha hpa; apply ha; apply hp; rw [hpa, hj]
  have hf := part3_fiber_le2 (p i) (p k) (p l) (n4 i hij) (n4 k hkj) (n4 l hlj) h1 h2
  rcases hf with h | h | h
  · exact hik (hp h)
  · exact hil (hp h)
  · exact hkl (hp h)
def antiPlusB (A : V -> V -> Bool) (p : V -> V) : Bool :=
  A (p 0) (p 1) && A (p 2) (p 1) && A (p 2) (p 3) &&
  A (p 4) (p 3) && A (p 4) (p 5) && A (p 6) (p 5)
def antiMinusB (A : V -> V -> Bool) (p : V -> V) : Bool :=
  A (p 1) (p 0) && A (p 1) (p 2) && A (p 3) (p 2) &&
  A (p 3) (p 4) && A (p 5) (p 4) && A (p 5) (p 6)
/-- Structural core: deleting z = p j from an anti-directed plus Hamilton path
    always forces three distinct vertices of H into a single 2-element part. -/
theorem no_antiPlus_aux (p : V -> V) (hp : Function.Injective p) (hs : Function.Surjective p)
    (h01 : g7 (p 0) (p 1) = true) (h21 : g7 (p 2) (p 1) = true)
    (h23 : g7 (p 2) (p 3) = true) (h43 : g7 (p 4) (p 3) = true)
    (h45 : g7 (p 4) (p 5) = true) (h65 : g7 (p 6) (p 5) = true) : False := by
  obtain ⟨j, hj⟩ := hs 4
  have n4 : ∀ i : V, i ≠ j -> p i ≠ 4 := by
    intro i hi hpi; apply hi; apply hp; rw [hpi, hj]
  have ca : ∀ i k : V, i ≠ j ∧ k ≠ j -> g7 (p i) (p k) = true ->
      compat3 (part3 (p i)) (part3 (p k)) = true :=
    fun i k hk h => part3_arc_compat (p i) (p k) (n4 i hk.1) (n4 k hk.2) h
  have hjval : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by
    have := j.isLt; omega
  rcases hjval with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hje : j = 0 := Fin.ext h0; subst hje
    have c23 := ca 2 3 (by decide) h23; have c43 := ca 4 3 (by decide) h43
    have c45 := ca 4 5 (by decide) h45; have c65 := ca 6 5 (by decide) h65
    have e24 := compat3_left _ _ _ c23 c43; have e46 := compat3_left _ _ _ c45 c65
    exact three_part_eq_false p hp 0 hj 2 4 6 (by decide) e24 e46
  · have hje : j = 1 := Fin.ext h1; subst hje
    have c23 := ca 2 3 (by decide) h23; have c43 := ca 4 3 (by decide) h43
    have c45 := ca 4 5 (by decide) h45; have c65 := ca 6 5 (by decide) h65
    have e24 := compat3_left _ _ _ c23 c43; have e46 := compat3_left _ _ _ c45 c65
    exact three_part_eq_false p hp 1 hj 2 4 6 (by decide) e24 e46
  · have hje : j = 2 := Fin.ext h2; subst hje
    have c01 := ca 0 1 (by decide) h01; have c43 := ca 4 3 (by decide) h43
    have c45 := ca 4 5 (by decide) h45; have c65 := ca 6 5 (by decide) h65
    have e35 : part3 (p 3) = part3 (p 5) := compat3_right _ _ _ c43 c45
    have e64 : part3 (p 6) = part3 (p 4) := (compat3_left _ _ _ c45 c65).symm
    have e43 : part3 (p 3) = nxt3 (part3 (p 4)) := compat3_eq _ _ c43
    have h0X : part3 (p 0) ≠ part3 (p 4) := fun h => three_part_eq_false p hp 2 hj 0 4 6 (by decide) h e64.symm
    have h0Y : part3 (p 0) ≠ nxt3 (part3 (p 4)) := fun h =>
      three_part_eq_false p hp 2 hj 0 3 5 (by decide) (h.trans e43.symm) e35
    have h0eq : part3 (p 0) = nxt3 (nxt3 (part3 (p 4))) := fin3_exhaust _ _ h0X h0Y
    have h1X : part3 (p 1) ≠ part3 (p 4) := fun h => three_part_eq_false p hp 2 hj 1 4 6 (by decide) h e64.symm
    have h1Y : part3 (p 1) ≠ nxt3 (part3 (p 4)) := fun h =>
      three_part_eq_false p hp 2 hj 1 3 5 (by decide) (h.trans e43.symm) e35
    have h1eq : part3 (p 1) = nxt3 (nxt3 (part3 (p 4))) := fin3_exhaust _ _ h1X h1Y
    exact compat3_ne _ _ c01 (h0eq.trans h1eq.symm)
  · have hje : j = 3 := Fin.ext h3; subst hje
    have c01 := ca 0 1 (by decide) h01; have c21 := ca 2 1 (by decide) h21
    have c45 := ca 4 5 (by decide) h45; have c65 := ca 6 5 (by decide) h65
    have e02 : part3 (p 0) = part3 (p 2) := compat3_left _ _ _ c01 c21
    have e46 : part3 (p 4) = part3 (p 6) := compat3_left _ _ _ c45 c65
    have e01 : part3 (p 1) = nxt3 (part3 (p 0)) := compat3_eq _ _ c01
    have e45 : part3 (p 5) = nxt3 (part3 (p 4)) := compat3_eq _ _ c45
    have hXY : part3 (p 0) ≠ part3 (p 4) := fun h =>
      three_part_eq_false p hp 3 hj 0 2 4 (by decide) e02 (e02.symm.trans h)
    rcases fin3_cases_nxt (part3 (p 0)) (part3 (p 4)) hXY with hY | hY
    · exact three_part_eq_false p hp 3 hj 1 4 6 (by decide) (e01.trans hY.symm) e46
    · have h5 : part3 (p 5) = part3 (p 0) := by rw [e45, hY, nxt3_cycle]
      exact three_part_eq_false p hp 3 hj 5 0 2 (by decide) h5 e02
  · have hje : j = 4 := Fin.ext h4; subst hje
    have c01 := ca 0 1 (by decide) h01; have c21 := ca 2 1 (by decide) h21
    have c23 := ca 2 3 (by decide) h23; have c65 := ca 6 5 (by decide) h65
    have e02 : part3 (p 0) = part3 (p 2) := compat3_left _ _ _ c01 c21
    have e13 : part3 (p 1) = part3 (p 3) := compat3_right _ _ _ c21 c23
    have e01 : part3 (p 1) = nxt3 (part3 (p 0)) := compat3_eq _ _ c01
    have h6X : part3 (p 6) ≠ part3 (p 0) := fun h => three_part_eq_false p hp 4 hj 6 0 2 (by decide) h e02
    have h6Y : part3 (p 6) ≠ nxt3 (part3 (p 0)) := fun h =>
      three_part_eq_false p hp 4 hj 6 1 3 (by decide) (h.trans e01.symm) e13
    have h6eq : part3 (p 6) = nxt3 (nxt3 (part3 (p 0))) := fin3_exhaust _ _ h6X h6Y
    have h5X : part3 (p 5) ≠ part3 (p 0) := fun h => three_part_eq_false p hp 4 hj 5 0 2 (by decide) h e02
    have h5Y : part3 (p 5) ≠ nxt3 (part3 (p 0)) := fun h =>
      three_part_eq_false p hp 4 hj 5 1 3 (by decide) (h.trans e01.symm) e13
    have h5eq : part3 (p 5) = nxt3 (nxt3 (part3 (p 0))) := fin3_exhaust _ _ h5X h5Y
    exact compat3_ne _ _ c65 (h6eq.trans h5eq.symm)
  · have hje : j = 5 := Fin.ext h5; subst hje
    have c01 := ca 0 1 (by decide) h01; have c21 := ca 2 1 (by decide) h21
    have c23 := ca 2 3 (by decide) h23; have c43 := ca 4 3 (by decide) h43
    have e02 : part3 (p 0) = part3 (p 2) := compat3_left _ _ _ c01 c21
    have e24 : part3 (p 2) = part3 (p 4) := compat3_left _ _ _ c23 c43
    exact three_part_eq_false p hp 5 hj 0 2 4 (by decide) e02 e24
  · have hje : j = 6 := Fin.ext h6; subst hje
    have c01 := ca 0 1 (by decide) h01; have c21 := ca 2 1 (by decide) h21
    have c23 := ca 2 3 (by decide) h23; have c43 := ca 4 3 (by decide) h43
    have e02 : part3 (p 0) = part3 (p 2) := compat3_left _ _ _ c01 c21
    have e24 : part3 (p 2) = part3 (p 4) := compat3_left _ _ _ c23 c43
    exact three_part_eq_false p hp 6 hj 0 2 4 (by decide) e02 e24
theorem no_antiPlus (p : V -> V) (hp : Function.Injective p) (hs : Function.Surjective p) :
    antiPlusB g7 p = false := by
  by_cases h : antiPlusB g7 p = true
  · exfalso
    simp only [antiPlusB, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨e01, e21⟩, e23⟩, e43⟩, e45⟩, e65⟩
    exact no_antiPlus_aux p hp hs e01 e21 e23 e43 e45 e65
  · simpa using h
/-- Self-converse symmetry: swap the parts B = {3,5} and A = {1,2}, fixing C and z. -/
def conj : V -> V :=
  fun v => if v = 1 then 3 else if v = 3 then 1 else if v = 2 then 5 else if v = 5 then 2 else v
theorem conj_involutive : ∀ v : V, conj (conj v) = v := by decide
theorem conj_injective : Function.Injective conj := by
  intro a b h
  rw [← conj_involutive a, ← conj_involutive b, h]
theorem conj_surjective : Function.Surjective conj :=
  fun b => ⟨conj b, conj_involutive b⟩
theorem g7_anti_auto : ∀ u v : V, g7 u v = g7 (conj v) (conj u) := by decide
theorem antiMinus_eq_plus_conj (p : V -> V) :
    antiMinusB g7 p = antiPlusB g7 (fun x => conj (p x)) := by
  unfold antiMinusB antiPlusB
  rw [g7_anti_auto (p 1) (p 0), g7_anti_auto (p 1) (p 2), g7_anti_auto (p 3) (p 2),
      g7_anti_auto (p 3) (p 4), g7_anti_auto (p 5) (p 4), g7_anti_auto (p 5) (p 6)]
theorem no_antiMinus (p : V -> V) (hp : Function.Injective p) (hs : Function.Surjective p) :
    antiMinusB g7 p = false := by
  rw [antiMinus_eq_plus_conj]
  exact no_antiPlus (fun x => conj (p x)) (fun a b h => hp (conj_injective h))
    (fun y => by
      obtain ⟨a, ha⟩ := hs (conj y)
      refine ⟨a, ?_⟩
      show conj (p a) = y
      rw [ha, conj_involutive])
theorem g7_no_antiDirected_hamilton_path :
    ∀ p : V -> V, Function.Injective p -> Function.Surjective p ->
      antiPlusB g7 p = false ∧ antiMinusB g7 p = false :=
  fun p hp hs => ⟨no_antiPlus p hp hs, no_antiMinus p hp hs⟩

/-! ## F_7, QR_7 and non-isomorphism -/
/-- F_7 from Proposition 4.2 (m = 3): X1 = {0,1,2}, X2 = {3,4}, y1 = 5, y2 = 6. -/
def f7 (u v : V) : Bool :=
  if u = v then false
  else if u.val < 3 && (v.val = 3 || v.val = 4 || v.val = 6) then true
  else if (u.val = 3 || u.val = 4) && (v.val < 3 || v.val = 5) then true
  else if u.val = 5 && v.val < 3 then true
  else if u.val = 6 && (v.val = 3 || v.val = 4 || v.val = 5) then true
  else false
/-- Paley tournament QR_7: arcs i -> i + 1, i + 2, i + 4 (mod 7). -/
def qr7 (u v : V) : Bool :=
  if u = v then false
  else
    let d := (v.val + 7 - u.val) % 7
    d == 1 || d == 2 || d == 4
theorem f7_arcCount : arcCount f7 = 23 := by decide
theorem f7_totalDeg_le_eight : ∀ v : V, totalDeg f7 v ≤ 8 := by decide
theorem f7_no_universal : ∀ x : V, ∃ w : V, w ≠ x ∧ ¬ (f7 x w = true ∧ f7 w x = true) := by decide
theorem qr7_arcCount : arcCount qr7 = 21 := by decide
theorem qr7_totalDeg : ∀ v : V, totalDeg qr7 v = 6 := by decide
theorem qr7_tournament : ∀ u v : V, u ≠ v -> ¬ (qr7 u v = true ∧ qr7 v u = true) := by decide
/-- Bijective adjacency-preserving map (digraph isomorphism). -/
def Iso (A B : V -> V -> Bool) : Prop :=
  ∃ φ : V -> V, Function.Injective φ ∧ Function.Surjective φ ∧ ∀ u v : V, A u v = B (φ u) (φ v)
/-- A loopless digraph with at most one arc in each direction between distinct vertices. -/
def IsTournament (A : V -> V -> Bool) : Prop :=
  (∀ v : V, A v v = false) ∧ (∀ u v : V, u ≠ v -> ¬ (A u v = true ∧ A v u = true))
theorem g7_not_iso_tournament : ∀ B : V -> V -> Bool, IsTournament B -> ¬ Iso g7 B := by
  intro B hB h
  rcases h with ⟨φ, hinj, hsurj, hmap⟩
  have h04 : B (φ 0) (φ 4) = true := by rw [← hmap 0 4]; decide
  have h40 : B (φ 4) (φ 0) = true := by rw [← hmap 4 0]; decide
  have hne : φ 0 ≠ φ 4 := by
    intro hh
    have h04eq : (0 : V) = 4 := hinj hh
    exact absurd h04eq (by decide)
  exact hB.2 (φ 0) (φ 4) hne ⟨h04, h40⟩
theorem g7_not_iso_f7 : ¬ Iso g7 f7 := by
  intro h
  rcases h with ⟨φ, hinj, hsurj, hmap⟩
  have huniv : ∀ u : V, u ≠ 4 -> f7 (φ 4) (φ u) = true ∧ f7 (φ u) (φ 4) = true := by
    intro u hu
    have hgu := g7_universal u hu
    constructor
    · rw [← hmap 4 u]; exact hgu.1
    · rw [← hmap u 4]; exact hgu.2
  obtain ⟨w, hwne, hwbad⟩ := f7_no_universal (φ 4)
  obtain ⟨u, hu⟩ := hsurj w
  have hu4 : u ≠ 4 := by
    intro hu4eq
    subst hu4eq
    exact hwne hu.symm
  have hgood := huniv u hu4
  rw [hu] at hgood
  exact hwbad hgood

/-! ## Tournament total degree bound -/
theorem bit_add_le_one {a b : Bool} (h : ¬ (a = true ∧ b = true)) : bit a + bit b ≤ 1 := by
  cases a <;> cases b <;> simp_all [bit]
theorem tournament_totalDeg_le_six :
    ∀ B : V -> V -> Bool, IsTournament B -> ∀ v : V, totalDeg B v ≤ 6 := by
  intro B hB v
  let g : V -> Nat := fun w => bit (B v w) + bit (B w v)
  have hsum : totalDeg B v = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
    unfold totalDeg outDeg inDeg g; omega
  have hg : ∀ w : V, g w ≤ 1 := by
    intro w
    by_cases hw : w = v
    · subst hw
      have h0 : bit (B w w) = 0 := by simp [bit, hB.1 w]
      simp [g, h0]
    · exact bit_add_le_one (hB.2 v w (Ne.symm hw))
  have hgv : g v = 0 := by simp [g, bit, hB.1 v]
  have hle : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 ≤ 6 := by
    have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
    have h4 := hg 4; have h5 := hg 5; have h6 := hg 6
    have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 := by
      have := v.isLt; omega
    rcases hv with h | h | h | h | h | h | h <;>
      first
        | (have hv : v = 0 := Fin.ext h; subst hv; omega)
        | (have hv : v = 1 := Fin.ext h; subst hv; omega)
        | (have hv : v = 2 := Fin.ext h; subst hv; omega)
        | (have hv : v = 3 := Fin.ext h; subst hv; omega)
        | (have hv : v = 4 := Fin.ext h; subst hv; omega)
        | (have hv : v = 5 := Fin.ext h; subst hv; omega)
        | (have hv : v = 6 := Fin.ext h; subst hv; omega)
  omega

/-! ## Extremality of G_7 and kernel-checked witnesses -/
def delArc (A : V -> V -> Bool) (u v : V) : V -> V -> Bool :=
  fun x y => if x = u ∧ y = v then false else A x y
def addArc (A : V -> V -> Bool) (u v : V) : V -> V -> Bool :=
  fun x y => if x = u ∧ y = v then true else A x y
/-- Every arc is essential for delta >= 6: deleting any arc creates degree <= 5. -/
theorem g7_edge_minimal : ∀ u v : V, g7 u v = true ->
    ∃ w : V, totalDeg (delArc g7 u v) w ≤ 5 := by decide
/-- A 7-tuple of vertices, convertible to a path map Fin 7 -> Fin 7. -/
structure Path7 where
  a0 : V
  a1 : V
  a2 : V
  a3 : V
  a4 : V
  a5 : V
  a6 : V
def Path7.at (q : Path7) (k : V) : V :=
  if k = 0 then q.a0
  else if k = 1 then q.a1
  else if k = 2 then q.a2
  else if k = 3 then q.a3
  else if k = 4 then q.a4
  else if k = 5 then q.a5
  else q.a6
def defaultPath : Path7 := ⟨0, 1, 2, 3, 4, 5, 6⟩
/-- For each ordered non-arc (u, v): (plus-witness, minus-witness) after adding arc (u, v). -/
def witPair : V -> V -> Path7 × Path7
  | u, v =>
    match u.val, v.val with
    | 0, 1 => (⟨0, 1, 3, 2, 4, 5, 6⟩, ⟨1, 0, 3, 6, 4, 5, 2⟩)
    | 0, 2 => (⟨0, 2, 3, 1, 4, 5, 6⟩, ⟨1, 3, 2, 0, 4, 6, 5⟩)
    | 0, 6 => (⟨0, 6, 1, 4, 3, 2, 5⟩, ⟨1, 3, 2, 4, 5, 0, 6⟩)
    | 1, 2 => (⟨0, 3, 4, 6, 1, 2, 5⟩, ⟨0, 1, 2, 3, 4, 6, 5⟩)
    | 1, 3 => (⟨0, 3, 1, 6, 2, 4, 5⟩, ⟨0, 1, 3, 6, 4, 5, 2⟩)
    | 1, 5 => (⟨0, 3, 4, 5, 1, 6, 2⟩, ⟨0, 1, 5, 6, 3, 4, 2⟩)
    | 2, 1 => (⟨0, 3, 4, 6, 2, 1, 5⟩, ⟨0, 2, 1, 3, 4, 6, 5⟩)
    | 2, 3 => (⟨0, 3, 2, 6, 1, 4, 5⟩, ⟨0, 1, 4, 2, 3, 6, 5⟩)
    | 2, 5 => (⟨0, 3, 4, 5, 2, 6, 1⟩, ⟨0, 1, 4, 2, 5, 6, 3⟩)
    | 3, 0 => (⟨1, 0, 3, 2, 4, 5, 6⟩, ⟨0, 3, 1, 5, 2, 4, 6⟩)
    | 3, 5 => (⟨0, 5, 3, 1, 4, 6, 2⟩, ⟨0, 1, 4, 6, 5, 3, 2⟩)
    | 3, 6 => (⟨0, 4, 1, 6, 3, 2, 5⟩, ⟨0, 1, 4, 5, 2, 3, 6⟩)
    | 5, 0 => (⟨1, 0, 5, 2, 3, 4, 6⟩, ⟨0, 5, 1, 3, 2, 4, 6⟩)
    | 5, 3 => (⟨0, 3, 5, 1, 4, 6, 2⟩, ⟨0, 1, 4, 6, 3, 5, 2⟩)
    | 5, 6 => (⟨0, 3, 4, 1, 5, 6, 2⟩, ⟨0, 1, 4, 3, 2, 5, 6⟩)
    | 6, 0 => (⟨1, 0, 6, 3, 4, 2, 5⟩, ⟨0, 6, 3, 4, 1, 5, 2⟩)
    | 6, 1 => (⟨0, 3, 4, 2, 5, 1, 6⟩, ⟨0, 2, 4, 3, 1, 6, 5⟩)
    | 6, 2 => (⟨0, 3, 4, 1, 5, 2, 6⟩, ⟨0, 1, 4, 3, 2, 6, 5⟩)
    | _, _ => (defaultPath, defaultPath)
/-- Every non-arc is essential for avoiding anti-directed Hamilton paths:
    adding any non-arc creates BOTH anti-directed Hamilton paths. -/
theorem g7_edge_maximal :
    ∀ u v : V, u ≠ v -> g7 u v = false ->
      antiPlusB (addArc g7 u v) (witPair u v).1.at = true ∧
      antiMinusB (addArc g7 u v) (witPair u v).2.at = true := by decide
/-- Complete bidirected digraph K_7 (positive control). -/
def k7 (u v : V) : Bool := decide (u ≠ v)
theorem k7_has_both_antiDirected :
    antiPlusB k7 id = true ∧ antiMinusB k7 id = true := by decide
/-- Directed Hamilton path predicate and a witness in G_7. -/
def dirHPB (A : V -> V -> Bool) (p : V -> V) : Bool :=
  A (p 0) (p 1) && A (p 1) (p 2) && A (p 2) (p 3) &&
  A (p 3) (p 4) && A (p 4) (p 5) && A (p 5) (p 6)
theorem g7_has_directed_hamilton_path :
    dirHPB g7 (Path7.at ⟨0, 3, 1, 4, 2, 6, 5⟩) = true := by decide
/-- Mixed orientation (1, 1, 1, -1, 1, 1): P_7 orientation present in G_7. -/
def mixedHPB (A : V -> V -> Bool) (p : V -> V) : Bool :=
  A (p 0) (p 1) && A (p 1) (p 2) && A (p 2) (p 3) &&
  A (p 4) (p 3) && A (p 4) (p 5) && A (p 5) (p 6)
theorem g7_has_mixed_hamilton_path :
    mixedHPB g7 (Path7.at ⟨0, 3, 1, 4, 2, 6, 5⟩) = true := by decide
end DeBiasioG7
