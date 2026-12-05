module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.LieTwoArithmetic
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Concrete 72-Dimensional Model for the Tetrahedral `-1`-Cocycle Nichols Algebra

Construction (under standard Lean axioms) and exact dimension computation of the $72$-dimensional
Nichols algebra
$\mathfrak{B}(\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}, -1)$ over any characteristic-zero field
$K$ (Heckenberger–Lochmann–Vendramin, *Transform. Groups* 17 (2012), Prop. 36).

## Main declarations

- `NicholsAlgebra.tetrahedral_neg_one_nichols_finite_of_charZero`: over any characteristic-zero
  field $K$, `BraidedNicholsAlgebra K (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4))
  alt4ThreeCycle) (fun _ _ ↦ -(1 : Kˣ)))` is finite-dimensional of dimension $72$.

## Construction overview

We realize the $72$-dimensional algebra as the centralizer subalgebra
`tetraAlg K ≤ Matrix (Fin 72) (Fin 72) K` of four sparse integer right-multiplication matrices
`R_0, …, R_3` pushed forward via `Int.castRingHom K`. Four sparse integer left-multiplication
matrices `L_0, …, L_3` commute with `R_0, …, R_3`, generate `tetraAlg K`, and satisfy the braided
Leibniz identities with four sparse skew-derivation matrices `D_0, …, D_3`. An explicit sparse
integer left inverse `G_0, …, G_3` satisfying `∑_m G_m D_m = 2 (I - E_{00})` proves injectivity
of the quotient morphism `BraidedNicholsAlgebra K V →ₐ[K] tetraAlg K`.
-/

open scoped Quandles TensorProduct

namespace NicholsAlgebra

/-! ### 1. Sparse `72 × 72` Integer Matrix Arithmetic -/

section SparseMatrix72

private abbrev SRow := List (ℕ × ℤ)

private abbrev SMat := Fin 72 → SRow

private def allFin72 (p : Fin 72 → Bool) : Bool :=
  go 72 (le_refl 72)
where
  go : (n : ℕ) → n ≤ 72 → Bool
  | 0, _ => true
  | n + 1, hn => p ⟨n, hn⟩ && go n (Nat.le_of_succ_le hn)

private lemma allFin72_go_spec (p : Fin 72 → Bool) :
    ∀ (n : ℕ) (hn : n ≤ 72), allFin72.go p n hn = true →
      ∀ (k : Fin 72), k.val < n → p k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k.val)
  | n + 1, hn, h, k, hk => by
    simp only [allFin72.go, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
    · exact allFin72_go_spec p n (Nat.le_of_succ_le hn) h.2 k hlt
    · have : k = ⟨n, hn⟩ := Fin.ext heq
      rw [this]; exact h.1

private lemma allFin72_spec {p : Fin 72 → Bool} (h : allFin72 p = true) (k : Fin 72) :
    p k = true :=
  allFin72_go_spec p 72 (le_refl 72) h k k.isLt

private def allFin4 (p : Fin 4 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3

private lemma allFin4_spec {p : Fin 4 → Bool} (h : allFin4 p = true) (i : Fin 4) : p i = true := by
  simp only [allFin4, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def matOfRows (rows : List SRow) : SMat :=
  fun r ↦ rows.getD r.val []

private def sRowEval : SRow → Fin 72 → ℤ
  | [], _ => 0
  | (k, v) :: rest, c => (if k = c.val then v else 0) + sRowEval rest c

private lemma sRowEval_append (l₁ l₂ : SRow) (c : Fin 72) :
    sRowEval (l₁ ++ l₂) c = sRowEval l₁ c + sRowEval l₂ c := by
  induction l₁ with
  | nil => simp [sRowEval]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp [sRowEval, ih, add_assoc]

private def sRowScale (v : ℤ) (l : SRow) : SRow :=
  l.map fun p ↦ (p.1, v * p.2)

private lemma sRowEval_scale (v : ℤ) (l : SRow) (c : Fin 72) :
    sRowEval (sRowScale v l) c = v * sRowEval l c := by
  induction l with
  | nil => simp [sRowScale, sRowEval]
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    change sRowEval ((k, v * w) :: sRowScale v rest) c = v * sRowEval ((k, w) :: rest) c
    simp only [sRowEval, ih]
    split_ifs <;> ring

private def sRowMul (row : SRow) (B : SMat) : SRow :=
  row.flatMap fun p ↦ sRowScale p.2 (B ⟨p.1 % 72, Nat.mod_lt _ (by decide)⟩)

private lemma sRowEval_mul (row : SRow) (hrow : ∀ p ∈ row, p.1 < 72) (B : SMat) (c : Fin 72) :
    sRowEval (sRowMul row B) c = ∑ k : Fin 72, sRowEval row k * sRowEval (B k) c := by
  induction row with
  | nil => simp [sRowMul, sRowEval]
  | cons p rest ih =>
    rcases p with ⟨k₀, v⟩
    have hk₀ : k₀ < 72 := hrow (k₀, v) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < 72 := fun q hq ↦ hrow q (List.mem_cons_of_mem _ hq)
    change sRowEval (sRowScale v (B ⟨k₀ % 72, Nat.mod_lt _ (by decide)⟩) ++ sRowMul rest B) c =
      ∑ k : Fin 72, sRowEval ((k₀, v) :: rest) k * sRowEval (B k) c
    rw [sRowEval_append, sRowEval_scale, ih hrest]
    simp only [Nat.mod_eq_of_lt hk₀, sRowEval, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨k₀, hk₀⟩]
    · simp
    · intro k _ hne
      have : k₀ ≠ k.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

private def sRowInsert (k : ℕ) (v : ℤ) : SRow → SRow
  | [] => if v = 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k < k' then
      if v = 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest
    else if k = k' then
      if v + v' = 0 then rest else (k', v + v') :: rest
    else
      (k', v') :: sRowInsert k v rest

private lemma sRowEval_insert (k : ℕ) (v : ℤ) (l : SRow) (c : Fin 72) :
    sRowEval (sRowInsert k v l) c = (if k = c.val then v else 0) + sRowEval l c := by
  induction l with
  | nil =>
    unfold sRowInsert
    split_ifs <;> simp_all [sRowEval]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold sRowInsert
    by_cases hlt : k < k'
    · simp only [hlt, ↓reduceIte]
      by_cases hv0 : v = 0
      · subst hv0; simp [sRowEval]
      · simp [hv0, sRowEval]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = k'
      · subst heq
        simp only [↓reduceIte]
        by_cases hsum : v + v' = 0
        · simp only [hsum, ↓reduceIte, sRowEval]
          by_cases hc : k = c.val
          · simp [hc, ← add_assoc, hsum]
          · simp [hc]
        · simp only [hsum, ↓reduceIte, sRowEval]
          by_cases hc : k = c.val
          · simp [hc, add_assoc]
          · simp [hc]
      · simp only [heq, ↓reduceIte, sRowEval, ih]
        ring

private def sRowNorm : SRow → SRow
  | [] => []
  | (k, v) :: rest => sRowInsert k v (sRowNorm rest)

private lemma sRowEval_norm (l : SRow) (c : Fin 72) :
    sRowEval (sRowNorm l) c = sRowEval l c := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp [sRowNorm, sRowEval_insert, ih, sRowEval]

private lemma sRowEval_ne_zero_mem {l : SRow} {c : Fin 72} (h : sRowEval l c ≠ 0) :
    ∃ v : ℤ, (c.val, v) ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [sRowEval] at h
    by_cases hkc : k = c.val
    · subst hkc; exact ⟨v, List.mem_cons_self⟩
    · simp only [hkc, ↓reduceIte, zero_add] at h
      obtain ⟨w, hw⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

private def sMatToMatrix (A : SMat) : Matrix (Fin 72) (Fin 72) ℤ :=
  Matrix.of fun r c ↦ sRowEval (A r) c

private def sMatAdd (A B : SMat) : SMat :=
  fun r ↦ A r ++ B r

private def sMatMul (A B : SMat) : SMat :=
  fun r ↦ sRowMul (A r) B

private def sMatOne : SMat :=
  fun r ↦ [(r.val, 1)]

private def sMatZero : SMat :=
  fun _ ↦ []

private def sMatTwoPos : SMat :=
  fun r ↦ if r.val = 0 then [] else [(r.val, 2)]

private def sMatInBounds (A : SMat) : Bool :=
  allFin72 fun r ↦ (A r).all fun p ↦ decide (p.1 < 72)

private lemma sMatInBounds_spec {A : SMat} (h : sMatInBounds A = true) (r : Fin 72)
    (p : ℕ × ℤ) (hp : p ∈ A r) : p.1 < 72 := by
  have hr := allFin72_spec h r
  rw [List.all_eq_true] at hr
  exact of_decide_eq_true (hr p hp)

private lemma sMatToMatrix_add (A B : SMat) :
    sMatToMatrix (sMatAdd A B) = sMatToMatrix A + sMatToMatrix B := by
  ext r c
  exact sRowEval_append (A r) (B r) c

private lemma sMatToMatrix_mul {A : SMat} (hA : sMatInBounds A = true) (B : SMat) :
    sMatToMatrix (sMatMul A B) = sMatToMatrix A * sMatToMatrix B := by
  ext r c
  exact sRowEval_mul (A r) (sMatInBounds_spec hA r) B c

private lemma sMatToMatrix_one : sMatToMatrix sMatOne = (1 : Matrix (Fin 72) (Fin 72) ℤ) := by
  ext r c
  simp only [sMatToMatrix, sMatOne, Matrix.of_apply, sRowEval, add_zero, Matrix.one_apply]
  by_cases h : r = c
  · subst h; simp
  · have hv : r.val ≠ c.val := fun heq ↦ h (Fin.ext heq)
    simp [h, hv]

private lemma sMatToMatrix_zero : sMatToMatrix sMatZero = (0 : Matrix (Fin 72) (Fin 72) ℤ) := by
  ext r c; rfl

private def sMatNormEq (A B : SMat) : Bool :=
  allFin72 fun r ↦ decide (sRowNorm (A r) = sRowNorm (B r))

private lemma sMatToMatrix_eq_of_normEq {A B : SMat} (h : sMatNormEq A B = true) :
    sMatToMatrix A = sMatToMatrix B := by
  ext r c
  have hr : sRowNorm (A r) = sRowNorm (B r) := of_decide_eq_true (allFin72_spec h r)
  change sRowEval (A r) c = sRowEval (B r) c
  rw [← sRowEval_norm (A r), ← sRowEval_norm (B r), hr]

end SparseMatrix72

/-! ### 2. Concrete Tetrahedral Matrices and Verified Integer Identities -/

section ConcreteTables

private def tetraAct : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 0
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 3

private def tetraInvAct : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 2
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 3

private lemma tetraAct_invAct (i j : Fin 4) : tetraAct i (tetraInvAct i j) = j := by
  revert i j; decide

private lemma tetraInvAct_act (i j : Fin 4) : tetraInvAct i (tetraAct i j) = j := by
  revert i j; decide

private def basisDeg (k : ℕ) : ℕ :=
  if k < 1 then 0 else if k < 5 then 1 else if k < 13 then 2 else if k < 24 then 3
  else if k < 36 then 4 else if k < 48 then 5 else if k < 59 then 6 else if k < 67 then 7
  else if k < 71 then 8 else 9

private lemma basisDeg_lt_ten (k : ℕ) : basisDeg k < 10 := by
  unfold basisDeg; split_ifs <;> omega

private def matL0 : List SRow := [
  [], [(0, 1)], [], [], [], [(2, 1)], [(3, 1)], [(4, 1)], [], [], [], [], [], [(8, 1)],
  [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [], [], [], [], [], [], [(18, 1)], [(19, 1)],
  [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [(30, 1)], [(31, 1)],
  [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)], [], [], [], [], [], [], [(42, 1)], [(43, 1)],
  [(44, 1)], [(45, 1)], [(46, 1)], [(47, 1)], [], [], [], [], [], [(54, 1)], [(55, 1)],
  [(56, 1)], [(57, 1)], [(58, 1)], [], [], [], [(64, 1)], [(65, 1)], [(66, 1)], [], [(70, 1)]
]

private def matL1 : List SRow := [
  [], [], [(0, 1)], [], [], [], [], [], [(1, 1)], [(3, 1)], [(4, 1)], [], [], [(5, 1)], [], [],
  [], [], [(6, 1)], [(7, 1)], [(11, 1)], [(12, 1)], [], [], [(14, 1)], [(15, 1)], [], [], [],
  [], [(16, 1)], [(17, 1)], [(22, 1)], [(23, 1)], [], [], [(26, 1)], [(27, 1)], [], [], [], [],
  [(28, 1)], [(29, 1)], [(34, 1)], [(35, 1)], [], [], [(38, 1)], [(39, 1)], [], [], [], [],
  [(40, 1)], [(41, 1)], [(46, 1)], [(47, 1)], [], [(50, 1)], [(51, 1)], [], [], [], [(52, 1)],
  [(53, 1)], [(58, 1)], [(61, 1)], [(62, 1)], [], [(63, 1)], [(69, 1)]
]

private def matL2 : List SRow := [
  [], [], [], [(0, 1)], [], [(1, -1)], [], [], [], [(1, -1)], [], [(2, 1)], [(4, 1)], [],
  [(6, -1)], [(7, -1)], [], [], [], [], [(5, -1), (9, 1)], [(7, -1)], [(8, 1)], [(10, 1)], [],
  [], [(16, -1)], [(17, -1)], [], [], [], [], [(13, -1)], [(15, -1), (21, 1)], [(18, 1)],
  [(19, 1)], [], [], [(28, -1)], [(29, -1)], [], [], [], [], [(24, -1)], [(25, -1)], [(30, 1)],
  [(31, 1)], [], [], [(40, -1)], [(41, -1)], [(42, -1)], [], [(42, -1)], [], [(36, -1)],
  [(37, -1)], [(43, 1)], [], [], [(52, -1), (54, 1)], [(53, -1)], [(55, -1)], [(48, 1)],
  [(55, -1)], [(49, -1)], [(59, -1)], [], [(63, -1), (65, 1)], [(60, 1)], [(68, -1)]
]

private def matL3 : List SRow := [
  [], [], [], [], [(0, 1)], [], [(1, -1)], [(2, -1)], [(2, -1)], [], [(3, -1)], [(3, -1)],
  [(1, -1)], [], [], [(5, -1), (9, 1)], [(5, -1), (9, 1)], [(7, -1), (8, 1)], [(9, -1)],
  [(10, -1), (11, 1)], [], [(5, -1)], [(5, 1)], [(6, 1), (12, -1)], [], [(20, -1)], [],
  [(13, 1)], [(13, -1)], [(15, -1), (18, -1), (21, 1)], [(20, -1)], [(21, -1), (22, -1)], [],
  [(14, 1)], [(14, 1)], [(15, 1), (16, -1)], [], [(32, 1)], [], [(24, -1)], [(24, -1)],
  [(25, -1), (30, 1)], [(32, -1)], [(33, -1), (34, 1)], [], [(26, -1)], [(26, 1)],
  [(27, 1), (28, 1)], [], [(44, -1)], [], [(36, 1)], [(36, -1), (38, -1)],
  [(37, -1), (42, -1)], [(38, -1), (44, -1)], [(45, -1), (46, -1)], [], [(38, 1)],
  [(39, 1), (40, -1)], [(48, 1)], [(56, 1)], [(50, 1)], [(48, -1)],
  [(49, -1), (51, -1), (52, -1), (54, 1)], [(56, -1)], [(51, -1), (52, -1), (57, -1)],
  [(50, -1)], [], [(60, 1), (64, 1)], [(59, 1), (62, 1)], [(61, -1), (66, -1)], [(67, 1)]
]

private def matR0 : List SRow := [
  [], [(0, 1)], [], [], [], [(3, -1)], [(4, -1)], [], [(2, 1)], [(3, -1)], [], [], [(4, -1)],
  [(5, 1), (9, -1)], [(6, -1), (12, 1)], [], [], [(7, -1)], [(10, -1)], [], [], [(10, -1)],
  [(11, 1)], [], [(15, -1), (18, -1), (21, 1)], [], [], [(15, -1)], [(16, 1)], [], [],
  [(19, -1)], [(20, 1)], [(23, -1)], [(23, -1)], [], [], [(25, -1)], [(26, 1)], [(29, -1)],
  [(29, -1)], [], [(30, 1)], [], [(33, -1), (34, 1)], [], [], [(35, -1)], [(36, 1)],
  [(43, -1)], [(39, -1), (40, 1)], [], [(46, -1)], [(41, -1)], [(43, -1), (46, -1)], [], [],
  [(45, -1)], [], [(49, -1), (52, -1), (54, 1)], [], [(58, -1)], [(51, -1)], [], [(56, -1)],
  [(55, -1)], [(58, 1)], [(61, -1), (66, -1)], [(60, -1)], [(63, 1)], [], [(70, 1)]
]

private def matR1 : List SRow := [
  [], [], [(0, 1)], [], [], [(1, 1)], [], [(4, -1)], [(4, -1)], [], [], [(3, 1)], [],
  [(7, -1), (8, 1)], [], [(12, 1)], [(6, 1)], [], [], [(10, -1)], [(9, 1)], [(12, 1)],
  [(12, -1)], [], [], [(15, -1), (21, 1)], [(14, 1)], [(17, 1)], [(17, -1)], [], [(18, 1)], [],
  [(21, -1), (22, -1)], [], [], [(23, -1)], [(24, 1)], [(31, 1)], [(27, -1), (28, -1)], [], [],
  [(29, -1)], [(31, -1)], [], [], [(33, -1)], [(34, 1)], [], [(37, -1), (42, -1)], [], [],
  [(39, -1)], [(40, 1), (47, 1)], [], [(47, 1)], [(43, -1)], [(44, 1)], [(47, -1)], [],
  [(53, 1)], [(49, -1)], [(50, 1)], [(53, -1)], [(58, 1)], [(54, 1), (57, 1)], [(58, 1)], [],
  [(59, 1), (62, 1)], [(63, 1), (65, -1)], [], [(66, 1)], [(69, 1)]
]

private def matR2 : List SRow := [
  [], [], [], [(0, 1)], [], [], [(1, 1)], [], [], [(2, 1)], [(4, -1)], [(4, -1)], [], [],
  [(5, 1)], [(7, -1)], [(7, -1)], [], [(8, 1)], [], [(10, -1), (11, 1)], [], [], [(12, -1)],
  [(13, 1)], [(19, -1)], [(15, -1), (16, 1)], [], [], [(17, -1)], [(19, -1)], [], [],
  [(21, -1)], [(22, 1)], [], [(25, -1), (30, 1)], [], [], [(27, -1)], [(28, 1)], [], [],
  [(31, -1)], [(32, 1)], [(35, 1)], [(35, -1)], [], [], [(37, -1)], [(38, 1)], [(41, 1)],
  [(41, -1)], [], [(42, 1)], [], [(45, -1), (46, -1)], [], [(47, -1)], [(48, 1)], [(55, 1)],
  [(51, -1), (52, -1)], [], [(53, -1)], [(55, -1)], [], [(57, -1)], [(60, -1), (64, -1)], [],
  [(62, -1)], [(65, -1)], [(68, -1)]
]

private def matR3 : List SRow := [
  [], [], [], [], [(0, 1)], [], [], [(1, 1)], [], [], [(2, 1)], [], [(3, 1)], [], [], [(5, 1)],
  [], [(6, 1)], [], [(8, 1)], [], [(9, 1)], [], [(11, 1)], [], [(13, 1)], [], [(14, 1)], [],
  [(16, 1)], [], [(18, 1)], [], [(20, 1)], [], [(22, 1)], [], [(24, 1)], [], [(26, 1)], [],
  [(28, 1)], [], [(30, 1)], [], [(32, 1)], [], [(34, 1)], [], [(36, 1)], [], [(38, 1)], [],
  [(40, 1)], [], [(42, 1)], [], [(44, 1)], [(46, 1)], [], [(48, 1)], [], [(50, 1)], [(52, 1)],
  [], [(54, 1)], [(56, 1)], [], [(59, 1)], [(61, 1)], [(64, 1)], [(67, 1)]
]

private def matD0 : List SRow := [
  [(1, 1)], [], [(5, 1), (9, -1)], [(6, 1), (12, -1)], [(7, 1)], [(14, 1)], [(17, 1)], [],
  [(13, 1)], [(14, 1)], [(15, 1), (21, -1)], [(16, 1), (22, 1)], [(17, 1)], [], [], [(27, 1)],
  [(28, -1)], [], [(24, 1)], [(25, 1)], [(26, 1), (33, -1), (34, 1)], [(27, 1)], [(28, 1)],
  [(29, 1), (35, 1)], [], [], [(39, 1), (40, -1)], [], [], [(41, -1)], [(36, 1)], [(37, 1)],
  [(38, 1), (44, 1)], [(39, 1), (47, 1)], [(40, 1), (47, 1)], [(41, 1)], [], [], [(50, -1)],
  [(53, -1)], [(53, -1)], [], [(48, 1)], [(49, 1)], [(50, 1)], [(51, 1), (57, 1)], [(52, 1)],
  [(53, 1)], [], [], [], [(62, -1)], [], [], [(59, 1)], [(60, 1)], [(61, 1), (66, 1)],
  [(62, 1)], [(63, 1)], [], [], [(69, -1)], [], [], [(67, 1)], [(68, 1)], [(69, 1)], [], [],
  [], [(71, 1)], []
]

private def matD1 : List SRow := [
  [(2, 1)], [(7, -1), (8, 1)], [], [(9, 1)], [(10, 1)], [(13, 1)], [(16, 1), (18, 1)],
  [(19, 1)], [(19, 1)], [], [], [(20, 1)], [(21, 1)], [], [(24, 1), (27, -1), (28, -1)],
  [(25, 1)], [(30, 1)], [(29, 1), (31, 1)], [(30, -1)], [], [], [], [(32, 1)], [(33, 1)],
  [(37, 1), (42, 1)], [], [(36, 1), (38, 1)], [(37, 1), (41, -1)], [(41, 1), (42, 1)],
  [(43, 1)], [], [(43, -1)], [], [], [(44, 1)], [(45, 1)], [(48, -1)], [(55, 1)], [(48, 1)],
  [(49, 1), (51, 1)], [(52, -1), (54, 1)], [(55, 1)], [(55, -1)], [], [], [], [(56, 1)],
  [(57, 1)], [], [(60, -1)], [(59, 1), (62, 1)], [(60, 1)], [(64, 1)], [(63, -1), (65, 1)],
  [(64, 1)], [], [], [], [(66, 1)], [(68, -1)], [], [(67, 1)], [(68, 1)], [(70, 1)], [],
  [(70, 1)], [], [], [], [(71, 1)], [], []
]

private def matD2 : List SRow := [
  [(3, 1)], [(5, -1)], [(10, -1), (11, 1)], [], [(12, 1)], [], [(14, -1)], [(15, -1)],
  [(18, 1), (22, 1)], [(20, 1)], [(23, 1)], [(23, 1)], [], [(25, -1), (30, 1), (32, -1)], [],
  [], [(26, -1)], [(27, -1)], [(34, 1)], [(31, 1), (35, 1)], [], [(33, 1)], [(34, -1)], [],
  [(36, 1), (44, -1)], [(43, 1), (45, -1)], [], [], [(38, -1)], [(39, -1)], [(43, 1), (46, 1)],
  [(47, 1)], [(45, 1), (46, 1)], [], [], [(47, -1)], [(56, -1)], [(49, 1), (57, -1)], [], [],
  [(50, -1)], [(51, -1)], [(54, -1)], [(58, 1)], [(56, -1)], [(58, 1)], [(58, -1)], [],
  [(60, 1), (64, 1)], [(66, -1)], [], [], [(61, -1)], [(62, -1)], [], [(65, -1)], [],
  [(66, -1)], [], [(67, -1)], [(70, 1)], [], [], [(69, -1)], [(70, -1)], [], [], [],
  [(71, -1)], [], [], []
]

private def matD3 : List SRow := [
  [(4, 1)], [(6, -1)], [(8, -1)], [(11, -1)], [], [(15, 1), (16, -1), (22, 1)], [], [(17, -1)],
  [], [(18, -1), (21, 1), (22, 1)], [(19, -1)], [], [(23, -1)], [(24, -1), (28, -1)],
  [(26, -1), (34, 1)], [(29, -1), (35, 1)], [(29, -1)], [], [(31, -1)], [],
  [(30, -1), (32, -1)], [(31, -1), (35, 1)], [(35, -1)], [], [(40, -1)], [(37, -1), (41, -1)],
  [(46, 1)], [(39, -1), (47, 1)], [(40, 1)], [], [(42, 1)], [], [(42, -1)],
  [(43, -1), (45, -1)], [(46, 1)], [], [(49, -1), (52, -1), (54, 1)], [(53, -1)],
  [(51, -1), (52, -1)], [(58, 1)], [], [(53, 1)], [], [(55, 1)], [(54, -1), (57, -1)],
  [(55, -1)], [], [(58, 1)], [(59, 1)], [(63, -1), (65, 1)], [(61, 1)], [(63, -1)], [(63, 1)],
  [], [(65, 1)], [], [(64, -1)], [(65, -1)], [], [], [(68, 1)], [], [(69, 1)], [], [], [],
  [(70, -1)], [(71, 1)], [], [], [], []
]

private def matG0 : List SRow := [
  [], [(0, 2)], [], [], [], [], [], [(4, 2)], [], [], [], [], [], [(8, 2)], [(5, 2)], [],
  [(11, 1)], [(6, 2)], [(11, -1)], [], [], [], [(11, 1)], [], [(18, 2)], [(19, 2)], [],
  [(15, 2)], [(16, -2)], [], [], [], [], [], [], [], [(30, 2)], [(31, 2)], [], [], [],
  [(29, -2)], [], [], [], [], [], [], [(42, 2)], [(43, 2)], [(38, -2)], [], [(46, 2)],
  [(39, -2)], [], [], [], [], [], [(54, 2)], [(55, 2)], [], [(51, -2)], [(58, 2)], [], [], [],
  [(64, 2)], [(65, 2)], [(61, -2)], [], [(70, 2)]
]

private def matG1 : List SRow := [
  [], [], [(0, 2)], [], [], [], [], [], [], [(3, 2)], [(4, 2)], [], [], [], [], [], [(6, 1)],
  [], [(6, 1)], [(7, 2)], [(11, 2)], [(12, 2)], [(6, -1)], [], [], [], [], [], [], [],
  [(16, 2)], [], [(22, 2)], [(23, 2)], [], [], [], [], [], [], [], [], [], [(29, 2)],
  [(34, 2)], [(35, 2)], [], [], [], [], [], [], [], [], [], [(37, 2)], [(46, 2)], [(47, 2)],
  [], [], [], [], [], [], [(52, 2)], [], [(58, 2)], [], [], [], [(63, 2)], []
]

private def matG2 : List SRow := [
  [], [], [], [(0, 2)], [], [(1, -2)], [], [], [], [], [], [], [(4, 2)], [], [], [(7, -2)],
  [(8, -1)], [], [(8, 1)], [], [], [], [(8, 1)], [(10, 2)], [], [], [(16, -2)], [], [], [], [],
  [], [], [], [(18, 2)], [], [], [], [(28, -2)], [(29, -2)], [], [], [], [], [], [], [],
  [(31, 2)], [], [], [], [(41, -2)], [], [], [(42, -2)], [], [], [], [(43, 2)], [], [],
  [(52, -2)], [], [], [], [(55, -2)], [], [], [], [], [], []
]

private def matG3 : List SRow := [
  [], [], [], [], [(0, 2)], [], [(1, -2)], [], [(2, -2)], [], [], [(3, -2)], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [(16, -2)], [], [(18, -2)], [], [], [],
  [(22, -2)], [], [], [], [], [(24, -2)], [], [(30, 2)], [], [], [], [(26, 2)], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []
]

private def leftLetterList : List ℕ := [
  0, 0, 1, 2, 3, 0, 0, 0, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1,
  1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 0, 0,
  0, 0, 1, 1, 1, 0, 0, 0, 1, 0
]

private def leftParentList : List ℕ := [
  0, 0, 0, 0, 0, 2, 3, 4, 1, 3, 4, 2, 4, 8, 9, 10, 11, 12, 6, 7, 11, 12, 8, 10, 18, 19, 20, 21,
  22, 23, 16, 17, 22, 23, 18, 19, 30, 31, 32, 33, 34, 35, 28, 29, 34, 35, 30, 31, 42, 43, 44,
  45, 46, 47, 40, 41, 46, 47, 43, 54, 55, 56, 57, 58, 52, 53, 58, 64, 65, 66, 63, 70
]

private def rightLetterList : List ℕ := [
  0, 0, 1, 2, 3, 1, 2, 3, 0, 2, 3, 1, 3, 0, 2, 3, 1, 3, 2, 3, 1, 3, 0, 3, 2, 3, 1, 3, 0, 3, 1,
  3, 0, 3, 2, 3, 1, 3, 0, 3, 2, 3, 0, 3, 2, 3, 1, 3, 0, 3, 2, 3, 1, 3, 2, 3, 1, 3, 3, 2, 3, 1,
  3, 3, 1, 3, 3, 1, 3, 3, 3, 3
]

private def rightParentList : List ℕ := [
  0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 5, 5, 5, 6, 6, 8, 8, 9, 9, 11, 11, 13, 13, 14, 14, 16,
  16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 34, 34, 36, 36, 38, 38,
  40, 40, 42, 42, 44, 44, 46, 48, 48, 50, 50, 52, 54, 54, 56, 59, 59, 61, 64, 67
]


private def LMat : Fin 4 → SMat
  | 0 => matOfRows matL0
  | 1 => matOfRows matL1
  | 2 => matOfRows matL2
  | 3 => matOfRows matL3

private def RMat : Fin 4 → SMat
  | 0 => matOfRows matR0
  | 1 => matOfRows matR1
  | 2 => matOfRows matR2
  | 3 => matOfRows matR3

private def DMat : Fin 4 → SMat
  | 0 => matOfRows matD0
  | 1 => matOfRows matD1
  | 2 => matOfRows matD2
  | 3 => matOfRows matD3

private def GMat : Fin 4 → SMat
  | 0 => matOfRows matG0
  | 1 => matOfRows matG1
  | 2 => matOfRows matG2
  | 3 => matOfRows matG3

private def Lℤ (i : Fin 4) : Matrix (Fin 72) (Fin 72) ℤ := sMatToMatrix (LMat i)

private def Rℤ (j : Fin 4) : Matrix (Fin 72) (Fin 72) ℤ := sMatToMatrix (RMat j)

private def Dℤ (m : Fin 4) : Matrix (Fin 72) (Fin 72) ℤ := sMatToMatrix (DMat m)

private def Gℤ (m : Fin 4) : Matrix (Fin 72) (Fin 72) ℤ := sMatToMatrix (GMat m)

private lemma LMat_inBounds (i : Fin 4) : sMatInBounds (LMat i) = true :=
  allFin4_spec (by decide : allFin4 (fun x ↦ sMatInBounds (LMat x)) = true) i

private lemma RMat_inBounds (j : Fin 4) : sMatInBounds (RMat j) = true :=
  allFin4_spec (by decide : allFin4 (fun x ↦ sMatInBounds (RMat x)) = true) j

private lemma DMat_inBounds (m : Fin 4) : sMatInBounds (DMat m) = true :=
  allFin4_spec (by decide : allFin4 (fun x ↦ sMatInBounds (DMat x)) = true) m

private lemma GMat_inBounds (m : Fin 4) : sMatInBounds (GMat m) = true :=
  allFin4_spec (by decide : allFin4 (fun x ↦ sMatInBounds (GMat x)) = true) m

private lemma Lℤ_mul_Rℤ (i j : Fin 4) : Lℤ i * Rℤ j = Rℤ j * Lℤ i := by
  have h : allFin4 (fun a ↦ allFin4 (fun b ↦
      sMatNormEq (sMatMul (LMat a) (RMat b)) (sMatMul (RMat b) (LMat a)))) = true := by decide
  have hij := allFin4_spec (allFin4_spec h i) j
  rw [Lℤ, Rℤ, ← sMatToMatrix_mul (LMat_inBounds i), ← sMatToMatrix_mul (RMat_inBounds j)]
  exact sMatToMatrix_eq_of_normEq hij

private lemma Dℤ_mul_Lℤ_add (i m : Fin 4) :
    Dℤ m * Lℤ i + Lℤ i * Dℤ (tetraInvAct i m) = if m = i then 1 else 0 := by
  have h : allFin4 (fun a ↦ allFin4 (fun b ↦
      sMatNormEq (sMatAdd (sMatMul (DMat b) (LMat a)) (sMatMul (LMat a) (DMat (tetraInvAct a b))))
        (if b = a then sMatOne else sMatZero))) = true := by decide
  have him := allFin4_spec (allFin4_spec h i) m
  have heq := sMatToMatrix_eq_of_normEq him
  rw [sMatToMatrix_add, sMatToMatrix_mul (DMat_inBounds m),
    sMatToMatrix_mul (LMat_inBounds i)] at heq
  rw [Dℤ, Lℤ, Dℤ, heq]
  split_ifs
  · exact sMatToMatrix_one
  · exact sMatToMatrix_zero

private lemma sum_Gℤ_mul_Dℤ :
    Gℤ 0 * Dℤ 0 + Gℤ 1 * Dℤ 1 + Gℤ 2 * Dℤ 2 + Gℤ 3 * Dℤ 3 = sMatToMatrix sMatTwoPos := by
  have h : sMatNormEq
      (sMatAdd (sMatAdd (sMatAdd (sMatMul (GMat 0) (DMat 0)) (sMatMul (GMat 1) (DMat 1)))
        (sMatMul (GMat 2) (DMat 2))) (sMatMul (GMat 3) (DMat 3)))
      sMatTwoPos = true := by decide
  have heq := sMatToMatrix_eq_of_normEq h
  simp only [sMatToMatrix_add, sMatToMatrix_mul (GMat_inBounds _)] at heq
  exact heq

private lemma Lℤ_zero_zero (i : Fin 4) : Lℤ i 0 0 = 0 := by
  have h : allFin4 (fun a ↦ decide (LMat a 0 = [])) = true := by decide
  have ha : LMat i 0 = [] := of_decide_eq_true (allFin4_spec h i)
  change sRowEval (LMat i 0) 0 = 0
  rw [ha]; rfl

private lemma Rℤ_row0 (j : Fin 4) (c : Fin 72) : Rℤ j 0 c = 0 := by
  have h : allFin4 (fun a ↦ decide (RMat a 0 = [])) = true := by decide
  have ha : RMat j 0 = [] := of_decide_eq_true (allFin4_spec h j)
  change sRowEval (RMat j 0) c = 0
  rw [ha]; rfl

private lemma Dℤ_col0 (m : Fin 4) (r : Fin 72) : Dℤ m r 0 = 0 := by
  have h : allFin4 (fun a ↦ allFin72 (fun row ↦ decide (sRowEval (DMat a row) 0 = 0))) = true := by
    decide
  exact of_decide_eq_true (allFin72_spec (allFin4_spec h m) r)

private lemma Dℤ_deg_lt (m : Fin 4) (r c : Fin 72) (h : Dℤ m r c ≠ 0) :
    basisDeg r.val < basisDeg c.val := by
  have hall : allFin4 (fun a ↦ allFin72 (fun row ↦
      (DMat a row).all fun p ↦ decide (basisDeg row.val < basisDeg p.1))) = true := by decide
  obtain ⟨v, hv⟩ := sRowEval_ne_zero_mem h
  have hr := allFin72_spec (allFin4_spec hall m) r
  rw [List.all_eq_true] at hr
  exact of_decide_eq_true (hr (c.val, v) hv)

private def leftLetter (k : Fin 72) : Fin 4 :=
  ⟨leftLetterList.getD k.val 0 % 4, Nat.mod_lt _ (by decide)⟩

private def leftParent (k : Fin 72) : Fin 72 :=
  ⟨leftParentList.getD k.val 0 % 72, Nat.mod_lt _ (by decide)⟩

private def rightLetter (k : Fin 72) : Fin 4 :=
  ⟨rightLetterList.getD k.val 0 % 4, Nat.mod_lt _ (by decide)⟩

private def rightParent (k : Fin 72) : Fin 72 :=
  ⟨rightParentList.getD k.val 0 % 72, Nat.mod_lt _ (by decide)⟩

private lemma leftParent_lt {k : Fin 72} (hk : k ≠ 0) : (leftParent k).val < k.val := by
  have h : allFin72 (fun a ↦ decide (a = 0 ∨ (leftParent a).val < a.val)) = true := by decide
  exact (of_decide_eq_true (allFin72_spec h k)).resolve_left hk

private lemma rightParent_lt {k : Fin 72} (hk : k ≠ 0) : (rightParent k).val < k.val := by
  have h : allFin72 (fun a ↦ decide (a = 0 ∨ (rightParent a).val < a.val)) = true := by decide
  exact (of_decide_eq_true (allFin72_spec h k)).resolve_left hk

private lemma Lℤ_leftParent_col {k : Fin 72} (hk : k ≠ 0) (r : Fin 72) :
    Lℤ (leftLetter k) r (leftParent k) = if r = k then 1 else 0 := by
  have h : allFin72 (fun a ↦
      if a = 0 then true
      else allFin72 fun row ↦
        decide (sRowEval (LMat (leftLetter a) row) (leftParent a) =
          if row = a then 1 else 0)) = true := by decide
  have ha := allFin72_spec h k
  simp only [hk, ↓reduceIte] at ha
  exact of_decide_eq_true (allFin72_spec ha r)

private lemma Rℤ_rightParent_col {k : Fin 72} (hk : k ≠ 0) (r : Fin 72) :
    Rℤ (rightLetter k) r (rightParent k) = if r = k then 1 else 0 := by
  have h : allFin72 (fun a ↦
      if a = 0 then true
      else allFin72 fun row ↦
        decide (sRowEval (RMat (rightLetter a) row) (rightParent a) =
          if row = a then 1 else 0)) = true := by decide
  have ha := allFin72_spec h k
  simp only [hk, ↓reduceIte] at ha
  exact of_decide_eq_true (allFin72_spec ha r)

end ConcreteTables

/-! ### 3. The 72-Dimensional Centralizer Algebra over `K` -/

section AlgebraOverK

universe u

variable (K : Type u) [Field K]

private def castMat72 (M : Matrix (Fin 72) (Fin 72) ℤ) : Matrix (Fin 72) (Fin 72) K :=
  (Int.castRingHom K).mapMatrix M

private def LK (i : Fin 4) : Matrix (Fin 72) (Fin 72) K := castMat72 K (Lℤ i)

private def RK (j : Fin 4) : Matrix (Fin 72) (Fin 72) K := castMat72 K (Rℤ j)

private def DK (m : Fin 4) : Matrix (Fin 72) (Fin 72) K := castMat72 K (Dℤ m)

private def GK (m : Fin 4) : Matrix (Fin 72) (Fin 72) K := castMat72 K (Gℤ m)

private lemma LK_mul_RK (i j : Fin 4) : LK K i * RK K j = RK K j * LK K i := by
  simp only [LK, RK, castMat72, ← map_mul, Lℤ_mul_Rℤ]

private lemma DK_mul_LK_add (i m : Fin 4) :
    DK K m * LK K i + LK K i * DK K (tetraInvAct i m) = if m = i then 1 else 0 := by
  simp only [DK, LK, castMat72, ← map_mul, ← map_add, Dℤ_mul_Lℤ_add]
  split_ifs <;> simp

private lemma RK_row0 (j : Fin 4) (c : Fin 72) : RK K j 0 c = 0 := by
  simp [RK, castMat72, Rℤ_row0]

private lemma LK_zero_zero (i : Fin 4) : LK K i 0 0 = 0 := by
  simp [LK, castMat72, Lℤ_zero_zero]

private lemma DK_col0 (m : Fin 4) (r : Fin 72) : DK K m r 0 = 0 := by
  simp [DK, castMat72, Dℤ_col0]

private lemma DK_deg_lt (m : Fin 4) (r c : Fin 72) (h : DK K m r c ≠ 0) :
    basisDeg r.val < basisDeg c.val := by
  apply Dℤ_deg_lt m r c
  intro h0
  apply h
  change ((Dℤ m r c : ℤ) : K) = 0
  rw [h0, Int.cast_zero]

private lemma LK_mulVec_leftParent {k : Fin 72} (hk : k ≠ 0) :
    (LK K (leftLetter k)).mulVec (Pi.single (leftParent k) (1 : K)) = Pi.single k 1 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change ((Lℤ (leftLetter k) r (leftParent k) : ℤ) : K) = if r = k then 1 else 0
  rw [Lℤ_leftParent_col hk r]
  split_ifs <;> simp

private lemma RK_mulVec_rightParent {k : Fin 72} (hk : k ≠ 0) :
    (RK K (rightLetter k)).mulVec (Pi.single (rightParent k) (1 : K)) = Pi.single k 1 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change ((Rℤ (rightLetter k) r (rightParent k) : ℤ) : K) = if r = k then 1 else 0
  rw [Rℤ_rightParent_col hk r]
  split_ifs <;> simp

private def tetraAlg : Subalgebra K (Matrix (Fin 72) (Fin 72) K) where
  carrier := {X | ∀ j : Fin 4, X * RK K j = RK K j * X}
  mul_mem' ha hb j := by rw [Matrix.mul_assoc, hb j, ← Matrix.mul_assoc, ha j, Matrix.mul_assoc]
  one_mem' _ := by simp
  add_mem' ha hb j := by rw [add_mul, mul_add, ha j, hb j]
  zero_mem' _ := by simp
  algebraMap_mem' r j := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

private def LAlg (i : Fin 4) : tetraAlg K :=
  ⟨LK K i, fun j ↦ LK_mul_RK K i j⟩

private def ev0 : tetraAlg K →ₗ[K] (Fin 72 → K) where
  toFun X r := X.1 r 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ev0_eq_mulVec (X : tetraAlg K) :
    ev0 K X = X.1.mulVec (Pi.single (0 : Fin 72) 1) := by
  ext r
  change X.1 r 0 = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma ev0_one : ev0 K 1 = Pi.single (0 : Fin 72) (1 : K) := by
  ext r
  change (1 : Matrix (Fin 72) (Fin 72) K) r 0 = _
  simp [Matrix.one_apply, Pi.single_apply]

private lemma ev0_LAlg_mul (i : Fin 4) (X : tetraAlg K) :
    ev0 K (LAlg K i * X) = (LK K i).mulVec (ev0 K X) := by
  rw [ev0_eq_mulVec, ev0_eq_mulVec]
  exact (Matrix.mulVec_mulVec _ _ _).symm

private lemma ev0_injective : Function.Injective (ev0 K) := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  have hcol : ∀ n : ℕ, ∀ k : Fin 72, k.val = n → X.1.mulVec (Pi.single k 1) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rwa [← ev0_eq_mulVec]
      · rw [← RK_mulVec_rightParent K hk0, Matrix.mulVec_mulVec, X.2 (rightLetter k),
          ← Matrix.mulVec_mulVec, ih (rightParent k).val (hk ▸ rightParent_lt hk0)
            (rightParent k) rfl, Matrix.mulVec_zero]
  apply Subtype.ext
  ext r c
  have hc := congrFun (hcol c.val c rfl) r
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hc

private lemma tetraAlg_row0_eq_zero (X : tetraAlg K) {k : Fin 72} (hk : k ≠ 0) :
    X.1 0 k = 0 := by
  have h1 : X.1 0 k = (X.1.mulVec (Pi.single k 1)) 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h1, ← RK_mulVec_rightParent K hk, Matrix.mulVec_mulVec, X.2 (rightLetter k),
    ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [RK_row0 K, zero_mul]

private def tetraCounit : tetraAlg K →ₐ[K] K where
  toFun X := X.1 0 0
  map_one' := by simp
  map_mul' X Y := by
    change (X.1 * Y.1) 0 0 = X.1 0 0 * Y.1 0 0
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 72)]
    · intro k _ hk; rw [tetraAlg_row0_eq_zero K X hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 72)) h
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

private lemma tetraCounit_LAlg (i : Fin 4) : tetraCounit K (LAlg K i) = 0 :=
  LK_zero_zero K i

private lemma tetraCounit_eq_ev0 (X : tetraAlg K) : tetraCounit K X = ev0 K X 0 := rfl

end AlgebraOverK

/-! ### 4. The Tetrahedral Rack Space, Lifting, and Braided Left Differential -/

section TetraRackAndDiff

universe u

private abbrev TetraRack := conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle

private abbrev TetraSpace (K : Type u) [Field K] :=
  RackBraidedSpace K TetraRack (fun _ _ ↦ -(1 : Kˣ))

private def tetraConjElem : Fin 4 → alternatingGroup (Fin 4)
  | 0 => 1
  | 1 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 2 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 3 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def tetraElem (i : Fin 4) : TetraRack :=
  ⟨conjAct (tetraConjElem i) alt4ThreeCycle, ⟨tetraConjElem i, rfl⟩⟩

private lemma tetraElem_injective : Function.Injective tetraElem := by
  intro i j hij
  have hval : (tetraElem i).1 = (tetraElem j).1 := congrArg Subtype.val hij
  revert i j hval
  decide

private lemma tetraElem_surjective : Function.Surjective tetraElem := by
  rintro ⟨τ, g, rfl⟩
  have hcases : ∀ x : alternatingGroup (Fin 4),
      conjAct x alt4ThreeCycle = (tetraElem 0).1 ∨
      conjAct x alt4ThreeCycle = (tetraElem 1).1 ∨
      conjAct x alt4ThreeCycle = (tetraElem 2).1 ∨
      conjAct x alt4ThreeCycle = (tetraElem 3).1 := by decide
  rcases hcases g with h | h | h | h
  · exact ⟨0, Subtype.ext h.symm⟩
  · exact ⟨1, Subtype.ext h.symm⟩
  · exact ⟨2, Subtype.ext h.symm⟩
  · exact ⟨3, Subtype.ext h.symm⟩

private lemma tetraElem_act (i j : Fin 4) :
    tetraElem i ◃ tetraElem j = tetraElem (tetraAct i j) := by
  apply Subtype.ext
  change conjAct (tetraElem i).1 (tetraElem j).1 = (tetraElem (tetraAct i j)).1
  revert i j
  decide

variable (K : Type u) [Field K]

private noncomputable def eV (i : Fin 4) : TetraSpace K :=
  RackModuleBraidedSpace.single (scalarToOpCocycle K fun _ _ ↦ -(1 : Kˣ)) (tetraElem i) 1

private noncomputable def eVDual (i : Fin 4) : Module.Dual K (TetraSpace K) :=
  (Finsupp.lapply (tetraElem i)).comp
    (RackModuleBraidedSpace.equivFinsupp (scalarToOpCocycle K fun _ _ ↦ -(1 : Kˣ))).toLinearMap

private lemma eVDual_eV (i j : Fin 4) : eVDual K i (eV K j) = if i = j then 1 else 0 := by
  classical
  simp only [eVDual, eV, LinearMap.comp_apply, LinearEquiv.coe_coe,
    RackModuleBraidedSpace.equivFinsupp_apply, RackModuleBraidedSpace.toFinsupp_single,
    Finsupp.lapply_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : tetraElem j ≠ tetraElem i := fun heq ↦ h (tetraElem_injective heq).symm
    simp [h, hne]

private lemma tetraSpace_eq_sum (v : TetraSpace K) :
    v = ∑ i : Fin 4, eVDual K i v • eV K i := by
  have hmap : LinearMap.id (R := K) (M := TetraSpace K) =
      ∑ i : Fin 4, (eVDual K i).smulRight (eV K i) := by
    apply RackModuleBraidedSpace.linearMap_ext
    intro x r
    obtain ⟨j, rfl⟩ := tetraElem_surjective x
    have hsingle : RackModuleBraidedSpace.single (scalarToOpCocycle K fun _ _ ↦ -(1 : Kˣ))
        (tetraElem j) r = r • eV K j := by
      apply RackModuleBraidedSpace.ext
      simp [eV, Finsupp.smul_single]
    rw [hsingle, LinearMap.id_apply, map_smul, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [LinearMap.smulRight_apply, eVDual_eV]
    · intro i _ hij
      simp [LinearMap.smulRight_apply, eVDual_eV, hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  simpa using LinearMap.congr_fun hmap v

private lemma braid_eV_tmul (i j : Fin 4) :
    BraidedVectorSpace.braid (eV K i ⊗ₜ[K] eV K j) =
      -(eV K (tetraAct i j) ⊗ₜ[K] eV K i) := by
  simp only [eV, RackModuleBraidedSpace.braid_single_tmul, tetraElem_act,
    scalarToOpCocycle_apply, Units.val_neg, Units.val_one, neg_mul, one_mul]
  change RackModuleBraidedSpace.lsingle (scalarToOpCocycle K fun _ _ ↦ -(1 : Kˣ))
    (tetraElem (tetraAct i j)) (-1) ⊗ₜ[K] _ = _
  rw [map_neg, TensorProduct.neg_tmul]
  rfl

private noncomputable def tetraGenMap : TetraSpace K →ₗ[K] tetraAlg K :=
  ∑ i : Fin 4, (eVDual K i).smulRight (LAlg K i)

private lemma tetraGenMap_eV (i : Fin 4) : tetraGenMap K (eV K i) = LAlg K i := by
  simp only [tetraGenMap, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [Finset.sum_eq_single i]
  · simp [eVDual_eV]
  · intro j _ hji; simp [eVDual_eV, hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma tetraCounit_tetraGenMap (v : TetraSpace K) :
    tetraCounit K (tetraGenMap K v) = 0 := by
  rw [tetraSpace_eq_sum K v, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, map_smul, tetraGenMap_eV, tetraCounit_LAlg, smul_zero]

private noncomputable def tetraLift : TensorAlgebra K (TetraSpace K) →ₐ[K] tetraAlg K :=
  TensorAlgebra.lift K (tetraGenMap K)

private lemma exists_tetraLift_ev0_single (k : Fin 72) :
    ∃ u : TensorAlgebra K (TetraSpace K), ev0 K (tetraLift K u) = Pi.single k 1 := by
  suffices h : ∀ n : ℕ, ∀ k : Fin 72, k.val = n →
      ∃ u : TensorAlgebra K (TetraSpace K), ev0 K (tetraLift K u) = Pi.single k 1 from
    h k.val k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, by rw [map_one, ev0_one]⟩
    · obtain ⟨u, hu⟩ := ih (leftParent k).val (hk ▸ leftParent_lt hk0) (leftParent k) rfl
      refine ⟨TensorAlgebra.ι K (eV K (leftLetter k)) * u, ?_⟩
      have hι : tetraLift K (TensorAlgebra.ι K (eV K (leftLetter k))) = LAlg K (leftLetter k) := by
        simp [tetraLift, tetraGenMap_eV]
      rw [map_mul, hι, ev0_LAlg_mul, hu, LK_mulVec_leftParent K hk0]

private lemma ev0_comp_tetraLift_surjective :
    Function.Surjective (fun u : TensorAlgebra K (TetraSpace K) ↦ ev0 K (tetraLift K u)) := by
  intro v
  choose u hu using exists_tetraLift_ev0_single K
  refine ⟨∑ k : Fin 72, v k • u k, ?_⟩
  dsimp only
  rw [map_sum, map_sum]
  ext r
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hu, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma ev0_surjective : Function.Surjective (ev0 K) := fun v ↦ by
  obtain ⟨u, hu⟩ := ev0_comp_tetraLift_surjective K v
  exact ⟨tetraLift K u, hu⟩

private noncomputable def ev0Equiv : tetraAlg K ≃ₗ[K] (Fin 72 → K) :=
  LinearEquiv.ofBijective (ev0 K) ⟨ev0_injective K, ev0_surjective K⟩

private lemma tetraLift_surjective : Function.Surjective (tetraLift K) := fun X ↦ by
  obtain ⟨u, hu⟩ := ev0_comp_tetraLift_surjective K (ev0 K X)
  exact ⟨u, ev0_injective K hu⟩

private noncomputable def DAlg (m : Fin 4) : tetraAlg K →ₗ[K] tetraAlg K :=
  (ev0Equiv K).symm.toLinearMap ∘ₗ Matrix.mulVecLin (DK K m) ∘ₗ (ev0Equiv K).toLinearMap

private lemma ev0_DAlg (m : Fin 4) (X : tetraAlg K) :
    ev0 K (DAlg K m X) = (DK K m).mulVec (ev0 K X) := by
  change (ev0Equiv K) ((ev0Equiv K).symm ((DK K m).mulVec (ev0 K X))) = _
  exact (ev0Equiv K).apply_symm_apply _

private noncomputable def tetraDiff : tetraAlg K →ₗ[K] TetraSpace K ⊗[K] tetraAlg K :=
  ∑ m : Fin 4, (TensorProduct.mk K (TetraSpace K) (tetraAlg K) (eV K m)).comp (DAlg K m)

private lemma evalDual_tetraDiff (m : Fin 4) (X : tetraAlg K) :
    evalDual (eVDual K m) (tetraDiff K X) = DAlg K m X := by
  simp only [tetraDiff, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    map_sum, evalDual_tmul]
  rw [Finset.sum_eq_single m]
  · simp [eVDual_eV]
  · intro k _ hkm; simp [eVDual_eV, hkm.symm]
  · intro h; exact absurd (Finset.mem_univ m) h

private lemma tetraDiff_one : tetraDiff K 1 = 0 := by
  simp only [tetraDiff, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hD : DAlg K m 1 = 0 := by
    apply ev0_injective K
    rw [ev0_DAlg, ev0_one, map_zero]
    ext r
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, DK_col0]
  rw [hD, TensorProduct.tmul_zero]

private lemma tetraDiff_mul (v : TetraSpace K) (X : tetraAlg K) :
    tetraDiff K (tetraGenMap K v * X) =
      v ⊗ₜ[K] X + braidStepAlg (tetraGenMap K) v (tetraDiff K X) := by
  have hbasis : ∀ i : Fin 4,
      tetraDiff K (tetraGenMap K (eV K i) * X) =
        eV K i ⊗ₜ[K] X + braidStepAlg (tetraGenMap K) (eV K i) (tetraDiff K X) := by
    intro i
    rw [tetraGenMap_eV]
    have hbraid : braidStepAlg (tetraGenMap K) (eV K i) (tetraDiff K X) =
        ∑ m : Fin 4, eV K m ⊗ₜ[K] (-(LAlg K i * DAlg K (tetraInvAct i m) X)) := by
      simp only [tetraDiff, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
        map_sum, braidStepAlg_tmul, braid_eV_tmul, TensorProduct.neg_tmul, map_neg,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mulLeftAlg_tmul, tetraGenMap_eV,
        TensorProduct.tmul_neg]
      let σ : Fin 4 ≃ Fin 4 :=
        ⟨tetraAct i, tetraInvAct i, tetraInvAct_act i, tetraAct_invAct i⟩
      refine Fintype.sum_equiv σ _ _ fun k ↦ ?_
      change -(eV K (tetraAct i k) ⊗ₜ[K] (LAlg K i * DAlg K k X)) =
        -(eV K (tetraAct i k) ⊗ₜ[K] (LAlg K i * DAlg K (tetraInvAct i (tetraAct i k)) X))
      rw [tetraInvAct_act]
    have hterm : eV K i ⊗ₜ[K] X = ∑ m : Fin 4, eV K m ⊗ₜ[K] (if m = i then X else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp [hmi]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hbraid, hterm, ← Finset.sum_add_distrib]
    simp only [tetraDiff, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← TensorProduct.tmul_add]
    congr 1
    apply ev0_injective K
    rw [ev0_DAlg, ev0_LAlg_mul, map_add, map_neg, ev0_LAlg_mul, ev0_DAlg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hid := congrArg (fun M : Matrix (Fin 72) (Fin 72) K ↦ M.mulVec (ev0 K X))
      (DK_mul_LK_add K i m)
    rw [Matrix.add_mulVec] at hid
    apply eq_add_neg_of_add_eq
    rw [hid]
    split_ifs <;> simp
  rw [tetraSpace_eq_sum K v]
  simp only [map_sum, map_smul, Finset.sum_mul, TensorProduct.sum_tmul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_mul_assoc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbasis i, smul_add, TensorProduct.smul_tmul']

end TetraRackAndDiff

/-! ### 5. Exact Radical Kernel Characterization and Dimension `72` -/

section ExactDimension

universe u

variable (K : Type u) [Field K]

private lemma tetraCounit_tetraLift (u : TensorAlgebra K (TetraSpace K)) :
    tetraCounit K (tetraLift K u) = TensorAlgebra.algebraMapInv u :=
  AlgHom.congr_fun (φ₁ := (tetraCounit K).comp (tetraLift K)) (φ₂ := TensorAlgebra.algebraMapInv)
    (TensorAlgebra.hom_ext (LinearMap.ext fun v ↦ by
      simp [tetraLift, tetraCounit_tetraGenMap, TensorAlgebra.algebraMapInv])) u

private lemma tetraDiff_tetraLift (u : TensorAlgebra K (TetraSpace K)) :
    tetraDiff K (tetraLift K u) =
      ((tetraLift K).toLinearMap.lTensor (TetraSpace K)) (leftDiff K (TetraSpace K) u) := by
  let F := tetraLift K
  let actA : TensorAlgebra K (TetraSpace K) →ₐ[K]
      Module.End K (tetraAlg K × (TetraSpace K ⊗[K] tetraAlg K)) :=
    TensorAlgebra.lift K (diffStepAlg (tetraGenMap K))
  have hactA : ∀ (x : TensorAlgebra K (TetraSpace K)) (a : tetraAlg K),
      actA x (a, tetraDiff K a) = (F x * a, tetraDiff K (F x * a)) := by
    intro x; induction x using TensorAlgebra.induction with
    | algebraMap _ =>
      intro _; ext
      · simp [actA, F, AlgHom.commutes, Algebra.smul_def]
      · simp [actA, F, AlgHom.commutes, ← Algebra.smul_def]
    | ι _ => intro _; ext <;> simp [actA, F, tetraLift, tetraDiff_mul]
    | mul a _ iha ihb =>
      intro _; rw [map_mul]; change actA a (actA _ _) = _
      rw [ihb, iha, ← mul_assoc, ← map_mul F]
    | add _ _ iha ihb => intro _; simp [map_add, iha, ihb, add_mul]
  have hinter : ∀ (x y : TensorAlgebra K (TetraSpace K))
      (ξ : TetraSpace K ⊗[K] TensorAlgebra K (TetraSpace K)),
      (F (diffAction K (TetraSpace K) x (y, ξ)).1,
        (F.toLinearMap.lTensor (TetraSpace K)) (diffAction K (TetraSpace K) x (y, ξ)).2) =
        actA x (F y, (F.toLinearMap.lTensor (TetraSpace K)) ξ) := fun x ↦ by
    induction x using TensorAlgebra.induction with
    | algebraMap _ => intro _ _; ext <;> simp [diffAction_def, actA, AlgHom.commutes]
    | ι v =>
      intro _ ξ; ext
      · simp [diffAction_def, actA, F, tetraLift]
      · simp only [diffAction_def, actA, TensorAlgebra.lift_ι_apply, diffStepAlg_apply,
          map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]; congr 1
        induction ξ using TensorProduct.inductionOn with
        | tmul w _ =>
          simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, braidStepAlg_tmul]
          induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
          | tmul _ _ => simp [F, tetraLift]
          | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul a b iha ihb =>
      intro y ξ; rw [map_mul, map_mul]
      change (F (diffAction K (TetraSpace K) a (diffAction K (TetraSpace K) b (y, ξ))).1,
        (F.toLinearMap.lTensor (TetraSpace K))
          (diffAction K (TetraSpace K) a (diffAction K (TetraSpace K) b (y, ξ))).2) =
        actA a (actA b (F y, (F.toLinearMap.lTensor (TetraSpace K)) ξ))
      rw [← ihb, iha]
    | add _ _ iha ihb => intro _ _; ext <;> simp [map_add, ← iha, ← ihb]
  have h1 := congrArg Prod.snd (hinter u 1 0)
  have h2 := congrArg Prod.snd (hactA u 1)
  simp only [map_one, map_zero, mul_one, tetraDiff_one] at h1 h2
  exact h2.symm.trans h1.symm

private lemma DAlg_tetraLift (m : Fin 4) (u : TensorAlgebra K (TetraSpace K)) :
    DAlg K m (tetraLift K u) = tetraLift K (braidedSkewDeriv (eVDual K m) u) := by
  rw [← evalDual_tetraDiff, tetraDiff_tetraLift, braidedSkewDeriv_apply]
  induction leftDiff K (TetraSpace K) u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private def DWord : List (Fin 4) → Matrix (Fin 72) (Fin 72) K
  | [] => 1
  | m :: w => DK K m * DWord w

private lemma DWord_append_singleton (w : List (Fin 4)) (m : Fin 4) :
    DWord K (w ++ [m]) = DWord K w * DK K m := by
  induction w with
  | nil => simp [DWord]
  | cons a rest ih => simp [DWord, ih, Matrix.mul_assoc]

private lemma ev0_tetraLift_iterated (w : List (Fin 4)) (u : TensorAlgebra K (TetraSpace K)) :
    ev0 K (tetraLift K (iteratedBraidedSkewDeriv (w.map (eVDual K)) u)) =
      (DWord K w).mulVec (ev0 K (tetraLift K u)) := by
  induction w with
  | nil => simp [DWord]
  | cons m rest ih =>
    simp only [List.map_cons, iteratedBraidedSkewDeriv_cons, LinearMap.comp_apply, DWord,
      ← DAlg_tetraLift, ev0_DAlg, ih, Matrix.mulVec_mulVec]

private lemma eq_zero_of_DK_zero [CharZero K] {v : Fin 72 → K}
    (hv0 : v 0 = 0) (hD : ∀ m : Fin 4, (DK K m).mulVec v = 0) : v = 0 := by
  have hsum : GK K 0 * DK K 0 + GK K 1 * DK K 1 + GK K 2 * DK K 2 + GK K 3 * DK K 3 =
      castMat72 K (sMatToMatrix sMatTwoPos) := by
    simp only [GK, DK, castMat72, ← map_mul, ← map_add, sum_Gℤ_mul_Dℤ]
  have hmv := congrArg (fun M : Matrix (Fin 72) (Fin 72) K ↦ M.mulVec v) hsum
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_zero, add_zero] at hmv
  ext r
  by_cases hr : r = 0
  · subst hr; exact hv0
  · have hrval : r.val ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
    have hr_eq := congrFun hmv r
    have hdiag : (castMat72 K (sMatToMatrix sMatTwoPos)).mulVec v r = (2 : K) * v r := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single r]
      · change ((sRowEval (if r.val = 0 then [] else [(r.val, 2)]) r : ℤ) : K) * v r =
          (2 : K) * v r
        simp [hrval, sRowEval]
      · intro c _ hcr
        have hne : r.val ≠ c.val := fun heq ↦ hcr (Fin.ext heq.symm)
        change ((sRowEval (if r.val = 0 then [] else [(r.val, 2)]) c : ℤ) : K) * v c = 0
        simp [hrval, sRowEval, hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hdiag] at hr_eq
    have h2 : (2 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hr_eq.symm).resolve_left h2

private lemma eq_zero_of_DWord_zero [CharZero K] {v : Fin 72 → K}
    (hv : ∀ w : List (Fin 4), ((DWord K w).mulVec v) 0 = 0) : v = 0 := by
  suffices h : ∀ n : ℕ, ∀ v : Fin 72 → K,
      (∀ k : Fin 72, n ≤ basisDeg k.val → v k = 0) →
      (∀ w : List (Fin 4), ((DWord K w).mulVec v) 0 = 0) → v = 0 from
    h 10 v (fun k hk ↦ absurd (basisDeg_lt_ten k.val) (Nat.not_lt.mpr hk)) hv
  intro n
  induction n with
  | zero =>
    intro v hdeg _
    ext k; exact hdeg k (Nat.zero_le _)
  | succ n ih =>
    intro v hdeg hw
    have hv0 : v 0 = 0 := by simpa [DWord] using hw []
    refine eq_zero_of_DK_zero K hv0 fun m ↦ ih ((DK K m).mulVec v) ?_ ?_
    · intro r hr
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hrc : DK K m r c = 0
      · rw [hrc, zero_mul]
      · have hlt : basisDeg r.val < basisDeg c.val := DK_deg_lt K m r c hrc
        rw [hdeg c (by omega), mul_zero]
    · intro w
      rw [Matrix.mulVec_mulVec, ← DWord_append_singleton]
      exact hw (w ++ [m])

private lemma tetraLift_eq_zero_iff [CharZero K] (u : TensorAlgebra K (TetraSpace K)) :
    tetraLift K u = 0 ↔ u ∈ braidedNicholsRadical K (TetraSpace K) := by
  refine ⟨fun hu ↦ ker_lift_le_braidedNicholsRadical (tetraCounit K) (tetraGenMap K)
      (tetraDiff K) (tetraCounit_tetraGenMap K) (tetraDiff_one K) (tetraDiff_mul K) u hu,
    fun hrad ↦ ev0_injective K ?_⟩
  rw [map_zero]
  refine eq_zero_of_DWord_zero K fun w ↦ ?_
  rw [← ev0_tetraLift_iterated, ← tetraCounit_eq_ev0, tetraCounit_tetraLift]
  exact hrad (w.map (eVDual K))

end ExactDimension

public section

universe u

/-- **Heckenberger–Lochmann–Vendramin tetrahedral `-1`-cocycle Nichols algebra theorem** over any
characteristic-zero field `K`: the Nichols algebra of the $4$-element tetrahedral conjugacy class
$\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}$ with constant scalar cocycle $q = -1$ is
finite-dimensional of dimension $72$. -/
theorem tetrahedral_neg_one_nichols_finite_of_charZero
    (K : Type u) [Field K] [CharZero K] :
    Module.Finite K (BraidedNicholsAlgebra K
      (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle)
        (fun _ _ ↦ -(1 : Kˣ)))) ∧
      Module.finrank K (BraidedNicholsAlgebra K
        (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle)
          (fun _ _ ↦ -(1 : Kˣ)))) = 72 := by
  let φ : BraidedNicholsAlgebra K (TetraSpace K) →ₐ[K] tetraAlg K :=
    BraidedNicholsAlgebra.lift (tetraLift K) fun u hu ↦ (tetraLift_eq_zero_iff K u).mpr hu
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun X ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
      rw [BraidedNicholsAlgebra.mk_eq_zero_iff]
      exact (tetraLift_eq_zero_iff K u).mp hx
    · obtain ⟨u, rfl⟩ := tetraLift_surjective K X
      exact ⟨BraidedNicholsAlgebra.mk K (TetraSpace K) u, rfl⟩
  let e : BraidedNicholsAlgebra K (TetraSpace K) ≃ₗ[K] (Fin 72 → K) :=
    (AlgEquiv.ofBijective φ hbij).toLinearEquiv.trans (ev0Equiv K)
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

end

end NicholsAlgebra
