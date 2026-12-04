module

public import PaperLib.Combinatorics.DistanceSpectrum.TreePeakConjecture
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.DistanceSpectrum.RealRooted

/-!
# Collins' Star Distance Peak Theorem and Small-Order Tree Verification

This module proves, under standard Lean axioms, the closed-form distance characteristic polynomial
and normalized distance characteristic coefficients of arbitrary finite star graphs `starGraph r`,
establishes Collins' 1989 theorem that `⌊|V| / 2⌋` is a mode of `(starGraph r).normDistCoeffSeq`
for every star graph on `3 ≤ |V|` vertices (`SimpleGraph.hasGrahamLovaszPeak_starGraph`), and
verifies `SimpleGraph.GrahamLovaszTreePeakConjectureAt` unconditionally for `n = 3` and `n = 4`.

## Main declarations

- **Star distance polynomial & Collins' star peak theorem (`SimpleGraph`)**:
  `distCharpoly_starGraph`, `normDistCoeff_starGraph`, `normDistCoeffSeq_starGraph_pos`,
  `isModeOfFin_normDistCoeffSeq_starGraph`, `isUnimodalFin_normDistCoeffSeq_starGraph`,
  `hasGrahamLovaszPeak_starGraph`.
- **Small-order verifications (`n = 3` and `n = 4`, `SimpleGraph`)**:
  `distCharpoly_pathGraph_three`, `normDistCoeffSeq_pathGraph_three`,
  `hasGrahamLovaszPeak_pathGraph_three`, `grahamLovaszTreePeakConjectureAt_three`,
  `normDistCoeffSeq_starGraph_fin_four`, `distCharpoly_pathGraph_four`,
  `normDistCoeffSeq_pathGraph_four`, `hasGrahamLovaszPeak_pathGraph_four`,
  `grahamLovaszTreePeakConjectureAt_four`.
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

section CollinsStarTheorem

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  have h4 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
  rw [← h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma nat_div_two_le_ceil_grahamLovasz (n : ℕ) :
    ((n / 2 : ℕ) : ℤ) ≤ ⌈(1 - 1 / Real.sqrt 5) * (n : ℝ)⌉ := by
  have hinv_lt : 1 / Real.sqrt 5 < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) two_lt_sqrt_five
  have hhalf_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hmulR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    linarith
  have hbound : (((n / 2 : ℕ) : ℤ) : ℝ) ≤ (⌈(1 - 1 / Real.sqrt 5) * (n : ℝ)⌉ : ℝ) :=
    calc (((n / 2 : ℕ) : ℤ) : ℝ)
        = ((n / 2 : ℕ) : ℝ) := Int.cast_natCast (n / 2)
      _ ≤ (n : ℝ) / 2 := hhalf_le
      _ ≤ (1 - 1 / Real.sqrt 5) * (n : ℝ) := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      _ ≤ (⌈(1 - 1 / Real.sqrt 5) * (n : ℝ)⌉ : ℝ) := Int.le_ceil _
  exact Int.cast_le.mp hbound

private lemma dist_starGraph_eq {V : Type*} [DecidableEq V] (r u v : V) :
    (starGraph r).dist u v = if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hur
  · subst huv; exact dist_self
  · rcases hur with rfl | rfl
    · exact dist_eq_one_iff_adj.mpr (starGraph_center_adj huv)
    · exact dist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm huv))
  · push Not at hur
    obtain ⟨hur, hvr⟩ := hur
    have hle : (starGraph r).dist u v ≤ 2 :=
      (starGraph r).dist_le (Walk.cons (starGraph_center_adj' (Ne.symm hur))
        (Walk.cons (starGraph_center_adj (Ne.symm hvr)) Walk.nil))
    have hpos : 0 < (starGraph r).dist u v := (connected_starGraph r).pos_dist_of_ne huv
    have hne1 : (starGraph r).dist u v ≠ 1 := fun h1 ↦
      ((starGraph_adj.mp (dist_eq_one_iff_adj.mp h1)).2).elim hur hvr
    omega

private def starSplitEquiv {V : Type*} [DecidableEq V] {r u₀ : V} (hru₀ : u₀ ≠ r) :
    Fin 2 ⊕ {w : V // w ≠ r ∧ w ≠ u₀} ≃ V where
  toFun := Sum.elim (fun i ↦ if i = 0 then r else u₀) Subtype.val
  invFun v :=
    if hr : v = r then .inl 0 else if hu : v = u₀ then .inl 1 else .inr ⟨v, hr, hu⟩
  left_inv x := by
    rcases x with i | ⟨w, hwr, hwu₀⟩
    · fin_cases i <;> simp [hru₀]
    · simp [hwr, hwu₀]
  right_inv v := by
    by_cases hr : v = r
    · subst hr; simp
    · by_cases hu : v = u₀
      · subst hu; simp [hr]
      · simp [hr, hu]

/-- **Distance Characteristic Polynomial of a Star Graph.** Over any commutative ring `R`, for any
star graph `starGraph r` on a finite vertex type `V` with `2 ≤ Fintype.card V`,
`p_{D(starGraph r)}(X) = (X + 2) ^ (|V| - 2) * (X ^ 2 - 2(|V| - 2) X - (|V| - 1))`. -/
theorem distCharpoly_starGraph {V : Type*} [Fintype V] (r : V) (R : Type*) [CommRing R]
    (hn : 2 ≤ Fintype.card V) :
    (starGraph r).distCharpoly R =
      (Polynomial.X + 2) ^ (Fintype.card V - 2) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * ((Fintype.card V - 2 : ℕ) : R)) * Polynomial.X -
          Polynomial.C (((Fintype.card V - 1 : ℕ) : R))) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, hru₀⟩ := exists_ne r
  let K := {w : V // w ≠ r ∧ w ≠ u₀}
  let e : Fin 2 ⊕ K ≃ V := starSplitEquiv hru₀
  have hcardK : Fintype.card K = Fintype.card V - 2 := by
    have hsum := Fintype.card_congr e; rw [Fintype.card_sum, Fintype.card_fin] at hsum; omega
  rw [distCharpoly_eq_charpoly, Matrix.charpoly, ← Matrix.det_submatrix_equiv_self e]
  set M : Matrix (Fin 2 ⊕ K) (Fin 2 ⊕ K) R[X] :=
    (Matrix.charmatrix ((starGraph r).distanceMatrix R)).submatrix e e
  let M₁₁ : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun i j ↦ if i = j then Polynomial.X else -1
  let M₁₂ : Matrix (Fin 2) K R[X] := Matrix.of fun i _ ↦ if i = 0 then -1 else -2
  let M₂₁ : Matrix K (Fin 2) R[X] := Matrix.of fun _ j ↦ if j = 0 then -1 else -2
  let M₂₂ : Matrix K K R[X] := Matrix.of fun w w' ↦ if w = w' then Polynomial.X else -2
  have hMblk : M = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | ⟨w, hwr, hwu₀⟩ <;> rcases y with j | ⟨w', hw'r, hw'u₀⟩
    · fin_cases i <;> fin_cases j <;>
        simp [M, M₁₁, e, starSplitEquiv, Matrix.charmatrix, distanceMatrix_apply,
          dist_starGraph_eq, hru₀, hru₀.symm]
    · fin_cases i <;>
        simp [M, M₁₂, e, starSplitEquiv, Matrix.charmatrix, distanceMatrix_apply,
          dist_starGraph_eq, hru₀, hw'r, Ne.symm hw'r, Ne.symm hw'u₀, map_ofNat]
    · fin_cases j <;>
        simp [M, M₂₁, e, starSplitEquiv, Matrix.charmatrix, distanceMatrix_apply,
          dist_starGraph_eq, hru₀, hwr, hwu₀, map_ofNat]
    · by_cases hww' : w = w'
      · subst hww'; simp [M, M₂₂, e, starSplitEquiv, Matrix.charmatrix, distanceMatrix_apply]
      · have hsub_ne : (⟨w, hwr, hwu₀⟩ : K) ≠ ⟨w', hw'r, hw'u₀⟩ :=
          fun h ↦ hww' (congrArg Subtype.val h)
        simp [M, M₂₂, e, starSplitEquiv, Matrix.charmatrix, distanceMatrix_apply,
          dist_starGraph_eq, hww', hsub_ne, hwr, hw'r, map_ofNat]
  let L₂₁ : Matrix K (Fin 2) R[X] := Matrix.of fun _ j ↦ if j = 1 then -1 else 0
  let R₂₁ : Matrix K (Fin 2) R[X] := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let E₁ : Matrix (Fin 2 ⊕ K) (Fin 2 ⊕ K) R[X] := Matrix.fromBlocks 1 0 L₂₁ 1
  let E₂ : Matrix (Fin 2 ⊕ K) (Fin 2 ⊕ K) R[X] := Matrix.fromBlocks 1 0 R₂₁ 1
  have hE₁_det : E₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hE₂_det : E₂.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let T₁₁ : Matrix (Fin 2) (Fin 2) R[X] := M₁₁ + M₁₂ * R₂₁
  have hTri : E₁ * M * E₂ =
      Matrix.fromBlocks T₁₁ M₁₂ 0 ((Polynomial.X + 2 : R[X]) • (1 : Matrix K K R[X])) := by
    rw [hMblk]
    simp only [E₁, E₂, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | w <;> rcases y with j | w'
    · rfl
    · rfl
    · fin_cases j
      · simp [L₂₁, R₂₁, M₁₁, M₁₂, M₂₁, M₂₂, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply,
          Fin.sum_univ_two, L₂₁, R₂₁, M₁₁, M₁₂, M₂₁, M₂₂, Matrix.of_apply, Matrix.zero_apply,
          Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul, zero_add,
          neg_one_mul, neg_neg]
        rw [Finset.sum_eq_single w (fun x _ hxw ↦ by simp [hxw.symm])
          (fun hw ↦ (hw (Finset.mem_univ w)).elim)]
        simp only [↓reduceIte, mul_one]; ring
    · by_cases hww' : w = w'
      · subst hww'; simp [L₂₁, M₁₂, M₂₂, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [L₂₁, M₁₂, M₂₂, hww', Matrix.mul_apply, Fin.sum_univ_two]
  have hDetEq : M.det = (E₁ * M * E₂).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hE₁_det, hE₂_det, one_mul, mul_one]
  rw [hDetEq, hTri, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
    hcardK, Matrix.det_fin_two]
  have hT00 : T₁₁ 0 0 = Polynomial.X := by simp [T₁₁, M₁₁, M₁₂, R₂₁, Matrix.mul_apply]
  have hT01 : T₁₁ 0 1 = -1 - ((Fintype.card V - 2 : ℕ) : R[X]) := by
    simp [T₁₁, M₁₁, M₁₂, R₂₁, Matrix.mul_apply, hcardK]; ring
  have hT10 : T₁₁ 1 0 = -1 := by simp [T₁₁, M₁₁, M₁₂, R₂₁, Matrix.mul_apply]
  have hT11 : T₁₁ 1 1 = Polynomial.X - 2 * ((Fintype.card V - 2 : ℕ) : R[X]) := by
    simp [T₁₁, M₁₁, M₁₂, R₂₁, Matrix.mul_apply, hcardK]; ring
  rw [hT00, hT01, hT10, hT11]
  have hC1 : ((Fintype.card V - 1 : ℕ) : R[X]) = ((Fintype.card V - 2 : ℕ) : R[X]) + 1 := by
    rw [show Fintype.card V - 1 = (Fintype.card V - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
  simp only [map_mul, map_ofNat, Polynomial.C_eq_natCast, hC1]; ring

/-- Closed-form normalized distance characteristic coefficients of `starGraph r` on a finite
vertex type `V` with `2 ≤ Fintype.card V` for `0 ≤ j ≤ Fintype.card V - 2`. -/
theorem normDistCoeff_starGraph {V : Type*} [Fintype V] (r : V) (hn : 2 ≤ Fintype.card V)
    {j : ℕ} (hj : j ≤ Fintype.card V - 2) :
    (starGraph r).normDistCoeff j =
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2).choose j : ℝ) +
        4 * ((Fintype.card V - 2 : ℕ) : ℝ) *
          (if 1 ≤ j then ((Fintype.card V - 2).choose (j - 1) : ℝ) else 0) -
        4 * (if 2 ≤ j then ((Fintype.card V - 2).choose (j - 2) : ℝ) else 0) := by
  set m := Fintype.card V - 2
  rw [normDistCoeff_eq_neg_coeff_div _ _ (by omega), show Fintype.card V - j - 2 = m - j by omega,
    distCharpoly_starGraph r ℝ hn]
  have hP_coeff : ∀ i : ℕ, ((Polynomial.X + 2 : ℝ[X]) ^ m).coeff i =
      (2 : ℝ) ^ (m - i) * (m.choose i : ℝ) := fun i ↦ by
    simpa only [map_ofNat] using Polynomial.coeff_X_add_C_pow (2 : ℝ) m i
  have hExpand :
      (Polynomial.X + 2 : ℝ[X]) ^ m *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (m : ℝ)) * Polynomial.X -
            Polynomial.C (((Fintype.card V - 1 : ℕ) : ℝ))) =
        (Polynomial.X + 2 : ℝ[X]) ^ m * Polynomial.X ^ 2 -
          Polynomial.C (2 * (m : ℝ)) * ((Polynomial.X + 2 : ℝ[X]) ^ m * Polynomial.X) -
          Polynomial.C (((Fintype.card V - 1 : ℕ) : ℝ)) * (Polynomial.X + 2 : ℝ[X]) ^ m := by ring
  rw [hExpand]; simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hTerm0 : ((Polynomial.X + 2 : ℝ[X]) ^ m).coeff j =
      (m.choose j : ℝ) * (2 : ℝ) ^ (m - j) := by rw [hP_coeff]; ring
  have hTerm1 : ((Polynomial.X + 2 : ℝ[X]) ^ m * Polynomial.X).coeff j =
      2 * (if 1 ≤ j then (m.choose (j - 1) : ℝ) else 0) * (2 : ℝ) ^ (m - j) := by
    rcases j with _ | j'
    · simp
    · rw [Polynomial.coeff_mul_X, hP_coeff, show m - j' = (m - (j' + 1)) + 1 by omega, pow_succ]
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hTerm2 : ((Polynomial.X + 2 : ℝ[X]) ^ m * Polynomial.X ^ 2).coeff j =
      4 * (if 2 ≤ j then (m.choose (j - 2) : ℝ) else 0) * (2 : ℝ) ^ (m - j) := by
    rcases j with _ | _ | j'
    · simp
    · rw [sq, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero]; simp
    · rw [show j' + 1 + 1 = j' + 2 from rfl, sq, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_X, hP_coeff, show m - j' = (m - (j' + 2)) + 2 by omega, pow_add]
      have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h22]; simp only [show 2 ≤ j' + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]; ring
  rw [hTerm0, hTerm1, hTerm2]
  have hpow_ne : (2 : ℝ) ^ (m - j) ≠ 0 := by positivity
  field_simp [hpow_ne]; ring

/-- Every normalized distance characteristic coefficient of `starGraph r` on `3 ≤ Fintype.card V`
vertices is strictly positive. -/
theorem normDistCoeffSeq_starGraph_pos {V : Type*} [Fintype V] (r : V)
    (hn : 3 ≤ Fintype.card V) (k : Fin (Fintype.card V - 1)) :
    0 < (starGraph r).normDistCoeffSeq k := by
  set idx := k.1
  have hkm : idx ≤ Fintype.card V - 2 := by omega
  rw [normDistCoeffSeq_apply, normDistCoeff_starGraph r (by omega) hkm]
  set m := Fintype.card V - 2
  have hm1 : 1 ≤ m := by omega
  have hm_plus : ((Fintype.card V - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [show Fintype.card V - 1 = m + 1 by omega]; push_cast; ring
  rw [hm_plus]
  rcases idx with _ | _ | j
  · simp only [show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, ↓reduceIte,
      Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero, add_zero, sub_zero]
    positivity
  · simp only [show (1 : ℕ) ≤ 1 from le_rfl, show ¬ (2 ≤ 1) by omega, ↓reduceIte,
      Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero, sub_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    positivity
  · rw [show j + 1 + 1 = j + 2 from rfl] at hkm ⊢
    simp only [show 1 ≤ j + 2 by omega, show 2 ≤ j + 2 by omega, ↓reduceIte,
      show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel]
    have hch_pos : (0 : ℝ) < (m.choose (j + 2) : ℝ) := by exact_mod_cast Nat.choose_pos hkm
    have hident : ((m - j : ℕ) : ℝ) * (m.choose j : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) := by exact_mod_cast Nat.sub_mul_choose_eq m j
    have hmj_ge2 : (2 : ℝ) ≤ ((m - j : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m - j by omega)
    have hj1_lt_m : ((j + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show j + 1 < m by omega)
    have hch0_nonneg : (0 : ℝ) ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
    have hch1_pos : (0 : ℝ) < (m.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ m)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

private lemma starGraph_local_peak_even {V : Type*} [Fintype V] (r : V) {t : ℕ}
    (ht2 : 2 ≤ t) (ht_even : Fintype.card V = 2 * t) :
    (starGraph r).normDistCoeff (t - 1) ≤ (starGraph r).normDistCoeff t ∧
      (t + 1 < Fintype.card V - 1 →
        (starGraph r).normDistCoeff (t + 1) ≤ (starGraph r).normDistCoeff t) := by
  have hm_eq : Fintype.card V - 2 = 2 * t - 2 := by omega
  have hn1_eq : ((Fintype.card V - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [show Fintype.card V - 1 = 2 * t - 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have hmR_eq : ((Fintype.card V - 2 : ℕ) : ℝ) = 2 * (t : ℝ) - 2 := by
    rw [hm_eq, Nat.cast_sub (by omega)]; push_cast; ring
  let B : ℝ := ((2 * t - 2).choose (t - 1) : ℝ)
  have hB_pos : 0 < B := by
    change (0 : ℝ) < ((2 * t - 2).choose (t - 1) : ℝ)
    exact_mod_cast Nat.choose_pos (by omega : t - 1 ≤ 2 * t - 2)
  have hB_right : (t : ℝ) * ((2 * t - 2).choose t : ℝ) = ((t : ℝ) - 1) * B := by
    have h := Nat.sub_mul_choose_eq (2 * t - 2) (t - 1)
    rw [show 2 * t - 2 - (t - 1) = t - 1 by omega, show t - 1 + 1 = t by omega] at h
    have hR : ((t - 1 : ℕ) : ℝ) * ((2 * t - 2).choose (t - 1) : ℝ) =
        (t : ℝ) * ((2 * t - 2).choose t : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hR; exact hR.symm
  have hB_left : (t : ℝ) * ((2 * t - 2).choose (t - 2) : ℝ) = ((t : ℝ) - 1) * B := by
    rw [show (2 * t - 2).choose (t - 2) = (2 * t - 2).choose t by
      rw [← Nat.choose_symm (by omega : t ≤ 2 * t - 2), show 2 * t - 2 - t = t - 2 by omega]]
    exact hB_right
  have hdt_val : (t : ℝ) * (starGraph r).normDistCoeff t =
      (10 * (t : ℝ) ^ 2 - 15 * (t : ℝ) + 5) * B := by
    rw [normDistCoeff_starGraph r (by omega) (by omega), hn1_eq, hmR_eq, hm_eq]
    simp only [show 1 ≤ t by omega, show 2 ≤ t by omega, ↓reduceIte]
    linear_combination (2 * (t : ℝ) - 1) * hB_right - 4 * hB_left
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htR_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  refine ⟨?_, fun hk1 ↦ ?_⟩
  · have hdt_prev_le : (t : ℝ) * (starGraph r).normDistCoeff (t - 1) ≤
        (10 * (t : ℝ) ^ 2 - 17 * (t : ℝ) + 8) * B := by
      rw [normDistCoeff_starGraph r (by omega) (by omega), hn1_eq, hmR_eq, hm_eq]
      simp only [show 1 ≤ t - 1 by omega, ↓reduceIte, show t - 1 - 1 = t - 2 by omega]
      have hdrop : (0 : ℝ) ≤
          4 * (if 2 ≤ t - 1 then ((2 * t - 2).choose (t - 1 - 2) : ℝ) else 0) := by
        split_ifs <;> positivity
      have hmain : (t : ℝ) * ((2 * (t : ℝ) - 1) * B +
            4 * (2 * (t : ℝ) - 2) * ((2 * t - 2).choose (t - 2) : ℝ)) =
          (10 * (t : ℝ) ^ 2 - 17 * (t : ℝ) + 8) * B := by
        linear_combination 4 * (2 * (t : ℝ) - 2) * hB_left
      nlinarith
    have hstrict : (t : ℝ) * (starGraph r).normDistCoeff (t - 1) <
        (t : ℝ) * (starGraph r).normDistCoeff t := by rw [hdt_val]; nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left hstrict ht_pos.le)
  · have htR_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
    have ht1_pos : (0 : ℝ) < (t : ℝ) * ((t : ℝ) + 1) := by positivity
    have hB_next : (t : ℝ) * ((t : ℝ) + 1) * ((2 * t - 2).choose (t + 1) : ℝ) =
        ((t : ℝ) - 2) * ((t : ℝ) - 1) * B := by
      have h := Nat.sub_mul_choose_eq (2 * t - 2) t
      rw [show 2 * t - 2 - t = t - 2 by omega] at h
      have hR : ((t - 2 : ℕ) : ℝ) * ((2 * t - 2).choose t : ℝ) =
          ((t + 1 : ℕ) : ℝ) * ((2 * t - 2).choose (t + 1) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hR
      linear_combination -hR * (t : ℝ) + ((t : ℝ) - 2) * hB_right
    have hdt_next : (t : ℝ) * ((t : ℝ) + 1) * (starGraph r).normDistCoeff (t + 1) =
        (10 * (t : ℝ) ^ 3 - 19 * (t : ℝ) ^ 2 - 5 * (t : ℝ) + 6) * B := by
      rw [normDistCoeff_starGraph r (by omega) (by omega), hn1_eq, hmR_eq, hm_eq]
      simp only [show 1 ≤ t + 1 by omega, show 2 ≤ t + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel, show t + 1 - 2 = t - 1 by omega]
      linear_combination (2 * (t : ℝ) - 1) * hB_next +
        4 * (2 * (t : ℝ) - 2) * ((t : ℝ) + 1) * hB_right
    have hdt_scaled : (t : ℝ) * ((t : ℝ) + 1) * (starGraph r).normDistCoeff t =
        (10 * (t : ℝ) ^ 3 - 5 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 5) * B := by
      linear_combination ((t : ℝ) + 1) * hdt_val
    have hstrict : (t : ℝ) * ((t : ℝ) + 1) * (starGraph r).normDistCoeff (t + 1) <
        (t : ℝ) * ((t : ℝ) + 1) * (starGraph r).normDistCoeff t := by
      rw [hdt_next, hdt_scaled]; nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left hstrict ht1_pos.le)

private lemma starGraph_local_peak_odd {V : Type*} [Fintype V] (r : V) {t : ℕ}
    (ht1 : 1 ≤ t) (ht_odd : Fintype.card V = 2 * t + 1) :
    (starGraph r).normDistCoeff (t - 1) ≤ (starGraph r).normDistCoeff t ∧
      (t + 1 < Fintype.card V - 1 →
        (starGraph r).normDistCoeff (t + 1) ≤ (starGraph r).normDistCoeff t) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · refine ⟨?_, fun hk1 ↦ by omega⟩
    have hd0 := normDistCoeff_starGraph r (by omega) (j := 0) (by omega)
    have hd1 := normDistCoeff_starGraph r (by omega) (j := 1) (by omega)
    rw [ht_odd] at hd0 hd1; norm_num at hd0 hd1 ⊢; linarith
  · have hm_eq : Fintype.card V - 2 = 2 * t - 1 := by omega
    have hn1_eq : ((Fintype.card V - 1 : ℕ) : ℝ) = 2 * (t : ℝ) := by
      rw [show Fintype.card V - 1 = 2 * t by omega]; push_cast; ring
    have hmR_eq : ((Fintype.card V - 2 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
      rw [hm_eq, Nat.cast_sub (by omega)]; push_cast; ring
    let B : ℝ := ((2 * t - 1).choose t : ℝ)
    have hB_pos : 0 < B := by
      change (0 : ℝ) < ((2 * t - 1).choose t : ℝ)
      exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t - 1)
    have hB_symm : ((2 * t - 1).choose (t - 1) : ℝ) = B := by
      change ((2 * t - 1).choose (t - 1) : ℝ) = ((2 * t - 1).choose t : ℝ)
      congr 1
      rw [← Nat.choose_symm (by omega : t ≤ 2 * t - 1), show 2 * t - 1 - t = t - 1 by omega]
    have hB_left : ((t : ℝ) + 1) * ((2 * t - 1).choose (t - 2) : ℝ) = ((t : ℝ) - 1) * B := by
      have h := Nat.sub_mul_choose_eq (2 * t - 1) (t - 2)
      rw [show 2 * t - 1 - (t - 2) = t + 1 by omega, show t - 2 + 1 = t - 1 by omega] at h
      have hR : ((t + 1 : ℕ) : ℝ) * ((2 * t - 1).choose (t - 2) : ℝ) =
          ((t - 1 : ℕ) : ℝ) * ((2 * t - 1).choose (t - 1) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one,
        hB_symm] at hR
      exact hR
    have hB_right : ((t : ℝ) + 1) * ((2 * t - 1).choose (t + 1) : ℝ) = ((t : ℝ) - 1) * B := by
      rw [show (2 * t - 1).choose (t + 1) = (2 * t - 1).choose (t - 2) by
        rw [← Nat.choose_symm (by omega : t + 1 ≤ 2 * t - 1),
          show 2 * t - 1 - (t + 1) = t - 2 by omega]]
      exact hB_left
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have htR_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have hdt_val : ((t : ℝ) + 1) * (starGraph r).normDistCoeff t =
        (10 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) * B := by
      rw [normDistCoeff_starGraph r (by omega) (by omega), hn1_eq, hmR_eq, hm_eq]
      simp only [show 1 ≤ t by omega, show 2 ≤ t by omega, ↓reduceIte, hB_symm]
      linear_combination -4 * hB_left
    refine ⟨?_, fun hk1 ↦ ?_⟩
    · have hdt_prev_le : ((t : ℝ) + 1) * (starGraph r).normDistCoeff (t - 1) ≤
          (10 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 4) * B := by
        rw [normDistCoeff_starGraph r (by omega) (by omega), hn1_eq, hmR_eq, hm_eq]
        simp only [show 1 ≤ t - 1 by omega, ↓reduceIte, hB_symm, show t - 1 - 1 = t - 2 by omega]
        have hdrop : (0 : ℝ) ≤
            4 * (if 2 ≤ t - 1 then ((2 * t - 1).choose (t - 1 - 2) : ℝ) else 0) := by
          split_ifs <;> positivity
        have hmain : ((t : ℝ) + 1) * (2 * (t : ℝ) * B +
              4 * (2 * (t : ℝ) - 1) * ((2 * t - 1).choose (t - 2) : ℝ)) =
            (10 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 4) * B := by
          linear_combination 4 * (2 * (t : ℝ) - 1) * hB_left
        nlinarith
      have hstrict : ((t : ℝ) + 1) * (starGraph r).normDistCoeff (t - 1) <
          ((t : ℝ) + 1) * (starGraph r).normDistCoeff t := by rw [hdt_val]; nlinarith
      exact le_of_lt (lt_of_mul_lt_mul_left hstrict ht1_pos.le)
    · have hdt_next : ((t : ℝ) + 1) * (starGraph r).normDistCoeff (t + 1) =
          (10 * (t : ℝ) ^ 2 - 2 * (t : ℝ) - 8) * B := by
        rw [normDistCoeff_starGraph r (by omega) (by omega), hn1_eq, hmR_eq, hm_eq]
        simp only [show 1 ≤ t + 1 by omega, show 2 ≤ t + 1 by omega, ↓reduceIte,
          Nat.add_sub_cancel, show t + 1 - 2 = t - 1 by omega, hB_symm]
        linear_combination 2 * (t : ℝ) * hB_right
      have hstrict : ((t : ℝ) + 1) * (starGraph r).normDistCoeff (t + 1) <
          ((t : ℝ) + 1) * (starGraph r).normDistCoeff t := by rw [hdt_next, hdt_val]; nlinarith
      exact le_of_lt (lt_of_mul_lt_mul_left hstrict ht1_pos.le)

/-- **Collins' Star Peak Theorem (Mode Form, 1989).** For any star graph `starGraph r` on a finite
vertex type `V` with `3 ≤ Fintype.card V`, the floor index `⌊|V| / 2⌋` is a mode of
`(starGraph r).normDistCoeffSeq`. -/
theorem isModeOfFin_normDistCoeffSeq_starGraph {V : Type*} [Fintype V] (r : V)
    (hn : 3 ≤ Fintype.card V) :
    IsModeOfFin (starGraph r).normDistCoeffSeq ⟨Fintype.card V / 2, by omega⟩ := by
  rw [(starGraph r).isLogConcaveFin_normDistCoeffSeq.isModeOfFin_iff_of_pos
    (normDistCoeffSeq_starGraph_pos r hn)]
  rcases Nat.even_or_odd' (Fintype.card V) with ⟨t, ht_even | ht_odd⟩
  · have hdiv : Fintype.card V / 2 = t := by omega
    obtain ⟨hprev, hnext⟩ := starGraph_local_peak_even r (by omega) ht_even
    exact ⟨fun _ ↦ by simp only [normDistCoeffSeq_apply, hdiv]; exact hprev,
      fun hk1 ↦ by simp only [normDistCoeffSeq_apply, hdiv] at hk1 ⊢; exact hnext hk1⟩
  · have hdiv : Fintype.card V / 2 = t := by omega
    obtain ⟨hprev, hnext⟩ := starGraph_local_peak_odd r (by omega) ht_odd
    exact ⟨fun _ ↦ by simp only [normDistCoeffSeq_apply, hdiv]; exact hprev,
      fun hk1 ↦ by simp only [normDistCoeffSeq_apply, hdiv] at hk1 ⊢; exact hnext hk1⟩

/-- For any star graph `starGraph r` on `3 ≤ Fintype.card V` vertices,
`(starGraph r).normDistCoeffSeq` is unimodal. -/
theorem isUnimodalFin_normDistCoeffSeq_starGraph {V : Type*} [Fintype V] (r : V)
    (hn : 3 ≤ Fintype.card V) :
    IsUnimodalFin (starGraph r).normDistCoeffSeq :=
  ⟨⟨Fintype.card V / 2, by omega⟩, isModeOfFin_normDistCoeffSeq_starGraph r hn⟩

/-- **Collins' Star Peak Theorem (1989).** Every star graph `starGraph r` of order
`3 ≤ Fintype.card V` satisfies the Graham–Lovász–Collins peak condition. -/
theorem hasGrahamLovaszPeak_starGraph {V : Type*} [Fintype V] (r : V)
    (hn : 3 ≤ Fintype.card V) :
    (starGraph r).HasGrahamLovaszPeak :=
  hasGrahamLovaszPeak_iff.mpr
    ⟨⟨Fintype.card V / 2, by omega⟩, isModeOfFin_normDistCoeffSeq_starGraph r hn, le_rfl,
      nat_div_two_le_ceil_grahamLovasz (Fintype.card V)⟩

end CollinsStarTheorem

/-! ### 6. Small-Order Verification (`n = 3`, `n = 4`) and Order-Threshold Sharpness (`n = 1, 2`) -/

section SmallOrdersAndSharpness

private lemma pathGraph_three_eq_starGraph : pathGraph 3 = starGraph (1 : Fin 3) := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- The real distance characteristic polynomial of `pathGraph 3` (`P_3`) is
`X ^ 3 - 6 X - 4`. -/
theorem distCharpoly_pathGraph_three :
    (pathGraph 3).distCharpoly ℝ =
      Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X - Polynomial.C 4 := by
  rw [pathGraph_three_eq_starGraph, distCharpoly_starGraph (1 : Fin 3) ℝ (by simp)]
  simp only [Fintype.card_fin, show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, pow_one,
    Nat.cast_one, Nat.cast_ofNat, mul_one, map_ofNat]
  ring

/-- `pathGraph 3` (`P_3`) has normalized distance characteristic coefficient sequence
`![2, 6]`. -/
theorem normDistCoeffSeq_pathGraph_three :
    (pathGraph 3).normDistCoeffSeq = ![2, 6] := by
  ext k; fin_cases k <;>
    (simp only [normDistCoeffSeq_apply, pathGraph_three_eq_starGraph];
      rw [normDistCoeff_starGraph (1 : Fin 3) (by simp) (by simp)]; norm_num; rfl)

/-- `pathGraph 3` satisfies the Graham–Lovász–Collins peak condition. -/
theorem hasGrahamLovaszPeak_pathGraph_three :
    (pathGraph 3).HasGrahamLovaszPeak :=
  pathGraph_three_eq_starGraph ▸ hasGrahamLovaszPeak_starGraph (1 : Fin 3) (by simp)

/-- Unconditional verification of `GrahamLovaszTreePeakConjectureAt 3`: every tree on `3`
vertices satisfies the Graham–Lovász–Collins peak condition. -/
theorem grahamLovaszTreePeakConjectureAt_three : GrahamLovaszTreePeakConjectureAt 3 := by
  rw [grahamLovaszTreePeakConjectureAt_iff]; intro T hT; classical
  have hdeg : ∀ x : Fin 3, T.degree x ≤ 2 := fun x ↦ by
    have hlt := T.degree_lt_card_verts x; rw [Fintype.card_fin] at hlt; omega
  obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
  exact e.hasGrahamLovaszPeak_iff.mpr hasGrahamLovaszPeak_pathGraph_three

/-- `starGraph (0 : Fin 4)` (`K_{1, 3}`) has normalized distance characteristic coefficient
sequence `![3, 14, 15]`. -/
theorem normDistCoeffSeq_starGraph_fin_four :
    (starGraph (0 : Fin 4)).normDistCoeffSeq = ![3, 14, 15] := by
  ext k; fin_cases k <;>
    (simp only [normDistCoeffSeq_apply];
      rw [normDistCoeff_starGraph (0 : Fin 4) (by simp) (by simp)]; norm_num; rfl)

private lemma natAbs_sub_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (p : (pathGraph n).Walk u v) : ((u.1 : ℤ) - (v.1 : ℤ)).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih => rw [pathGraph_adj] at hab; rw [Walk.length_cons]; omega

private lemma dist_pathGraph_four (i j : Fin 4) :
    (pathGraph 4).dist i j = ((i.1 : ℤ) - (j.1 : ℤ)).natAbs := by
  have h01 : (pathGraph 4).Adj 0 1 := by decide
  have h12 : (pathGraph 4).Adj 1 2 := by decide
  have h23 : (pathGraph 4).Adj 2 3 := by decide
  have hup : ∀ a b : Fin 4, a ≤ b → (pathGraph 4).dist a b ≤ ((a.1 : ℤ) - (b.1 : ℤ)).natAbs := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab
    exacts [by simp, (pathGraph 4).dist_le (Walk.cons h01 Walk.nil),
      (pathGraph 4).dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil)),
      (pathGraph 4).dist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))),
      by simp, (pathGraph 4).dist_le (Walk.cons h12 Walk.nil),
      (pathGraph 4).dist_le (Walk.cons h12 (Walk.cons h23 Walk.nil)),
      by simp, (pathGraph 4).dist_le (Walk.cons h23 Walk.nil), by simp]
  obtain ⟨p, hp⟩ := ((connected_pathGraph_add_one 3) i j).exists_walk_length_eq_dist
  refine le_antisymm ?_ (hp ▸ natAbs_sub_le_walk_length_pathGraph p)
  rcases le_total i j with hij | hji
  · exact hup i j hij
  · rw [dist_comm]; exact (hup j i hji).trans (by omega)

/-- The real distance characteristic polynomial of `pathGraph 4` (`P_4`) is
`X ^ 4 - 20 X ^ 2 - 32 X - 12`. -/
theorem distCharpoly_pathGraph_four :
    (pathGraph 4).distCharpoly ℝ =
      Polynomial.X ^ 4 - Polynomial.C 20 * Polynomial.X ^ 2 -
        Polynomial.C 32 * Polynomial.X - Polynomial.C 12 := by
  rw [distCharpoly_eq_charpoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.charmatrix,
    Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sub_apply, distanceMatrix_apply, dist_pathGraph_four, Fin.succAbove_zero,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.succAbove, map_ofNat]; ring

/-- `pathGraph 4` (`P_4`) has normalized distance characteristic coefficient sequence
`![3, 16, 20]`. -/
theorem normDistCoeffSeq_pathGraph_four :
    (pathGraph 4).normDistCoeffSeq = ![3, 16, 20] := by
  ext k; fin_cases k <;>
    (simp only [normDistCoeffSeq_apply];
      rw [normDistCoeff_eq_neg_coeff_div _ _ (by simp), distCharpoly_pathGraph_four];
      norm_num [Fintype.card_fin, Polynomial.coeff_X_pow, Polynomial.coeff_X]; rfl)

/-- `pathGraph 4` (`P_4`) satisfies the Graham–Lovász–Collins peak condition. -/
theorem hasGrahamLovaszPeak_pathGraph_four :
    (pathGraph 4).HasGrahamLovaszPeak := by
  refine hasGrahamLovaszPeak_iff.mpr ⟨⟨2, by simp⟩, ?_, by simp, by
    simpa only [Fintype.card_fin] using nat_div_two_le_ceil_grahamLovasz 4⟩
  rw [normDistCoeffSeq_pathGraph_four]
  exact isModeOfFin_last_of_monotone fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- Unconditional verification of `GrahamLovaszTreePeakConjectureAt 4`: every tree on `4`
vertices is either a star or isomorphic to `pathGraph 4`, and therefore satisfies the
Graham–Lovász–Collins peak condition. -/
theorem grahamLovaszTreePeakConjectureAt_four : GrahamLovaszTreePeakConjectureAt 4 := by
  rw [grahamLovaszTreePeakConjectureAt_iff]; intro T hT; classical
  by_cases hdeg : ∀ x : Fin 4, T.degree x ≤ 2
  · obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
    exact e.hasGrahamLovaszPeak_iff.mpr hasGrahamLovaszPeak_pathGraph_four
  · push Not at hdeg; obtain ⟨r, hr⟩ := hdeg
    have hlt := T.degree_lt_card_verts r; rw [Fintype.card_fin] at hlt
    have hdeg3 : T.degree r = 3 := by omega
    have hsub : T.neighborFinset r ⊆ Finset.univ.erase r := fun v hv ↦
      Finset.mem_erase.mpr
        ⟨(T.ne_of_adj ((T.mem_neighborFinset r v).mp hv)).symm, Finset.mem_univ v⟩
    have hEq : T.neighborFinset r = Finset.univ.erase r :=
      Finset.eq_of_subset_of_card_le hsub (by simp [card_neighborFinset_eq_degree, hdeg3])
    have huniv : T.IsUniversal r := fun v hvr ↦
      (T.mem_neighborFinset r v).mp (hEq ▸ Finset.mem_erase.mpr ⟨hvr.symm, Finset.mem_univ v⟩)
    rw [eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three]
    exact hasGrahamLovaszPeak_starGraph r (by simp)


end SmallOrdersAndSharpness

end SimpleGraph
