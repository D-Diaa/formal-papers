module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Row-Sum Matrix Operator Norms and Primal-Dual Witness Incoherence Perturbation

For finite real matrices indexed by arbitrary finite row and column types, this module extends the
`Matrix.linftyOpNorm` API (bridging `Mathlib.Analysis.Matrix.Normed`), proves dimension-explicit
comparisons with the Euclidean (`ℓ_2`) operator norm (`Matrix.Norms.L2Operator`), establishes
four-term resolvent perturbation bounds transferring mutual incoherence `(H * G⁻¹).linftyOpNorm ≤
1 - μ` to `(HHat * GHat⁻¹).linftyOpNorm ≤ 1 - μ / 2` via `HermitianInverse`,
and gives `Fin 2` attainment and Weyl-threshold sharpness witnesses.

## Main declarations

- **Row-sum `ℓ_∞` matrix operator norm API**:
  `Matrix.sum_abs_le_linftyOpNorm`, `Matrix.linftyOpNorm_le_iff`,
  `Matrix.linftyOpNorm_eq_ite_sup'`, `Matrix.linftyOpNorm_eq_sup'_sum_abs`,
  `Matrix.linftyOpNorm_zero`, `Matrix.linftyOpNorm_neg`, `Matrix.linftyOpNorm_smul`,
  `Matrix.linftyOpNorm_add_le`, `Matrix.linftyOpNorm_sub_le`,
  `Matrix.abs_mulVec_le_linftyOpNorm_mul`, `Matrix.norm_mulVec_le_linftyOpNorm`.
- **Norm comparisons**:
  `Matrix.linftyOpNorm_le_sqrt_card_mul_l2OpNorm`,
  `Matrix.l2OpNorm_le_sqrt_card_mul_entry`.
- **Incoherence matrix perturbation**:
  `Matrix.incoherence_perturbation_bound`,
  `Matrix.incoherence_le_one_sub_half_of_pert`.
- **`Fin 2` attainment and sharpness witnesses**:
  `Matrix.linftyOpNorm_and_l2OpNorm_inv_attainment_fin_two`,
  `Matrix.minEigenvalue_perturbation_sharpness_fin_two`.
-/

public section

open scoped InnerProductSpace Matrix NNReal

namespace Matrix

/-! ### 1. Row-Sum `ℓ_∞` Matrix Operator Norm API -/

section LinftyOpNorm

private lemma coe_sum_nnnorm_eq_sum_abs {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) = ∑ j : n, |A i j| := by
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Every absolute row sum `∑ j, |A i j|` is bounded above by `A.linftyOpNorm`. -/
theorem sum_abs_le_linftyOpNorm (A : Matrix m n ℝ) (i : m) :
    ∑ j : n, |A i j| ≤ A.linftyOpNorm := by
  rw [linftyOpNorm_def, ← coe_sum_nnnorm_eq_sum_abs, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)

/-- For `0 ≤ B`, `A.linftyOpNorm ≤ B` holds if and only if every absolute row sum is at most `B`. -/
theorem linftyOpNorm_le_iff {A : Matrix m n ℝ} {B : ℝ} (hB : 0 ≤ B) :
    A.linftyOpNorm ≤ B ↔ ∀ i : m, ∑ j : n, |A i j| ≤ B := by
  refine ⟨fun h i ↦ (A.sum_abs_le_linftyOpNorm i).trans h, fun h ↦ ?_⟩
  rw [linftyOpNorm_def]
  exact (NNReal.coe_le_coe.mpr <| Finset.sup_le fun i _ ↦ by
    rw [← NNReal.coe_le_coe, coe_sum_nnnorm_eq_sum_abs]
    exact (h i).trans_eq (Real.coe_toNNReal B hB).symm).trans_eq (Real.coe_toNNReal B hB)

/-- Explicit guarded `Finset.sup'` formula for `Matrix.linftyOpNorm`: the maximum absolute row sum
over `i : m` when `m` is nonempty, and `0` when `m` is empty. -/
theorem linftyOpNorm_eq_ite_sup' (A : Matrix m n ℝ) :
    A.linftyOpNorm =
      if h : (Finset.univ : Finset m).Nonempty then
        Finset.univ.sup' h (fun i ↦ ∑ j : n, |A i j|)
      else 0 := by
  split_ifs with h
  · apply le_antisymm
    · obtain ⟨i₀, hi₀⟩ := h
      have hsup_nn : 0 ≤ Finset.univ.sup' ⟨i₀, hi₀⟩ (fun i ↦ ∑ j : n, |A i j|) :=
        (Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans
          (Finset.le_sup' (fun i ↦ ∑ j : n, |A i j|) hi₀)
      rw [linftyOpNorm_le_iff hsup_nn]
      intro i
      exact Finset.le_sup' (fun r ↦ ∑ j : n, |A r j|) (Finset.mem_univ i)
    · exact Finset.sup'_le h _ fun i _ ↦ A.sum_abs_le_linftyOpNorm i
  · rw [linftyOpNorm_def, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]
    rfl

/-- On a nonempty row index type `m`, `Matrix.linftyOpNorm` equals the supremum over `i : m` of the
absolute row sums `∑ j : n, |A i j|`. -/
theorem linftyOpNorm_eq_sup'_sum_abs [Nonempty m] (A : Matrix m n ℝ) :
    A.linftyOpNorm = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : n, |A i j|) := by
  have h := linftyOpNorm_eq_ite_sup' A
  split_ifs at h with hne
  · exact h
  · exact (hne Finset.univ_nonempty).elim

/-- The `ℓ_∞` operator norm of the zero matrix is zero. -/
@[simp, grind =]
theorem linftyOpNorm_zero : (0 : Matrix m n ℝ).linftyOpNorm = 0 := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_zero

/-- The `ℓ_∞` operator norm is invariant under matrix negation. -/
@[simp, grind =]
theorem linftyOpNorm_neg (A : Matrix m n ℝ) : (-A).linftyOpNorm = A.linftyOpNorm := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_neg A

/-- Absolute homogeneity of `Matrix.linftyOpNorm` under real scalar multiplication. -/
@[simp, grind =]
theorem linftyOpNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).linftyOpNorm = |c| * A.linftyOpNorm := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
  exact (norm_smul c A).trans (by rw [Real.norm_eq_abs]; rfl)

/-- Triangle inequality for `Matrix.linftyOpNorm`. -/
theorem linftyOpNorm_add_le (A B : Matrix m n ℝ) :
    (A + B).linftyOpNorm ≤ A.linftyOpNorm + B.linftyOpNorm := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_add_le A B

/-- Triangle inequality for matrix differences under `Matrix.linftyOpNorm`. -/
theorem linftyOpNorm_sub_le (A B : Matrix m n ℝ) :
    (A - B).linftyOpNorm ≤ A.linftyOpNorm + B.linftyOpNorm := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_sub_le A B

/-- Coordinatewise `ℓ_∞` matrix-vector bound: if `∀ j, |v j| ≤ B`, then every coordinate of
`A *ᵥ v` satisfies `|(A *ᵥ v) i| ≤ A.linftyOpNorm * B`. -/
theorem abs_mulVec_le_linftyOpNorm_mul (A : Matrix m n ℝ) {v : n → ℝ} {B : ℝ}
    (hv : ∀ j : n, |v j| ≤ B) (i : m) :
    |(A *ᵥ v) i| ≤ A.linftyOpNorm * B := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    have hA : A.linftyOpNorm = 0 := by
      rw [linftyOpNorm_def]
      simp
    simp [Matrix.mulVec, dotProduct, hA]
  | inr _ =>
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hB : 0 ≤ B := (abs_nonneg (v j₀)).trans (hv j₀)
    calc |(A *ᵥ v) i|
        = |∑ j : n, A i j * v j| := rfl
      _ ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A i j| * |v j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul (A i j) (v j)
      _ ≤ ∑ j : n, |A i j| * B :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _ = (∑ j : n, |A i j|) * B := (Finset.sum_mul _ _ B).symm
      _ ≤ A.linftyOpNorm * B := mul_le_mul_of_nonneg_right (A.sum_abs_le_linftyOpNorm i) hB

/-- Operator-norm matrix-vector inequality under the canonical `Pi` supremum norm:
`‖A *ᵥ v‖ ≤ A.linftyOpNorm * ‖v‖`. -/
theorem norm_mulVec_le_linftyOpNorm (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ A.linftyOpNorm * ‖v‖ := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact Matrix.linfty_opNorm_mulVec A v

end LinftyOpNorm

/-! ### 2. Comparisons Between `linftyOpNorm`, `L2Operator` Norm, and Entrywise Bounds -/

section NormComparisons

open scoped Matrix.Norms.L2Operator

private lemma sqrt_sum_row_sq_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) :
    Real.sqrt (∑ j : n, (A i j) ^ 2) ≤ ‖A‖ := by
  classical
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ A i j)
  set e : EuclideanSpace ℝ m := EuclideanSpace.single i 1
  have hv_sq : ‖v‖ ^ 2 = ∑ j : n, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [v]
  have hv_norm : ‖v‖ = Real.sqrt (∑ j : n, (A i j) ^ 2) := by
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  rw [← hv_norm]
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    exact norm_nonneg A
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hinner : ⟪e, A.toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [hv_sq, PiLp.inner_apply]
      simp [e, v, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, sq]
    have hcs : ‖v‖ ^ 2 ≤ ‖A‖ * ‖v‖ := by
      calc ‖v‖ ^ 2
          = ⟪e, A.toEuclideanLin v⟫_ℝ := hinner.symm
        _ ≤ ‖e‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm _ _
        _ = ‖A.toEuclideanLin v‖ := by rw [he_norm, one_mul]
        _ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v
    exact le_of_mul_le_mul_right (by simpa only [sq] using hcs) hv_pos

/-- **Row-sum to Euclidean operator norm bound**: for any rectangular matrix `A : Matrix m n ℝ`,
`A.linftyOpNorm ≤ √(Fintype.card n) * ‖A‖` under `Matrix.Norms.L2Operator`. -/
theorem linftyOpNorm_le_sqrt_card_mul_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    A.linftyOpNorm ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ := by
  rw [linftyOpNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))]
  intro i
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ A i j)
  have hsum : ∑ j : n, |A i j| = ∑ j : n, ‖v j‖ :=
    Finset.sum_congr rfl fun j _ ↦ (Real.norm_eq_abs (A i j)).symm
  have hv_norm : ‖v‖ = Real.sqrt (∑ j : n, (A i j) ^ 2) := by
    have hv_sq : ‖v‖ ^ 2 = ∑ j : n, (A i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v]
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  calc ∑ j : n, |A i j|
      = ∑ j : n, ‖v j‖ := hsum
    _ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖v‖ := PiLp.sum_norm_le_sqrt_card_mul_norm v
    _ = Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (∑ j : n, (A i j) ^ 2) := by rw [hv_norm]
    _ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ :=
        mul_le_mul_of_nonneg_left (sqrt_sum_row_sq_le_l2OpNorm A i) (Real.sqrt_nonneg _)

/-- **Entrywise to Euclidean operator norm bound**: if `0 ≤ ε` bounds every entry `|A i j| ≤ ε` of
a rectangular matrix `A : Matrix m n ℝ`, then `‖A‖ ≤ √(Fintype.card m) * ε * √(Fintype.card n)`
under `Matrix.Norms.L2Operator`. -/
theorem l2OpNorm_le_sqrt_card_mul_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ i j, |A i j| ≤ ε) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m : ℝ) * ε * Real.sqrt (Fintype.card n : ℝ) := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hentry : ∀ i j, ‖A i j‖ ≤ ε := fun i j ↦ by
    simpa only [Real.norm_eq_abs] using hA i j
  simpa only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap'] using
    norm_toEuclideanLin_le_of_entry_le hentry x

end NormComparisons

/-! ### 3. Primal-Dual Witness Incoherence Matrix Perturbation Bounds -/

section IncoherencePerturbation

open scoped Matrix.Norms.L2Operator

private lemma incoherence_four_term_decomp {S Sc : Type*} [Fintype S] [DecidableEq S]
    {G GHat : Matrix S S ℝ} (H HHat : Matrix Sc S ℝ) (hG : IsUnit G) (hGHat : IsUnit GHat) :
    HHat * GHat⁻¹ =
      H * G⁻¹ +
        (H * G⁻¹) * (G - GHat) * GHat⁻¹ +
        (HHat - H) * G⁻¹ +
        (HHat - H) * G⁻¹ * (G - GHat) * GHat⁻¹ := by
  have hinv := Matrix.inv_sub_inv_eq_right hG hGHat
  calc HHat * GHat⁻¹
      = (H + (HHat - H)) * (G⁻¹ + (GHat⁻¹ - G⁻¹)) := by
          rw [add_sub_cancel, add_sub_cancel]
    _ = H * G⁻¹ + H * (GHat⁻¹ - G⁻¹) + (HHat - H) * G⁻¹ + (HHat - H) * (GHat⁻¹ - G⁻¹) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          abel
    _ = H * G⁻¹ +
          (H * G⁻¹) * (G - GHat) * GHat⁻¹ +
          (HHat - H) * G⁻¹ +
          (HHat - H) * G⁻¹ * (G - GHat) * GHat⁻¹ := by
          rw [hinv]
          simp only [Matrix.mul_assoc]

private lemma linftyOpNorm_add_four_le {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ A₃ A₄ : Matrix m n ℝ) :
    (A₁ + A₂ + A₃ + A₄).linftyOpNorm ≤
      A₁.linftyOpNorm + A₂.linftyOpNorm + A₃.linftyOpNorm + A₄.linftyOpNorm := by
  have h1 := linftyOpNorm_add_le (A₁ + A₂ + A₃) A₄
  have h2 := linftyOpNorm_add_le (A₁ + A₂) A₃
  have h3 := linftyOpNorm_add_le A₁ A₂
  linarith

private lemma sqrt_card_le_card {S : Type*} [Fintype S] [Nonempty S] :
    Real.sqrt (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) := by
  have hcard1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := S))
  have h1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card S : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hcard1
  calc Real.sqrt (Fintype.card S : ℝ)
      = 1 * Real.sqrt (Fintype.card S : ℝ) := (one_mul _).symm
    _ ≤ Real.sqrt (Fintype.card S : ℝ) * Real.sqrt (Fintype.card S : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = (Fintype.card S : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- **Quantitative perturbation bound for the mutual-incoherence matrix**: let `G, GHat` be
real symmetric (`IsHermitian`) `S × S` matrices on a nonempty finite active set `S` and `H, HHat` be
`Sc × S` cross-Gram matrices. If `0 < Cmin ≤ hG.minEigenvalue`, `(H * G⁻¹).linftyOpNorm ≤ 1 - μ`
for `μ ∈ (0, 1]`, `‖GHat - G‖ ≤ δG ≤ Cmin / 2`, and `‖HHat - H‖ ≤ δH`, then
`(HHat * GHat⁻¹).linftyOpNorm` is bounded by `(1 - μ)` plus three explicit perturbation terms in
`δG` and `δH`. -/
theorem incoherence_perturbation_bound
    {S Sc : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Sc]
    {G GHat : Matrix S S ℝ} (hG : G.IsHermitian) (hGHat : GHat.IsHermitian)
    (H HHat : Matrix Sc S ℝ) {Cmin μ δG δH : ℝ}
    (hCmin : 0 < Cmin) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) (hlam : Cmin ≤ hG.minEigenvalue)
    (hincoh : (H * G⁻¹).linftyOpNorm ≤ 1 - μ)
    (hδG : ‖GHat - G‖ ≤ δG) (hδH : ‖HHat - H‖ ≤ δH) (hδG_half : δG ≤ Cmin / 2) :
    (HHat * GHat⁻¹).linftyOpNorm ≤
      (1 - μ) +
        (2 * (Fintype.card S : ℝ) * (1 - μ) / Cmin) * δG +
        ((Fintype.card S : ℝ) / Cmin) * δH +
        (2 * (Fintype.card S : ℝ) / Cmin ^ 2) * δH * δG := by
  have hδG_nn : 0 ≤ δG := (norm_nonneg _).trans hδG
  have hδH_nn : 0 ≤ δH := (norm_nonneg _).trans hδH
  have h1μ_nn : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have hGpd : G.PosDef := hG.posDef_iff_minEigenvalue_pos.mpr (hCmin.trans_le hlam)
  have hunitG : IsUnit G := hGpd.isUnit
  have hGinv : ‖G⁻¹‖ ≤ Cmin⁻¹ :=
    hGpd.l2_opNorm_inv_eq_inv_minEigenvalue.le.trans (inv_anti₀ hCmin hlam)
  have hG_sub : ‖G - GHat‖ ≤ δG := by rwa [norm_sub_rev]
  have hpert_G : ‖G - GHat‖ ≤ (1 / 2 : ℝ) * hG.minEigenvalue :=
    hG_sub.trans (hδG_half.trans (by linarith))
  have hGHat_pd : GHat.PosDef :=
    hGpd.posDef_of_l2_opNorm_sub_le hGHat (by norm_num : (1 / 2 : ℝ) < 1) hpert_G
  have hunitGHat : IsUnit GHat := hGHat_pd.isUnit
  have hGHatinv : ‖GHat⁻¹‖ ≤ 2 / Cmin := by
    have h1 := hGpd.l2_opNorm_inv_le_of_l2_opNorm_sub_le hGHat (by norm_num : (1 / 2 : ℝ) < 1)
      hpert_G
    have h2 : ((1 - (1 / 2 : ℝ)) * hG.minEigenvalue)⁻¹ ≤ ((1 - (1 / 2 : ℝ)) * Cmin)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    exact (h1.trans h2).trans_eq (by ring)
  have hs_sq : Real.sqrt (Fintype.card S : ℝ) * Real.sqrt (Fintype.card S : ℝ) =
      (Fintype.card S : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsqrt_le_s : Real.sqrt (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) := sqrt_card_le_card
  have hGGHat_l2 : ‖(G - GHat) * GHat⁻¹‖ ≤ δG * (2 / Cmin) :=
    (l2_opNorm_mul (G - GHat) GHat⁻¹).trans (mul_le_mul hG_sub hGHatinv (norm_nonneg _) hδG_nn)
  have hT1 : ((H * G⁻¹) * (G - GHat) * GHat⁻¹).linftyOpNorm ≤
      (2 * (Fintype.card S : ℝ) * (1 - μ) / Cmin) * δG := by
    have hlinf : ((G - GHat) * GHat⁻¹).linftyOpNorm ≤
        Real.sqrt (Fintype.card S : ℝ) * (δG * (2 / Cmin)) :=
      (linftyOpNorm_le_sqrt_card_mul_l2OpNorm _).trans
        (mul_le_mul_of_nonneg_left hGGHat_l2 (Real.sqrt_nonneg _))
    have hmul := (linftyOpNorm_mul_le (H * G⁻¹) ((G - GHat) * GHat⁻¹)).trans
      (mul_le_mul hincoh hlinf (linftyOpNorm_nonneg _) h1μ_nn)
    rw [← Matrix.mul_assoc] at hmul
    refine hmul.trans ?_
    calc (1 - μ) * (Real.sqrt (Fintype.card S : ℝ) * (δG * (2 / Cmin)))
        ≤ (1 - μ) * ((Fintype.card S : ℝ) * (δG * (2 / Cmin))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt_le_s
              (mul_nonneg hδG_nn (div_nonneg zero_le_two hCmin.le)))
            h1μ_nn
      _ = (2 * (Fintype.card S : ℝ) * (1 - μ) / Cmin) * δG := by ring
  have hHH_linf : (HHat - H).linftyOpNorm ≤ Real.sqrt (Fintype.card S : ℝ) * δH :=
    (linftyOpNorm_le_sqrt_card_mul_l2OpNorm _).trans
      (mul_le_mul_of_nonneg_left hδH (Real.sqrt_nonneg _))
  have hT2 : ((HHat - H) * G⁻¹).linftyOpNorm ≤ ((Fintype.card S : ℝ) / Cmin) * δH := by
    have hGi_linf : G⁻¹.linftyOpNorm ≤ Real.sqrt (Fintype.card S : ℝ) * Cmin⁻¹ :=
      (linftyOpNorm_le_sqrt_card_mul_l2OpNorm _).trans
        (mul_le_mul_of_nonneg_left hGinv (Real.sqrt_nonneg _))
    have hmul := (linftyOpNorm_mul_le (HHat - H) G⁻¹).trans
      (mul_le_mul hHH_linf hGi_linf (linftyOpNorm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hδH_nn))
    refine hmul.trans_eq ?_
    calc (Real.sqrt (Fintype.card S : ℝ) * δH) * (Real.sqrt (Fintype.card S : ℝ) * Cmin⁻¹)
        = (Real.sqrt (Fintype.card S : ℝ) * Real.sqrt (Fintype.card S : ℝ)) * Cmin⁻¹ * δH := by
            ring
      _ = ((Fintype.card S : ℝ) / Cmin) * δH := by rw [hs_sq, div_eq_mul_inv]
  have hT3 : ((HHat - H) * G⁻¹ * (G - GHat) * GHat⁻¹).linftyOpNorm ≤
      (2 * (Fintype.card S : ℝ) / Cmin ^ 2) * δH * δG := by
    have hres_l2 : ‖G⁻¹ * ((G - GHat) * GHat⁻¹)‖ ≤ Cmin⁻¹ * (δG * (2 / Cmin)) :=
      (l2_opNorm_mul G⁻¹ ((G - GHat) * GHat⁻¹)).trans
        (mul_le_mul hGinv hGGHat_l2 (norm_nonneg _) (inv_nonneg.mpr hCmin.le))
    have hres_linf : (G⁻¹ * ((G - GHat) * GHat⁻¹)).linftyOpNorm ≤
        Real.sqrt (Fintype.card S : ℝ) * (Cmin⁻¹ * (δG * (2 / Cmin))) :=
      (linftyOpNorm_le_sqrt_card_mul_l2OpNorm _).trans
        (mul_le_mul_of_nonneg_left hres_l2 (Real.sqrt_nonneg _))
    have hmul := (linftyOpNorm_mul_le (HHat - H) (G⁻¹ * ((G - GHat) * GHat⁻¹))).trans
      (mul_le_mul hHH_linf hres_linf (linftyOpNorm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hδH_nn))
    have hassoc : (HHat - H) * G⁻¹ * (G - GHat) * GHat⁻¹ =
        (HHat - H) * (G⁻¹ * ((G - GHat) * GHat⁻¹)) := by
      simp only [Matrix.mul_assoc]
    rw [← hassoc] at hmul
    refine hmul.trans_eq ?_
    calc (Real.sqrt (Fintype.card S : ℝ) * δH) *
            (Real.sqrt (Fintype.card S : ℝ) * (Cmin⁻¹ * (δG * (2 / Cmin))))
        = (Real.sqrt (Fintype.card S : ℝ) * Real.sqrt (Fintype.card S : ℝ)) *
            (2 * Cmin⁻¹ * Cmin⁻¹) * δH * δG := by
            rw [div_eq_mul_inv]
            ring
      _ = (2 * (Fintype.card S : ℝ) / Cmin ^ 2) * δH * δG := by
            rw [hs_sq, sq, div_eq_mul_inv, mul_inv]
            ring
  rw [incoherence_four_term_decomp H HHat hunitG hunitGHat]
  have hsum := linftyOpNorm_add_four_le (H * G⁻¹) ((H * G⁻¹) * (G - GHat) * GHat⁻¹)
    ((HHat - H) * G⁻¹) ((HHat - H) * G⁻¹ * (G - GHat) * GHat⁻¹)
  linarith

/-- **Half-margin mutual incoherence preservation**: under `0 < Cmin ≤ hG.minEigenvalue` and
`(H * G⁻¹).linftyOpNorm ≤ 1 - μ` with `μ ∈ (0, 1]`, if `‖GHat - G‖ ≤ δG ≤ Cmin / 2`,
`(2 * |S| * (1 - μ) / Cmin) * δG ≤ μ / 6`, and `(|S| / Cmin) * δH ≤ μ / 6`, then
`(HHat * GHat⁻¹).linftyOpNorm ≤ 1 - μ / 2`. -/
theorem incoherence_le_one_sub_half_of_pert
    {S Sc : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Sc]
    {G GHat : Matrix S S ℝ} (hG : G.IsHermitian) (hGHat : GHat.IsHermitian)
    (H HHat : Matrix Sc S ℝ) {Cmin μ δG δH : ℝ}
    (hCmin : 0 < Cmin) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) (hlam : Cmin ≤ hG.minEigenvalue)
    (hincoh : (H * G⁻¹).linftyOpNorm ≤ 1 - μ)
    (hδG : ‖GHat - G‖ ≤ δG) (hδH : ‖HHat - H‖ ≤ δH)
    (hδG_half : δG ≤ Cmin / 2)
    (hδG_small : (2 * (Fintype.card S : ℝ) * (1 - μ) / Cmin) * δG ≤ μ / 6)
    (hδH_small : ((Fintype.card S : ℝ) / Cmin) * δH ≤ μ / 6) :
    (HHat * GHat⁻¹).linftyOpNorm ≤ 1 - μ / 2 := by
  have hδH_nn : 0 ≤ δH := (norm_nonneg _).trans hδH
  have hbd := incoherence_perturbation_bound hG hGHat H HHat hCmin hμ hlam hincoh hδG hδH hδG_half
  have hquad : (2 * (Fintype.card S : ℝ) / Cmin ^ 2) * δH * δG ≤ μ / 6 := by
    have hratio : 2 * δG / Cmin ≤ 1 := (div_le_one hCmin).mpr (by linarith)
    have hrew : (2 * (Fintype.card S : ℝ) / Cmin ^ 2) * δH * δG =
        (((Fintype.card S : ℝ) / Cmin) * δH) * (2 * δG / Cmin) := by
      field_simp [hCmin.ne']
    rw [hrew]
    have hfac_nn : 0 ≤ ((Fintype.card S : ℝ) / Cmin) * δH :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hCmin.le) hδH_nn
    calc (((Fintype.card S : ℝ) / Cmin) * δH) * (2 * δG / Cmin)
        ≤ (((Fintype.card S : ℝ) / Cmin) * δH) * 1 :=
          mul_le_mul_of_nonneg_left hratio hfac_nn
      _ = ((Fintype.card S : ℝ) / Cmin) * δH := mul_one _
      _ ≤ μ / 6 := hδH_small
  linarith

end IncoherencePerturbation

/-! ### 4. Nontrivial `Fin 2` Attainment and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma minEigenvalue_diagonal_fin_two_of_le {a b : ℝ} (hab : a ≤ b) :
    (isHermitian_diagonal ![a, b]).minEigenvalue = a := by
  have hsym : (diagonal ![a, b]).IsSymm := (isHermitian_diagonal ![a, b]).isSymm
  have htr : (diagonal ![a, b]).trace = a + b := by simp
  have hdet : (diagonal ![a, b]).det = a * b := by simp
  have hdisc : (diagonal ![a, b]).trace ^ 2 - 4 * (diagonal ![a, b]).det = (b - a) ^ 2 := by
    rw [htr, hdet]; ring
  rw [IsHermitian.minEigenvalue_congr rfl (isHermitian_diagonal ![a, b])
      (isHermitian_iff_isSymm.mpr hsym),
    minEigenvalue_fin_two_of_isSymm hsym, hdisc, Real.sqrt_sq (sub_nonneg.mpr hab), htr]
  ring

/-- **Attainment witness on `Fin 2`**: for the non-diagonal cross-Gram matrix
`H = of ![![1, -1/2], ![1/4, 1/4]]` and positive-definite Gram matrix `G = diagonal ![2, 4]`,
`H.linftyOpNorm = 3 / 2`, `(H * G⁻¹).linftyOpNorm = 5 / 8 ≤ 1 - 3 / 8`, `λ_min(G) = 2`, and
`‖G⁻¹‖ = 1 / 2` attains `PosDef.l2_opNorm_inv_eq_inv_minEigenvalue`. -/
theorem linftyOpNorm_and_l2OpNorm_inv_attainment_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else (-1 / 2 : ℝ))
        else (1 / 4 : ℝ)
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 4]
    ∃ hG : G.PosDef,
      H.linftyOpNorm = 3 / 2 ∧
      hG.isHermitian.minEigenvalue = 2 ∧
      IsUnit G ∧
      ‖G⁻¹‖ = (2 : ℝ)⁻¹ ∧
      (H * G⁻¹).linftyOpNorm = 5 / 8 := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else (-1 / 2 : ℝ))
      else (1 / 4 : ℝ)
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 4]
  have hH_G : G.IsHermitian := isHermitian_diagonal ![(2 : ℝ), 4]
  have hmin : hH_G.minEigenvalue = 2 :=
    minEigenvalue_diagonal_fin_two_of_le (show (2 : ℝ) ≤ 4 by norm_num)
  have hG : G.PosDef := hH_G.posDef_iff_minEigenvalue_pos.mpr (by rw [hmin]; norm_num)
  have hunit : IsUnit G := hG.isUnit
  have hinv_eq : ‖G⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [hG.l2_opNorm_inv_eq_inv_minEigenvalue,
      IsHermitian.minEigenvalue_congr rfl hG.isHermitian hH_G, hmin]
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ)⁻¹, (4 : ℝ)⁻¹]
  have hmul : G * Ginv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]
  have hGinv_eq : G⁻¹ = Ginv := inv_eq_right_inv hmul
  have hH_norm : H.linftyOpNorm = 3 / 2 := by
    apply le_antisymm
    · rw [linftyOpNorm_le_iff (by norm_num)]
      intro i
      fin_cases i <;> simp [H, Fin.sum_univ_two] <;> norm_num
    · refine le_trans ?_ (H.sum_abs_le_linftyOpNorm 0)
      simp [H, Fin.sum_univ_two]
      norm_num
  have hHG_norm : (H * G⁻¹).linftyOpNorm = 5 / 8 := by
    apply le_antisymm
    · rw [linftyOpNorm_le_iff (by norm_num)]
      intro i
      fin_cases i <;> simp [H, hGinv_eq, Ginv, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
    · refine le_trans ?_ ((H * G⁻¹).sum_abs_le_linftyOpNorm 0)
      simp [H, hGinv_eq, Ginv, Fin.sum_univ_two, Matrix.mul_apply]
      norm_num
  exact ⟨hG, hH_norm, hmin, hunit, hinv_eq, hHG_norm⟩

/-- **Sharpness witness on `Fin 2` when `‖GHat - G‖ ≥ Cmin`**: for `G = diagonal ![1, 3]` with
`λ_min(G) = Cmin = 1`, positive-semidefinite `GHat = diagonal ![0, 3]`, and symmetric
`GHat' = diagonal ![-1/2, 3]`, a perturbation of norm `‖GHat - G‖ = 1 = Cmin` already makes `GHat`
singular (`¬ IsUnit GHat`, `λ_min(GHat) = 0`), while `‖GHat' - G‖ = 3 / 2 > Cmin` drives
`λ_min(GHat') = -1 / 2 < 0` and destroys positive semidefiniteness. -/
theorem minEigenvalue_perturbation_sharpness_fin_two :
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 3]
    let GHat : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(0 : ℝ), 3]
    let GHat' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-1 / 2 : ℝ), 3]
    ∃ (hG : G.PosDef) (hGHat : GHat.PosSemidef) (hGHat' : GHat'.IsHermitian),
      hG.isHermitian.minEigenvalue = 1 ∧
      ‖GHat - G‖ = 1 ∧
      hGHat.isHermitian.minEigenvalue = 0 ∧
      ¬ IsUnit GHat ∧
      ‖GHat' - G‖ = 3 / 2 ∧
      1 < ‖GHat' - G‖ ∧
      hGHat'.minEigenvalue = -1 / 2 ∧
      ¬ GHat'.PosSemidef := by
  dsimp only
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 3]
  let GHat : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(0 : ℝ), 3]
  let GHat' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-1 / 2 : ℝ), 3]
  have hH_G : G.IsHermitian := isHermitian_diagonal ![(1 : ℝ), 3]
  have hH_GHat : GHat.IsHermitian := isHermitian_diagonal ![(0 : ℝ), 3]
  have hGHat' : GHat'.IsHermitian := isHermitian_diagonal ![(-1 / 2 : ℝ), 3]
  have hminG : hH_G.minEigenvalue = 1 :=
    minEigenvalue_diagonal_fin_two_of_le (show (1 : ℝ) ≤ 3 by norm_num)
  have hminGHat : hH_GHat.minEigenvalue = 0 :=
    minEigenvalue_diagonal_fin_two_of_le (show (0 : ℝ) ≤ 3 by norm_num)
  have hminGHat' : hGHat'.minEigenvalue = -1 / 2 :=
    minEigenvalue_diagonal_fin_two_of_le (show (-1 / 2 : ℝ) ≤ 3 by norm_num)
  have hG : G.PosDef := hH_G.posDef_iff_minEigenvalue_pos.mpr (by rw [hminG]; norm_num)
  have hGHat : GHat.PosSemidef :=
    hH_GHat.posSemidef_iff_minEigenvalue_nonneg.mpr (by rw [hminGHat])
  have hsub1 : GHat - G = diagonal ![(-1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GHat, G]
  have hnorm1 : ‖GHat - G‖ = 1 := by
    rw [hsub1, l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![(-1 : ℝ), 0]) 0
  have hnot_unit : ¬ IsUnit GHat := by
    rw [GHat.isUnit_iff_isUnit_det]
    have hdet : GHat.det = 0 := by simp [GHat, Fin.prod_univ_two]
    rw [hdet]
    exact not_isUnit_zero
  let w : Fin 2 → ℝ := ![(-3 / 2 : ℝ), 0]
  have hsub2 : GHat' - G = diagonal w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GHat', G, w]; norm_num
  have hnorm2 : ‖GHat' - G‖ = 3 / 2 := by
    rw [hsub2, l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> simp [w]; norm_num
    · have h0 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
      have hw0 : ‖w 0‖ = 3 / 2 := by simp [w]
      linarith
  have hnot_psd : ¬ GHat'.PosSemidef := fun hpsd ↦ by
    have hnn := hGHat'.posSemidef_iff_minEigenvalue_nonneg.mp hpsd
    linarith [hminGHat']
  exact ⟨hG, hGHat, hGHat', hminG, hnorm1, hminGHat, hnot_unit, hnorm2,
    by rw [hnorm2]; norm_num, hminGHat', hnot_psd⟩

end Witnesses

end Matrix
