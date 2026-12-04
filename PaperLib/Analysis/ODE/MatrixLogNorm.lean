/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Matrix Infinity Logarithmic Norms, Dual Operators, and Monotone Coordinate Norms

Develops explicit row-sum formulas for the matrix $\ell^\infty$ operator norm and $\ell^\infty$
logarithmic norm, invariance of the operator norm and Lozinskii--Dahlquist logarithmic norm under
passage to the strong dual operator on real normed spaces, coordinate-chart matrix operators
together with monotonicity of vector coordinate norms (`NormedSpace.IsMonotoneCoordNorm`), and
concrete two-dimensional non-vacuity and sharpness counterexamples.

## Main declarations

* `Matrix.absEntry`, `Matrix.absEntry_def`, `Matrix.absEntry_apply`, `Matrix.absEntry_transpose`,
  `Matrix.absEntry_nonneg`: entrywise absolute value of a real matrix.
* `Matrix.norm_toLpCLM_infty`, `Matrix.norm_toLpCLM_infty_absEntry`,
  `Matrix.norm_toLpCLM_infty_mono`, `Matrix.lpLogNorm_infty`, `Matrix.lpLogNorm_infty_neg`,
  `Matrix.neg_lpLogNorm_infty_neg`: explicit $\ell^\infty$ operator norm, monotonicity, and row-sum
  logarithmic norm formulas.
* `ContinuousLinearMap.dualOp`, `ContinuousLinearMap.dualOp_def`,
  `ContinuousLinearMap.dualOp_apply`, `ContinuousLinearMap.dualOp_zero`,
  `ContinuousLinearMap.dualOp_one`, `ContinuousLinearMap.dualOp_add`,
  `ContinuousLinearMap.dualOp_neg`, `ContinuousLinearMap.dualOp_sub`,
  `ContinuousLinearMap.dualOp_smul`, `ContinuousLinearMap.dualOp_comp`,
  `ContinuousLinearMap.norm_dualOp`, `ContinuousLinearMap.logNorm_dualOp`: strong dual operator
  algebra and invariance of operator norm and logarithmic norm.
* `Matrix.toCoordCLM`, `Matrix.toCoordCLM_def`, `Matrix.toCoordCLM_apply`,
  `Matrix.toCoordCLM_zero`, `Matrix.toCoordCLM_one`, `Matrix.toCoordCLM_add`,
  `Matrix.toCoordCLM_neg`, `Matrix.toCoordCLM_sub`, `Matrix.toCoordCLM_smul`,
  `Matrix.toCoordCLM_mul`, `Matrix.continuous_toCoordCLM`, `Matrix.toCoordCLM_lpEquiv`:
  coordinate-chart matrix endomorphisms.
* `NormedSpace.IsMonotoneCoordNorm`, `NormedSpace.isMonotoneCoordNorm_def`,
  `NormedSpace.isMonotoneCoordNorm_iff`, `NormedSpace.isMonotoneCoordNorm_lp`,
  `NormedSpace.IsMonotoneCoordNorm.norm_toCoordCLM_le_of_abs_le`,
  `NormedSpace.IsMonotoneCoordNorm.norm_toCoordCLM_le_of_entrywise_le`: monotone coordinate norms
  and entrywise operator-norm domination.
* `Matrix.nonDiagTwoByTwo`, `Matrix.norm_toLpCLM_infty_nonDiagTwoByTwo`,
  `Matrix.lpLogNorm_infty_nonDiagTwoByTwo`, `Matrix.lpLogNorm_infty_neg_nonDiagTwoByTwo`,
  `NormedSpace.skewCoordEquivFinTwo`, `NormedSpace.not_isMonotoneCoordNorm_skewCoordEquivFinTwo`,
  `NormedSpace.exists_strict_lt_toCoordCLM_skewCoordEquivFinTwo`: non-vacuity and sharpness
  witnesses on `Fin 2`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Matrix Topology

/-! ### Explicit $\ell^\infty$ matrix operator norm and logarithmic norm -/

namespace Matrix

section AbsEntry

variable {m n : Type*}

/-- Entrywise absolute value `A.map abs` of a real matrix `A : Matrix m n ℝ`. -/
noncomputable def absEntry (A : Matrix m n ℝ) : Matrix m n ℝ := A.map abs

/-- Definitional unfolding of `Matrix.absEntry`. -/
theorem absEntry_def (A : Matrix m n ℝ) : absEntry A = A.map abs := by rfl

@[simp, grind =]
theorem absEntry_apply (A : Matrix m n ℝ) (i : m) (j : n) : absEntry A i j = |A i j| := by rfl

@[simp, grind =]
theorem absEntry_transpose (A : Matrix m n ℝ) : absEntry Aᵀ = (absEntry A)ᵀ := by rfl

/-- Every entry of `Matrix.absEntry A` is nonnegative. -/
theorem absEntry_nonneg (A : Matrix m n ℝ) (i : m) (j : n) : 0 ≤ absEntry A i j :=
  abs_nonneg (A i j)

@[simp, grind =]
theorem absEntry_zero : absEntry (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

@[simp, grind =]
theorem absEntry_neg (A : Matrix m n ℝ) : absEntry (-A) = absEntry A := by
  ext i j; simp

@[simp, grind =]
theorem absEntry_absEntry (A : Matrix m n ℝ) : absEntry (absEntry A) = absEntry A := by
  ext i j; simp

end AbsEntry

section LinftyLogNorm

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_toLpCLM_infty_eq_linfty_opNorm (A : Matrix n n ℝ) :
    ‖toLpCLM ∞ A‖ = ‖A‖ := by
  let e : PiLp ∞ (fun _ : n ↦ ℝ) ≃ₗᵢ[ℝ] (n → ℝ) := PiLp.equivₗᵢ (fun _ : n ↦ ℝ)
  let T : (n → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have heq : toLpCLM ∞ A =
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext x i
    rw [toLpCLM_apply]
    rfl
  have hT : ‖T‖ = ‖A‖ := by
    rw [linfty_opNorm_eq_opNorm A]
    exact ContinuousLinearMap.opNorm_ext _ _ fun _ ↦ rfl
  rw [heq, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hT]

/-- **Explicit $\ell^\infty$ matrix operator norm**: maximum absolute row sum. -/
theorem norm_toLpCLM_infty [Nonempty n] (A : Matrix n n ℝ) :
    ‖toLpCLM ∞ A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |A i j|) := by
  rw [norm_toLpCLM_infty_eq_linfty_opNorm, linfty_opNorm_def,
    ← Finset.sup'_eq_sup Finset.univ_nonempty]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : n ↦ ∑ j : n, ‖A i j‖₊)
    rw [hi₀]
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
    exact Finset.le_sup' (fun i : n ↦ ∑ j : n, |A i j|) (Finset.mem_univ i₀)
  · have hle : (∑ j : n, ‖A i j‖₊) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ∑ j : n, ‖A k j‖₊) :=
      Finset.le_sup' (fun k : n ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i)
    have hle' := NNReal.coe_le_coe.mpr hle
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hle'

/-- Replacing every entry by its absolute value preserves the $\ell^\infty$ matrix operator norm. -/
theorem norm_toLpCLM_infty_absEntry (A : Matrix n n ℝ) :
    ‖toLpCLM ∞ (absEntry A)‖ = ‖toLpCLM ∞ A‖ := by
  cases isEmpty_or_nonempty n
  · have : Subsingleton (WithLp ∞ (n → ℝ)) := ⟨fun x y ↦ PiLp.ext fun i ↦ isEmptyElim i⟩
    simp [ContinuousLinearMap.opNorm_subsingleton]
  · rw [norm_toLpCLM_infty, norm_toLpCLM_infty]
    congr 1; ext i
    simp [absEntry_apply]

/-- Entrywise monotonicity of the $\ell^\infty$ matrix operator norm for nonnegative matrices. -/
theorem norm_toLpCLM_infty_mono {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ‖toLpCLM ∞ A‖ ≤ ‖toLpCLM ∞ B‖ := by
  cases isEmpty_or_nonempty n
  · have : Subsingleton (WithLp ∞ (n → ℝ)) := ⟨fun x y ↦ PiLp.ext fun i ↦ isEmptyElim i⟩
    simp [ContinuousLinearMap.opNorm_subsingleton]
  · rw [norm_toLpCLM_infty, norm_toLpCLM_infty]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.le_sup' (fun k ↦ ∑ j, |B k j|) (Finset.mem_univ i))
    rw [abs_of_nonneg (hA i j), abs_of_nonneg ((hA i j).trans (hAB i j))]
    exact hAB i j

/-- **Explicit $\ell^\infty$ matrix logarithmic norm**: `max_i (A i i + ∑_{j ≠ i} |A i j|)`. -/
theorem lpLogNorm_infty [Nonempty n] (A : Matrix n n ℝ) :
    lpLogNorm ∞ A = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have : Nontrivial (WithLp ∞ (n → ℝ)) := ⟨0, WithLp.toLp ∞ (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp ∞ (n → ℝ) ↦ x.ofLp i₀) h)⟩
  set μ :=
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|)
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |A i i|)
  have hB1_pos : 0 < B + 1 := by
    linarith [(abs_nonneg (A i₀ i₀)).trans (Finset.le_sup' (fun i ↦ |A i i|) (Finset.mem_univ i₀))]
  have hev : (fun h : ℝ ↦ (‖(1 : WithLp ∞ (n → ℝ) →L[ℝ] WithLp ∞ (n → ℝ)) +
      h • toLpCLM ∞ A‖ - 1) / h) =ᶠ[𝓝[>] 0] fun _ ↦ μ := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hB1_pos)] with h ⟨hh_pos, hh_lt⟩
    have hhB : h * B < 1 := by
      have hm := mul_lt_mul_of_pos_right hh_lt hB1_pos
      rw [inv_mul_cancel₀ hB1_pos.ne'] at hm; nlinarith
    have hsum_eq : (1 : WithLp ∞ (n → ℝ) →L[ℝ] WithLp ∞ (n → ℝ)) +
        h • toLpCLM ∞ A = toLpCLM ∞ (1 + h • A) := by
      rw [← toLpCLM_one ∞, ← toLpCLM_smul ∞, ← toLpCLM_add ∞]
    have hrow : ∀ i : n, ∑ j : n, |(1 + h • A) i j| =
        1 + h * (A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |(1 + h • A) i j|) (Finset.mem_univ i)]
      have h1pos : 0 ≤ 1 + h * A i i := by
        have := neg_le_of_abs_le (Finset.le_sup' (fun k ↦ |A k k|) (Finset.mem_univ i)); nlinarith
      have hdiag : |(1 + h • A) i i| = 1 + h * A i i := by
        simpa [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using
          abs_of_nonneg h1pos
      have hoff : ∑ j ∈ Finset.univ.erase i, |(1 + h • A) i j| =
          h * ∑ j ∈ Finset.univ.erase i, |A i j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [Matrix.add_apply, hij, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hh_pos]
      rw [hdiag, hoff]; ring
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : n, |(1 + h • A) i j|) =
        1 + h * μ := by
      simp_rw [hrow]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k ↦ A k k + ∑ j ∈ Finset.univ.erase k, |A k j|) (Finset.mem_univ i))
          hh_pos.le) 1
      · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k ↦ A k k + ∑ j ∈ Finset.univ.erase k, |A k j|)
        calc 1 + h * μ
          _ = 1 + h * (A i_max i_max + ∑ j ∈ Finset.univ.erase i_max, |A i_max j|) := by
            dsimp only [μ]; rw [hi_max]
          _ ≤ _ := Finset.le_sup'
            (fun i ↦ 1 + h * (A i i + ∑ j ∈ Finset.univ.erase i, |A i j|)) (Finset.mem_univ i_max)
    rw [hsum_eq, norm_toLpCLM_infty, hsup_eq]
    field_simp [hh_pos.ne']; ring
  rw [lpLogNorm_def]
  exact tendsto_nhds_unique (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT _)
    ((tendsto_const_nhds (x := μ)).congr' hev.symm)

/-- **Explicit $\ell^\infty$ matrix logarithmic norm of `-A`**:
`max_i (-A i i + ∑_{j ≠ i} |A i j|)`. -/
theorem lpLogNorm_infty_neg [Nonempty n] (A : Matrix n n ℝ) :
    lpLogNorm ∞ (-A) = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ -A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  rw [lpLogNorm_infty]
  congr 1; ext i; simp

/-- **Negated lower $\ell^\infty$ logarithmic norm**: `min_i (A i i - ∑_{j ≠ i} |A i j|)`. -/
theorem neg_lpLogNorm_infty_neg [Nonempty n] (A : Matrix n n ℝ) :
    -lpLogNorm ∞ (-A) = Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  rw [lpLogNorm_infty_neg]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hi := Finset.le_sup' (fun k ↦ -A k k + ∑ j ∈ Finset.univ.erase k, |A k j|)
      (Finset.mem_univ i)
    linarith
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ -A k k + ∑ j ∈ Finset.univ.erase k, |A k j|)
    have hi := Finset.inf'_le (fun k ↦ A k k - ∑ j ∈ Finset.univ.erase k, |A k j|)
      (Finset.mem_univ i_max)
    linarith

end LinftyLogNorm

end Matrix

/-! ### Dual operator logarithmic norm invariance -/

namespace ContinuousLinearMap

section DualOp

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **strong dual (transpose) operator** `T.dualOp : StrongDual ℝ E →L[ℝ] StrongDual ℝ E`
acting by precomposition `T.dualOp φ x = φ (T x)`. -/
noncomputable def dualOp (T : E →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip T

/-- Definitional unfolding of `ContinuousLinearMap.dualOp`. -/
theorem dualOp_def (T : E →L[ℝ] E) :
    T.dualOp = (ContinuousLinearMap.compL ℝ E E ℝ).flip T := by rfl

@[simp, grind =]
theorem dualOp_apply (T : E →L[ℝ] E) (φ : StrongDual ℝ E) (x : E) :
    T.dualOp φ x = φ (T x) := by rfl

@[simp, grind =]
theorem dualOp_zero : (0 : E →L[ℝ] E).dualOp = 0 := by
  ext φ x; simp

@[simp, grind =]
theorem dualOp_one : (1 : E →L[ℝ] E).dualOp = 1 := by
  ext φ x; simp

@[simp, grind =]
theorem dualOp_add (S T : E →L[ℝ] E) : (S + T).dualOp = S.dualOp + T.dualOp := by
  ext φ x; simp

@[simp, grind =]
theorem dualOp_neg (T : E →L[ℝ] E) : (-T).dualOp = -T.dualOp := by
  ext φ x; simp

@[simp, grind =]
theorem dualOp_sub (S T : E →L[ℝ] E) : (S - T).dualOp = S.dualOp - T.dualOp := by
  ext φ x; simp

@[simp, grind =]
theorem dualOp_smul (c : ℝ) (T : E →L[ℝ] E) : (c • T).dualOp = c • T.dualOp := by
  ext φ x; simp

@[simp, grind =]
theorem dualOp_comp (S T : E →L[ℝ] E) : (S ∘L T).dualOp = T.dualOp ∘L S.dualOp := by
  ext φ x; simp

/-- **Isometric duality**: the strong dual operator has the same operator norm as `T`. -/
theorem norm_dualOp (T : E →L[ℝ] E) : ‖T.dualOp‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg T) fun φ ↦
      opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg φ)) fun x ↦ ?_
    rw [dualOp_apply]
    calc ‖φ (T x)‖
      _ ≤ ‖φ‖ * ‖T x‖ := φ.le_opNorm (T x)
      _ ≤ ‖φ‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg φ)
      _ = ‖T‖ * ‖φ‖ * ‖x‖ := by ring
  · refine opNorm_le_bound _ (norm_nonneg T.dualOp) fun x ↦
      NormedSpace.norm_le_dual_bound ℝ (T x) (mul_nonneg (norm_nonneg T.dualOp) (norm_nonneg x))
        fun φ ↦ ?_
    calc ‖φ (T x)‖
      _ = ‖T.dualOp φ x‖ := rfl
      _ ≤ ‖T.dualOp φ‖ * ‖x‖ := (T.dualOp φ).le_opNorm x
      _ ≤ (‖T.dualOp‖ * ‖φ‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (T.dualOp.le_opNorm φ) (norm_nonneg x)
      _ = ‖T.dualOp‖ * ‖x‖ * ‖φ‖ := by ring

/-- **Dual logarithmic norm invariance**: `T.dualOp.logNorm = T.logNorm`. -/
theorem logNorm_dualOp (T : E →L[ℝ] E) : T.dualOp.logNorm = T.logNorm := by
  rw [logNorm_eq_sInf, logNorm_eq_sInf]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_Ioi]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  have h1 : ‖(1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)‖ = ‖(1 : E →L[ℝ] E)‖ := by
    rw [← dualOp_one, norm_dualOp]
  have h2 : ‖(1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) + h • T.dualOp‖ =
      ‖(1 : E →L[ℝ] E) + h • T‖ := by
    rw [← dualOp_one, ← dualOp_smul, ← dualOp_add, norm_dualOp]
  rw [h1, h2]

end DualOp

end ContinuousLinearMap

/-! ### Coordinate-chart matrix operators and monotone coordinate norms -/

namespace Matrix

section CoordCLM

variable {n E : Type*} [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous real-linear endomorphism on `E` induced by `A : Matrix n n ℝ` through a
coordinate linear equivalence `e : (n → ℝ) ≃ₗ[ℝ] E`. -/
noncomputable def toCoordCLM (e : (n → ℝ) ≃ₗ[ℝ] E) (A : Matrix n n ℝ) : E →L[ℝ] E :=
  (e.toLinearMap ∘ₗ Matrix.mulVecLin A ∘ₗ e.symm.toLinearMap).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.toCoordCLM`. -/
theorem toCoordCLM_def (e : (n → ℝ) ≃ₗ[ℝ] E) (A : Matrix n n ℝ) :
    toCoordCLM e A =
      (e.toLinearMap ∘ₗ Matrix.mulVecLin A ∘ₗ e.symm.toLinearMap).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toCoordCLM_apply (e : (n → ℝ) ≃ₗ[ℝ] E) (A : Matrix n n ℝ) (x : E) :
    toCoordCLM e A x = e (A *ᵥ e.symm x) := by rfl

@[simp, grind =]
theorem toCoordCLM_zero (e : (n → ℝ) ≃ₗ[ℝ] E) : toCoordCLM e 0 = 0 := by
  ext x; simp

@[simp, grind =]
theorem toCoordCLM_one [DecidableEq n] (e : (n → ℝ) ≃ₗ[ℝ] E) : toCoordCLM e 1 = 1 := by
  ext x; simp

@[simp, grind =]
theorem toCoordCLM_add (e : (n → ℝ) ≃ₗ[ℝ] E) (A B : Matrix n n ℝ) :
    toCoordCLM e (A + B) = toCoordCLM e A + toCoordCLM e B := by
  ext x; simp [add_mulVec]

@[simp, grind =]
theorem toCoordCLM_neg (e : (n → ℝ) ≃ₗ[ℝ] E) (A : Matrix n n ℝ) :
    toCoordCLM e (-A) = -toCoordCLM e A := by
  ext x; simp [neg_mulVec]

@[simp, grind =]
theorem toCoordCLM_sub (e : (n → ℝ) ≃ₗ[ℝ] E) (A B : Matrix n n ℝ) :
    toCoordCLM e (A - B) = toCoordCLM e A - toCoordCLM e B := by
  ext x; simp [sub_mulVec]

@[simp, grind =]
theorem toCoordCLM_smul (e : (n → ℝ) ≃ₗ[ℝ] E) (c : ℝ) (A : Matrix n n ℝ) :
    toCoordCLM e (c • A) = c • toCoordCLM e A := by
  ext x; simp [smul_mulVec]

@[simp, grind =]
theorem toCoordCLM_mul (e : (n → ℝ) ≃ₗ[ℝ] E) (A B : Matrix n n ℝ) :
    toCoordCLM e (A * B) = toCoordCLM e A ∘L toCoordCLM e B := by
  ext x; simp [mulVec_mulVec]

/-- Continuity of `A ↦ Matrix.toCoordCLM e A`. -/
theorem continuous_toCoordCLM (e : (n → ℝ) ≃ₗ[ℝ] E) :
    Continuous (toCoordCLM e : Matrix n n ℝ → E →L[ℝ] E) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := toCoordCLM e, map_add' := toCoordCLM_add e, map_smul' := toCoordCLM_smul e }

/-- Under the canonical `WithLp` coordinate equivalence, `Matrix.toCoordCLM` agrees with
`Matrix.toLpCLM`. -/
@[simp]
theorem toCoordCLM_lpEquiv [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    toCoordCLM (WithLp.linearEquiv p ℝ (n → ℝ)).symm A = toLpCLM p A := by
  ext x i; simp [toCoordCLM_apply, toLpCLM_apply]

end CoordCLM

end Matrix

namespace NormedSpace

section MonotoneCoordNorm

variable {n E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A coordinate linear equivalence `e : (n → ℝ) ≃ₗ[ℝ] E` induces a **monotone coordinate norm**
if `‖e x‖ ≤ ‖e y‖` whenever `|x i| ≤ |y i|` for every coordinate `i`. -/
def IsMonotoneCoordNorm (e : (n → ℝ) ≃ₗ[ℝ] E) : Prop :=
  ∀ x y : n → ℝ, (∀ i, |x i| ≤ |y i|) → ‖e x‖ ≤ ‖e y‖

/-- Definitional unfolding of `NormedSpace.IsMonotoneCoordNorm`. -/
theorem isMonotoneCoordNorm_def (e : (n → ℝ) ≃ₗ[ℝ] E) :
    IsMonotoneCoordNorm e = (∀ x y : n → ℝ, (∀ i, |x i| ≤ |y i|) → ‖e x‖ ≤ ‖e y‖) := by rfl

@[simp, grind =]
theorem isMonotoneCoordNorm_iff (e : (n → ℝ) ≃ₗ[ℝ] E) :
    IsMonotoneCoordNorm e ↔ ∀ x y : n → ℝ, (∀ i, |x i| ≤ |y i|) → ‖e x‖ ≤ ‖e y‖ :=
  Iff.rfl

/-- Every $\ell^p$ coordinate norm (`1 ≤ p ≤ ∞`) is a monotone coordinate norm. -/
theorem isMonotoneCoordNorm_lp [Fintype n] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsMonotoneCoordNorm (WithLp.linearEquiv p ℝ (n → ℝ)).symm := by
  rw [isMonotoneCoordNorm_iff]
  intro x y hxy
  rcases p.dichotomy with rfl | hp1
  · simp only [WithLp.linearEquiv_symm_apply, PiLp.norm_eq_ciSup, Real.norm_eq_abs]
    cases isEmpty_or_nonempty n
    · simp
    · exact ciSup_le fun i ↦ le_ciSup_of_le (Finite.bddAbove_range _) i (hxy i)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    simp only [WithLp.linearEquiv_symm_apply, PiLp.norm_eq_sum hp_pos, Real.norm_eq_abs]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hxy i) hp_pos.le)
      (by positivity)

/-- If `e` induces a monotone coordinate norm and `∀ i j, |C i j| ≤ D i j`, then
`‖Matrix.toCoordCLM e C‖ ≤ ‖Matrix.toCoordCLM e D‖`. -/
theorem IsMonotoneCoordNorm.norm_toCoordCLM_le_of_abs_le [Fintype n] [FiniteDimensional ℝ E]
    {e : (n → ℝ) ≃ₗ[ℝ] E} (he : IsMonotoneCoordNorm e) {C D : Matrix n n ℝ}
    (hCD : ∀ i j, |C i j| ≤ D i j) :
    ‖Matrix.toCoordCLM e C‖ ≤ ‖Matrix.toCoordCLM e D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let v : n → ℝ := e.symm x
  let vAbs : n → ℝ := fun j ↦ |v j|
  have hvAbs_norm : ‖e vAbs‖ ≤ ‖x‖ := by
    simpa [v, vAbs] using (isMonotoneCoordNorm_iff e).mp he vAbs v fun j ↦ by simp [vAbs]
  have hcoord : ∀ i : n, |(C *ᵥ v) i| ≤ |(D *ᵥ vAbs) i| := fun i ↦ by
    have hD_nn : ∀ j, 0 ≤ D i j := fun j ↦ (abs_nonneg _).trans (hCD i j)
    have hsum_nn : 0 ≤ ∑ j, D i j * |v j| :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hD_nn j) (abs_nonneg _)
    calc |(C *ᵥ v) i|
      _ = |∑ j, C i j * v j| := rfl
      _ ≤ ∑ j, |C i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |C i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, D i j * |v j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hCD i j) (abs_nonneg _)
      _ = |(D *ᵥ vAbs) i| := by
        rw [show (D *ᵥ vAbs) i = ∑ j, D i j * |v j| from rfl, abs_of_nonneg hsum_nn]
  have hnorm_mv : ‖e (C *ᵥ v)‖ ≤ ‖e (D *ᵥ vAbs)‖ := (isMonotoneCoordNorm_iff e).mp he _ _ hcoord
  calc ‖Matrix.toCoordCLM e C x‖
    _ = ‖e (C *ᵥ v)‖ := by rw [Matrix.toCoordCLM_apply]
    _ ≤ ‖e (D *ᵥ vAbs)‖ := hnorm_mv
    _ = ‖Matrix.toCoordCLM e D (e vAbs)‖ := by simp [Matrix.toCoordCLM_apply]
    _ ≤ ‖Matrix.toCoordCLM e D‖ * ‖e vAbs‖ := (Matrix.toCoordCLM e D).le_opNorm _
    _ ≤ ‖Matrix.toCoordCLM e D‖ * ‖x‖ := mul_le_mul_of_nonneg_left hvAbs_norm (norm_nonneg _)

/-- **Entrywise operator-norm domination under monotone coordinate norms**: if
`he : IsMonotoneCoordNorm e` and `∀ i j, |A i j| ≤ B i j`, then
`‖Matrix.toCoordCLM e A‖ ≤ ‖Matrix.toCoordCLM e (Matrix.absEntry A)‖` and
`‖Matrix.toCoordCLM e (Matrix.absEntry A)‖ ≤ ‖Matrix.toCoordCLM e B‖`. -/
theorem IsMonotoneCoordNorm.norm_toCoordCLM_le_of_entrywise_le [Fintype n] [FiniteDimensional ℝ E]
    {e : (n → ℝ) ≃ₗ[ℝ] E} (he : IsMonotoneCoordNorm e) {A B : Matrix n n ℝ}
    (hAB : ∀ i j, |A i j| ≤ B i j) :
    ‖Matrix.toCoordCLM e A‖ ≤ ‖Matrix.toCoordCLM e (Matrix.absEntry A)‖ ∧
      ‖Matrix.toCoordCLM e (Matrix.absEntry A)‖ ≤ ‖Matrix.toCoordCLM e B‖ :=
  ⟨he.norm_toCoordCLM_le_of_abs_le fun i j ↦ by simp,
    he.norm_toCoordCLM_le_of_abs_le fun i j ↦ by simpa using hAB i j⟩

end MonotoneCoordNorm

end NormedSpace

/-! ### Non-vacuity and sharpness witnesses -/

namespace Matrix

/-- A non-diagonal `2 × 2` real matrix with strictly negative $\ell^\infty$ logarithmic norm
`lpLogNorm ∞ nonDiagTwoByTwo = -2` despite positive operator norm `‖toLpCLM ∞ nonDiagTwoByTwo‖ = 7`.
-/
def nonDiagTwoByTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -3 else 1) else (if j = 0 then 2 else -5)

/-- Definitional unfolding of `Matrix.nonDiagTwoByTwo`. -/
theorem nonDiagTwoByTwo_def :
    nonDiagTwoByTwo =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -3 else 1) else (if j = 0 then 2 else -5) := by rfl

@[simp, grind =]
theorem nonDiagTwoByTwo_apply (i j : Fin 2) :
    nonDiagTwoByTwo i j =
      if i = 0 then (if j = 0 then -3 else 1) else (if j = 0 then 2 else -5) := by rfl

private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp
  · exact Finset.le_sup' f (Finset.mem_univ 0)
  · exact Finset.le_sup' f (Finset.mem_univ 1)

/-- Concrete $\ell^\infty$ operator norm evaluation: `‖toLpCLM ∞ nonDiagTwoByTwo‖ = 7`. -/
theorem norm_toLpCLM_infty_nonDiagTwoByTwo :
    ‖toLpCLM ∞ nonDiagTwoByTwo‖ = 7 := by
  rw [norm_toLpCLM_infty, sup'_fin_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [nonDiagTwoByTwo_apply]
  norm_num

/-- Concrete $\ell^\infty$ logarithmic norm evaluation: `lpLogNorm ∞ nonDiagTwoByTwo = -2`. -/
theorem lpLogNorm_infty_nonDiagTwoByTwo :
    lpLogNorm ∞ nonDiagTwoByTwo = -2 := by
  rw [lpLogNorm_infty, sup'_fin_two]
  have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
    ext j; fin_cases j <;> simp
  have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  simp [nonDiagTwoByTwo_apply]
  norm_num

/-- Concrete $\ell^\infty$ logarithmic norm evaluation of `-nonDiagTwoByTwo`:
`lpLogNorm ∞ (-nonDiagTwoByTwo) = 7`. -/
theorem lpLogNorm_infty_neg_nonDiagTwoByTwo :
    lpLogNorm ∞ (-nonDiagTwoByTwo) = 7 := by
  rw [lpLogNorm_infty_neg, sup'_fin_two]
  have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
    ext j; fin_cases j <;> simp
  have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  simp [nonDiagTwoByTwo_apply]
  norm_num

end Matrix

namespace NormedSpace

/-- A sheared coordinate linear equivalence `(Fin 2 → ℝ) ≃ₗ[ℝ] WithLp 1 (Fin 2 → ℝ)`
given by `x ↦ WithLp.toLp 1 (fun i ↦ if i = 0 then x 0 - 2 * x 1 else x 1)`, inducing a
non-monotone coordinate norm. -/
def skewCoordEquivFinTwo : (Fin 2 → ℝ) ≃ₗ[ℝ] WithLp 1 (Fin 2 → ℝ) where
  toFun x := WithLp.toLp 1 (fun i ↦ if i = 0 then x 0 - 2 * x 1 else x 1)
  invFun y := fun i ↦ if i = 0 then y 0 + 2 * y 1 else y 1
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv y := by
    ext i; fin_cases i <;> simp
  map_add' x y := by
    ext i; fin_cases i <;> simp; ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp; ring

@[simp, grind =]
theorem skewCoordEquivFinTwo_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    skewCoordEquivFinTwo x i = if i = 0 then x 0 - 2 * x 1 else x 1 := by rfl

@[simp, grind =]
theorem skewCoordEquivFinTwo_symm_apply (y : WithLp 1 (Fin 2 → ℝ)) (i : Fin 2) :
    skewCoordEquivFinTwo.symm y i = if i = 0 then y 0 + 2 * y 1 else y 1 := by rfl

/-- `NormedSpace.skewCoordEquivFinTwo` fails coordinate monotonicity on `(2, -1)` vs `(2, 1)`. -/
theorem not_isMonotoneCoordNorm_skewCoordEquivFinTwo :
    ¬ IsMonotoneCoordNorm skewCoordEquivFinTwo := by
  intro hmono
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hxy : ∀ i : Fin 2, |x i| ≤ |y i| := fun i ↦ by fin_cases i <;> simp [x, y]
  have hle := (isMonotoneCoordNorm_iff skewCoordEquivFinTwo).mp hmono x y hxy
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two] at hle
  simp [x, y, Real.norm_eq_abs] at hle

/-- Sharpness counterexample for
`NormedSpace.IsMonotoneCoordNorm.norm_toCoordCLM_le_of_entrywise_le`: under the non-monotone
coordinate norm `skewCoordEquivFinTwo`, there exist `2 × 2` matrices `A` and `B` with
`|A i j| ≤ B i j` everywhere yet `‖Matrix.toCoordCLM skewCoordEquivFinTwo B‖ <
‖Matrix.toCoordCLM skewCoordEquivFinTwo (Matrix.absEntry A)‖`. -/
theorem exists_strict_lt_toCoordCLM_skewCoordEquivFinTwo :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, |A i j| ≤ B i j) ∧
      ‖Matrix.toCoordCLM skewCoordEquivFinTwo B‖ <
        ‖Matrix.toCoordCLM skewCoordEquivFinTwo (Matrix.absEntry A)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [A, B]
  · have hB_le : ‖Matrix.toCoordCLM skewCoordEquivFinTwo B‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
      have happ0 : Matrix.toCoordCLM skewCoordEquivFinTwo B y 0 = 0 := by
        simp [Matrix.toCoordCLM_apply, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have happ1 : Matrix.toCoordCLM skewCoordEquivFinTwo B y 1 = y 0 + 2 * y 1 := by
        simp [Matrix.toCoordCLM_apply, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two,
        happ0, happ1, norm_zero, zero_add, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |y 0 + 2 * y 1|
        _ ≤ |y 0| + |2 * y 1| := abs_add_le _ _
        _ = |y 0| + 2 * |y 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (|y 0| + |y 1|) := by linarith [abs_nonneg (y 0)]
    have hA_ge : 6 ≤ ‖Matrix.toCoordCLM skewCoordEquivFinTwo (Matrix.absEntry A)‖ := by
      let y₀ : WithLp 1 (Fin 2 → ℝ) := PiLp.single 1 1 1
      have hy₀_norm : ‖y₀‖ = 1 := by simp [y₀]
      have hle := (Matrix.toCoordCLM skewCoordEquivFinTwo (Matrix.absEntry A)).le_opNorm y₀
      have hval : ‖Matrix.toCoordCLM skewCoordEquivFinTwo (Matrix.absEntry A) y₀‖ = 6 := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        simp [y₀, Matrix.toCoordCLM_apply, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      rw [hy₀_norm, hval, mul_one] at hle
      exact hle
    linarith

end NormedSpace
