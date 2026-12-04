/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Partial-Fraction Resolvent Calculus for Greedy Rational Approximation

Uniform-to-operator rational approximation estimates, shifted resolvent positivity preservation,
and generalized-eigenvalue congruence identities supporting greedy rational approximations of
functions of self-adjoint operators and Hermitian matrices. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Approximation.partialFractionEval`: scalar partial-fraction rational function
  $c_0 + \sum_{j=0}^{n-1} c_j / (z - p_j)$ on `ℝ`.
* `Approximation.partialFractionCLM`: bounded linear operator partial-fraction evaluator
  $c_0 I + \sum_{j=0}^{n-1} c_j (A - p_j I)^{-1}$ on a real normed space via `Ring.inverse`.
* `Approximation.partialFractionMatrix`: square real matrix partial-fraction evaluator
  $c_0 I + \sum_{j=0}^{n-1} c_j (A - p_j I)^{-1}$.

## Main results

* **Scalar rescaling and continuity**: `Approximation.partialFractionEval_zero`,
  `Approximation.partialFractionEval_const_mul`, `Approximation.partialFractionEval_rescale`,
  `Approximation.continuousOn_partialFractionEval`.
* **Hilbert-space operator calculus and SPD preservation**:
  `Approximation.smul_one_le_sub_smul_one`, `Approximation.isStrictlyPositive_sub_smul_one`,
  `Approximation.isStrictlyPositive_sub_smul_one_of_nonneg`,
  `Approximation.isStrictlyPositive_ringInverse_sub_smul_one`,
  `Approximation.opNorm_ringInverse_sub_smul_one_le`, `Approximation.cfc_partialFractionEval_eq`,
  `Approximation.norm_cfc_sub_partialFractionCLM_le`,
  `Approximation.norm_cfc_apply_sub_partialFractionCLM_apply_le`.
* **Hermitian matrix calculus and generalized-eigenvalue congruence**:
  `Approximation.cfc_partialFractionEval_matrix_eq`,
  `Approximation.partialFractionMatrix_eq_conjStarAlgAut_diagonal`,
  `Approximation.trace_partialFractionMatrix`,
  `Approximation.toEuclideanLin_partialFractionMatrix_apply_of_apply_eq_smul`,
  `Approximation.l2_opNorm_cfc_sub_partialFractionMatrix_le`,
  `Approximation.norm_toEuclideanLin_cfc_sub_partialFractionMatrix_le`,
  `Approximation.isUnit_of_transpose_mul_mul_eq_one`,
  `Approximation.inv_eq_transpose_mul_of_transpose_mul_mul_eq_one`,
  `Approximation.inv_matrix_eq_mul_transpose_of_congruence`,
  `Approximation.inv_sub_smul_matrix_eq_of_congruence`.
* **Nontriviality and sharpness witnesses**:
  `Approximation.witness_partialFractionCLM_diagOneFour_finTwo`,
  `Approximation.witness_partialFractionMatrix_diagOneFour_finTwo`,
  `Approximation.witness_resolvent_pole_sharpness_finTwo`,
  `Approximation.witness_matrix_resolvent_pole_sharpness_finTwo`,
  `Approximation.witness_generalized_eigen_resolvent_finTwo`.

## References

* J. H. Adler, X. Hu, X. Wang, and Z. Xue, *Improving Greedy Algorithms for Rational
  Approximation*, SIAM J. Sci. Comput. (2025), doi:10.1137/24M1677629.

## Tags

rational approximation, resolvent calculus, partial fractions, continuous functional calculus,
strictly positive operators, generalized eigenvalue problem
-/

public section

namespace Approximation

/-! ### 1. Partial-Fraction Rational Evaluators and Rescaling -/

section ScalarEvaluator

/-- Partial-fraction rational function
$R(z) = c_0 + \sum_{j=0}^{n-1} \frac{c_j}{z - p_j}$ on $\mathbb{R}$. -/
@[expose] noncomputable def partialFractionEval {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) (z : ℝ) :
    ℝ :=
  c₀ + ∑ j : Fin n, c j / (z - p j)

/-- Definitional expansion of `Approximation.partialFractionEval`. -/
theorem partialFractionEval_def {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) (z : ℝ) :
    partialFractionEval c₀ c p z = c₀ + ∑ j : Fin n, c j / (z - p j) := rfl

/-- With zero poles (`n = 0`), `Approximation.partialFractionEval` reduces to the constant `c₀`. -/
@[simp, grind =]
theorem partialFractionEval_zero (c₀ : ℝ) (c p : Fin 0 → ℝ) (z : ℝ) :
    partialFractionEval c₀ c p z = c₀ := by
  simp [partialFractionEval_def]

/-- Scaling the constant term and all residues by `μ` multiplies
`Approximation.partialFractionEval` by `μ`. -/
theorem partialFractionEval_const_mul {n : ℕ} (μ c₀ : ℝ) (c p : Fin n → ℝ) (z : ℝ) :
    partialFractionEval (μ * c₀) (fun j ↦ μ * c j) p z = μ * partialFractionEval c₀ c p z := by
  simp only [partialFractionEval_def, mul_div_assoc, ← Finset.mul_sum, mul_add]

/-- Positive spectral rescaling: for `0 < r`, scaling residues by `μ * r` and poles by `r`
evaluates `μ * partialFractionEval c₀ c p (z / r)`. -/
theorem partialFractionEval_rescale {n : ℕ} (μ c₀ : ℝ) (c p : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (z : ℝ) :
    partialFractionEval (μ * c₀) (fun j ↦ μ * r * c j) (fun j ↦ r * p j) z =
      μ * partialFractionEval c₀ c p (z / r) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hterm (j : Fin n) : μ * r * c j / (z - r * p j) = μ * (c j / (z / r - p j)) := by
    by_cases hz : z - r * p j = 0
    · have hz' : z / r - p j = 0 := by
        rw [sub_eq_zero] at hz ⊢
        rw [hz, mul_div_cancel_left₀ _ hr0]
      simp [hz, hz']
    · have hz' : z / r - p j ≠ 0 := by
        intro h0
        apply hz
        rw [sub_eq_zero] at h0 ⊢
        rw [← h0, mul_div_cancel₀ _ hr0]
      field_simp [hr0, hz, hz']
  simp only [partialFractionEval_def, hterm, ← Finset.mul_sum, mul_add]

/-- Off the poles `p j`, `Approximation.partialFractionEval c₀ c p` is continuous on `S`. -/
theorem continuousOn_partialFractionEval {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ} {S : Set ℝ}
    (hp : ∀ j, p j ∉ S) : ContinuousOn (partialFractionEval c₀ c p) S := by
  refine continuousOn_const.add (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
  refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz hsub ↦ ?_
  exact hp j (sub_eq_zero.mp hsub ▸ hz)

end ScalarEvaluator

/-! ### 2. Bounded Hilbert-Space Operator Calculus and SPD Preservation -/

section OperatorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial-fraction rational operator
$c_0 I + \sum_{j=0}^{n-1} c_j (A - p_j I)^{-1}$ on a real normed space, using `Ring.inverse`
as the resolvent inverse. -/
@[expose] noncomputable def partialFractionCLM {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ)
    (A : E →L[ℝ] E) : E →L[ℝ] E :=
  c₀ • 1 + ∑ j : Fin n, c j • Ring.inverse (A - p j • 1)

/-- Definitional expansion of `Approximation.partialFractionCLM`. -/
theorem partialFractionCLM_def {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) (A : E →L[ℝ] E) :
    partialFractionCLM c₀ c p A = c₀ • 1 + ∑ j : Fin n, c j • Ring.inverse (A - p j • 1) := rfl

/-- With zero poles (`n = 0`), `Approximation.partialFractionCLM` reduces to `c₀ • 1`. -/
@[simp, grind =]
theorem partialFractionCLM_zero (c₀ : ℝ) (c p : Fin 0 → ℝ) (A : E →L[ℝ] E) :
    partialFractionCLM c₀ c p A = c₀ • 1 := by
  simp [partialFractionCLM_def]

/-- Pointwise action of `Approximation.partialFractionCLM` on a vector `w : E`. -/
@[simp]
theorem partialFractionCLM_apply {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) (A : E →L[ℝ] E) (w : E) :
    partialFractionCLM c₀ c p A w = c₀ • w + ∑ j : Fin n, c j • Ring.inverse (A - p j • 1) w := by
  simp [partialFractionCLM_def]

end OperatorAlgebra

section HilbertOperatorCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isSelfAdjoint_smul_one_real (p : ℝ) : IsSelfAdjoint (p • (1 : E →L[ℝ] E)) :=
  IsSelfAdjoint.smul (star_trivial p) (IsSelfAdjoint.one _)

private lemma cfc_partialFractionEval_ringInverse {R : Type*} {q : R → Prop}
    [TopologicalSpace R] [Ring R] [StarRing R] [Algebra ℝ R]
    [ContinuousFunctionalCalculus ℝ R q] {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) {a : R}
    (ha : q a) (hp : ∀ j, p j ∉ spectrum ℝ a) :
    cfc (partialFractionEval c₀ c p) a =
      c₀ • (1 : R) + ∑ j : Fin n, c j • Ring.inverse (a - p j • (1 : R)) := by
  have hcont_sub (j : Fin n) : ContinuousOn (fun z : ℝ ↦ z - p j) (spectrum ℝ a) :=
    continuousOn_id.sub continuousOn_const
  have hnz (j : Fin n) : ∀ z ∈ spectrum ℝ a, z - p j ≠ 0 := fun z hz hsub ↦
    hp j (sub_eq_zero.mp hsub ▸ hz)
  have hcont_term (j : Fin n) : ContinuousOn (fun z : ℝ ↦ c j / (z - p j)) (spectrum ℝ a) :=
    continuousOn_const.div (hcont_sub j) (hnz j)
  have hterm (j : Fin n) :
      cfc (fun z : ℝ ↦ c j / (z - p j)) a = c j • Ring.inverse (a - p j • (1 : R)) := by
    have hinv : cfc (fun z : ℝ ↦ (z - p j)⁻¹) a = Ring.inverse (a - p j • (1 : R)) := by
      rw [cfc_inv (fun z : ℝ ↦ z - p j) a (hnz j) (hcont_sub j) ha,
        cfc_sub (fun z : ℝ ↦ z) (fun _ ↦ p j) a continuousOn_id continuousOn_const, cfc_id' ℝ a ha,
        cfc_const (p j) a ha, Algebra.algebraMap_eq_smul_one]
    have hdiv : (fun z : ℝ ↦ c j / (z - p j)) = fun z ↦ c j * (z - p j)⁻¹ := by
      ext z; exact div_eq_mul_inv (c j) (z - p j)
    rw [hdiv, cfc_const_mul (c j) (fun z : ℝ ↦ (z - p j)⁻¹) a
      ((hcont_sub j).inv₀ (hnz j)), hinv]
  have hsum :
      cfc (fun z : ℝ ↦ ∑ j : Fin n, c j / (z - p j)) a =
        ∑ j : Fin n, cfc (fun z : ℝ ↦ c j / (z - p j)) a := by
    have hfun : (fun z : ℝ ↦ ∑ j : Fin n, c j / (z - p j)) =
        ∑ j : Fin n, (fun z : ℝ ↦ c j / (z - p j)) := by
      ext z; simp
    rw [hfun, cfc_sum_univ _ a hcont_term]
  have hcont_sum : ContinuousOn (fun z : ℝ ↦ ∑ j : Fin n, c j / (z - p j)) (spectrum ℝ a) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ hcont_term j
  rw [show partialFractionEval c₀ c p =
      fun z ↦ c₀ + ∑ j : Fin n, c j / (z - p j) from funext (partialFractionEval_def c₀ c p),
    cfc_const_add c₀ _ a hcont_sum ha, Algebra.algebraMap_eq_smul_one, hsum]
  simp_rw [hterm]

/-- Shifting a self-adjoint operator bounded below by `a • 1` by `-p • 1` preserves the Loewner
lower bound with constant `a - p`. -/
theorem smul_one_le_sub_smul_one {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) {a : ℝ}
    (hle : a • (1 : E →L[ℝ] E) ≤ A) (p : ℝ) :
    (a - p) • (1 : E →L[ℝ] E) ≤ A - p • 1 := by
  have hAp : IsSelfAdjoint (A - p • (1 : E →L[ℝ] E)) := hA.sub (isSelfAdjoint_smul_one_real p)
  rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn hAp,
    ContinuousLinearMap.lowerFormBoundOn_iff]
  have hlo := (ContinuousLinearMap.lowerFormBoundOn_iff A ⊤ a).mp
    ((ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn hA).mp hle)
  intro x _
  have hx := hlo x Submodule.mem_top
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, RCLike.re_to_real] at *
  linarith

/-- If `A` is self-adjoint with `a • 1 ≤ A` and `p < a`, then the shifted operator `A - p • 1` is
strictly positive. -/
theorem isStrictlyPositive_sub_smul_one {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) {a p : ℝ}
    (hle : a • (1 : E →L[ℝ] E) ≤ A) (hp : p < a) :
    IsStrictlyPositive (A - p • (1 : E →L[ℝ] E)) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    (hA.sub (isSelfAdjoint_smul_one_real p)) (sub_pos.mpr hp)
    (smul_one_le_sub_smul_one hA hle p)

/-- If `0 ≤ A` and `p < 0`, then the shifted operator `A - p • 1` is strictly positive. -/
theorem isStrictlyPositive_sub_smul_one_of_nonneg {A : E →L[ℝ] E} (hA : 0 ≤ A) {p : ℝ}
    (hp : p < 0) : IsStrictlyPositive (A - p • (1 : E →L[ℝ] E)) :=
  isStrictlyPositive_sub_smul_one (IsSelfAdjoint.of_nonneg hA)
    (by simpa only [zero_smul] using hA) hp

/-- If `A` is self-adjoint with `a • 1 ≤ A` and `p < a`, then the resolvent
`Ring.inverse (A - p • 1)` is strictly positive. -/
theorem isStrictlyPositive_ringInverse_sub_smul_one {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    {a p : ℝ} (hle : a • (1 : E →L[ℝ] E) ≤ A) (hp : p < a) :
    IsStrictlyPositive (Ring.inverse (A - p • (1 : E →L[ℝ] E))) := by
  have hsp : IsStrictlyPositive (A - p • (1 : E →L[ℝ] E)) :=
    isStrictlyPositive_sub_smul_one hA hle hp
  have hAp : IsSelfAdjoint (A - p • (1 : E →L[ℝ] E)) := hA.sub (isSelfAdjoint_smul_one_real p)
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (spectrum ℝ (A - p • (1 : E →L[ℝ] E))) :=
    continuousOn_inv₀.mono fun t ht ↦ (hsp.spectrum_pos ht).ne'
  rw [← cfc_ringInverse_id (R := ℝ) (A - p • (1 : E →L[ℝ] E)) hsp.isUnit hAp,
    cfc_isStrictlyPositive_iff _ _ hcont hAp]
  exact fun t ht ↦ inv_pos.mpr (hsp.spectrum_pos ht)

/-- If `A` is self-adjoint with `a • 1 ≤ A` and `p < a`, then the resolvent operator norm obeys
`‖Ring.inverse (A - p • 1)‖ ≤ (a - p)⁻¹`. -/
theorem opNorm_ringInverse_sub_smul_one_le {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) {a p : ℝ}
    (hle : a • (1 : E →L[ℝ] E) ≤ A) (hp : p < a) :
    ‖Ring.inverse (A - p • (1 : E →L[ℝ] E))‖ ≤ (a - p)⁻¹ := by
  have hap : 0 < a - p := sub_pos.mpr hp
  have hAp : IsSelfAdjoint (A - p • (1 : E →L[ℝ] E)) := hA.sub (isSelfAdjoint_smul_one_real p)
  have hle' : (a - p) • (1 : E →L[ℝ] E) ≤ A - p • 1 := smul_one_le_sub_smul_one hA hle p
  have hsp : IsStrictlyPositive (A - p • (1 : E →L[ℝ] E)) :=
    isStrictlyPositive_sub_smul_one hA hle hp
  have hsp_inv : IsStrictlyPositive (Ring.inverse (A - p • (1 : E →L[ℝ] E))) :=
    isStrictlyPositive_ringInverse_sub_smul_one hA hle hp
  rw [ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hsp_inv.nonneg
    (inv_nonneg.mpr hap.le)]
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (spectrum ℝ (A - p • (1 : E →L[ℝ] E))) :=
    continuousOn_inv₀.mono fun t ht ↦ (hsp.spectrum_pos ht).ne'
  rw [← cfc_ringInverse_id (R := ℝ) (A - p • (1 : E →L[ℝ] E)) hsp.isUnit hAp,
    ← Algebra.algebraMap_eq_smul_one]
  refine cfc_le_algebraMap (fun t : ℝ ↦ t⁻¹) (a - p)⁻¹ (A - p • (1 : E →L[ℝ] E))
    (fun t ht ↦ ?_) hcont hAp
  exact inv_anti₀ hap ((ContinuousLinearMap.smul_one_le_iff_spectrum_subset_Ici hAp).mp hle' ht)

/-- For self-adjoint `A` and poles outside `spectrum ℝ A`, the continuous functional calculus
of `Approximation.partialFractionEval c₀ c p` at `A` equals
`Approximation.partialFractionCLM c₀ c p A`. -/
theorem cfc_partialFractionEval_eq {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ} {A : E →L[ℝ] E}
    (hA : IsSelfAdjoint A) (hp : ∀ j, p j ∉ spectrum ℝ A) :
    cfc (partialFractionEval c₀ c p) A = partialFractionCLM c₀ c p A := by
  simpa only [partialFractionCLM_def] using cfc_partialFractionEval_ringInverse c₀ c p hA hp

/-- Uniform-to-operator approximation bound: on any complete real Hilbert space, if
`a • 1 ≤ A ≤ b • 1` for self-adjoint `A`, `f` is continuous on `[a, b]`, all poles lie outside
`[a, b]`, and `|f z - partialFractionEval c₀ c p z| ≤ ε` on `[a, b]` (`0 ≤ ε`), then
`‖cfc f A - partialFractionCLM c₀ c p A‖ ≤ ε`. -/
theorem norm_cfc_sub_partialFractionCLM_le {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ}
    {A : E →L[ℝ] E} {f : ℝ → ℝ} {a b ε : ℝ} (hA : IsSelfAdjoint A)
    (hlo : a • (1 : E →L[ℝ] E) ≤ A) (hhi : A ≤ b • (1 : E →L[ℝ] E))
    (hf : ContinuousOn f (Set.Icc a b)) (hp : ∀ j, p j ∉ Set.Icc a b) (hε : 0 ≤ ε)
    (hbound : ∀ z ∈ Set.Icc a b, |f z - partialFractionEval c₀ c p z| ≤ ε) :
    ‖cfc f A - partialFractionCLM c₀ c p A‖ ≤ ε := by
  have hspec : spectrum ℝ A ⊆ Set.Icc a b :=
    (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hA a b).mp ⟨hlo, hhi⟩
  have hp_spec : ∀ j, p j ∉ spectrum ℝ A := fun j hj ↦ hp j (hspec hj)
  rw [← cfc_partialFractionEval_eq hA hp_spec,
    ← cfc_sub f (partialFractionEval c₀ c p) A (hf.mono hspec)
      (continuousOn_partialFractionEval hp_spec)]
  refine norm_cfc_le hε fun z hz ↦ ?_
  simpa only [Real.norm_eq_abs] using hbound z (hspec hz)

/-- Vector-action error bound for bounded Hilbert-space operators: under the hypotheses of
`Approximation.norm_cfc_sub_partialFractionCLM_le`,
`‖cfc f A w - partialFractionCLM c₀ c p A w‖ ≤ ε * ‖w‖`. -/
theorem norm_cfc_apply_sub_partialFractionCLM_apply_le {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ}
    {A : E →L[ℝ] E} {f : ℝ → ℝ} {a b ε : ℝ} (hA : IsSelfAdjoint A)
    (hlo : a • (1 : E →L[ℝ] E) ≤ A) (hhi : A ≤ b • (1 : E →L[ℝ] E))
    (hf : ContinuousOn f (Set.Icc a b)) (hp : ∀ j, p j ∉ Set.Icc a b) (hε : 0 ≤ ε)
    (hbound : ∀ z ∈ Set.Icc a b, |f z - partialFractionEval c₀ c p z| ≤ ε) (w : E) :
    ‖cfc f A w - partialFractionCLM c₀ c p A w‖ ≤ ε * ‖w‖ := by
  rw [← sub_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_cfc_sub_partialFractionCLM_le hA hlo hhi hf hp hε hbound) w

end HilbertOperatorCalculus

/-! ### 3. Hermitian Matrix Calculus and Generalized Eigenvalue Congruence -/

section MatrixPartialFraction

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial-fraction matrix evaluator
$c_0 I + \sum_{j=0}^{n-1} c_j (A - p_j I)^{-1}$ on square real matrices. -/
@[expose] noncomputable def partialFractionMatrix {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ)
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  c₀ • 1 + ∑ j : Fin n, c j • (A - p j • 1)⁻¹

/-- Definitional expansion of `Approximation.partialFractionMatrix`. -/
theorem partialFractionMatrix_def {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) (A : Matrix ι ι ℝ) :
    partialFractionMatrix c₀ c p A = c₀ • 1 + ∑ j : Fin n, c j • (A - p j • 1)⁻¹ := rfl

/-- With zero poles (`n = 0`), `Approximation.partialFractionMatrix` reduces to `c₀ • 1`. -/
@[simp, grind =]
theorem partialFractionMatrix_zero (c₀ : ℝ) (c p : Fin 0 → ℝ) (A : Matrix ι ι ℝ) :
    partialFractionMatrix c₀ c p A = c₀ • 1 := by
  simp [partialFractionMatrix_def]

/-- For a Hermitian matrix `A` and poles outside `spectrum ℝ A`, the matrix continuous functional
calculus of `Approximation.partialFractionEval c₀ c p` at `A` equals
`Approximation.partialFractionMatrix c₀ c p A`. -/
theorem cfc_partialFractionEval_matrix_eq {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hp : ∀ j, p j ∉ spectrum ℝ A) :
    cfc (partialFractionEval c₀ c p) A = partialFractionMatrix c₀ c p A := by
  rw [partialFractionMatrix_def]
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact cfc_partialFractionEval_ringInverse c₀ c p hA.isSelfAdjoint hp

/-- Spectral diagonalization of `Approximation.partialFractionMatrix c₀ c p A` by the eigenvector
unitary of a Hermitian matrix `A` with poles outside `spectrum ℝ A`. -/
theorem partialFractionMatrix_eq_conjStarAlgAut_diagonal {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hp : ∀ j, p j ∉ spectrum ℝ A) :
    partialFractionMatrix c₀ c p A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ partialFractionEval c₀ c p (hA.eigenvalues i)) := by
  rw [partialFractionMatrix_def]
  have hterm (j : Fin n) :
      c j • (A - p j • (1 : Matrix ι ι ℝ))⁻¹ =
        Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ c j / (hA.eigenvalues i - p j)) := by
    rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hp j), ← map_smul]
    congr 1
    ext i j'
    by_cases hij : i = j' <;> simp [hij, div_eq_mul_inv]
  have hc₀ :
      c₀ • (1 : Matrix ι ι ℝ) =
        Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (Matrix.diagonal fun _ ↦ c₀) := by
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary), ← map_smul]
    congr 1
    ext i j'
    by_cases hij : i = j' <;> simp [hij]
  simp_rw [hterm, hc₀, ← map_sum, ← map_add]
  congr 1
  ext i j'
  by_cases hij : i = j' <;> simp [hij, partialFractionEval_def, Matrix.sum_apply]

/-- Trace of `Approximation.partialFractionMatrix c₀ c p A` in terms of the eigenvalues of `A`. -/
theorem trace_partialFractionMatrix {n : ℕ} (c₀ : ℝ) (c p : Fin n → ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hp : ∀ j, p j ∉ spectrum ℝ A) :
    (partialFractionMatrix c₀ c p A).trace =
      ∑ i, partialFractionEval c₀ c p (hA.eigenvalues i) := by
  simp [← cfc_partialFractionEval_matrix_eq hA hp, hA.trace_cfc]

/-- Action of `Approximation.partialFractionMatrix c₀ c p A` on an eigenvector of `A`. -/
theorem toEuclideanLin_partialFractionMatrix_apply_of_apply_eq_smul {n : ℕ} (c₀ : ℝ)
    (c p : Fin n → ℝ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hp : ∀ j, p j ∉ spectrum ℝ A)
    {μ : ℝ} {x : EuclideanSpace ℝ ι} (hx : Matrix.toEuclideanLin A x = μ • x) :
    Matrix.toEuclideanLin (partialFractionMatrix c₀ c p A) x =
      partialFractionEval c₀ c p μ • x := by
  rw [← cfc_partialFractionEval_matrix_eq hA hp]
  exact hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (partialFractionEval c₀ c p) hx

open scoped Matrix.Norms.L2Operator in
/-- Spectral `ℓ²` operator-norm error bound for Hermitian matrices: if every eigenvalue of `A` lies
in `[a, b]`, all poles lie outside `[a, b]`, and `|f z - partialFractionEval c₀ c p z| ≤ ε` on
`[a, b]` (`0 ≤ ε`), then `‖cfc f A - partialFractionMatrix c₀ c p A‖ ≤ ε`. -/
theorem l2_opNorm_cfc_sub_partialFractionMatrix_le {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ}
    {A : Matrix ι ι ℝ} {f : ℝ → ℝ} {a b ε : ℝ} (hA : A.IsHermitian)
    (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc a b) (hp : ∀ j, p j ∉ Set.Icc a b)
    (hε : 0 ≤ ε) (hbound : ∀ z ∈ Set.Icc a b, |f z - partialFractionEval c₀ c p z| ≤ ε) :
    ‖cfc f A - partialFractionMatrix c₀ c p A‖ ≤ ε := by
  have hspec : spectrum ℝ A ⊆ Set.Icc a b := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact heig i
  have hp_spec : ∀ j, p j ∉ spectrum ℝ A := fun j hj ↦ hp j (hspec hj)
  rw [← cfc_partialFractionEval_matrix_eq hA hp_spec,
    ← cfc_sub f (partialFractionEval c₀ c p) A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  refine norm_cfc_le hε fun z hz ↦ ?_
  simpa only [Real.norm_eq_abs] using hbound z (hspec hz)

/-- Euclidean vector-action error bound for Hermitian matrices: under the hypotheses of
`Approximation.l2_opNorm_cfc_sub_partialFractionMatrix_le`,
`‖Matrix.toEuclideanLin (cfc f A) w - Matrix.toEuclideanLin (partialFractionMatrix c₀ c p A) w‖`
is at most `ε * ‖w‖`. -/
theorem norm_toEuclideanLin_cfc_sub_partialFractionMatrix_le {n : ℕ} {c₀ : ℝ} {c p : Fin n → ℝ}
    {A : Matrix ι ι ℝ} {f : ℝ → ℝ} {a b ε : ℝ} (hA : A.IsHermitian)
    (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc a b) (hp : ∀ j, p j ∉ Set.Icc a b)
    (hε : 0 ≤ ε) (hbound : ∀ z ∈ Set.Icc a b, |f z - partialFractionEval c₀ c p z| ≤ ε)
    (w : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin (cfc f A) w -
      Matrix.toEuclideanLin (partialFractionMatrix c₀ c p A) w‖ ≤ ε * ‖w‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖cfc f A - partialFractionMatrix c₀ c p A‖ ≤ ε :=
    l2_opNorm_cfc_sub_partialFractionMatrix_le hA heig hp hε hbound
  rw [← LinearMap.sub_apply, ← map_sub]
  exact (Matrix.l2_opNorm_mulVec (cfc f A - partialFractionMatrix c₀ c p A) w).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg w))

end MatrixPartialFraction

section GeneralizedEigenvalueCongruence

open scoped Matrix

variable {𝕜 ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a commutative ring, if `Uᵀ * M * U = 1`, then `U` is a unit in `Matrix ι ι 𝕜`. -/
theorem isUnit_of_transpose_mul_mul_eq_one [CommRing 𝕜] {U M : Matrix ι ι 𝕜}
    (hUM : Uᵀ * M * U = 1) : IsUnit U := by
  have hleft : (Uᵀ * M) * U = 1 := by simpa only [Matrix.mul_assoc] using hUM
  exact ⟨⟨U, Uᵀ * M, mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩

/-- Over a commutative ring, if `Uᵀ * M * U = 1`, then `U⁻¹ = Uᵀ * M`. -/
theorem inv_eq_transpose_mul_of_transpose_mul_mul_eq_one [CommRing 𝕜] {U M : Matrix ι ι 𝕜}
    (hUM : Uᵀ * M * U = 1) : U⁻¹ = Uᵀ * M :=
  Matrix.inv_eq_left_inv (by simpa only [Matrix.mul_assoc] using hUM)

/-- Over a commutative ring, if `Uᵀ * M * U = 1`, then `M⁻¹ = U * Uᵀ`. -/
theorem inv_matrix_eq_mul_transpose_of_congruence [CommRing 𝕜] {U M : Matrix ι ι 𝕜}
    (hUM : Uᵀ * M * U = 1) : M⁻¹ = U * Uᵀ := by
  have hleft : (Uᵀ * M) * U = 1 := by simpa only [Matrix.mul_assoc] using hUM
  have hright : U * (Uᵀ * M) = 1 := mul_eq_one_comm.mp hleft
  exact Matrix.inv_eq_left_inv (by simpa only [Matrix.mul_assoc] using hright)

/-- Generalized-eigenvalue congruence resolvent identity: if `Uᵀ * M * U = 1`,
`Uᵀ * B * U = Matrix.diagonal lam`, and `∀ i, lam i - p ≠ 0`, then
`(B - p • M)⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i - p)⁻¹) * Uᵀ`. -/
theorem inv_sub_smul_matrix_eq_of_congruence [Field 𝕜] {U M B : Matrix ι ι 𝕜} {lam : ι → 𝕜}
    {p : 𝕜} (hUM : Uᵀ * M * U = 1) (hUB : Uᵀ * B * U = Matrix.diagonal lam)
    (hlam : ∀ i, lam i - p ≠ 0) :
    (B - p • M)⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i - p)⁻¹) * Uᵀ := by
  have hleft : (Uᵀ * M) * U = 1 := by simpa only [Matrix.mul_assoc] using hUM
  have hright : U * (Uᵀ * M) = 1 := mul_eq_one_comm.mp hleft
  have hMU_UT : (M * U) * Uᵀ = 1 := by
    have h1 : (U * Uᵀ) * M = 1 := by simpa only [Matrix.mul_assoc] using hright
    simpa only [Matrix.mul_assoc] using mul_eq_one_comm.mp h1
  have hdiag : Uᵀ * (B - p • M) * U = Matrix.diagonal (fun i ↦ lam i - p) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUB, hUM,
      ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_sub]
    simp only [Pi.smul_def, smul_eq_mul, mul_one]
  have hBM : B - p • M = (M * U) * Matrix.diagonal (fun i ↦ lam i - p) * (Uᵀ * M) := by
    calc
      B - p • M = ((M * U) * Uᵀ) * (B - p • M) * (U * (Uᵀ * M)) := by
        rw [hMU_UT, hright, Matrix.one_mul, Matrix.mul_one]
      _ = (M * U) * (Uᵀ * (B - p • M) * U) * (Uᵀ * M) := by
        simp only [Matrix.mul_assoc]
      _ = (M * U) * Matrix.diagonal (fun i ↦ lam i - p) * (Uᵀ * M) := by
        rw [hdiag]
  have hprod : (B - p • M) * (U * Matrix.diagonal (fun i ↦ (lam i - p)⁻¹) * Uᵀ) = 1 := by
    calc
      (B - p • M) * (U * Matrix.diagonal (fun i ↦ (lam i - p)⁻¹) * Uᵀ)
          = (M * U) * Matrix.diagonal (fun i ↦ lam i - p) * ((Uᵀ * M) * U) *
              Matrix.diagonal (fun i ↦ (lam i - p)⁻¹) * Uᵀ := by
            rw [hBM]
            simp only [Matrix.mul_assoc]
      _ = (M * U) * (Matrix.diagonal (fun i ↦ lam i - p) *
              Matrix.diagonal (fun i ↦ (lam i - p)⁻¹)) * Uᵀ := by
            rw [hleft, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (M * U) * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i ↦ (lam i - p) * (lam i - p)⁻¹) = fun _ ↦ 1 from
                funext fun i ↦ mul_inv_cancel₀ (hlam i),
              Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hMU_UT]
  exact Matrix.inv_eq_right_inv hprod

end GeneralizedEigenvalueCongruence

/-! ### 4. Nontriviality and Sharpness Witnesses -/

section Witnesses

private lemma witness_pole_neg_one_not_mem_Icc :
    ∀ j : Fin 1, (![-1] : Fin 1 → ℝ) j ∉ Set.Icc (1 : ℝ) 4 := by
  intro j hj
  fin_cases j
  norm_num at hj

private lemma witness_pole_neg_one_approx_bound :
    ∀ z ∈ Set.Icc (1 : ℝ) 4,
      |((z + 1)⁻¹ + 1 / 10) - partialFractionEval 0 ![1] ![-1] z| ≤ (1 / 10 : ℝ) := by
  intro z _
  simp only [partialFractionEval_def, Fin.sum_univ_one, Matrix.cons_val_zero, zero_add,
    one_div, sub_neg_eq_add, add_sub_cancel_left]
  norm_num

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for `A = diagFinTwo 1 4` and
negative pole `p = ![-1]`, `A - (-1) • 1` and `Ring.inverse (A - (-1) • 1)` are strictly
positive, `cfc` matches `partialFractionCLM 0 ![1] ![-1] A = diagFinTwo 2⁻¹ 5⁻¹`, and the
uniform-to-operator bound holds for `f z = (z + 1)⁻¹ + 1 / 10` with `ε = 1 / 10`. -/
theorem witness_partialFractionCLM_diagOneFour_finTwo :
    let A := ContinuousLinearMap.diagFinTwo 1 4
    let c : Fin 1 → ℝ := ![1]
    let p : Fin 1 → ℝ := ![-1]
    IsStrictlyPositive (A - (-1 : ℝ) • 1) ∧
      IsStrictlyPositive (Ring.inverse (A - (-1 : ℝ) • 1)) ∧
      ‖Ring.inverse (A - (-1 : ℝ) • 1)‖ ≤ (1 - (-1 : ℝ))⁻¹ ∧
      cfc (partialFractionEval 0 c p) A = partialFractionCLM 0 c p A ∧
      partialFractionCLM 0 c p A = ContinuousLinearMap.diagFinTwo (2 : ℝ)⁻¹ (5 : ℝ)⁻¹ ∧
      ‖cfc (fun z : ℝ ↦ (z + 1)⁻¹ + 1 / 10) A - partialFractionCLM 0 c p A‖ ≤ 1 / 10 := by
  intro A c p
  obtain ⟨hspA, hlo, hhi, -, -, -⟩ := ContinuousLinearMap.witness_diagOneFour_finTwo
  have hAsa : IsSelfAdjoint A := hspA.isSelfAdjoint
  have hp_lt : (-1 : ℝ) < 1 := by norm_num
  have hsp : IsStrictlyPositive (A - (-1 : ℝ) • 1) :=
    isStrictlyPositive_sub_smul_one hAsa hlo hp_lt
  have hsp_inv : IsStrictlyPositive (Ring.inverse (A - (-1 : ℝ) • 1)) :=
    isStrictlyPositive_ringInverse_sub_smul_one hAsa hlo hp_lt
  have hnorm_inv : ‖Ring.inverse (A - (-1 : ℝ) • 1)‖ ≤ (1 - (-1 : ℝ))⁻¹ :=
    opNorm_ringInverse_sub_smul_one_le hAsa hlo hp_lt
  have hspec : spectrum ℝ A ⊆ Set.Icc (1 : ℝ) 4 :=
    (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hAsa 1 4).mp
      ⟨hlo, hhi⟩
  have hcfc : cfc (partialFractionEval 0 c p) A = partialFractionCLM 0 c p A :=
    cfc_partialFractionEval_eq hAsa fun j hj ↦ witness_pole_neg_one_not_mem_Icc j (hspec hj)
  have hshift_eq : A - (-1 : ℝ) • 1 = ContinuousLinearMap.diagFinTwo 2 5 := by
    ext x i
    fin_cases i <;> simp [A] <;> ring
  have hmul_left :
      ContinuousLinearMap.diagFinTwo (2 : ℝ)⁻¹ (5 : ℝ)⁻¹ * (A - (-1 : ℝ) • 1) = 1 := by
    rw [hshift_eq]
    ext x i
    fin_cases i <;> simp
  have hmul_right :
      (A - (-1 : ℝ) • 1) * ContinuousLinearMap.diagFinTwo (2 : ℝ)⁻¹ (5 : ℝ)⁻¹ = 1 := by
    rw [hshift_eq]
    ext x i
    fin_cases i <;> simp
  let u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
    ⟨A - (-1 : ℝ) • 1, ContinuousLinearMap.diagFinTwo (2 : ℝ)⁻¹ (5 : ℝ)⁻¹, hmul_right, hmul_left⟩
  have hinv_eq :
      Ring.inverse (A - (-1 : ℝ) • 1) = ContinuousLinearMap.diagFinTwo (2 : ℝ)⁻¹ (5 : ℝ)⁻¹ :=
    Ring.inverse_unit u
  have hclm_eq :
      partialFractionCLM 0 c p A = ContinuousLinearMap.diagFinTwo (2 : ℝ)⁻¹ (5 : ℝ)⁻¹ := by
    rw [partialFractionCLM_def, Fin.sum_univ_one]
    simp only [c, p, Matrix.cons_val_zero, zero_smul, zero_add, one_smul]
    exact hinv_eq
  have hf_cont : ContinuousOn (fun z : ℝ ↦ (z + 1)⁻¹ + 1 / 10) (Set.Icc (1 : ℝ) 4) := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const) fun z hz h0 ↦ ?_
    rw [Set.mem_singleton_iff] at h0
    linarith [hz.1]
  have hnorm_err :=
    norm_cfc_sub_partialFractionCLM_le hAsa hlo hhi hf_cont witness_pole_neg_one_not_mem_Icc
      (by norm_num) witness_pole_neg_one_approx_bound
  exact ⟨hsp, hsp_inv, hnorm_inv, hcfc, hclm_eq, hnorm_err⟩

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: for `M = diagonal ![1, 4]` and
pole `p = ![-1]`, `M - (-1) • 1` is positive definite, `cfc` matches `partialFractionMatrix`, and
the `ℓ²` operator-norm bound holds for `f z = (z + 1)⁻¹ + 1 / 10` with `ε = 1 / 10`. -/
theorem witness_partialFractionMatrix_diagOneFour_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let c : Fin 1 → ℝ := ![1]
    let p : Fin 1 → ℝ := ![-1]
    (M - (-1 : ℝ) • 1).PosDef ∧
      cfc (partialFractionEval 0 c p) M = partialFractionMatrix 0 c p M ∧
      partialFractionMatrix 0 c p M = Matrix.diagonal ![(2 : ℝ)⁻¹, (5 : ℝ)⁻¹] ∧
      open scoped Matrix.Norms.L2Operator in
        ‖cfc (fun z : ℝ ↦ (z + 1)⁻¹ + 1 / 10) M - partialFractionMatrix 0 c p M‖ ≤ 1 / 10 := by
  intro M c p
  have hM : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hMshift : M - (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![2, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
  have hposdef : (M - (-1 : ℝ) • 1).PosDef := by
    rw [hMshift, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hdiag_eig : ∀ i : Fin 2, hM.eigenvalues i ∈ Set.Icc (1 : ℝ) 4 := by
    intro i
    have hi := hM.eigenvalues_mem_spectrum_real i
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hi
    have hdet : ((hM.eigenvalues i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M).det =
        (hM.eigenvalues i - 1) * (hM.eigenvalues i - 4) := by
      have hmat : (hM.eigenvalues i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M =
          Matrix.diagonal ![hM.eigenvalues i - 1, hM.eigenvalues i - 4] := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [M]
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hi
    rcases hi with h1 | h4
    · rw [h1]; exact ⟨le_rfl, by norm_num⟩
    · rw [h4]; exact ⟨by norm_num, le_rfl⟩
  have hspec : spectrum ℝ M ⊆ Set.Icc (1 : ℝ) 4 := by
    rw [hM.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hdiag_eig i
  have hcfc : cfc (partialFractionEval 0 c p) M = partialFractionMatrix 0 c p M :=
    cfc_partialFractionEval_matrix_eq hM fun j hj ↦ witness_pole_neg_one_not_mem_Icc j (hspec hj)
  have hinv :
      (M - (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal ![(2 : ℝ)⁻¹, (5 : ℝ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hMshift, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmat_eq : partialFractionMatrix 0 c p M = Matrix.diagonal ![(2 : ℝ)⁻¹, (5 : ℝ)⁻¹] := by
    rw [partialFractionMatrix_def, Fin.sum_univ_one]
    simp only [c, p, Matrix.cons_val_zero, zero_smul, zero_add, one_smul]
    exact hinv
  open scoped Matrix.Norms.L2Operator in
  have hnorm :=
    l2_opNorm_cfc_sub_partialFractionMatrix_le hM hdiag_eig witness_pole_neg_one_not_mem_Icc
      (by norm_num) witness_pole_neg_one_approx_bound
  exact ⟨hposdef, hcfc, hmat_eq, hnorm⟩

/-- Sharpness counterexample for `Approximation.isStrictlyPositive_sub_smul_one` on
`EuclideanSpace ℝ (Fin 2)`: for `A = diagFinTwo 1 4` (`1 • 1 ≤ A ≤ 4 • 1`), the boundary pole
`p = 1 ∈ [1, 4]` produces a singular shifted operator `¬ IsStrictlyPositive (A - 1 • 1)`. -/
theorem witness_resolvent_pole_sharpness_finTwo :
    let A := ContinuousLinearMap.diagFinTwo 1 4
    IsSelfAdjoint A ∧ (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ A ∧
      A ≤ (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ∧
      (1 : ℝ) ∈ Set.Icc (1 : ℝ) 4 ∧ ¬ IsStrictlyPositive (A - (1 : ℝ) • 1) := by
  intro A
  obtain ⟨hspA, hlo, hhi, -, -, -⟩ := ContinuousLinearMap.witness_diagOneFour_finTwo
  have hnot : ¬ IsStrictlyPositive (A - (1 : ℝ) • 1) := by
    intro hsp
    have hker : (A - (1 : ℝ) • 1) (WithLp.toLp 2 ![1, 0]) = 0 := by
      ext i; fin_cases i <;> simp [A]
    have h0 : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) = 0 :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp hsp.isUnit).injective
        (hker.trans (map_zero _).symm)
    have h10 : (1 : ℝ) = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num at h10
  exact ⟨hspA.isSelfAdjoint, hlo, hhi, ⟨le_rfl, by norm_num⟩, hnot⟩

/-- Sharpness counterexample on `Matrix (Fin 2) (Fin 2) ℝ`: for `M = diagonal ![1, 4]`, the pole
`p = 1 ∈ [1, 4]` violates strict positivity (`¬ IsStrictlyPositive (M - 1 • 1)`). -/
theorem witness_matrix_resolvent_pole_sharpness_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    open scoped MatrixOrder in
      M.IsHermitian ∧ (1 : ℝ) ∈ Set.Icc (1 : ℝ) 4 ∧ ¬ IsStrictlyPositive (M - (1 : ℝ) • 1) := by
  intro M
  have hM : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  open scoped MatrixOrder in
  have hnot : ¬ IsStrictlyPositive (M - (1 : ℝ) • 1) := by
    intro hsp
    have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hsp
    rw [show M - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 3] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]; norm_num,
      Matrix.posDef_diagonal_iff] at hpd
    have h0 := hpd 0
    norm_num at h0
  exact ⟨hM, ⟨le_rfl, by norm_num⟩, hnot⟩

open scoped Matrix in
/-- Non-identity congruence witness on `Matrix (Fin 2) (Fin 2) ℝ`: for non-diagonal `U` and
symmetric positive-definite `M ≠ 1` satisfying `Uᵀ * M * U = 1` and
`Uᵀ * B * U = Matrix.diagonal ![2, 5]`, `U` is a unit, `M⁻¹ = U * Uᵀ`, and
`(B - (-1 : ℝ) • M)⁻¹ = U * Matrix.diagonal ![(3 : ℝ)⁻¹, (6 : ℝ)⁻¹] * Uᵀ`. -/
theorem witness_generalized_eigen_resolvent_finTwo :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * V
    let B : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * Matrix.diagonal ![2, 5] * V
    M ≠ 1 ∧ U ≠ 1 ∧ IsUnit U ∧ M⁻¹ = U * Uᵀ ∧
      (B - (-1 : ℝ) • M)⁻¹ = U * Matrix.diagonal ![(3 : ℝ)⁻¹, (6 : ℝ)⁻¹] * Uᵀ := by
  intro U V M B
  have hM_ne : M ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [M, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h01
  have hU_ne : U ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [U] at h01
  have hVU : V * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hUM : Uᵀ * M * U = 1 := by
    calc
      Uᵀ * (Vᵀ * V) * U = (V * U)ᵀ * (V * U) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVU, Matrix.transpose_one, Matrix.one_mul]
  have hUB : Uᵀ * B * U = Matrix.diagonal ![2, 5] := by
    calc
      Uᵀ * (Vᵀ * Matrix.diagonal ![2, 5] * V) * U =
          (V * U)ᵀ * Matrix.diagonal ![2, 5] * (V * U) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal ![2, 5] := by
        rw [hVU, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hlam : ∀ i : Fin 2, (![2, 5] : Fin 2 → ℝ) i - (-1 : ℝ) ≠ 0 := by
    intro i; fin_cases i <;> norm_num
  have hinv := inv_sub_smul_matrix_eq_of_congruence hUM hUB hlam
  have hdiag :
      (fun i : Fin 2 ↦ ((![2, 5] : Fin 2 → ℝ) i - (-1 : ℝ))⁻¹) = ![(3 : ℝ)⁻¹, (6 : ℝ)⁻¹] := by
    ext i; fin_cases i <;> norm_num
  rw [hdiag] at hinv
  exact ⟨hM_ne, hU_ne, isUnit_of_transpose_mul_mul_eq_one hUM,
    inv_matrix_eq_mul_transpose_of_congruence hUM, hinv⟩

end Witnesses

end Approximation
