module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.PeriodicPoincare

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Matrix Logarithmic Norms, Riemannian Metric Fields, and Contraction Predicates

This module provides the Euclidean ($\ell^2$) matrix logarithmic norm bridge, uniformly positive
definite Riemannian metric fields, Riemannian contraction operators, and core ODE contraction,
periodicity, global exponential stability, and entrainment predicates:

1. **Euclidean matrix logarithmic norm (`PaperLib.Matrix`)**: unit-sphere numerical-range and
   symmetric-part characterizations `PaperLib.Matrix.lpLogNorm_two_eq_sSup_inner_sphere`,
   `PaperLib.Matrix.inner_toEuclideanLin_symmPart`,
   `PaperLib.Matrix.lpLogNorm_two_eq_sSup_symmPart`,
   and `PaperLib.Matrix.lpLogNorm_two_eq_eigenvalues₀_symmPart`, Loewner monotonicity
   `PaperLib.Matrix.lpLogNorm_two_mono_of_le`, operator-norm product bound
   `PaperLib.Matrix.lpLogNorm_two_mul_le`, transpose invariance
   `PaperLib.Matrix.lpLogNorm_two_transpose`, and symmetric zero-forcing
   `PaperLib.Matrix.eq_zero_of_isSymm_of_lpLogNorm_two_nonpos`.
2. **Uniformly positive definite Riemannian metric fields and contraction operators
   (`PaperLib.Matrix`)**: `PaperLib.Matrix.IsUniformlyPosDef` (pointwise symmetric with uniform
   quadratic lower bound), directional derivative `PaperLib.Matrix.metricDirDeriv`, and the
   Riemannian differential contraction operator `PaperLib.Matrix.riemannianContractOp` with
   symmetry, quadratic-form identity, and constant-shift additivity.
3. **ODE contraction, periodicity, global exponential stability, and entrainment
   (`PaperLib.ODE`)**: `PaperLib.ODE.IsContractionMetric`,
   `PaperLib.ODE.IsUniformlyContractiveOn`, `PaperLib.ODE.IsTimeUniformlyContractiveOn`,
   `PaperLib.ODE.PeriodicFromZero`, `PaperLib.ODE.IsGloballyExpStable`, and
   `PaperLib.ODE.EntrainsToPeriodicInputs`, together with exponentially damped linear entrainment
   (`PaperLib.ODE.entrainsToPeriodicInputs_neg_smul_add`) and concrete positive and sharpness
   witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Matrix.lpLogNorm_two_eq_sSup_inner_sphere`,
  `PaperLib.Matrix.inner_toEuclideanLin_symmPart`, `PaperLib.Matrix.lpLogNorm_two_eq_sSup_symmPart`,
  `PaperLib.Matrix.isHermitian_symmPart`, `PaperLib.Matrix.lpLogNorm_two_eq_eigenvalues₀_symmPart`,
  `PaperLib.Matrix.IsHermitian.lpLogNorm_two_eq_eigenvalues₀`,
  `PaperLib.Matrix.lpLogNorm_two_mono_of_le`, `PaperLib.Matrix.lpLogNorm_two_mul_le`,
  `PaperLib.Matrix.lpLogNorm_two_transpose`,
  `PaperLib.Matrix.eq_zero_of_isSymm_of_lpLogNorm_two_nonpos`.
- `PaperLib.Matrix.IsUniformlyPosDef`, `PaperLib.Matrix.isUniformlyPosDef_def`,
  `PaperLib.Matrix.isUniformlyPosDef_iff`, `PaperLib.Matrix.IsUniformlyPosDef.isSymm`,
  `PaperLib.Matrix.IsUniformlyPosDef.posDef`, `PaperLib.Matrix.IsUniformlyPosDef.posSemidef`,
  `PaperLib.Matrix.IsUniformlyPosDef.smul_one_le`, `PaperLib.Matrix.isUniformlyPosDef_const`.
- `PaperLib.Matrix.metricDirDeriv`, `PaperLib.Matrix.metricDirDeriv_def`,
  `PaperLib.Matrix.metricDirDeriv_apply_entry`, `PaperLib.Matrix.isSymm_metricDirDeriv`,
  `PaperLib.Matrix.metricDirDeriv_add`, `PaperLib.Matrix.metricDirDeriv_smul`,
  `PaperLib.Matrix.metricDirDeriv_const`.
- `PaperLib.Matrix.riemannianContractOp`, `PaperLib.Matrix.riemannianContractOp_def`,
  `PaperLib.Matrix.isSymm_riemannianContractOp`, `PaperLib.Matrix.inner_riemannianContractOp_eq`,
  `PaperLib.Matrix.riemannianContractOp_add_const`.
- `PaperLib.ODE.IsContractionMetric`, `PaperLib.ODE.isContractionMetric_def`,
  `PaperLib.ODE.isContractionMetric_iff`, `PaperLib.ODE.isContractionMetric_const_one_neg_id`,
  `PaperLib.ODE.IsUniformlyContractiveOn`, `PaperLib.ODE.IsTimeUniformlyContractiveOn`,
  `PaperLib.ODE.PeriodicFromZero`, `PaperLib.ODE.PeriodicFromZero.of_periodic`,
  `PaperLib.ODE.PeriodicFromZero.nat_mul`, `PaperLib.ODE.IsGloballyExpStable`,
  `PaperLib.ODE.EntrainsToPeriodicInputs`, `PaperLib.ODE.EntrainsToPeriodicInputs.mono`,
  `PaperLib.ODE.entrainsToPeriodicInputs_neg_smul_add`,
  `PaperLib.ODE.entrainsToPeriodicInputs_neg_id_add`.
- `PaperLib.ODE.isContractionMetric_neg_id_fin_two`,
  `PaperLib.ODE.not_isContractionMetric_id_fin_two`,
  `PaperLib.ODE.isGloballyExpStable_neg_id_fin_two`,
  `PaperLib.ODE.not_isGloballyExpStable_id_fin_two`,
  `PaperLib.ODE.not_entrainsToPeriodicInputs_id_add_fin_two`.
-/

public section

open Filter Function Metric Set

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Euclidean Matrix Logarithmic Norm -/

section EuclideanLogNormHelpers

private lemma nontrivial_euclideanSpace {ι : Type*} [Nonempty ι] :
    Nontrivial (EuclideanSpace ℝ ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i₀) h
    simp at h0⟩

/-- The symmetric part `(1 / 2 : ℝ) • (A + Aᵀ)` of a real square matrix is Hermitian. -/
theorem isHermitian_symmPart {ι : Type*} (A : Matrix ι ι ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ)).IsHermitian :=
  isHermitian_iff_isSymm.mpr ((isSymm_add_transpose_self A).smul (1 / 2 : ℝ))

end EuclideanLogNormHelpers

section EuclideanLogNorm

open scoped InnerProductSpace MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toLpCLM_two_apply_eq (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    toLpCLM 2 A x = A.toEuclideanLin x := by
  rw [toLpCLM_apply, toEuclideanLin, toLpLin_apply]

private lemma inner_toEuclideanLin_eq_transpose (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, Aᵀ.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_inner_transpose, transpose_transpose, real_inner_comm]

/-- On a nonempty finite index type, the Euclidean (`p = 2`) logarithmic norm of `A` equals the
supremum of the Rayleigh quadratic form `⟪x, A.toEuclideanLin x⟫_ℝ` on the unit sphere. -/
theorem lpLogNorm_two_eq_sSup_inner_sphere [Nonempty ι] (A : Matrix ι ι ℝ) :
    lpLogNorm 2 A =
      sSup ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  rw [lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  congr 1; ext r
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, toLpCLM_two_apply_eq]

/-- The quadratic form of the symmetric part `(1 / 2 : ℝ) • (A + Aᵀ)` agrees with that of `A`. -/
theorem inner_toEuclideanLin_symmPart (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, ((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, inner_toEuclideanLin_eq_transpose]
  ring

/-- On a nonempty finite index type, `lpLogNorm 2 A` equals the supremum of the quadratic form of
the symmetric part `(1 / 2 : ℝ) • (A + Aᵀ)` on the Euclidean unit sphere. -/
theorem lpLogNorm_two_eq_sSup_symmPart [Nonempty ι] (A : Matrix ι ι ℝ) :
    lpLogNorm 2 A = sSup ((fun x : EuclideanSpace ℝ ι ↦
      ⟪x, ((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) := by
  rw [lpLogNorm_two_eq_sSup_inner_sphere]
  congr 1; ext r
  simp only [Set.mem_image, inner_toEuclideanLin_symmPart]

private lemma sSup_inner_sphere_eq_eigenvalues₀ [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) :
    sSup ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) =
      hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let b := hS.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hS_basis : ∀ i : ι, S.toEuclideanLin (b i) = (hS.eigenvalues i) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using hS.mulVec_eigenvectorBasis i
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      ⟪x, S.toEuclideanLin x⟫_ℝ = ∑ i : ι, hS.eigenvalues i * (b.repr x i) ^ 2 := fun x ↦ by
    have hcomm : ∀ i : ι,
        b.repr (S.toEuclideanLin x) i = hS.eigenvalues i * b.repr x i := fun i ↦ by
      rw [b.repr_apply_apply, inner_toEuclideanLin_comm hS, hS_basis, inner_smul_left,
        conj_trivial, b.repr_apply_apply]
    have hin := b.repr.inner_map_map x (S.toEuclideanLin x)
    rw [← hin, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hcomm i]; ring
  have hnorm_sq : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 = ∑ i : ι, (b.repr x i) ^ 2 := fun x ↦ by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hle_top : ∀ i : ι, hS.eigenvalues i ≤ hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := fun i ↦ by
    rw [IsHermitian.eigenvalues]
    exact hS.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
  have hupper : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪x, S.toEuclideanLin x⟫_ℝ ≤ hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := fun x hx ↦ by
    have hx1 : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    calc ⟪x, S.toEuclideanLin x⟫_ℝ
        = ∑ i : ι, hS.eigenvalues i * (b.repr x i) ^ 2 := hquad x
      _ ≤ ∑ i : ι, hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (b.repr x i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_top i) (sq_nonneg _)
      _ = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ∑ i : ι, (b.repr x i) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rw [← hnorm_sq x, hx1, one_pow, mul_one]
  let j₀ : ι := e ⟨0, Fintype.card_pos⟩
  let v₀ : EuclideanSpace ℝ ι := b j₀
  have hv₀_mem : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using b.norm_eq_one j₀
  have hv₀_val : ⟪v₀, S.toEuclideanLin v₀⟫_ℝ = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [show v₀ = b j₀ from rfl, hS_basis, inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one j₀, one_pow, mul_one, IsHermitian.eigenvalues]
    simp only [j₀, e, Equiv.symm_apply_apply]
  refine le_antisymm (csSup_le ⟨_, v₀, hv₀_mem, rfl⟩ ?_) (le_csSup ?_ ⟨v₀, hv₀_mem, hv₀_val⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact hupper x hx
  · refine ⟨hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hupper x hx

/-- On a nonempty finite index type, `lpLogNorm 2 A` equals the largest eigenvalue of the
symmetric part `(1 / 2 : ℝ) • (A + Aᵀ)`. -/
theorem lpLogNorm_two_eq_eigenvalues₀_symmPart [Nonempty ι] (A : Matrix ι ι ℝ) :
    lpLogNorm 2 A = (isHermitian_symmPart A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [lpLogNorm_two_eq_sSup_symmPart, sSup_inner_sphere_eq_eigenvalues₀ (isHermitian_symmPart A)]

/-- On a nonempty finite index type, `lpLogNorm 2 S` of a Hermitian matrix `S` equals its largest
eigenvalue `hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem IsHermitian.lpLogNorm_two_eq_eigenvalues₀ [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) :
    lpLogNorm 2 S = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [lpLogNorm_two_eq_sSup_inner_sphere, sSup_inner_sphere_eq_eigenvalues₀ hS]

private lemma bddAbove_inner_sphere (B : Matrix ι ι ℝ) :
    BddAbove ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨‖B‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  calc ⟪x, B.toEuclideanLin x⟫_ℝ
      ≤ ‖x‖ * ‖B.toEuclideanLin x‖ := real_inner_le_norm x (B.toEuclideanLin x)
    _ ≤ ‖x‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B x) (norm_nonneg x)
    _ = ‖B‖ := by rw [hx1]; ring

/-- Monotonicity of the Euclidean logarithmic norm `lpLogNorm 2` with respect to the Loewner order
on real symmetric matrices. -/
theorem lpLogNorm_two_mono_of_le {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hle : A ≤ B) : lpLogNorm 2 A ≤ lpLogNorm 2 B := by
  by_cases hne : Nonempty ι
  · rw [lpLogNorm_two_eq_sSup_inner_sphere, lpLogNorm_two_eq_sSup_inner_sphere]
    obtain ⟨i₀⟩ := hne
    have hne_set :
        ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1).Nonempty :=
      ⟨_, EuclideanSpace.single i₀ (1 : ℝ), by simp [PiLp.norm_single], rfl⟩
    refine csSup_le hne_set ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ((le_iff_forall_inner_toEuclideanLin_le (isHermitian_iff_isSymm.mpr hA)
      (isHermitian_iff_isSymm.mpr hB)).mp hle x).trans
      (le_csSup (bddAbove_inner_sphere B) ⟨x, hx, rfl⟩)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim A B]

open scoped Matrix.Norms.L2Operator in
/-- Submultiplicative Euclidean operator-norm bound on `lpLogNorm 2 (A * B)`. -/
theorem lpLogNorm_two_mul_le (A B : Matrix ι ι ℝ) : lpLogNorm 2 (A * B) ≤ ‖A‖ * ‖B‖ := by
  rw [lpLogNorm_def]
  calc (toLpCLM 2 (A * B)).logNorm
      ≤ ‖toLpCLM 2 (A * B)‖ := ContinuousLinearMap.logNorm_le_norm _
    _ = ‖A * B‖ := by rw [norm_toLpCLM_two, l2_opNorm_toEuclideanCLM]
    _ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B

/-- Transpose invariance of the Euclidean logarithmic norm `lpLogNorm 2`. -/
theorem lpLogNorm_two_transpose (A : Matrix ι ι ℝ) : lpLogNorm 2 Aᵀ = lpLogNorm 2 A := by
  by_cases hne : Nonempty ι
  · rw [lpLogNorm_two_eq_sSup_inner_sphere, lpLogNorm_two_eq_sSup_inner_sphere]
    congr 1; ext r
    simp only [Set.mem_image, inner_toEuclideanLin_eq_transpose]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim Aᵀ A]

/-- If a symmetric matrix `G` satisfies `lpLogNorm 2 G ≤ 0` and `lpLogNorm 2 (-G) ≤ 0`, then
`G = 0`. -/
theorem eq_zero_of_isSymm_of_lpLogNorm_two_nonpos {G : Matrix ι ι ℝ} (hG : G.IsSymm)
    (hpos : lpLogNorm 2 G ≤ 0) (hneg : lpLogNorm 2 (-G) ≤ 0) : G = 0 := by
  have hzero : ∀ x : EuclideanSpace ℝ ι, ⟪x, G.toEuclideanLin x⟫_ℝ = 0 := fun x ↦ by
    have h1 : ⟪x, G.toEuclideanLin x⟫_ℝ ≤ 0 := by
      have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (toLpCLM 2 G) x
      rw [← lpLogNorm_def, toLpCLM_two_apply_eq] at hle
      exact hle.trans (mul_nonpos_of_nonpos_of_nonneg hpos (sq_nonneg _))
    have h2 : ⟪x, (-G).toEuclideanLin x⟫_ℝ ≤ 0 := by
      have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (toLpCLM 2 (-G)) x
      rw [← lpLogNorm_def, toLpCLM_two_apply_eq] at hle
      exact hle.trans (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _))
    rw [map_neg, LinearMap.neg_apply, inner_neg_right] at h2
    linarith
  have hbilin : ∀ x y : EuclideanSpace ℝ ι, ⟪x, G.toEuclideanLin y⟫_ℝ = 0 := fun x y ↦ by
    have hxy := hzero (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hzero x, hzero y,
      inner_toEuclideanLin_comm_of_isSymm hG y x] at hxy
    linarith
  have hlin : G.toEuclideanLin = 0 := LinearMap.ext fun y ↦
    ext_inner_left ℝ fun x ↦ by simpa using hbilin x y
  simpa using congrArg Matrix.toEuclideanLin.symm hlin

end EuclideanLogNorm

/-! ### Uniformly Positive Definite Riemannian Metric Fields and Contraction Operators -/

section UniformlyPosDef

open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix-valued field `M : EuclideanSpace ℝ ι → Matrix ι ι ℝ` is **uniformly positive
definite** if `M x` is symmetric at every `x` and there exists `a > 0` such that
`a * ‖v‖ ^ 2 ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ` for all `x` and `v`. -/
def IsUniformlyPosDef (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  (∀ x, (M x).IsSymm) ∧
    ∃ a > 0, ∀ x (v : EuclideanSpace ℝ ι), a * ‖v‖ ^ 2 ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ

/-- Definitional unfolding of `PaperLib.Matrix.IsUniformlyPosDef`. -/
theorem isUniformlyPosDef_def (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    IsUniformlyPosDef M = ((∀ x, (M x).IsSymm) ∧
      ∃ a > 0, ∀ x (v : EuclideanSpace ℝ ι), a * ‖v‖ ^ 2 ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ) := by
  rfl

@[grind =]
theorem isUniformlyPosDef_iff {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} :
    IsUniformlyPosDef M ↔ (∀ x, (M x).IsSymm) ∧
      ∃ a > 0, ∀ x (v : EuclideanSpace ℝ ι), a * ‖v‖ ^ 2 ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ := by
  exact Iff.rfl

/-- Every value of a uniformly positive definite metric field is symmetric. -/
theorem IsUniformlyPosDef.isSymm {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : IsUniformlyPosDef M) (x : EuclideanSpace ℝ ι) : (M x).IsSymm := hM.1 x

/-- Every value of a uniformly positive definite metric field is Hermitian. -/
theorem IsUniformlyPosDef.isHermitian {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : IsUniformlyPosDef M) (x : EuclideanSpace ℝ ι) : (M x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (hM.isSymm x)

/-- Every value of a uniformly positive definite metric field is positive definite. -/
theorem IsUniformlyPosDef.posDef {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : IsUniformlyPosDef M) (x : EuclideanSpace ℝ ι) : (M x).PosDef := by
  have hH : (M x).IsHermitian := hM.isHermitian x
  rcases hM with ⟨_, a, ha, hquad⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v hv ↦ ?_⟩
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hinner : ⟪w, (M x).toEuclideanLin w⟫_ℝ = v ⬝ᵥ M x *ᵥ v := by
    have hclm := inner_toEuclideanCLM (M x) w w
    rw [toEuclideanCLM_apply] at hclm
    simpa only [w, WithLp.ofLp_toLp] using hclm
  exact (mul_pos ha hw_pos).trans_le (hinner ▸ hquad x w)

/-- Every value of a uniformly positive definite metric field is positive semidefinite. -/
theorem IsUniformlyPosDef.posSemidef {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : IsUniformlyPosDef M) (x : EuclideanSpace ℝ ι) : (M x).PosSemidef :=
  (hM.posDef x).posSemidef

/-- A uniformly positive definite metric field admits a uniform Loewner lower bound
`a • 1 ≤ M x` with `0 < a`. -/
theorem IsUniformlyPosDef.smul_one_le {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : IsUniformlyPosDef M) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, a • (1 : Matrix ι ι ℝ) ≤ M x := by
  have hpsd : ∀ x, (M x).PosSemidef := fun x ↦ hM.posSemidef x
  rcases hM with ⟨_, a, ha, hquad⟩
  refine ⟨a, ha, fun x ↦ (smul_one_le_iff_forall_le_weightedNorm_sq (hpsd x)).mpr fun v ↦ ?_⟩
  rw [weightedNorm_sq_of_posSemidef (hpsd x)]
  exact hquad x v

/-- Constant positive definite matrices define uniformly positive definite metric fields. -/
theorem isUniformlyPosDef_const {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    IsUniformlyPosDef (fun _ : EuclideanSpace ℝ ι ↦ M₀) := by
  refine ⟨fun _ ↦ hM₀.isHermitian.isSymm, ?_⟩
  by_cases hne : Nonempty ι
  · exact ⟨minEig M₀, minEig_pos hM₀, fun _ v ↦ minEig_mul_norm_sq_le_inner hM₀.isHermitian v⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun _ v ↦ by simp [Subsingleton.elim v 0]⟩

theorem isUniformlyPosDef_const_iff {M₀ : Matrix ι ι ℝ} :
    IsUniformlyPosDef (fun _ : EuclideanSpace ℝ ι ↦ M₀) ↔ M₀.PosDef :=
  ⟨fun h ↦ h.posDef 0, isUniformlyPosDef_const⟩

end UniformlyPosDef

section MetricDirDeriv

variable {ι : Type*}

/-- The directional derivative `(D_v M)(x) = fderiv ℝ M x v` of a matrix-valued field `M` at `x`
along `v`. -/
noncomputable def metricDirDeriv (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  fderiv ℝ M x v

/-- Definitional unfolding of `PaperLib.Matrix.metricDirDeriv`. -/
theorem metricDirDeriv_def (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (v x : EuclideanSpace ℝ ι) :
    metricDirDeriv M v x = fderiv ℝ M x v := by rfl

private noncomputable def entryEvalCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Entrywise characterization of `PaperLib.Matrix.metricDirDeriv` at a differentiable point `x`.
-/
theorem metricDirDeriv_apply_entry [Finite ι] {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hM : DifferentiableAt ℝ M x) (v : EuclideanSpace ℝ ι) (i j : ι) :
    metricDirDeriv M v x i j = fderiv ℝ (fun y ↦ M y i j) x v := by
  let _ := Fintype.ofFinite ι
  classical
  open scoped Matrix.Norms.L2Operator in
  have hev : HasFDerivAt (fun y ↦ M y i j) ((entryEvalCLM i j).comp (fderiv ℝ M x)) x :=
    (entryEvalCLM i j).hasFDerivAt.comp x hM.hasFDerivAt
  rw [hev.fderiv, ContinuousLinearMap.comp_apply, metricDirDeriv_def]
  rfl

/-- If `M` is pointwise symmetric, then its directional derivative `metricDirDeriv M v x` is
symmetric at every point `x` and direction `v`. -/
theorem isSymm_metricDirDeriv [Finite ι] {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : ∀ y, (M y).IsSymm) (v x : EuclideanSpace ℝ ι) : (metricDirDeriv M v x).IsSymm := by
  by_cases hdiff : DifferentiableAt ℝ M x
  · refine IsSymm.ext fun i j ↦ ?_
    rw [metricDirDeriv_apply_entry hdiff v j i, metricDirDeriv_apply_entry hdiff v i j]
    have hfun : (fun y ↦ M y j i) = fun y ↦ M y i j := funext fun y ↦ (hM y).apply i j
    rw [hfun]
  · rw [metricDirDeriv_def, fderiv_zero_of_not_differentiableAt hdiff]
    exact isSymm_zero

/-- Additivity of `metricDirDeriv` in the metric field at a jointly differentiable point. -/
theorem metricDirDeriv_add [Finite ι] {M₁ M₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (h₁ : DifferentiableAt ℝ M₁ x) (h₂ : DifferentiableAt ℝ M₂ x)
    (v : EuclideanSpace ℝ ι) :
    metricDirDeriv (fun y ↦ M₁ y + M₂ y) v x = metricDirDeriv M₁ v x + metricDirDeriv M₂ v x := by
  let _ := Fintype.ofFinite ι
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [metricDirDeriv_def, metricDirDeriv_def, metricDirDeriv_def, fderiv_fun_add h₁ h₂]
  rfl

/-- Scalar homogeneity of `metricDirDeriv` in the metric field. -/
theorem metricDirDeriv_smul [Finite ι] (c : ℝ) (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v x : EuclideanSpace ℝ ι) :
    metricDirDeriv (fun y ↦ c • M y) v x = c • metricDirDeriv M v x := by
  let _ := Fintype.ofFinite ι
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [metricDirDeriv_def, metricDirDeriv_def,
    show (fun y ↦ c • M y) = c • M from rfl, fderiv_const_smul_field c]
  rfl

@[simp]
theorem metricDirDeriv_const (M₀ : Matrix ι ι ℝ) (v x : EuclideanSpace ℝ ι) :
    metricDirDeriv (fun _ ↦ M₀) v x = 0 := by
  rw [metricDirDeriv_def, fderiv_const_apply]
  rfl

@[simp, grind =]
theorem metricDirDeriv_zero_dir (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : metricDirDeriv M 0 x = 0 := by
  rw [metricDirDeriv_def, map_zero]

/-- Additivity of `metricDirDeriv` in the direction vector `v`. -/
theorem metricDirDeriv_add_dir (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v w x : EuclideanSpace ℝ ι) :
    metricDirDeriv M (v + w) x = metricDirDeriv M v x + metricDirDeriv M w x := by
  rw [metricDirDeriv_def, metricDirDeriv_def, metricDirDeriv_def, map_add]

/-- Scalar homogeneity of `metricDirDeriv` in the direction vector `v`. -/
theorem metricDirDeriv_smul_dir (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (c : ℝ) (v x : EuclideanSpace ℝ ι) :
    metricDirDeriv M (c • v) x = c • metricDirDeriv M v x := by
  rw [metricDirDeriv_def, metricDirDeriv_def, map_smul]

@[simp]
theorem metricDirDeriv_neg_dir (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v x : EuclideanSpace ℝ ι) :
    metricDirDeriv M (-v) x = -metricDirDeriv M v x := by
  rw [metricDirDeriv_def, metricDirDeriv_def, map_neg]

end MetricDirDeriv

section RiemannianContractOp

open scoped InnerProductSpace MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Riemannian contraction operator** at `x` for vector field `f` and metric field `M`:
`(J_f(x))ᵀ M(x) + M(x) J_f(x) + (D_{f(x)} M)(x)`. -/
noncomputable def riemannianContractOp (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (deformationMatrix f x)ᵀ * M x + M x * deformationMatrix f x + metricDirDeriv M (f x) x

/-- Definitional unfolding of `PaperLib.Matrix.riemannianContractOp`. -/
theorem riemannianContractOp_def (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    riemannianContractOp M f x =
      (deformationMatrix f x)ᵀ * M x + M x * deformationMatrix f x +
        metricDirDeriv M (f x) x := by rfl

/-- If `M` is pointwise symmetric, then `riemannianContractOp M f x` is symmetric. -/
theorem isSymm_riemannianContractOp {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : ∀ y, (M y).IsSymm) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : (riemannianContractOp M f x).IsSymm := by
  rw [riemannianContractOp_def, IsSymm, transpose_add, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, (hM x).eq, (isSymm_metricDirDeriv hM (f x) x).eq,
    add_comm (M x * deformationMatrix f x)]

/-- Quadratic-form identity for `PaperLib.Matrix.riemannianContractOp` when `(M x).IsSymm`. -/
theorem inner_riemannianContractOp_eq {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hM : (M x).IsSymm)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    ⟪v, (riemannianContractOp M f x).toEuclideanLin v⟫_ℝ =
      2 * ⟪v, (M x).toEuclideanLin (fderiv ℝ f x v)⟫_ℝ +
        ⟪v, (metricDirDeriv M (f x) x).toEuclideanLin v⟫_ℝ := by
  have h1 : ⟪v, ((deformationMatrix f x)ᵀ * M x).toEuclideanLin v⟫_ℝ =
      ⟪v, (M x).toEuclideanLin (fderiv ℝ f x v)⟫_ℝ := by
    rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_eq_inner_transpose, transpose_transpose,
      deformationMatrix_mulVec, inner_toEuclideanLin_comm_of_isSymm hM]
  have h2 : ⟪v, (M x * deformationMatrix f x).toEuclideanLin v⟫_ℝ =
      ⟪v, (M x).toEuclideanLin (fderiv ℝ f x v)⟫_ℝ := by
    rw [mul_toEuclideanLin_apply, deformationMatrix_mulVec]
  rw [riemannianContractOp_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    inner_add_right, inner_add_right, h1, h2]
  ring

/-- Additive constant input shift law for `PaperLib.Matrix.riemannianContractOp`:
`riemannianContractOp M (fun y ↦ f y + c) x = riemannianContractOp M f x + metricDirDeriv M c x`. -/
theorem riemannianContractOp_add_const (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c x : EuclideanSpace ℝ ι) :
    riemannianContractOp M (fun y ↦ f y + c) x =
      riemannianContractOp M f x + metricDirDeriv M c x := by
  have hJ : deformationMatrix (fun y ↦ f y + c) x = deformationMatrix f x := by
    rw [deformationMatrix_def, deformationMatrix_def, fderiv_add_const]
  simp only [riemannianContractOp_def, hJ, metricDirDeriv_add_dir, add_assoc]

@[simp]
theorem riemannianContractOp_const_metric (M₀ : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    riemannianContractOp (fun _ ↦ M₀) f x =
      (deformationMatrix f x)ᵀ * M₀ + M₀ * deformationMatrix f x := by
  rw [riemannianContractOp_def, metricDirDeriv_const, add_zero]

end RiemannianContractOp

end PaperLib.Matrix

/-! ### ODE Contraction, Periodicity, Global Exponential Stability, and Entrainment Predicates -/

namespace PaperLib.ODE

open PaperLib.Matrix
open _root_.ODE

section ContractionPredicates

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An autonomous vector field `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is **contracting**
with respect to Riemannian metric field `M` at rate `β > 0` if `f` and `M` are `C¹`, `M` is
uniformly positive definite, and `riemannianContractOp M f x ≤ -(β • M x)` for every `x`. -/
def IsContractionMetric (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (β : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
    ∀ x, riemannianContractOp M f x ≤ -(β • M x)

/-- Definitional unfolding of `PaperLib.ODE.IsContractionMetric`. -/
theorem isContractionMetric_def (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (β : ℝ) :
    IsContractionMetric f M β = (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧
      0 < β ∧ ∀ x, riemannianContractOp M f x ≤ -(β • M x)) := by rfl

@[grind =]
theorem isContractionMetric_iff {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ} :
    IsContractionMetric f M β ↔ ContDiff ℝ 1 f ∧ ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧
      0 < β ∧ ∀ x, riemannianContractOp M f x ≤ -(β • M x) := by exact Iff.rfl

/-- Lowering the contraction rate `β' ≤ β` preserves `PaperLib.ODE.IsContractionMetric`. -/
theorem IsContractionMetric.mono {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β β' : ℝ}
    (hf : IsContractionMetric f M β) (hβ' : 0 < β') (hle : β' ≤ β) :
    IsContractionMetric f M β' := by
  obtain ⟨hf1, hM1, hMpd, _, hcon⟩ := hf
  refine ⟨hf1, hM1, hMpd, hβ', fun x ↦ (hcon x).trans ?_⟩
  rw [Matrix.le_iff, sub_neg_eq_add, neg_add_eq_sub, ← sub_smul]
  exact (hMpd.posSemidef x).smul (sub_nonneg.mpr hle)

/-- The identity contraction benchmark: `f(x) = -x` is contracting with respect to the constant
identity metric `M(x) = 1` at rate `β = 2`. -/
theorem isContractionMetric_const_one_neg_id :
    IsContractionMetric (fun x : EuclideanSpace ℝ ι ↦ -x)
      (fun _ : EuclideanSpace ℝ ι ↦ (1 : Matrix ι ι ℝ)) 2 := by
  refine ⟨contDiff_id.neg, contDiff_const, isUniformlyPosDef_const Matrix.PosDef.one,
    by norm_num, fun x ↦ ?_⟩
  have hdef : Matrix.deformationMatrix (fun y : EuclideanSpace ℝ ι ↦ -y) x = -1 := by
    have hfun : (fun y : EuclideanSpace ℝ ι ↦ -y) =
        fun y ↦ (-1 : Matrix ι ι ℝ).toEuclideanLin y + 0 := by
      ext y i
      simp [Matrix.toEuclideanLin]
    rw [hfun, Matrix.deformationMatrix_affine]
  rw [riemannianContractOp_const_metric, hdef, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul]
  dsimp only
  rw [← two_smul ℝ (-1 : Matrix ι ι ℝ), smul_neg]

/-- A parameterized vector field `f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is
**uniformly contractive on `U : Set E_in`** with respect to `M` at rate `β > 0` if `M` is `C¹` and
uniformly positive definite, and each `f u` (`u ∈ U`) is `C¹` and satisfies
`riemannianContractOp M (f u) x ≤ -(β • M x)`. -/
def IsUniformlyContractiveOn {E_in : Type*}
    (f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (U : Set E_in)
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (β : ℝ) : Prop :=
  ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
    ∀ u ∈ U, ContDiff ℝ 1 (f u) ∧ ∀ x, riemannianContractOp M (f u) x ≤ -(β • M x)

/-- Definitional unfolding of `PaperLib.ODE.IsUniformlyContractiveOn`. -/
theorem isUniformlyContractiveOn_def {E_in : Type*}
    (f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (U : Set E_in)
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (β : ℝ) :
    IsUniformlyContractiveOn f U M β = (ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
      ∀ u ∈ U, ContDiff ℝ 1 (f u) ∧ ∀ x, riemannianContractOp M (f u) x ≤ -(β • M x)) := by rfl

@[grind =]
theorem isUniformlyContractiveOn_iff {E_in : Type*}
    {f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {U : Set E_in}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ} :
    IsUniformlyContractiveOn f U M β ↔ ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
      ∀ u ∈ U, ContDiff ℝ 1 (f u) ∧ ∀ x, riemannianContractOp M (f u) x ≤ -(β • M x) := by
  exact Iff.rfl

/-- Uniform contractivity on `U` yields `PaperLib.ODE.IsContractionMetric (f u) M β` for each
`u ∈ U`. -/
theorem IsUniformlyContractiveOn.isContractionMetric {E_in : Type*}
    {f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {U : Set E_in}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn f U M β) {u : E_in} (hu : u ∈ U) :
    IsContractionMetric (f u) M β :=
  ⟨(hf.2.2.2 u hu).1, hf.1, hf.2.1, hf.2.2.1, (hf.2.2.2 u hu).2⟩

/-- Restricting uniform contractivity from `U` to a subset `U' ⊆ U`. -/
theorem IsUniformlyContractiveOn.mono {E_in : Type*}
    {f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {U U' : Set E_in}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn f U M β) (hU : U' ⊆ U) :
    IsUniformlyContractiveOn f U' M β :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun u hu ↦ hf.2.2.2 u (hU hu)⟩

/-- A time-varying vector field `F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is **uniformly
contractive on `S : Set ℝ`** with respect to `M` at rate `β > 0` if `M` is `C¹` and uniformly
positive definite, and each slice `F t` (`t ∈ S`) is `C¹` and satisfies
`riemannianContractOp M (F t) x ≤ -(β • M x)`. -/
def IsTimeUniformlyContractiveOn
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (S : Set ℝ)
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (β : ℝ) : Prop :=
  ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
    ∀ t ∈ S, ContDiff ℝ 1 (F t) ∧ ∀ x, riemannianContractOp M (F t) x ≤ -(β • M x)

/-- Definitional unfolding of `PaperLib.ODE.IsTimeUniformlyContractiveOn`. -/
theorem isTimeUniformlyContractiveOn_def
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (S : Set ℝ)
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (β : ℝ) :
    IsTimeUniformlyContractiveOn F S M β = (ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
      ∀ t ∈ S, ContDiff ℝ 1 (F t) ∧ ∀ x, riemannianContractOp M (F t) x ≤ -(β • M x)) := by
  rfl

@[grind =]
theorem isTimeUniformlyContractiveOn_iff
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : Set ℝ}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ} :
    IsTimeUniformlyContractiveOn F S M β ↔ ContDiff ℝ 1 M ∧ IsUniformlyPosDef M ∧ 0 < β ∧
      ∀ t ∈ S, ContDiff ℝ 1 (F t) ∧ ∀ x, riemannianContractOp M (F t) x ≤ -(β • M x) := by
  exact Iff.rfl

/-- Time-uniform contractivity on `S` yields `PaperLib.ODE.IsContractionMetric (F t) M β` at each
`t ∈ S`. -/
theorem IsTimeUniformlyContractiveOn.isContractionMetric
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : Set ℝ}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hF : IsTimeUniformlyContractiveOn F S M β) {t : ℝ} (ht : t ∈ S) :
    IsContractionMetric (F t) M β :=
  ⟨(hF.2.2.2 t ht).1, hF.1, hF.2.1, hF.2.2.1, (hF.2.2.2 t ht).2⟩

/-- Feeding an input trajectory `u : ℝ → E_in` taking values in `U` on `S` into a uniformly
contractive system produces a time-uniformly contractive system on `S`. -/
theorem IsUniformlyContractiveOn.comp_input {E_in : Type*}
    {f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {U : Set E_in}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn f U M β) {u : ℝ → E_in} {S : Set ℝ}
    (hu : ∀ t ∈ S, u t ∈ U) :
    IsTimeUniformlyContractiveOn (fun t x ↦ f (u t) x) S M β :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun t ht ↦ hf.2.2.2 (u t) (hu t ht)⟩

end ContractionPredicates

section PeriodicityAndStability

/-- A curve `v : ℝ → E` is **periodic from zero with period `T`** if `0 < T` and
`v (t + T) = v t` for all `t ≥ 0`. -/
def PeriodicFromZero {E : Type*} (T : ℝ) (v : ℝ → E) : Prop :=
  0 < T ∧ ∀ t : ℝ, 0 ≤ t → v (t + T) = v t

/-- Definitional unfolding of `PaperLib.ODE.PeriodicFromZero`. -/
theorem periodicFromZero_def {E : Type*} (T : ℝ) (v : ℝ → E) :
    PeriodicFromZero T v = (0 < T ∧ ∀ t : ℝ, 0 ≤ t → v (t + T) = v t) := by rfl

@[grind =]
theorem periodicFromZero_iff {E : Type*} {T : ℝ} {v : ℝ → E} :
    PeriodicFromZero T v ↔ 0 < T ∧ ∀ t : ℝ, 0 ≤ t → v (t + T) = v t := by exact Iff.rfl

/-- A globally `T`-periodic function with `0 < T` satisfies `PaperLib.ODE.PeriodicFromZero T v`.
-/
theorem PeriodicFromZero.of_periodic {E : Type*} {T : ℝ} {v : ℝ → E}
    (hT : 0 < T) (hv : Function.Periodic v T) : PeriodicFromZero T v :=
  ⟨hT, fun t _ ↦ hv t⟩

/-- Iterated period shift `v (t + n * T) = v t` for `t ≥ 0` and `n : ℕ`. -/
theorem PeriodicFromZero.nat_mul {E : Type*} {T : ℝ} {v : ℝ → E}
    (hv : PeriodicFromZero T v) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    v (t + (n : ℝ) * T) = v t := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc,
      hv.2 _ (add_nonneg ht (mul_nonneg (Nat.cast_nonneg k) hv.1.le)), ih]

/-- A nonautonomous vector field `f : ℝ → E → E` is **globally exponentially stable (GES)** at
the origin if `f t 0 = 0` for all `t` and there exists `lam > 0` such that every forward solution
`x` on `[t₀, ∞)` satisfies `‖x t‖ ≤ Real.exp (-lam * (t - t₀)) * ‖x t₀‖` for `t₀ ≤ t`. -/
def IsGloballyExpStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) : Prop :=
  (∀ t, f t 0 = 0) ∧ ∃ lam > 0, ∀ (t₀ : ℝ) (x : ℝ → E),
    IsNonautODESolOn f x (Set.Ici t₀) → ∀ t, t₀ ≤ t →
      ‖x t‖ ≤ Real.exp (-lam * (t - t₀)) * ‖x t₀‖

/-- Definitional unfolding of `PaperLib.ODE.IsGloballyExpStable`. -/
theorem isGloballyExpStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) :
    IsGloballyExpStable f = ((∀ t, f t 0 = 0) ∧ ∃ lam > 0, ∀ (t₀ : ℝ) (x : ℝ → E),
      IsNonautODESolOn f x (Set.Ici t₀) → ∀ t, t₀ ≤ t →
        ‖x t‖ ≤ Real.exp (-lam * (t - t₀)) * ‖x t₀‖) := by rfl

@[grind =]
theorem isGloballyExpStable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} :
    IsGloballyExpStable f ↔ (∀ t, f t 0 = 0) ∧ ∃ lam > 0, ∀ (t₀ : ℝ) (x : ℝ → E),
      IsNonautODESolOn f x (Set.Ici t₀) → ∀ t, t₀ ≤ t →
        ‖x t‖ ≤ Real.exp (-lam * (t - t₀)) * ‖x t₀‖ := by exact Iff.rfl

/-- An input-driven system `x' = f x u` **entrains to periodic inputs** in `Admissible` if for
every `u ∈ Admissible` with `PeriodicFromZero T u`, the forced ODE admits a `T`-periodic
solution `γ` on `[0, ∞)`, unique on `[0, ∞)` among `T`-periodic solutions, to which every forward
solution `x` on `[0, ∞)` converges asymptotically as `t → ∞`. -/
def EntrainsToPeriodicInputs {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (Admissible : Set (ℝ → U)) : Prop :=
  ∀ (T : ℝ) (u : ℝ → U), PeriodicFromZero T u → u ∈ Admissible →
    ∃ γ : ℝ → E, PeriodicFromZero T γ ∧
      IsNonautODESolOn (fun t x ↦ f x (u t)) γ (Set.Ici 0) ∧
      (∀ γ' : ℝ → E, PeriodicFromZero T γ' →
        IsNonautODESolOn (fun t x ↦ f x (u t)) γ' (Set.Ici 0) →
        Set.EqOn γ' γ (Set.Ici 0)) ∧
      ∀ (x : ℝ → E), IsNonautODESolOn (fun t y ↦ f y (u t)) x (Set.Ici 0) →
        Filter.Tendsto (fun t ↦ ‖x t - γ t‖) Filter.atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.ODE.EntrainsToPeriodicInputs`. -/
theorem entrainsToPeriodicInputs_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (Admissible : Set (ℝ → U)) :
    EntrainsToPeriodicInputs f Admissible =
      (∀ (T : ℝ) (u : ℝ → U), PeriodicFromZero T u → u ∈ Admissible →
        ∃ γ : ℝ → E, PeriodicFromZero T γ ∧
          IsNonautODESolOn (fun t x ↦ f x (u t)) γ (Set.Ici 0) ∧
          (∀ γ' : ℝ → E, PeriodicFromZero T γ' →
            IsNonautODESolOn (fun t x ↦ f x (u t)) γ' (Set.Ici 0) →
            Set.EqOn γ' γ (Set.Ici 0)) ∧
          ∀ (x : ℝ → E), IsNonautODESolOn (fun t y ↦ f y (u t)) x (Set.Ici 0) →
            Filter.Tendsto (fun t ↦ ‖x t - γ t‖) Filter.atTop (nhds 0)) := by rfl

@[grind =]
theorem entrainsToPeriodicInputs_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {Admissible : Set (ℝ → U)} :
    EntrainsToPeriodicInputs f Admissible ↔
      ∀ (T : ℝ) (u : ℝ → U), PeriodicFromZero T u → u ∈ Admissible →
        ∃ γ : ℝ → E, PeriodicFromZero T γ ∧
          IsNonautODESolOn (fun t x ↦ f x (u t)) γ (Set.Ici 0) ∧
          (∀ γ' : ℝ → E, PeriodicFromZero T γ' →
            IsNonautODESolOn (fun t x ↦ f x (u t)) γ' (Set.Ici 0) →
            Set.EqOn γ' γ (Set.Ici 0)) ∧
          ∀ (x : ℝ → E), IsNonautODESolOn (fun t y ↦ f y (u t)) x (Set.Ici 0) →
            Filter.Tendsto (fun t ↦ ‖x t - γ t‖) Filter.atTop (nhds 0) := by exact Iff.rfl

/-- The autonomous damped linear vector field `x' = -x` is globally exponentially stable on any
real normed space. -/
theorem isGloballyExpStable_neg_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsGloballyExpStable (fun (_ : ℝ) (x : E) ↦ -x) := by
  refine ⟨fun _ ↦ neg_zero, 1, zero_lt_one, fun t₀ x hx t ht ↦ ?_⟩
  let g : ℝ → E := fun s ↦ Real.exp (s - t₀) • x s
  have hg_deriv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt g 0 (Set.Ici t₀) s := fun s hs ↦ by
    have hexp :
        HasDerivWithinAt (fun r ↦ Real.exp (r - t₀)) (Real.exp (s - t₀)) (Set.Ici t₀) s :=
      (((hasDerivAt_id' s).sub_const t₀).exp).hasDerivWithinAt.congr_deriv (mul_one _)
    have hsmul := hexp.smul (hx s hs)
    convert hsmul using 1
    simp
  have hdiff : ‖g t - g t₀‖ ≤ 0 * ‖t - t₀‖ :=
    (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun _ _ ↦ by simp) le_rfl ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
  have hxt : x t = Real.exp (-(t - t₀)) • x t₀ := by
    have hinv := congrArg (fun v : E ↦ Real.exp (-(t - t₀)) • v) hdiff
    simp only [g, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_self]
      at hinv
    exact hinv
  rw [hxt, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

/-- Restricting entrainment from an admissible class `Admissible` to a subclass
`Admissible' ⊆ Admissible`. -/
theorem EntrainsToPeriodicInputs.mono {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {Admissible Admissible' : Set (ℝ → U)}
    (hf : EntrainsToPeriodicInputs f Admissible) (hsub : Admissible' ⊆ Admissible) :
    EntrainsToPeriodicInputs f Admissible' :=
  fun T u hper hu ↦ hf T u hper (hsub hu)

private lemma sub_eq_exp_smul_of_neg_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {u x y : ℝ → E}
    (hx : IsNonautODESolOn (fun t z ↦ -(c • z) + u t) x (Set.Ici 0))
    (hy : IsNonautODESolOn (fun t z ↦ -(c • z) + u t) y (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    x t - y t = Real.exp (-c * t) • (x 0 - y 0) := by
  let h : ℝ → E := fun s ↦ Real.exp (c * s) • (x s - y s)
  have hh_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt h 0 (Set.Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) (Set.Ici 0) s :=
      (((hasDerivAt_id' s).const_mul c).exp).hasDerivWithinAt.congr_deriv (by ring)
    have hxy : HasDerivWithinAt (fun r ↦ x r - y r) (-(c • (x s - y s))) (Set.Ici 0) s := by
      convert (hx s hs).sub (hy s hs) using 1
      rw [smul_sub]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      abel
    convert hexp.smul hxy using 1
    rw [smul_neg, smul_smul, neg_add_cancel]
  have hdiff : ‖h t - h 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hh_deriv
      (fun _ _ ↦ by simp) le_rfl ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
  have hinv := congrArg (fun v : E ↦ Real.exp (-c * t) • v) hdiff
  simp only [h, smul_smul, ← Real.exp_add, mul_zero, Real.exp_zero, one_smul] at hinv
  simpa [neg_mul, neg_add_cancel] using hinv

/-- Every exponentially damped forced linear system `x' = -(c • x) + u(t)` (`c > 0`) on a real
Banach space `E` entrains to all periodic inputs that are continuous on `[0, ∞)`. -/
theorem entrainsToPeriodicInputs_neg_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 < c) :
    EntrainsToPeriodicInputs (fun (x u : E) ↦ -(c • x) + u)
      {u : ℝ → E | ContinuousOn u (Set.Ici 0)} := by
  intro T u hu_per hu_cont
  have hT : 0 < T := hu_per.1
  have hcT : 0 < c * T := mul_pos hc hT
  let g : ℝ → E := fun s ↦ Real.exp (c * s) • u s
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).smul hu_cont
  have hg_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b ha hb
    refine (hg_cont.mono ?_).intervalIntegrable
    intro s hs
    exact (le_min ha hb).trans hs.1
  let I : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let γ₀ : E := (Real.exp (c * T) - 1)⁻¹ • I T
  let γ : ℝ → E := fun t ↦ Real.exp (-c * t) • (γ₀ + I t)
  have hγ_per : PeriodicFromZero T γ := by
    refine ⟨hT, fun t ht ↦ ?_⟩
    have hshift : ∫ s in T..(t + T), g s = Real.exp (c * T) • I t := by
      have hcomp := intervalIntegral.integral_comp_add_right g T (a := (0 : ℝ)) (b := t)
      rw [zero_add] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := by
        rw [Set.uIcc_of_le ht] at hs
        exact hs.1
      simp only [g, hu_per.2 s hs0, smul_smul, ← Real.exp_add]
      congr 2
      ring
    have hIadd : I (t + T) = I T + Real.exp (c * T) • I t := by
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 T le_rfl hT.le) (hg_int T (t + T) hT.le (by linarith)), hshift]
    have hden : Real.exp (c * T) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hcT))
    have hγ₀_add : γ₀ + I T = Real.exp (c * T) • γ₀ := by
      calc
        γ₀ + I T = ((Real.exp (c * T) - 1)⁻¹ + 1) • I T := by rw [add_smul, one_smul]
        _ = (Real.exp (c * T) * (Real.exp (c * T) - 1)⁻¹) • I T := by
          congr 1
          field_simp [hden]
          ring
        _ = Real.exp (c * T) • γ₀ := by rw [smul_smul]
    dsimp only [γ]
    rw [hIadd, ← add_assoc, hγ₀_add, ← smul_add, smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hγ_sol : IsNonautODESolOn (fun t x ↦ -(c • x) + u t) γ (Set.Ici 0) := by
    intro t ht
    have hI_deriv : HasDerivWithinAt I (g t) (Set.Ici 0) t := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · exact intervalIntegral.integral_hasDerivWithinAt_right (hg_int 0 0 le_rfl le_rfl)
          ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi 0)
          ((hg_cont 0 ht).mono Ioi_subset_Ici_self)
      · exact (intervalIntegral.integral_hasDerivAt_right (hg_int 0 t le_rfl ht)
          ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t hpos)
          (hg_cont.continuousAt (Ici_mem_nhds hpos))).hasDerivWithinAt
    have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (-c * s))
        (Real.exp (-c * t) * (-c)) (Set.Ici 0) t :=
      (((hasDerivAt_id' t).const_mul (-c)).exp).hasDerivWithinAt.congr_deriv (by ring)
    have hprod := hexp_deriv.smul (hI_deriv.const_add γ₀)
    convert hprod using 1
    dsimp only [γ, g]
    rw [smul_smul, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul,
      mul_comm (Real.exp (-(c * t))) (-c), neg_mul, neg_smul, add_comm]
  refine ⟨γ, hγ_per, hγ_sol, ?_, ?_⟩
  · intro γ' hγ'_per hγ'_sol t ht
    have hT_eq := sub_eq_exp_smul_of_neg_smul_add hγ'_sol hγ_sol hT.le
    have hγ'T : γ' T = γ' 0 := by simpa using hγ'_per.2 0 le_rfl
    have hγT : γ T = γ 0 := by simpa using hγ_per.2 0 le_rfl
    rw [hγ'T, hγT] at hT_eq
    have hzero_smul : (1 - Real.exp (-c * T)) • (γ' 0 - γ 0) = 0 := by
      rw [sub_smul, one_smul, ← hT_eq, sub_self]
    have hcoeff : 1 - Real.exp (-c * T) ≠ 0 := by
      have hlt : Real.exp (-c * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h0 : γ' 0 - γ 0 = 0 := (smul_eq_zero.mp hzero_smul).resolve_left hcoeff
    have ht_eq := sub_eq_exp_smul_of_neg_smul_add hγ'_sol hγ_sol ht
    rw [h0, smul_zero, sub_eq_zero] at ht_eq
    exact ht_eq
  · intro x hx
    have hev : (fun t ↦ ‖x t - γ t‖) =ᶠ[Filter.atTop]
        fun t ↦ Real.exp (-c * t) * ‖x 0 - γ 0‖ := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [sub_eq_exp_smul_of_neg_smul_add hx hγ_sol ht, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlim : Filter.Tendsto (fun t ↦ Real.exp (-c * t) * ‖x 0 - γ 0‖) Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun t ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id)
      simpa using hexp.mul_const ‖x 0 - γ 0‖
    exact hlim.congr' hev.symm

/-- The unit-damped forced linear system `x' = -x + u(t)` on a real Banach space `E` entrains to
all periodic inputs continuous on `[0, ∞)`. -/
theorem entrainsToPeriodicInputs_neg_id_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    EntrainsToPeriodicInputs (fun (x u : E) ↦ -x + u)
      {u : ℝ → E | ContinuousOn u (Set.Ici 0)} := by
  simpa using entrainsToPeriodicInputs_neg_smul_add (E := E) zero_lt_one

end PeriodicityAndStability

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open scoped InnerProductSpace MatrixOrder

/-- Positive contraction witness on `EuclideanSpace ℝ (Fin 2)`: `f(x) = -x` is contracting with
respect to the constant identity metric `1` at rate `2`. -/
theorem isContractionMetric_neg_id_fin_two :
    IsContractionMetric (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 :=
  isContractionMetric_const_one_neg_id

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: `f(x) = x` cannot be contracting with
respect to any metric field `M` and any rate `β`. -/
theorem not_isContractionMetric_id_fin_two
    (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    ¬ IsContractionMetric (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) M β := by
  rintro ⟨_, _, hMpd, hβ, hcon⟩
  have hsymm : (M 0).IsSymm := hMpd.isSymm 0
  have hcon0 := hcon 0
  have hid : Matrix.deformationMatrix (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 =
      1 := Matrix.deformationMatrix_id 0
  rw [riemannianContractOp_def, hid, id_eq, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, metricDirDeriv_zero_dir, add_zero, ← two_smul ℝ (M 0)] at hcon0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rcases hMpd with ⟨_, a, ha, hquad⟩
  have hpos_q : 0 < ⟪e₀, (M 0).toEuclideanLin e₀⟫_ℝ := by
    have hq := hquad 0 e₀
    rw [he₀, one_pow, mul_one] at hq
    exact ha.trans_le hq
  have hneg_q := (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (Matrix.isHermitian_iff_isSymm.mpr (hsymm.smul (2 : ℝ)))
    (Matrix.isHermitian_iff_isSymm.mpr (hsymm.smul (-β)))).mp
    (by simpa only [neg_smul] using hcon0) e₀
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right] at hneg_q
  nlinarith

/-- Positive global exponential stability witness on `EuclideanSpace ℝ (Fin 2)`: `x' = -x` is
globally exponentially stable. -/
theorem isGloballyExpStable_neg_id_fin_two :
    IsGloballyExpStable (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ -x) :=
  isGloballyExpStable_neg_id

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: `x' = x` is not globally exponentially
stable. -/
theorem not_isGloballyExpStable_id_fin_two :
    ¬ IsGloballyExpStable (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x) := by
  rintro ⟨_, lam, hlam, hbound⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp t • e₀
  have hx_sol : IsNonautODESolOn (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) ↦ y) x (Set.Ici 0) :=
    fun t _ ↦ ((Real.hasDerivAt_exp t).smul_const e₀).hasDerivWithinAt
  have h1 := hbound 0 x hx_sol 1 zero_le_one
  simp only [x, sub_zero, mul_one, Real.exp_zero, one_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one] at h1
  have hlt : Real.exp (-lam) < Real.exp 1 := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the expanding system `x' = x + u(t)` does
not entrain to continuous periodic inputs on `[0, ∞)`. -/
theorem not_entrainsToPeriodicInputs_id_add_fin_two :
    ¬ EntrainsToPeriodicInputs (fun (x u : EuclideanSpace ℝ (Fin 2)) ↦ x + u)
      {u : ℝ → EuclideanSpace ℝ (Fin 2) | ContinuousOn u (Set.Ici 0)} := by
  intro hent
  obtain ⟨γ, _, _, _, hconv⟩ := hent 1 (fun _ ↦ 0) ⟨zero_lt_one, fun _ _ ↦ rfl⟩ continuousOn_const
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp t • e₀
  have hx₁ : IsNonautODESolOn (fun _ (y : EuclideanSpace ℝ (Fin 2)) ↦ y + 0) x₁ (Set.Ici 0) :=
    fun t _ ↦ by
      simpa [x₁] using
        (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2)))
  have hx₂ : IsNonautODESolOn (fun _ (y : EuclideanSpace ℝ (Fin 2)) ↦ y + 0) x₂ (Set.Ici 0) :=
    fun t _ ↦ by simpa [x₂] using ((Real.hasDerivAt_exp t).smul_const e₀).hasDerivWithinAt
  have hsum : Filter.Tendsto (fun t ↦ ‖x₂ t - γ t‖ + ‖x₁ t - γ t‖) Filter.atTop (nhds 0) := by
    simpa using (hconv x₂ hx₂).add (hconv x₁ hx₁)
  have hev_lt : ∀ᶠ t in Filter.atTop, ‖x₂ t - γ t‖ + ‖x₁ t - γ t‖ < 1 :=
    hsum.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨t, ht0, hlt⟩ := (Filter.eventually_ge_atTop (0 : ℝ) |>.and hev_lt).exists
  have hnorm_x₂ : 1 ≤ ‖x₂ t‖ := by
    simp only [x₂, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one]
    exact Real.one_le_exp ht0
  have htri : ‖x₂ t‖ ≤ ‖x₂ t - γ t‖ + ‖x₁ t - γ t‖ := by
    simpa [x₁] using norm_sub_le (x₂ t - γ t) (x₁ t - γ t)
  linarith

end Witnesses

end PaperLib.ODE
