/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Variational.Hemivariational.ContactElasticity

/-!
# Smallest Positive Variational Eigenvalues and Contact Steklov Bounds

Proves the reciprocal correspondence between the smallest positive variational eigenvalue
`lam₁ = ‖hB.formSolutionOperator J‖⁻¹` and the sharp Rayleigh--Poincaré `(A4)` trace bound
`‖J v‖ ≤ c_Γ ‖v‖` (`c_Γ ≥ √(1 / lam₁)`), specializes it to the tangential (`λ₁`) and normal
(`λ₂`) contact Steklov eigenvalue problems on bounded Lipschitz domains, and furnishes general
parametric planar plane-stress / plane-strain isotropic Hooke--Lamé constitutive laws and an exact
eigenvalue sharpness witness.

## Main definitions

* `PaperLib.Variational.Hemivariational.diagScale2L`: diagonal linear operator
  `(v₀, v₁) ↦ (2 v₀, v₁)` on `ℝ²` witnessing sharp attainment of the smallest positive variational
  eigenvalue.

## Main results

* `PaperLib.Variational.Hemivariational.exists_least_variational_eigenvalue`,
  `PaperLib.Variational.Hemivariational.isCoercive_innerSL_real`,
  `PaperLib.Variational.Hemivariational.exists_least_inner_eigenvalue_and_norm_bound`: smallest
  positive variational eigenvalue `lam₁ = ‖hB.formSolutionOperator J‖⁻¹` and sharp `(A4)` bound
  `‖J v‖ ≤ c_Γ ‖v‖`.
* `PaperLib.Variational.Hemivariational.bilateral_tangential_eigenvalue_and_trace_bound`: smallest
  positive tangential Steklov eigenvalue `λ₁` on `BilateralStrainSpace` (`V₁`) and `(A4)` bound for
  `γ_{j_τ}`.
* `PaperLib.Variational.Hemivariational.clamped_normal_eigenvalue_and_trace_bound`: smallest
  positive normal Steklov eigenvalue `λ₂` on `ClampedStrainSpace` (`V`) and `(A4)` bound for
  `γ_{j_ν}`.
* `PaperLib.Variational.Hemivariational.isElasticityTensor_planeStress`,
  `PaperLib.Variational.Hemivariational.isElasticityTensor_planeStrain`: parametric planar
  plane-stress / plane-strain constitutive laws.

## References

* W. Han and M. Sofonea, *Numerical analysis of hemivariational inequalities in contact mechanics*,
  Acta Numerica 28 (2019), 175–286, DOI `10.1017/s0962492919000023`.
* W. Han, M. Sofonea, and M. Barboteu, *Numerical Analysis of Elliptic Hemivariational
  Inequalities*, SIAM J. Numer. Anal. 55 (2017), no. 2, 640–663, DOI `10.1137/16m1072085`.
* I. R. Ionescu and M. Sofonea, *Functional and Numerical Methods in Viscoplasticity*,
  Oxford University Press, 1993, ISBN `9780198535904`.
* G. Duvaut and J. L. Lions, *Inequalities in Mechanics and Physics*, Springer, 1976,
  ISBN `9783642661679`.
-/

public section

noncomputable section

namespace PaperLib.Variational.Hemivariational

open MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped InnerProductSpace

/-! ### Section 1: Smallest Positive Variational Eigenvalue and Sharp `(A4)` Trace Bound -/

section VariationalEigenvalues

/-- **Smallest positive variational eigenvalue and sharp Rayleigh--Poincaré bound**:
for any complete real Hilbert space `V`, symmetric coercive continuous bilinear form
`B : V →L[ℝ] V →L[ℝ] ℝ`, real inner-product space `H`, and nonzero compact linear operator
`J : V →L[ℝ] H`, setting `lam₁ := ‖hB.formSolutionOperator J‖⁻¹` yields:
1. `0 < lam₁`,
2. `lam₁` is attained by a nonzero variational eigenfunction `u ∈ V` solving
   `B u v = lam₁ * ⟪J u, J v⟫_ℝ` for all `v ∈ V`,
3. `lam₁` is the smallest variational eigenvalue (`lam₁ ≤ μ` for every eigenvalue `μ`), and
4. `‖J v‖² ≤ (1 / lam₁) * B v v` for every `v ∈ V`. -/
theorem exists_least_variational_eigenvalue
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hsymm : ∀ u v : V, B u v = B v u)
    {J : V →L[ℝ] H} (hJ_comp : IsCompactOperator J) (hJ_ne : J ≠ 0) :
    let lam₁ : ℝ := ‖hB.formSolutionOperator J‖⁻¹
    0 < lam₁ ∧
      (∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = lam₁ * ⟪J u, J v⟫_ℝ) ∧
      (∀ μ : ℝ, (∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = μ * ⟪J u, J v⟫_ℝ) → lam₁ ≤ μ) ∧
      (∀ v : V, ‖J v‖ ^ 2 ≤ (1 / lam₁) * B v v) := by
  let S := hB.formSolutionOperator J
  have hS_ne : S ≠ 0 := hB.formSolutionOperator_ne_zero hJ_ne
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
  have hlam₁_pos : 0 < ‖S‖⁻¹ := inv_pos.mpr hS_pos
  refine ⟨hlam₁_pos, hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ_comp hsymm hJ_ne,
    ?_, ?_⟩
  · rintro μ ⟨u, hu, heq⟩
    have hμ_pos : 0 < μ := hB.pos_of_forall_apply_eq_smul_inner J hu heq
    have hev := hB.hasEigenvector_formSolutionOperator J hu heq
    have hSw : S (μ • J u) = μ⁻¹ • (μ • J u) :=
      Module.End.mem_eigenspace_iff.mp hev.1
    have hw_pos : 0 < ‖μ • J u‖ := norm_pos_iff.mpr hev.2
    have hnorm_Sw : μ⁻¹ * ‖μ • J u‖ ≤ ‖S‖ * ‖μ • J u‖ := by
      calc μ⁻¹ * ‖μ • J u‖
          = ‖μ⁻¹ • (μ • J u)‖ := by
              rw [norm_smul μ⁻¹ (μ • J u), Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
        _ = ‖S (μ • J u)‖ := by rw [← hSw]
        _ ≤ ‖S‖ * ‖μ • J u‖ := S.le_opNorm (μ • J u)
    have hinv_le : μ⁻¹ ≤ ‖S‖ := le_of_mul_le_mul_right hnorm_Sw hw_pos
    exact (inv_le_comm₀ hS_pos hμ_pos).mpr hinv_le
  · intro v
    have h1div : (1 : ℝ) / ‖S‖⁻¹ = ‖S‖ := by rw [one_div, inv_inv]
    rw [h1div]
    have hCS : ∀ x y : V, (B x y) ^ 2 ≤ B x x * B y y := fun x y ↦ by
      rcases eq_or_lt_of_le (hB.apply_self_nonneg y) with hy0 | hy_pos
      · have hy_zero : y = 0 := by
          by_contra hy_ne
          obtain ⟨c, hc, hcle⟩ := hB
          have hpos : 0 < B y y :=
            (mul_pos (mul_pos hc (norm_pos_iff.mpr hy_ne)) (norm_pos_iff.mpr hy_ne)).trans_le
              (hcle y)
          exact hpos.ne' hy0.symm
        subst hy_zero; simp
      · have hquad (t : ℝ) : 0 ≤ B (x - t • y) (x - t • y) := hB.apply_self_nonneg _
        have hexp (t : ℝ) : B (x - t • y) (x - t • y) =
            B x x - 2 * t * B x y + t ^ 2 * B y y := by
          simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
          rw [hsymm y x]
          ring
        have hopt := hquad (B x y / B y y)
        rw [hexp] at hopt
        have hmul := mul_le_mul_of_nonneg_right hopt hy_pos.le
        field_simp [hy_pos.ne'] at hmul
        linarith
    let u := hB.formSolutionMap J (J v)
    have hJv : ‖J v‖ ^ 2 = B u v := by
      rw [← real_inner_self_eq_norm_sq, ← hB.apply_formSolutionMap J (J v) v]
    have hBuu : B u u ≤ ‖S‖ * ‖J v‖ ^ 2 := by
      calc B u u = ⟪J v, S (J v)⟫_ℝ := (hB.inner_formSolutionOperator_self J (J v)).symm
        _ ≤ |⟪J v, S (J v)⟫_ℝ| := le_abs_self _
        _ ≤ ‖J v‖ * ‖S (J v)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖J v‖ * (‖S‖ * ‖J v‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm (J v)) (norm_nonneg _)
        _ = ‖S‖ * ‖J v‖ ^ 2 := by ring
    have hsq : (‖J v‖ ^ 2) ^ 2 ≤ (‖S‖ * ‖J v‖ ^ 2) * B v v := by
      calc (‖J v‖ ^ 2) ^ 2 = (B u v) ^ 2 := by rw [hJv]
        _ ≤ B u u * B v v := hCS u v
        _ ≤ (‖S‖ * ‖J v‖ ^ 2) * B v v :=
            mul_le_mul_of_nonneg_right hBuu (hB.apply_self_nonneg v)
    rcases eq_or_lt_of_le (sq_nonneg ‖J v‖) with h0 | hpos
    · rw [← h0]; exact mul_nonneg hS_pos.le (hB.apply_self_nonneg v)
    · have hcancel : ‖J v‖ ^ 2 * ‖J v‖ ^ 2 ≤ (‖S‖ * B v v) * ‖J v‖ ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_right hcancel hpos

/-- Coercivity of the canonical Hilbert inner-product form `innerSL ℝ` with constant `1`. -/
theorem isCoercive_innerSL_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsCoercive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩

/-- **Sharp `(A4)` norm bound for compact operators on Hilbert spaces (`B = innerSL ℝ`)**:
for any complete real Hilbert space `V`, inner-product space `H`, and nonzero compact operator
`J : V →L[ℝ] H`, setting `lam₁ := ‖isCoercive_innerSL_real.formSolutionOperator J‖⁻¹` gives the
smallest positive eigenvalue of `⟪u, v⟫_V = lam₁ ⟪J u, J v⟫_H`, and for every `c_Γ ≥ √(1 / lam₁)`
one has `‖J v‖ ≤ c_Γ * ‖v‖` for all `v ∈ V`! -/
theorem exists_least_inner_eigenvalue_and_norm_bound
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : V →L[ℝ] H} (hJ_comp : IsCompactOperator J) (hJ_ne : J ≠ 0) :
    let lam₁ : ℝ := ‖(isCoercive_innerSL_real (V := V)).formSolutionOperator J‖⁻¹
    0 < lam₁ ∧
      (∃ u : V, u ≠ 0 ∧ ∀ v : V, ⟪u, v⟫_ℝ = lam₁ * ⟪J u, J v⟫_ℝ) ∧
      (∀ μ : ℝ, (∃ u : V, u ≠ 0 ∧ ∀ v : V, ⟪u, v⟫_ℝ = μ * ⟪J u, J v⟫_ℝ) → lam₁ ≤ μ) ∧
      (∀ c_Γ : ℝ, Real.sqrt (1 / lam₁) ≤ c_Γ → ∀ v : V, ‖J v‖ ≤ c_Γ * ‖v‖) := by
  have hsymm : ∀ u v : V, (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) u v = innerSL ℝ v u :=
    fun u v ↦ real_inner_comm v u
  obtain ⟨hpos, ⟨u, hu_ne, hu_eq⟩, hleast, hbound⟩ :=
    exists_least_variational_eigenvalue (isCoercive_innerSL_real (V := V)) hsymm hJ_comp hJ_ne
  refine ⟨hpos, ⟨u, hu_ne, fun v ↦ ?_⟩, fun μ ⟨w, hw_ne, hw_eq⟩ ↦ ?_, fun c_Γ hc v ↦ ?_⟩
  · have h := hu_eq v
    rwa [innerSL_apply_apply] at h
  · exact hleast μ ⟨w, hw_ne, fun v ↦ by
      rw [innerSL_apply_apply]; exact hw_eq v⟩
  · have hc_nn : 0 ≤ c_Γ := (Real.sqrt_nonneg _).trans hc
    have hsq_le : ‖J v‖ ^ 2 ≤ (c_Γ * ‖v‖) ^ 2 := by
      have hv : ‖J v‖ ^ 2 ≤
          (1 / ‖(isCoercive_innerSL_real (V := V)).formSolutionOperator J‖⁻¹) * ‖v‖ ^ 2 := by
        have h0 := hbound v
        rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h0
      have hc2 : 1 / ‖(isCoercive_innerSL_real (V := V)).formSolutionOperator J‖⁻¹ ≤ c_Γ ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
        rwa [Real.sq_sqrt (div_nonneg zero_le_one hpos.le)] at h1
      calc ‖J v‖ ^ 2
          ≤ (1 / ‖(isCoercive_innerSL_real (V := V)).formSolutionOperator J‖⁻¹) * ‖v‖ ^ 2 := hv
        _ ≤ c_Γ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
        _ = (c_Γ * ‖v‖) ^ 2 := (mul_pow _ _ 2).symm
    exact le_of_sq_le_sq hsq_le (mul_nonneg hc_nn (norm_nonneg v))

section ContactEigenvalueSpecializations

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {ΓD ΓC : Set (EuclideanSpace ℝ (Fin d))}
  (hΓD_meas : MeasurableSet ΓD)
  (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)

/-- **Smallest positive tangential Steklov eigenvalue `lam₁` on `BilateralStrainSpace` (`V₁`) and
sharp `(A4)` tangential trace bound**:
assuming `bilateralTangentialTraceL ≠ 0`, there exists a smallest positive eigenvalue `lam₁ > 0` of
`∫_Ω ε(u) : ε(v) dx = lam₁ ∫_{Γ_C} u_τ · v_τ ds` (`v ∈ V₁`), and `(A4)` holds for every
`c_Γ ≥ √(1 / lam₁)`. -/
theorem bilateral_tangential_eigenvalue_and_trace_bound
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (hne : bilateralTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le ≠ 0) :
    let V₁ := BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le
    let γτ := bilateralTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le
    let lam₁ : ℝ := ‖(isCoercive_innerSL_real (V := V₁)).formSolutionOperator γτ‖⁻¹
    0 < lam₁ ∧
      (∃ u : V₁, u ≠ 0 ∧ ∀ v : V₁, ⟪u, v⟫_ℝ = lam₁ * ⟪γτ u, γτ v⟫_ℝ) ∧
      (∀ μ : ℝ, (∃ u : V₁, u ≠ 0 ∧ ∀ v : V₁, ⟪u, v⟫_ℝ = μ * ⟪γτ u, γτ v⟫_ℝ) → lam₁ ≤ μ) ∧
      (∀ c_Γ : ℝ, Real.sqrt (1 / lam₁) ≤ c_Γ → ∀ v : V₁, ‖γτ v‖ ≤ c_Γ * ‖v‖) :=
  exists_least_inner_eigenvalue_and_norm_bound
    (isCompactOperator_bilateralTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
      hν_meas hν_le)
    hne

/-- **Smallest positive normal Steklov eigenvalue `lam₂` on `ClampedStrainSpace` (`V`) and sharp
`(A4)` normal trace bound**:
assuming `clampedNormalTraceFin1L ≠ 0`, there exists a smallest positive eigenvalue `lam₂ > 0` of
`∫_Ω ε(u) : ε(v) dx = lam₂ ∫_{Γ_C} u_ν · v_ν ds` (`v ∈ V`), and `(A4)` holds for every
`c_Γ ≥ √(1 / lam₂)` both for `clampedNormalTraceFin1L` and for scalar `clampedNormalTraceL`. -/
theorem clamped_normal_eigenvalue_and_trace_bound
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (hne : clampedNormalTraceFin1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le ≠ 0) :
    let V := ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
    let γν₁ := clampedNormalTraceFin1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le
    let γν := clampedNormalTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le
    let lam₂ : ℝ := ‖(isCoercive_innerSL_real (V := V)).formSolutionOperator γν₁‖⁻¹
    0 < lam₂ ∧
      (∃ u : V, u ≠ 0 ∧ ∀ v : V, ⟪u, v⟫_ℝ = lam₂ * ⟪γν₁ u, γν₁ v⟫_ℝ) ∧
      (∀ μ : ℝ, (∃ u : V, u ≠ 0 ∧ ∀ v : V, ⟪u, v⟫_ℝ = μ * ⟪γν₁ u, γν₁ v⟫_ℝ) → lam₂ ≤ μ) ∧
      (∀ c_Γ : ℝ, Real.sqrt (1 / lam₂) ≤ c_Γ → ∀ v : V, ‖γν₁ v‖ ≤ c_Γ * ‖v‖) ∧
      (∀ c_Γ : ℝ, Real.sqrt (1 / lam₂) ≤ c_Γ → ∀ v : V, ‖γν v‖ ≤ c_Γ * ‖v‖) := by
  obtain ⟨hpos, heig, hleast, hbound⟩ :=
    exists_least_inner_eigenvalue_and_norm_bound
      (isCompactOperator_clampedNormalTraceFin1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
        hν_meas hν_le)
      hne
  refine ⟨hpos, heig, hleast, hbound, fun c_Γ hc v ↦ ?_⟩
  have hnorm_eq :
      ‖clampedNormalTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le v‖ =
        ‖clampedNormalTraceFin1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le v‖ := by
    rw [clampedNormalTraceL_apply, clampedNormalTraceFin1L_apply]
    exact (norm_normalTraceFin1L hd hΩ hν_meas hν_le (v.val : SobolevH1Vec Ω)).symm
  rw [hnorm_eq]
  exact hbound c_Γ hc v

end ContactEigenvalueSpecializations

end VariationalEigenvalues

/-! ### Section 2: Parametric Planar Constitutive Laws and Sharpness Verification -/

section ConcreteWitnesses

/-- **Planar Plane-Stress Isotropic Elasticity Law**: for any Young's modulus `E > 0` and Poisson
ratio `κ ∈ [0, 1)`, setting `lam = E * κ / (1 - κ ^ 2)` and `mu = E / (2 * (1 + κ))` yields
`IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu) (E / (1 + κ))` with constitutive
action `(ℱ σ)_{ij} = (E κ / (1 - κ²)) (σ_{00} + σ_{11}) δ_{ij} + (E / (1 + κ)) σ_{ij}` on symmetric
`2 × 2` strain matrices. -/
theorem isElasticityTensor_planeStress
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) {E κ : ℝ}
    (hE : 0 < E) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    let lam : ℝ := E * κ / (1 - κ ^ 2)
    let mu : ℝ := E / (2 * (1 + κ))
    IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu) (E / (1 + κ)) ∧
      ∀ (σ : Fin 2 → Fin 2 → ℝ), (∀ i j : Fin 2, σ i j = σ j i) → ∀ i j : Fin 2,
        (∑ k : Fin 2, ∑ l : Fin 2, isotropicElasticityTensor lam mu i j k l * σ k l) =
          (E * κ / (1 - κ ^ 2)) * (σ 0 0 + σ 1 1) * (if i = j then 1 else 0) +
            (E / (1 + κ)) * σ i j := by
  dsimp only
  have h1κ : 0 < 1 + κ := by linarith
  have h1κ2 : 0 < 1 - κ ^ 2 := by nlinarith
  have hmu : 0 < E / (2 * (1 + κ)) := div_pos hE (by linarith)
  have hlam : 0 ≤ E * κ / (1 - κ ^ 2) := div_nonneg (mul_nonneg hE.le hκ0) h1κ2.le
  have h2mu : 2 * (E / (2 * (1 + κ))) = E / (1 + κ) := by field_simp [h1κ.ne']
  refine ⟨h2mu ▸ isElasticityTensor_isotropic Ω hmu hlam, fun σ hσ i j ↦ ?_⟩
  rw [sum_isotropicElasticityTensor_two_mul_symm _ _ hσ i j, h2mu]

/-- **Planar Plane-Strain Isotropic Elasticity Law**: for any Young's modulus `E > 0` and Poisson
ratio `κ ∈ [0, 1 / 2)`, setting `lam = E * κ / ((1 + κ) * (1 - 2 * κ))` and
`mu = E / (2 * (1 + κ))` yields
`IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu) (E / (1 + κ))` with constitutive
action `(ℱ σ)_{ij} = (E κ / ((1 + κ)(1 - 2 κ))) (σ_{00} + σ_{11}) δ_{ij} + (E / (1 + κ)) σ_{ij}` on
symmetric `2 × 2` strain matrices. -/
theorem isElasticityTensor_planeStrain
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) {E κ : ℝ}
    (hE : 0 < E) (hκ0 : 0 ≤ κ) (hκ_half : κ < 1 / 2) :
    let lam : ℝ := E * κ / ((1 + κ) * (1 - 2 * κ))
    let mu : ℝ := E / (2 * (1 + κ))
    IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu) (E / (1 + κ)) ∧
      ∀ (σ : Fin 2 → Fin 2 → ℝ), (∀ i j : Fin 2, σ i j = σ j i) → ∀ i j : Fin 2,
        (∑ k : Fin 2, ∑ l : Fin 2, isotropicElasticityTensor lam mu i j k l * σ k l) =
          (E * κ / ((1 + κ) * (1 - 2 * κ))) * (σ 0 0 + σ 1 1) * (if i = j then 1 else 0) +
            (E / (1 + κ)) * σ i j := by
  dsimp only
  have h1κ : 0 < 1 + κ := by linarith
  have h2κ : 0 < 1 - 2 * κ := by linarith
  have hmu : 0 < E / (2 * (1 + κ)) := div_pos hE (by linarith)
  have hlam : 0 ≤ E * κ / ((1 + κ) * (1 - 2 * κ)) :=
    div_nonneg (mul_nonneg hE.le hκ0) (mul_pos h1κ h2κ).le
  have h2mu : 2 * (E / (2 * (1 + κ))) = E / (1 + κ) := by field_simp [h1κ.ne']
  refine ⟨h2mu ▸ isElasticityTensor_isotropic Ω hmu hlam, fun σ hσ i j ↦ ?_⟩
  rw [sum_isotropicElasticityTensor_two_mul_symm _ _ hσ i j, h2mu]

/-- Diagonal linear operator `(v₀, v₁) ↦ (2 v₀, v₁)` on `ℝ²` witnessing sharp attainment of the
smallest positive variational eigenvalue `lam₁ = 1 / 4` and `(A4)` norm constant `√(1 / lam₁) = 2`.
-/
def diagScale2L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * v 0 else v 1
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by
        fin_cases i
        · simp [mul_add]
        · simp
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ by
        fin_cases i
        · simp; ring
        · simp }

/-- Evaluation formula for `diagScale2L`. -/
theorem diagScale2L_apply (v : EuclideanSpace ℝ (Fin 2)) :
    diagScale2L v = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * v 0 else v 1 := by
  rfl

/-- **Concrete `exists_least_variational_eigenvalue` witness and sharpness of `√(1 / lam₁)`** on
`EuclideanSpace ℝ (Fin 2)`: for `J(v₀, v₁) = (2 v₀, v₁)` and `B = innerSL ℝ`, the variational
eigenvalues are `1 / 4` (on `e₀`) and `1` (on `e₁`), the smallest eigenvalue is `lam₁ = 1 / 4`, the
sharp `(A4)` constant `√(1 / lam₁) = 2` is attained at `e₀`, and every `c < √(1 / lam₁)` violates
`∀ v, ‖J v‖ ≤ c * ‖v‖`! -/
private theorem variational_eigenvalue_sharpness_euclid2_witness :
    let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagScale2L
    let lam₁ : ℝ :=
      ‖(isCoercive_innerSL_real (V := EuclideanSpace ℝ (Fin 2))).formSolutionOperator J‖⁻¹
    lam₁ = 1 / 4 ∧
      Real.sqrt (1 / lam₁) = 2 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖J v‖ ≤ Real.sqrt (1 / lam₁) * ‖v‖) ∧
      (∀ c : ℝ, c < Real.sqrt (1 / lam₁) →
        ¬ ∀ v : EuclideanSpace ℝ (Fin 2), ‖J v‖ ≤ c * ‖v‖) := by
  have hJ_comp : IsCompactOperator diagScale2L :=
    isCompactOperator_of_locallyCompactSpace_dom diagScale2L
  have hJ_ne : diagScale2L ≠ 0 := by
    intro h0
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (f (EuclideanSpace.single 0 1)) 0) h0
    change (diagScale2L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 = 0 at h
    simp [diagScale2L, EuclideanSpace.single] at h
  obtain ⟨hpos, ⟨u_eig, hu_ne, hu_eq⟩, hleast, hbound⟩ :=
    exists_least_inner_eigenvalue_and_norm_bound hJ_comp hJ_ne
  set lam₁ : ℝ :=
    ‖(isCoercive_innerSL_real (V := EuclideanSpace ℝ (Fin 2))).formSolutionOperator diagScale2L‖⁻¹
  have he0_eig : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), v⟫_ℝ =
        (1 / 4 : ℝ) * ⟪diagScale2L (EuclideanSpace.single 0 1), diagScale2L v⟫_ℝ := fun v ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [diagScale2L, EuclideanSpace.single]
    ring
  have he0_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [EuclideanSpace.single] at h
  have hle_quarter : lam₁ ≤ 1 / 4 := hleast (1 / 4) ⟨_, he0_ne, he0_eig⟩
  have hnorm_le_two : ∀ w : EuclideanSpace ℝ (Fin 2), ‖diagScale2L w‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 :=
    fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [diagScale2L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h10, ↓reduceIte]
      nlinarith [sq_nonneg (w 1)]
  have hge_quarter : 1 / 4 ≤ lam₁ := by
    have hu_self := hu_eq u_eig
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu_self
    have hu_sq_pos : 0 < ‖u_eig‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hle4 : ‖u_eig‖ ^ 2 ≤ lam₁ * (4 * ‖u_eig‖ ^ 2) := by
      calc ‖u_eig‖ ^ 2 = lam₁ * ‖diagScale2L u_eig‖ ^ 2 := hu_self
        _ ≤ lam₁ * (4 * ‖u_eig‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hnorm_le_two u_eig) hpos.le
    nlinarith
  have hlam₁_eq : lam₁ = 1 / 4 := le_antisymm hle_quarter hge_quarter
  have hsqrt_eq : Real.sqrt (1 / lam₁) = 2 := by
    rw [hlam₁_eq, show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  refine ⟨hlam₁_eq, hsqrt_eq, hbound _ le_rfl, fun c hc hall ↦ ?_⟩
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [EuclideanSpace.single]
    exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hJe0_norm : ‖diagScale2L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 2 := by
    have hsq : ‖diagScale2L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [diagScale2L, EuclideanSpace.single]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have htest := hall (EuclideanSpace.single 0 1)
  rw [hJe0_norm, he0_norm, mul_one] at htest
  linarith [hsqrt_eq]

end ConcreteWitnesses

end PaperLib.Variational.Hemivariational

end
