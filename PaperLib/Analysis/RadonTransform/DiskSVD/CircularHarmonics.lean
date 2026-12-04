module

public import PaperLib.Analysis.MvPolynomial.CircleZonal
public import PaperLib.Analysis.RadonTransform.DiskSVD.Measures

/-!
# Orthonormal Real Circular Harmonics on the Planar Unit Circle

This module constructs the $L^2(\sigma)$-orthonormal basis `MeasureTheory.circleHarmonic (m : ℤ)`
on $\mathbb{S}^1 \subset \mathbb{R}^2$ (where $\sigma = \mathrm{vol}.\mathrm{toSphere}$ has
total mass $2\pi$), proves angular evaluation, antipodal parity, and spherical harmonic degree
membership, and packages the family as `MeasureTheory.circleHarmonicHilbertBasis`.

## Main declarations

- `MeasureTheory.circleHarmonic`, `MeasureTheory.circleHarmonic_def`,
  `MeasureTheory.circleHarmonic_apply`, `MeasureTheory.circleHarmonic_zero`,
  `MeasureTheory.circleHarmonic_of_pos`, `MeasureTheory.circleHarmonic_of_neg`,
  `MeasureTheory.circleSphereHomeomorph_coe_eq_unitCircleMap`,
  `MeasureTheory.circleHarmonic_unitCircleMap`, `MeasureTheory.circleHarmonic_neg_apply`,
  `MeasureTheory.circleHarmonic_mem_sphericalHarmonicSubmodule`,
  `MeasureTheory.integral_circleHarmonic_mul_toSphere`,
  `MeasureTheory.orthonormal_toLp_circleHarmonic`,
  `MeasureTheory.orthogonal_span_toLp_circleHarmonic_eq_bot`,
  `MeasureTheory.circleHarmonicHilbertBasis`, `MeasureTheory.circleHarmonicHilbertBasis_apply`.
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal InnerProductSpace InnerProduct

section CircularHarmonics

private lemma integral_cos_int_mul_zero_two_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) =
      if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [intervalIntegral.integral_comp_mul_left Real.cos hnr, mul_zero, integral_cos,
      show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

private lemma integral_sin_int_mul_zero_two_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [intervalIntegral.integral_comp_mul_left Real.sin hnr, mul_zero, integral_sin, Real.cos_zero,
      show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * n) = 1 by rw [zpow_mul]; norm_num,
      sub_self, smul_zero]

private lemma integral_cos_int_mul_zero_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = if n = 0 then Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [intervalIntegral.integral_comp_mul_left Real.cos hnr, mul_zero, integral_cos,
      Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

private lemma integral_cos_nat_mul_cos_two_pi (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if j = k then (if j = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hfun : (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.cos (((j : ℤ) + k : ℤ) * θ) +
        Real.cos (((j : ℤ) - k : ℤ) * θ)) := by
    ext θ; push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  have hc1 : Continuous (fun θ : ℝ ↦ Real.cos (((j : ℤ) + k : ℤ) * θ)) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ ↦ Real.cos (((j : ℤ) - k : ℤ) * θ)) := by fun_prop
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_cos_int_mul_zero_two_pi, integral_cos_int_mul_zero_two_pi]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j = 0
    · simp [hj0]; ring
    · simp [hj0]
  · have hp : (j : ℤ) + k ≠ 0 := by omega
    have hm : (j : ℤ) - k ≠ 0 := by omega
    simp [hjk, hp, hm]

private lemma integral_sin_nat_mul_sin_two_pi (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ) =
      if j = k then (if j = 0 then 0 else Real.pi) else 0 := by
  have hfun : (fun θ : ℝ ↦ Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.cos (((j : ℤ) - k : ℤ) * θ) -
        Real.cos (((j : ℤ) + k : ℤ) * θ)) := by
    ext θ; push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  have hc1 : Continuous (fun θ : ℝ ↦ Real.cos (((j : ℤ) - k : ℤ) * θ)) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ ↦ Real.cos (((j : ℤ) + k : ℤ) * θ)) := by fun_prop
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_cos_int_mul_zero_two_pi, integral_cos_int_mul_zero_two_pi]
  by_cases hjk : j = k
  · subst hjk; by_cases hj0 : j = 0 <;> simp [hj0]
  · have hp : (j : ℤ) + k ≠ 0 := by omega
    have hm : (j : ℤ) - k ≠ 0 := by omega
    simp [hjk, hp, hm]

private lemma integral_cos_nat_mul_sin_two_pi (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ) = 0 := by
  have hfun : (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.sin (((j : ℤ) + k : ℤ) * θ) -
        Real.sin (((j : ℤ) - k : ℤ) * θ)) := by
    ext θ; push_cast
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  have hc1 : Continuous (fun θ : ℝ ↦ Real.sin (((j : ℤ) + k : ℤ) * θ)) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ ↦ Real.sin (((j : ℤ) - k : ℤ) * θ)) := by fun_prop
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_sin_int_mul_zero_two_pi, integral_sin_int_mul_zero_two_pi, sub_self, mul_zero]

/-- Orthonormal real circular harmonic $\phi_m \in C(\mathbb{S}^1, \mathbb{R})$ indexed by
$m \in \mathbb{Z}$, normalized in $L^2(\sigma)$ ($\sigma(\mathbb{S}^1) = 2\pi$):
$\phi_0 = (2\pi)^{-1/2}$, $\phi_m(\omega) = \pi^{-1/2} T_m(\omega_0)$ for $m > 0$, and
$\phi_m(\omega) = \pi^{-1/2} \omega_1 U_{|m|-1}(\omega_0)$ for $m < 0$. -/
noncomputable def circleHarmonic (m : ℤ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
  if m = 0 then (Real.sqrt (2 * Real.pi))⁻¹ • 1
  else if 0 < m then (Real.sqrt Real.pi)⁻¹ • MvPolynomial.circularCosHarmonic m.natAbs
  else (Real.sqrt Real.pi)⁻¹ • MvPolynomial.circularSinHarmonic m.natAbs

/-- Definitional unfolding of `MeasureTheory.circleHarmonic`. -/
lemma circleHarmonic_def (m : ℤ) :
    circleHarmonic m =
      if m = 0 then (Real.sqrt (2 * Real.pi))⁻¹ • 1
      else if 0 < m then (Real.sqrt Real.pi)⁻¹ • MvPolynomial.circularCosHarmonic m.natAbs
      else (Real.sqrt Real.pi)⁻¹ • MvPolynomial.circularSinHarmonic m.natAbs := rfl

/-- Pointwise evaluation of `MeasureTheory.circleHarmonic`. -/
@[simp, grind =]
theorem circleHarmonic_apply (m : ℤ) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleHarmonic m ω =
      if m = 0 then (Real.sqrt (2 * Real.pi))⁻¹
      else if 0 < m then (Real.sqrt Real.pi)⁻¹ * MvPolynomial.circularCosHarmonic m.natAbs ω
      else (Real.sqrt Real.pi)⁻¹ * MvPolynomial.circularSinHarmonic m.natAbs ω := by
  rw [circleHarmonic_def]
  split_ifs <;> simp

/-- Degree-$0$ evaluation of `MeasureTheory.circleHarmonic`. -/
theorem circleHarmonic_zero :
    circleHarmonic 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ •
        (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) := by
  simp [circleHarmonic_def]

/-- Positive-index cosine branch of `MeasureTheory.circleHarmonic`. -/
theorem circleHarmonic_of_pos {m : ℤ} (hm : 0 < m) :
    circleHarmonic m = (Real.sqrt Real.pi)⁻¹ • MvPolynomial.circularCosHarmonic m.natAbs := by
  simp [circleHarmonic_def, hm.ne', hm]

/-- Negative-index sine branch of `MeasureTheory.circleHarmonic`. -/
theorem circleHarmonic_of_neg {m : ℤ} (hm : m < 0) :
    circleHarmonic m = (Real.sqrt Real.pi)⁻¹ • MvPolynomial.circularSinHarmonic m.natAbs := by
  simp [circleHarmonic_def, hm.ne, hm.not_gt]

/-- Compatibility between `TauCeti.circleSphereHomeomorph` and `MeasureTheory.unitCircleMap`. -/
theorem circleSphereHomeomorph_coe_eq_unitCircleMap (θ : ℝ) :
    TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) = unitCircleMap θ := by
  apply Subtype.ext
  rw [TauCeti.circleSphereHomeomorph_coe]
  ext i
  fin_cases i <;> simp [unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]

/-- Angular evaluation of `MeasureTheory.circleHarmonic` along `MeasureTheory.unitCircleMap`. -/
theorem circleHarmonic_unitCircleMap (m : ℤ) (θ : ℝ) :
    circleHarmonic m (unitCircleMap θ) =
      if m = 0 then (Real.sqrt (2 * Real.pi))⁻¹
      else if 0 < m then (Real.sqrt Real.pi)⁻¹ * Real.cos ((m : ℝ) * θ)
      else (Real.sqrt Real.pi)⁻¹ * Real.sin ((m.natAbs : ℝ) * θ) := by
  rw [← circleSphereHomeomorph_coe_eq_unitCircleMap, circleHarmonic_apply]
  split_ifs with hm0 hmp
  · rfl
  · rw [MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
      show (m.natAbs : ℝ) = (m : ℝ) from
        congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hmp.le)]
  · rw [MvPolynomial.circularSinHarmonic_circleSphereHomeomorph]

/-- Antipodal parity of `MeasureTheory.circleHarmonic`:
$\phi_m(-\omega) = (-1)^{|m|} \phi_m(\omega)$. -/
theorem circleHarmonic_neg_apply (m : ℤ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleHarmonic m (-ω) = (-1 : ℝ) ^ m.natAbs * circleHarmonic m ω := by
  rw [circleHarmonic_apply, circleHarmonic_apply]
  have hneg0 : ((-ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      EuclideanSpace ℝ (Fin 2)) 0 = -(ω.1 0) := rfl
  have hneg1 : ((-ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      EuclideanSpace ℝ (Fin 2)) 1 = -(ω.1 1) := rfl
  split_ifs with hm0 hmp
  · simp [hm0]
  · simp only [MvPolynomial.circularCosHarmonic_apply, hneg0,
      Polynomial.Chebyshev.T_eval_neg, Int.coe_negOnePow, Int.natAbs_natCast]
    ring
  · have hne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
    have hpow : (-1 : ℝ) ^ (m.natAbs - 1) * (-1 : ℝ) = (-1 : ℝ) ^ m.natAbs := by
      conv_rhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)), pow_succ]
    simp only [MvPolynomial.circularSinHarmonic_apply, hne, ↓reduceIte, hneg0, hneg1,
      Polynomial.Chebyshev.U_eval_neg, Int.coe_negOnePow, Int.natAbs_natCast]
    linear_combination ((Real.sqrt Real.pi)⁻¹ * ω.1 1 *
      (Polynomial.Chebyshev.U ℝ ((m.natAbs - 1 : ℕ) : ℤ)).eval (ω.1 0)) * hpow

/-- Every `circleHarmonic m` belongs to `MvPolynomial.sphericalHarmonicSubmodule (Fin 2) m.natAbs`.
-/
theorem circleHarmonic_mem_sphericalHarmonicSubmodule (m : ℤ) :
    circleHarmonic m ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) m.natAbs := by
  rw [circleHarmonic_def]
  split_ifs with hm0 hmp
  · subst hm0
    have h1 : (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) =
        MvPolynomial.circularCosHarmonic 0 := by
      ext ω; simp [MvPolynomial.circularCosHarmonic_apply]
    rw [h1, Int.natAbs_zero]
    exact Submodule.smul_mem _ _ (MvPolynomial.circularCosHarmonic_mem_sphericalHarmonicSubmodule 0)
  · exact Submodule.smul_mem _ _
      (MvPolynomial.circularCosHarmonic_mem_sphericalHarmonicSubmodule m.natAbs)
  · exact Submodule.smul_mem _ _
      (MvPolynomial.circularSinHarmonic_mem_sphericalHarmonicSubmodule m.natAbs)

private lemma sqrt_pi_inv_mul_self_mul_pi :
    (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.pi = 1 := by
  rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, inv_mul_cancel₀ Real.pi_pos.ne']

/-- Pairwise $L^2(\sigma)$ orthonormality of `MeasureTheory.circleHarmonic`. -/
theorem integral_circleHarmonic_mul_toSphere (m n : ℤ) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        circleHarmonic m ω * circleHarmonic n ω
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      if m = n then 1 else 0 := by
  rw [integral_toSphere_two_eq_intervalIntegral]
  simp_rw [circleHarmonic_unitCircleMap]
  rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hmn : m.natAbs = n.natAbs ↔ m = n := by omega
    simp only [hm.ne, hm.not_gt, hn.ne, hn.not_gt, ↓reduceIte]
    have hfun : (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.sin ((m.natAbs : ℝ) * θ) *
          ((Real.sqrt Real.pi)⁻¹ * Real.sin ((n.natAbs : ℝ) * θ))) =
        fun θ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.sin ((m.natAbs : ℝ) * θ) * Real.sin ((n.natAbs : ℝ) * θ)) := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_sin_nat_mul_sin_two_pi]
    simp only [hmn]
    by_cases hmeq : m = n
    · simp [hmeq, hn.ne, sqrt_pi_inv_mul_self_mul_pi]
    · simp [hmeq]
  · simp only [hm.ne, hm.not_gt, ↓reduceIte]
    have hfun : (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.sin ((m.natAbs : ℝ) * θ) *
          (Real.sqrt (2 * Real.pi))⁻¹) =
        fun θ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.cos ((0 : ℕ) * θ) * Real.sin ((m.natAbs : ℝ) * θ)) := by
      ext θ; simp; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_sin_two_pi, mul_zero]
  · have hne : m ≠ n := by omega
    simp only [hm.ne, hm.not_gt, hn.ne', hn, hne, ↓reduceIte]
    have hneq : (n : ℝ) = (n.natAbs : ℝ) :=
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hn.le)).symm
    have hfun : (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.sin ((m.natAbs : ℝ) * θ) *
          ((Real.sqrt Real.pi)⁻¹ * Real.cos ((n : ℝ) * θ))) =
        fun θ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.cos ((n.natAbs : ℝ) * θ) * Real.sin ((m.natAbs : ℝ) * θ)) := by
      ext θ; rw [hneq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_sin_two_pi, mul_zero]
  · have hne : (0 : ℤ) ≠ n := hn.ne'
    simp only [hn.ne, hn.not_gt, hne, ↓reduceIte]
    have hfun : (fun θ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt Real.pi)⁻¹ * Real.sin ((n.natAbs : ℝ) * θ))) =
        fun θ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.cos ((0 : ℕ) * θ) * Real.sin ((n.natAbs : ℝ) * θ)) := by
      ext θ; simp; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_sin_two_pi, mul_zero]
  · simp only [↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt Real.two_pi_pos.le]
    field_simp [Real.pi_pos.ne']
  · have hne : (0 : ℤ) ≠ n := hn.ne
    have h0ne : (0 : ℕ) ≠ n.natAbs := by omega
    simp only [hn.ne', hn, hne, ↓reduceIte]
    have hneq : (n : ℝ) = (n.natAbs : ℝ) :=
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hn.le)).symm
    have hfun : (fun θ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt Real.pi)⁻¹ * Real.cos ((n : ℝ) * θ))) =
        fun θ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.cos ((0 : ℕ) * θ) * Real.cos ((n.natAbs : ℝ) * θ)) := by
      ext θ; rw [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, hneq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_cos_two_pi]
    simp [h0ne]
  · have hne : m ≠ n := by omega
    simp only [hm.ne', hm, hn.ne, hn.not_gt, hne, ↓reduceIte]
    have hmeq : (m : ℝ) = (m.natAbs : ℝ) :=
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hm.le)).symm
    have hfun : (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos ((m : ℝ) * θ) *
          ((Real.sqrt Real.pi)⁻¹ * Real.sin ((n.natAbs : ℝ) * θ))) =
        fun θ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.cos ((m.natAbs : ℝ) * θ) * Real.sin ((n.natAbs : ℝ) * θ)) := by
      ext θ; rw [hmeq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_sin_two_pi, mul_zero]
  · have hm0 : m.natAbs ≠ 0 := by omega
    simp only [hm.ne', hm, ↓reduceIte]
    have hmeq : (m : ℝ) = (m.natAbs : ℝ) :=
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hm.le)).symm
    have hfun : (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos ((m : ℝ) * θ) *
          (Real.sqrt (2 * Real.pi))⁻¹) =
        fun θ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.cos ((m.natAbs : ℝ) * θ) * Real.cos ((0 : ℕ) * θ)) := by
      ext θ; rw [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, hmeq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_cos_two_pi]
    simp [hm0]
  · have hmn : m.natAbs = n.natAbs ↔ m = n := by omega
    simp only [hm.ne', hm, hn.ne', hn, ↓reduceIte]
    have hmeq : (m : ℝ) = (m.natAbs : ℝ) :=
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hm.le)).symm
    have hneq : (n : ℝ) = (n.natAbs : ℝ) :=
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hn.le)).symm
    have hfun : (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos ((m : ℝ) * θ) *
          ((Real.sqrt Real.pi)⁻¹ * Real.cos ((n : ℝ) * θ))) =
        fun θ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.cos ((m.natAbs : ℝ) * θ) * Real.cos ((n.natAbs : ℝ) * θ)) := by
      ext θ; rw [hmeq, hneq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_nat_mul_cos_two_pi]
    simp only [hmn]
    by_cases hmeq' : m = n
    · simp [hmeq', hn.ne', sqrt_pi_inv_mul_self_mul_pi]
    · simp [hmeq']

private lemma inner_toLp_toSphere_eq_integral
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ℝ f,
      ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ℝ
        g⟫_ℝ =
      ∫ ω, f ω * g ω ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun _, g.coeFn_toAEEqFun _] with ω h1 h2
  simp [h1, h2, mul_comm]

/-- Orthonormality of `(circleHarmonic m)` embedded in
$L^2(\mathbb{S}^1, \sigma)$ (`Measure.toSphere volume`). -/
theorem orthonormal_toLp_circleHarmonic :
    Orthonormal ℝ (fun m : ℤ ↦
      ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ℝ
        (circleHarmonic m)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_toLp_toSphere_eq_integral, integral_circleHarmonic_mul_toSphere]

/-- Density of the real circular harmonics in
$L^2(\mathbb{S}^1, \sigma)$ (`Measure.toSphere volume`): the orthogonal complement of their
span is `⊥`. -/
theorem orthogonal_span_toLp_circleHarmonic_eq_bot :
    (Submodule.span ℝ (Set.range fun m : ℤ ↦
      ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ℝ
        (circleHarmonic m)))ᗮ = ⊥ := by
  have hle : (⨆ j : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 2) j) ≤
      Submodule.span ℝ (Set.range fun m : ℤ ↦
        ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ℝ
          (circleHarmonic m)) := by
    refine iSup_le fun j f hf ↦ ?_
    rw [MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff] at hf
    obtain ⟨Y, hY, rfl⟩ := hf
    obtain ⟨a, b, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_fin_two_iff.mp hY
    rw [map_add, map_smul, map_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rcases eq_or_ne j 0 with rfl | hj
      · have hc0 : MvPolynomial.circularCosHarmonic 0 =
            Real.sqrt (2 * Real.pi) • circleHarmonic 0 := by
          ext ω
          simp [MvPolynomial.circularCosHarmonic_apply, circleHarmonic_zero]
          field_simp
        rw [hc0, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · have hpos : (0 : ℤ) < (j : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hj)
        have hcj : MvPolynomial.circularCosHarmonic j =
            Real.sqrt Real.pi • circleHarmonic (j : ℤ) := by
          ext ω
          simp [circleHarmonic_of_pos hpos, (Real.sqrt_pos.mpr Real.pi_pos).ne']
        rw [hcj, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j : ℤ), rfl⟩)
    · rcases eq_or_ne j 0 with rfl | hj
      · have hs0 : MvPolynomial.circularSinHarmonic 0 = 0 := by
          ext ω; simp [MvPolynomial.circularSinHarmonic_apply]
        rw [hs0, map_zero]
        exact Submodule.zero_mem _
      · have hneg : -(j : ℤ) < 0 :=
          neg_lt_zero.mpr (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hj))
        have hsj : MvPolynomial.circularSinHarmonic j =
            Real.sqrt Real.pi • circleHarmonic (-(j : ℤ)) := by
          ext ω
          simp [circleHarmonic_of_neg hneg, Int.natAbs_neg, Int.natAbs_natCast,
            (Real.sqrt_pos.mpr Real.pi_pos).ne']
        rw [hsj, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-(j : ℤ), rfl⟩)
  exact eq_bot_iff.mpr ((Submodule.orthogonal_le hle).trans_eq
    MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot)

/-- Complete real orthonormal `HilbertBasis` of $L^2(\mathbb{S}^1, \sigma)$ indexed by
$m \in \mathbb{Z}$ via `MeasureTheory.circleHarmonic`. -/
noncomputable def circleHarmonicHilbertBasis :
    HilbertBasis ℤ ℝ (Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_toLp_circleHarmonic
    orthogonal_span_toLp_circleHarmonic_eq_bot

/-- Evaluation of `MeasureTheory.circleHarmonicHilbertBasis` at index $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem circleHarmonicHilbertBasis_apply (m : ℤ) :
    circleHarmonicHilbertBasis m =
      ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ℝ
        (circleHarmonic m) := by
  rw [circleHarmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end CircularHarmonics

end MeasureTheory
