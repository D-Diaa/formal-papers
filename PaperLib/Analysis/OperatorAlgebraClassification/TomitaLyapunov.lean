module

public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaModularGroup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Lyapunov Equation and Scaling Law for the Weak Modular Integral

Using the bounded modular unitary group `modUnitary` and the Cauchy-strip integral identity from
`TomitaModularGroup`, this module constructs the weak modular integral $I_1(A)$, solves and proves
uniqueness for the bounded Lyapunov equation, establishes the scaling law for the modular unitary
group under spectral rescaling $R_\lambda$, and shows $I_1(J x'^* J) \in M$ for all $x' \in M'$.

## Main declarations

* `VonNeumannAlgebra.continuous_inv_two_cosh_complex`,
  `VonNeumannAlgebra.norm_inv_two_cosh_complex`: continuity and norm of the complex weight
  $t \mapsto (2 \cosh(\pi t))^{-1}$.
* `VonNeumannAlgebra.weakModFunctional`, `VonNeumannAlgebra.weakModIntegral`,
  `VonNeumannAlgebra.inner_weakModIntegral_apply`: the weak operator integral
  $I_1(A) = \int_{-\infty}^{\infty} (2\cosh(\pi t))^{-1} U_t A U_{-t}\,dt \in B(H)$.
* `VonNeumannAlgebra.weakModIntegral_lyapunov`:
  $(2 - R) I_1(A) R + R I_1(A) (2 - R) = \sqrt{R(2-R)} A \sqrt{R(2-R)}$.
* `VonNeumannAlgebra.lyapunov_unique`: uniqueness of bounded solutions to
  $(2 - R) Z R + R Z (2 - R) = 0$.
* `VonNeumannAlgebra.modUnitary_scaling`: scaling law for
  $R_\lambda = 2\lambda R ((2 - R) + \lambda R)^{-1}$, giving
  $U_t(R_\lambda) = e^{-i t \log \lambda} U_t(R)$.
* `VonNeumannAlgebra.weakModIntegral_conjJ_star_mem`: for every $x' \in M'$,
  $I_1(J x'^* J) \in M$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter Metric MeasureTheory

namespace VonNeumannAlgebra

section ModularLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inv_two_cosh_ofReal (t : ℝ) :
    ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) = (((2 * Real.cosh (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  push_cast; rfl

/-- Continuity of the complex-valued modular weight `t ↦ (2 cosh(π t))⁻¹`. -/
theorem continuous_inv_two_cosh_complex :
    Continuous (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ)) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).inv₀ fun _ ↦
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

/-- Norm of the complex-valued modular weight `t ↦ (2 cosh(π t))⁻¹`. -/
theorem norm_inv_two_cosh_complex (t : ℝ) :
    ‖((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ)‖ = (2 * Real.cosh (Real.pi * t))⁻¹ := by
  rw [inv_two_cosh_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (Real.cosh_pos _).le))]

private lemma two_sub_eq_cfc {R : H →L[ℂ] H} (hRsa : IsSelfAdjoint R) :
    (2 : H →L[ℂ] H) - R = cfc (fun r : ℝ ↦ 2 - r) R := by
  rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun r : ℝ ↦ r) R, cfc_id' ℝ R, cfc_const (2 : ℝ) R,
    map_ofNat]

private lemma mul_two_sub_eq_cfc {R : H →L[ℂ] H} (hRsa : IsSelfAdjoint R) :
    R * ((2 : H →L[ℂ] H) - R) = cfc (fun r : ℝ ↦ r * (2 - r)) R := by
  rw [cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ 2 - r) R, two_sub_eq_cfc hRsa, cfc_id' ℝ R]

private lemma comm_mul_cutoffG {R : H →L[ℂ] H} (hRsa : IsSelfAdjoint R) (δ : ℝ) :
    R * cutoffG R δ = cutoffG R δ * R := by
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  rw [cutoffG_eq_cfc]
  conv_lhs => arg 1; rw [hRid]
  conv_rhs => arg 2; rw [hRid]
  rw [← cfc_mul (fun r : ℝ ↦ r) (cutoffFn δ) R
      continuous_id.continuousOn (continuous_cutoffFn δ).continuousOn,
    ← cfc_mul (cutoffFn δ) (fun r : ℝ ↦ r) R
      (continuous_cutoffFn δ).continuousOn continuous_id.continuousOn]
  exact cfc_congr fun _ _ ↦ mul_comm _ _

private lemma comm_two_sub_cutoffG {R : H →L[ℂ] H} (hRsa : IsSelfAdjoint R) (δ : ℝ) :
    ((2 : H →L[ℂ] H) - R) * cutoffG R δ = cutoffG R δ * ((2 : H →L[ℂ] H) - R) := by
  rw [sub_mul, mul_sub, comm_mul_cutoffG hRsa δ]
  congr 1
  rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
  simp [mul_add, add_mul]

private lemma weakModIntegrand_bound {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) (u v : H) (t : ℝ) :
    ‖((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
        ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
          (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ‖ ≤
      (‖u‖ * ‖A‖ * ‖v‖) * (2 * Real.cosh (Real.pi * t))⁻¹ := by
  let U := modUnitary R hR0 hR2 hRinj h2Rinj
  have hpos : 0 ≤ (2 * Real.cosh (Real.pi * t))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg zero_le_two (Real.cosh_pos _).le)
  have h1 : ‖⟪u, U t (A (U (-t) v))⟫_ℂ‖ ≤ ‖u‖ * ‖A‖ * ‖v‖ := by
    calc ‖⟪u, U t (A (U (-t) v))⟫_ℂ‖
        ≤ ‖u‖ * ‖U t (A (U (-t) v))‖ := norm_inner_le_norm _ _
      _ = ‖u‖ * ‖A (U (-t) v)‖ := by rw [norm_modUnitary_apply]
      _ ≤ ‖u‖ * (‖A‖ * ‖U (-t) v‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg u)
      _ = ‖u‖ * ‖A‖ * ‖v‖ := by rw [norm_modUnitary_apply]; ring
  calc ‖((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U t (A (U (-t) v))⟫_ℂ‖
      = ‖((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ)‖ * ‖⟪u, U t (A (U (-t) v))⟫_ℂ‖ := norm_mul _ _
    _ = (2 * Real.cosh (Real.pi * t))⁻¹ * ‖⟪u, U t (A (U (-t) v))⟫_ℂ‖ := by
        rw [norm_inv_two_cosh_complex]
    _ ≤ (2 * Real.cosh (Real.pi * t))⁻¹ * (‖u‖ * ‖A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left h1 hpos
    _ = (‖u‖ * ‖A‖ * ‖v‖) * (2 * Real.cosh (Real.pi * t))⁻¹ := mul_comm _ _

private lemma weakModIntegrand_integrable {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) (u v : H) :
    Integrable (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
      ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
        (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ) := by
  let U := modUnitary R hR0 hR2 hRinj h2Rinj
  have hcont : Continuous (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
      ⟪u, U t (A (U (-t) v))⟫_ℂ) := by
    have hinner : Continuous (fun t : ℝ ↦ ⟪u, U t (A (U (-t) v))⟫_ℂ) := by
      have hEq : (fun t : ℝ ↦ ⟪u, U t (A (U (-t) v))⟫_ℂ) =
          fun t : ℝ ↦ ⟪U (-t) u, A (U (-t) v)⟫_ℂ := by
        ext t
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_modUnitary]
      rw [hEq]
      exact ((continuous_modUnitary_apply hR0 hR2 hRinj h2Rinj u).comp continuous_neg).inner
        (A.continuous.comp ((continuous_modUnitary_apply hR0 hR2 hRinj h2Rinj v).comp
          continuous_neg))
    exact continuous_inv_two_cosh_complex.mul hinner
  exact (integrable_inv_two_mul_cosh_pi.const_mul _).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (weakModIntegrand_bound hR0 hR2 hRinj h2Rinj A u v))

private lemma weakModIntegral_norm_le {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) (u v : H) :
    ‖∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
        ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
          (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ‖ ≤
      2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ := by
  have hdom : Integrable
      (fun t : ℝ ↦ (‖u‖ * ‖A‖ * ‖v‖) * (2 * Real.cosh (Real.pi * t))⁻¹) :=
    integrable_inv_two_mul_cosh_pi.const_mul _
  calc ‖∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
          ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
            (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ‖
      ≤ ∫ t : ℝ, ‖((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
          ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
            (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (‖u‖ * ‖A‖ * ‖v‖) * (2 * Real.cosh (Real.pi * t))⁻¹ :=
        integral_mono (weakModIntegrand_integrable hR0 hR2 hRinj h2Rinj A u v).norm hdom
          (weakModIntegrand_bound hR0 hR2 hRinj h2Rinj A u v)
    _ = (‖u‖ * ‖A‖ * ‖v‖) * 2⁻¹ := by
        rw [integral_const_mul, integral_inv_two_mul_cosh_pi]
    _ = 2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ := by ring

/-- Riesz-representing linear functional `u ↦ conj (∫ (2 cosh(π t))⁻¹ ⟪u, U_t A U_{-t} v⟫ dt)`. -/
def weakModFunctional (R : H →L[ℂ] H) (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) (v : H) : StrongDual ℂ H :=
  let U := modUnitary R hR0 hR2 hRinj h2Rinj
  let f (u : H) (t : ℝ) : ℂ := ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U t (A (U (-t) v))⟫_ℂ
  let L : H →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ starRingEnd ℂ (∫ t : ℝ, f u t)
      map_add' := fun u₁ u₂ ↦ by
        have hadd : (fun t : ℝ ↦ f (u₁ + u₂) t) = fun t : ℝ ↦ f u₁ t + f u₂ t := by
          ext t; simp only [f, inner_add_left, mul_add]
        rw [hadd, integral_add (weakModIntegrand_integrable hR0 hR2 hRinj h2Rinj A u₁ v)
          (weakModIntegrand_integrable hR0 hR2 hRinj h2Rinj A u₂ v), map_add]
      map_smul' := fun c u ↦ by
        have hsm : (fun t : ℝ ↦ f (c • u) t) = fun t : ℝ ↦ (starRingEnd ℂ c) * f u t := by
          ext t; simp only [f, inner_smul_left]; ring
        rw [hsm, integral_const_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        simp }
  L.mkContinuous (2⁻¹ * ‖A‖ * ‖v‖) fun u ↦ by
    change ‖starRingEnd ℂ (∫ t : ℝ, f u t)‖ ≤ 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖
    rw [RCLike.norm_conj]
    calc ‖∫ t : ℝ, f u t‖ ≤ 2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ :=
          weakModIntegral_norm_le hR0 hR2 hRinj h2Rinj A u v
      _ = 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖ := by ring

private lemma weakModFunctional_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) (v u : H) :
    weakModFunctional R hR0 hR2 hRinj h2Rinj A v u =
      starRingEnd ℂ (∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
        ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
          (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ) := rfl

/-- The weak operator integral $I_1(A) = \int_{-\infty}^{\infty} \frac{1}{2\cosh(\pi t)}
U_t A U_{-t}\,dt \in B(H)$, constructed via Riesz representation. -/
def weakModIntegral (R : H →L[ℂ] H) (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) : H →L[ℂ] H :=
  let mapVec (v : H) : H :=
    (InnerProductSpace.toDual ℂ H).symm (weakModFunctional R hR0 hR2 hRinj h2Rinj A v)
  have hinner_mapVec (u v : H) :
      ⟪u, mapVec v⟫_ℂ = ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
        ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
          (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ := by
    have h1 : ⟪mapVec v, u⟫_ℂ = weakModFunctional R hR0 hR2 hRinj h2Rinj A v u := by
      change (InnerProductSpace.toDual ℂ H) (mapVec v) u = _
      simp [mapVec]
    rw [← inner_conj_symm, h1, weakModFunctional_apply, starRingEnd_self_apply]
  let L : H →ₗ[ℂ] H :=
    { toFun := mapVec
      map_add' := fun v₁ v₂ ↦ ext_inner_left ℂ fun u ↦ by
        rw [inner_add_right, hinner_mapVec, hinner_mapVec, hinner_mapVec]
        have hadd :
            (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
              ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
                (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) (v₁ + v₂)))⟫_ℂ) =
            fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
              ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
                (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v₁))⟫_ℂ +
              ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
                ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
                  (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v₂))⟫_ℂ := by
          ext t; simp only [map_add, inner_add_right, mul_add]
        rw [hadd, integral_add (weakModIntegrand_integrable hR0 hR2 hRinj h2Rinj A u v₁)
          (weakModIntegrand_integrable hR0 hR2 hRinj h2Rinj A u v₂)]
      map_smul' := fun c v ↦ ext_inner_left ℂ fun u ↦ by
        rw [RingHom.id_apply, inner_smul_right, hinner_mapVec, hinner_mapVec]
        have hsm :
            (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
              ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
                (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) (c • v)))⟫_ℂ) =
            fun t : ℝ ↦ c * (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
              ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
                (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ) := by
          ext t; simp only [map_smul, inner_smul_right]; ring
        rw [hsm, integral_const_mul] }
  L.mkContinuous (2⁻¹ * ‖A‖) fun v ↦ by
    change ‖mapVec v‖ ≤ 2⁻¹ * ‖A‖ * ‖v‖
    rw [show ‖mapVec v‖ = ‖weakModFunctional R hR0 hR2 hRinj h2Rinj A v‖ from
      (InnerProductSpace.toDual ℂ H).symm.norm_map _]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
      rw [weakModFunctional_apply, RCLike.norm_conj]
      calc ‖∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
              ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
                (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ‖
          ≤ 2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ := weakModIntegral_norm_le hR0 hR2 hRinj h2Rinj A u v
        _ = 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖ := by ring

/-- Inner product formula defining `weakModIntegral` as a Bochner integral against
`(2 cosh(π t))⁻¹`. -/
theorem inner_weakModIntegral_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) (u v : H) :
    ⟪u, weakModIntegral R hR0 hR2 hRinj h2Rinj A v⟫_ℂ =
      ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
        ⟪u, modUnitary R hR0 hR2 hRinj h2Rinj t
          (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) v))⟫_ℂ := by
  have h1 : ⟪weakModIntegral R hR0 hR2 hRinj h2Rinj A v, u⟫_ℂ =
      weakModFunctional R hR0 hR2 hRinj h2Rinj A v u := by
    change (InnerProductSpace.toDual ℂ H)
      ((InnerProductSpace.toDual ℂ H).symm (weakModFunctional R hR0 hR2 hRinj h2Rinj A v)) u = _
    rw [(InnerProductSpace.toDual ℂ H).apply_symm_apply]
  rw [← inner_conj_symm, h1, weakModFunctional_apply, starRingEnd_self_apply]

private lemma sqrt_mul_two_sub_eq_cfc {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2) :
    CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) = cfc (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) R := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  refine CFC.sqrt_unique ?_ (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  rw [← cfc_mul (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) R
      (Real.continuous_sqrt.comp (continuous_id.mul
        (continuous_const.sub continuous_id))).continuousOn
      (Real.continuous_sqrt.comp (continuous_id.mul
        (continuous_const.sub continuous_id))).continuousOn,
    mul_two_sub_eq_cfc hRsa]
  refine cfc_congr fun r hr ↦ ?_
  obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
  exact Real.mul_self_sqrt (mul_nonneg hr0 (sub_nonneg.mpr hr2))

private lemma differentiable_regExp_conj (R A : H →L[ℂ] H) (ε : ℝ) (uδ vδ : H) :
    Differentiable ℂ (fun z : ℂ ↦ ⟪uδ, regExp R ε z (A (regExp R ε (-z) vδ))⟫_ℂ) := by
  intro z
  have h1_eq : (fun w : ℂ ↦ regExp R ε w) =
      fun w : ℂ ↦ NormedSpace.exp (w • (Complex.I • regLog R ε)) := by
    ext w; simp only [regExp_eq_exp, smul_smul]
  have h1 : HasDerivAt (fun w : ℂ ↦ regExp R ε w)
      (NormedSpace.exp (z • (Complex.I • regLog R ε)) * (Complex.I • regLog R ε)) z := by
    rw [h1_eq]; exact hasDerivAt_exp_smul_const (Complex.I • regLog R ε) z
  have h2_eq : (fun w : ℂ ↦ regExp R ε (-w)) =
      fun w : ℂ ↦ NormedSpace.exp (w • (-(Complex.I • regLog R ε))) := by
    ext w; simp only [regExp_eq_exp, smul_neg, neg_mul, neg_smul, smul_smul]
  have h2 : HasDerivAt (fun w : ℂ ↦ regExp R ε (-w))
      (NormedSpace.exp (z • (-(Complex.I • regLog R ε))) * (-(Complex.I • regLog R ε))) z := by
    rw [h2_eq]; exact hasDerivAt_exp_smul_const (-(Complex.I • regLog R ε)) z
  have hprod : HasDerivAt (fun w : ℂ ↦ regExp R ε w * A * regExp R ε (-w)) _ z :=
    (h1.mul_const A).mul h2
  have hev : DifferentiableAt ℂ (fun w : ℂ ↦ (regExp R ε w * A * regExp R ε (-w)) vδ) z :=
    (ContinuousLinearMap.apply ℂ H vδ).differentiableAt.comp z hprod.differentiableAt
  exact (InnerProductSpace.toDual ℂ H uδ).differentiableAt.comp z hev

private lemma exp_smul_regLog_eq_cfc {R : H →L[ℂ] H} (hRsa : IsSelfAdjoint R)
    {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    NormedSpace.exp (α • regLog R ε) = cfc (fun r : ℝ ↦ Real.exp (α * regLogFn ε r)) R := by
  have h1 : α • regLog R ε = cfc (fun r : ℝ ↦ α * regLogFn ε r) R := by
    rw [regLog_eq_cfc, ← cfc_const_mul α (regLogFn ε) R (continuous_regLogFn hε).continuousOn]
  have hsa : IsSelfAdjoint (α • regLog R ε) := by rw [h1]; exact cfc_predicate _ R
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, h1,
    ← cfc_comp' Real.exp (fun r : ℝ ↦ α * regLogFn ε r) R
      Real.continuous_exp.continuousOn
      (continuous_const.mul (continuous_regLogFn hε)).continuousOn]

private lemma norm_exp_smul_regLog_le {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : |s| ≤ 1) :
    ‖NormedSpace.exp (s • regLog R ε)‖ ≤ max 2 ε / ε := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hMpos : 0 < max 2 ε / ε := div_pos (lt_of_lt_of_le hε (le_max_right 2 ε)) hε
  rw [exp_smul_regLog_eq_cfc hRsa hε s]
  refine norm_cfc_le hMpos.le fun r hr ↦ ?_
  obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_log hMpos]
  apply Real.exp_le_exp.mpr
  have h2r_pos : 0 < max (2 - r) ε := lt_of_lt_of_le hε (le_max_right _ _)
  have hr_pos : 0 < max r ε := lt_of_lt_of_le hε (le_max_right _ _)
  have htop : max (2 - r) ε / max r ε ≤ max 2 ε / ε :=
    div_le_div₀ (le_trans hε.le (le_max_right 2 ε)) (max_le_max (by linarith) le_rfl)
      hε (le_max_right r ε)
  have hbot : (max 2 ε / ε)⁻¹ ≤ max (2 - r) ε / max r ε := by
    rw [inv_div]
    exact div_le_div₀ h2r_pos.le (le_max_right _ _) hr_pos (max_le_max hr2 le_rfl)
  have hlog_le : regLogFn ε r ≤ Real.log (max 2 ε / ε) :=
    Real.log_le_log (div_pos h2r_pos hr_pos) htop
  have hlog_ge : -Real.log (max 2 ε / ε) ≤ regLogFn ε r := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hMpos) hbot
  have habs : |regLogFn ε r| ≤ Real.log (max 2 ε / ε) := abs_le.mpr ⟨hlog_ge, hlog_le⟩
  calc s * regLogFn ε r ≤ |s * regLogFn ε r| := le_abs_self _
    _ = |s| * |regLogFn ε r| := abs_mul s _
    _ ≤ 1 * Real.log (max 2 ε / ε) :=
        mul_le_mul hs habs (abs_nonneg _) zero_le_one
    _ = Real.log (max 2 ε / ε) := one_mul _

private lemma cfc_cutoff_congr {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℝ}
    (h : ∀ r : ℝ, 0 < r → 0 < 2 - r →
      regLogFn (δ / 2) r = Real.log ((2 - r) / r) → f r = g r) :
    cfc (fun r : ℝ ↦ f r * cutoffFn δ r) R = cfc (fun r : ℝ ↦ g r * cutoffFn δ r) R := by
  have hε : 0 < δ / 2 := by positivity
  refine cfc_congr fun r hr ↦ ?_
  obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
  by_cases hle : r * (2 - r) ≤ δ
  · simp [cutoffFn_eq_zero_of_le hδ hle]
  · push Not at hle
    have hr_gt : δ / 2 < r := by nlinarith
    have h2r_gt : δ / 2 < 2 - r := by nlinarith
    have hlog : regLogFn (δ / 2) r = Real.log ((2 - r) / r) := by
      simp only [regLogFn_eq]; rw [max_eq_left h2r_gt.le, max_eq_left hr_gt.le]
    rw [h r (hε.trans hr_gt) (hε.trans h2r_gt) hlog]

private lemma regExp_half_cutoff_left {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    regExp R (δ / 2) (Complex.I / 2) * (((2 : H →L[ℂ] H) - R) * cutoffG R δ) =
      CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) * cutoffG R δ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hε : 0 < δ / 2 := by positivity
  have harg : regExp R (δ / 2) (Complex.I / 2) =
      NormedSpace.exp ((-2⁻¹ : ℝ) • regLog R (δ / 2)) := by
    simp only [regExp_eq_exp]
    have hc : (Complex.I / 2) * Complex.I = ((-2⁻¹ : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.I_mul_I]; push_cast; ring
    rw [hc, Complex.coe_smul]
  rw [← mul_assoc, harg, exp_smul_regLog_eq_cfc hRsa hε (-2⁻¹), sqrt_mul_two_sub_eq_cfc hR0 hR2,
    cutoffG_eq_cfc, two_sub_eq_cfc hRsa]
  rw [← cfc_mul (fun r : ℝ ↦ Real.exp ((-2⁻¹ : ℝ) * regLogFn (δ / 2) r)) (fun r : ℝ ↦ 2 - r) R
      (Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).continuousOn
      (continuous_const.sub continuous_id).continuousOn,
    ← cfc_mul (fun r : ℝ ↦ Real.exp ((-2⁻¹ : ℝ) * regLogFn (δ / 2) r) * (2 - r)) (cutoffFn δ) R
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).mul
        (continuous_const.sub continuous_id)).continuousOn
      (continuous_cutoffFn δ).continuousOn,
    ← cfc_mul (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) (cutoffFn δ) R
      (Real.continuous_sqrt.comp (continuous_id.mul
        (continuous_const.sub continuous_id))).continuousOn
      (continuous_cutoffFn δ).continuousOn]
  refine cfc_cutoff_congr hR0 hR2 hδ fun r hr_pos h2r_pos hlog ↦ ?_
  rw [hlog, neg_mul, Real.exp_neg]
  have hhalf : Real.exp (2⁻¹ * Real.log ((2 - r) / r)) = Real.sqrt ((2 - r) / r) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h2r_pos hr_pos), one_div, mul_comm]
  rw [hhalf, Real.sqrt_div h2r_pos.le, inv_div, Real.sqrt_mul hr_pos.le,
    div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr h2r_pos).ne', mul_assoc,
    Real.mul_self_sqrt h2r_pos.le]

private lemma regExp_half_cutoff_right {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    regExp R (δ / 2) (-(Complex.I / 2)) * (R * cutoffG R δ) =
      CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) * cutoffG R δ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hε : 0 < δ / 2 := by positivity
  have harg : regExp R (δ / 2) (-(Complex.I / 2)) =
      NormedSpace.exp ((2⁻¹ : ℝ) • regLog R (δ / 2)) := by
    simp only [regExp_eq_exp]
    have hc : (-(Complex.I / 2)) * Complex.I = ((2⁻¹ : ℝ) : ℂ) := by
      rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]; push_cast; ring
    rw [hc, Complex.coe_smul]
  rw [← mul_assoc, harg, exp_smul_regLog_eq_cfc hRsa hε (2⁻¹), sqrt_mul_two_sub_eq_cfc hR0 hR2,
    cutoffG_eq_cfc]
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  conv_lhs => arg 1; arg 2; rw [hRid]
  rw [← cfc_mul (fun r : ℝ ↦ Real.exp ((2⁻¹ : ℝ) * regLogFn (δ / 2) r)) (fun r : ℝ ↦ r) R
      (Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).continuousOn
      continuous_id.continuousOn,
    ← cfc_mul (fun r : ℝ ↦ Real.exp ((2⁻¹ : ℝ) * regLogFn (δ / 2) r) * r) (cutoffFn δ) R
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).mul
        continuous_id).continuousOn
      (continuous_cutoffFn δ).continuousOn,
    ← cfc_mul (fun r : ℝ ↦ Real.sqrt (r * (2 - r))) (cutoffFn δ) R
      (Real.continuous_sqrt.comp (continuous_id.mul
        (continuous_const.sub continuous_id))).continuousOn
      (continuous_cutoffFn δ).continuousOn]
  refine cfc_cutoff_congr hR0 hR2 hδ fun r hr_pos h2r_pos hlog ↦ ?_
  rw [hlog]
  have hhalf : Real.exp (2⁻¹ * Real.log ((2 - r) / r)) = Real.sqrt ((2 - r) / r) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h2r_pos hr_pos), one_div, mul_comm]
  rw [hhalf, Real.sqrt_div h2r_pos.le, Real.sqrt_mul hr_pos.le,
    div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hr_pos).ne', mul_comm (Real.sqrt r),
    mul_assoc, Real.mul_self_sqrt hr_pos.le]

private lemma regExp_one_cutoff_left {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    regExp R (δ / 2) Complex.I * (((2 : H →L[ℂ] H) - R) * cutoffG R δ) = R * cutoffG R δ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hε : 0 < δ / 2 := by positivity
  have harg : regExp R (δ / 2) Complex.I = NormedSpace.exp ((-1 : ℝ) • regLog R (δ / 2)) := by
    simp only [regExp_eq_exp]
    have hc : Complex.I * Complex.I = ((-1 : ℝ) : ℂ) := by simp
    rw [hc, Complex.coe_smul]
  rw [← mul_assoc, harg, exp_smul_regLog_eq_cfc hRsa hε (-1), cutoffG_eq_cfc, two_sub_eq_cfc hRsa]
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  rw [← cfc_mul (fun r : ℝ ↦ Real.exp ((-1 : ℝ) * regLogFn (δ / 2) r)) (fun r : ℝ ↦ 2 - r) R
      (Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).continuousOn
      (continuous_const.sub continuous_id).continuousOn,
    ← cfc_mul (fun r : ℝ ↦ Real.exp ((-1 : ℝ) * regLogFn (δ / 2) r) * (2 - r)) (cutoffFn δ) R
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).mul
        (continuous_const.sub continuous_id)).continuousOn
      (continuous_cutoffFn δ).continuousOn]
  conv_rhs => arg 1; rw [hRid]
  rw [← cfc_mul (fun r : ℝ ↦ r) (cutoffFn δ) R
    continuous_id.continuousOn (continuous_cutoffFn δ).continuousOn]
  refine cfc_cutoff_congr hR0 hR2 hδ fun r hr_pos h2r_pos hlog ↦ ?_
  rw [hlog, neg_one_mul, Real.exp_neg, Real.exp_log (div_pos h2r_pos hr_pos), inv_div]
  exact div_mul_cancel₀ r h2r_pos.ne'

private lemma regExp_one_cutoff_right {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    regExp R (δ / 2) (-Complex.I) * (R * cutoffG R δ) =
      ((2 : H →L[ℂ] H) - R) * cutoffG R δ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hε : 0 < δ / 2 := by positivity
  have harg : regExp R (δ / 2) (-Complex.I) = NormedSpace.exp ((1 : ℝ) • regLog R (δ / 2)) := by
    simp only [regExp_eq_exp]
    have hc : (-Complex.I) * Complex.I = ((1 : ℝ) : ℂ) := by simp
    rw [hc, Complex.coe_smul]
  rw [← mul_assoc, harg, exp_smul_regLog_eq_cfc hRsa hε 1, cutoffG_eq_cfc, two_sub_eq_cfc hRsa]
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  conv_lhs => arg 1; arg 2; rw [hRid]
  rw [← cfc_mul (fun r : ℝ ↦ Real.exp ((1 : ℝ) * regLogFn (δ / 2) r)) (fun r : ℝ ↦ r) R
      (Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).continuousOn
      continuous_id.continuousOn,
    ← cfc_mul (fun r : ℝ ↦ Real.exp ((1 : ℝ) * regLogFn (δ / 2) r) * r) (cutoffFn δ) R
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))).mul
        continuous_id).continuousOn
      (continuous_cutoffFn δ).continuousOn,
    ← cfc_mul (fun r : ℝ ↦ 2 - r) (cutoffFn δ) R
      (continuous_const.sub continuous_id).continuousOn (continuous_cutoffFn δ).continuousOn]
  refine cfc_cutoff_congr hR0 hR2 hδ fun r hr_pos h2r_pos hlog ↦ ?_
  rw [hlog, one_mul, Real.exp_log (div_pos h2r_pos hr_pos)]
  exact div_mul_cancel₀ (2 - r) hr_pos.ne'

private lemma norm_regExp_conj_strip_le {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (A : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) (uδ vδ : H) {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖⟪uδ, regExp R ε ((x : ℂ) + (y : ℂ) * Complex.I)
      (A (regExp R ε (-((x : ℂ) + (y : ℂ) * Complex.I)) vδ))⟫_ℂ‖ ≤
      ‖uδ‖ * ‖A‖ * ‖vδ‖ * ((max 2 ε / ε) * (max 2 ε / ε)) := by
  let M : ℝ := max 2 ε / ε
  have hsplit1 : regExp R ε ((x : ℂ) + (y : ℂ) * Complex.I) =
      regExp R ε x * NormedSpace.exp ((-y : ℝ) • regLog R ε) := by
    rw [regExp_add]
    congr 1
    simp only [regExp_eq_exp]
    have hc : ((y : ℂ) * Complex.I) * Complex.I = ((-y : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; push_cast; ring
    rw [hc, Complex.coe_smul]
  have hsplit2 : regExp R ε (-((x : ℂ) + (y : ℂ) * Complex.I)) =
      regExp R ε ((-x : ℝ) : ℂ) * NormedSpace.exp (y • regLog R ε) := by
    rw [neg_add, regExp_add, Complex.ofReal_neg]
    congr 1
    simp only [regExp_eq_exp]
    have hc : (-((y : ℂ) * Complex.I)) * Complex.I = (y : ℂ) := by
      rw [neg_mul, mul_assoc, Complex.I_mul_I]; ring
    rw [hc, Complex.coe_smul]
  have hn1 : ‖NormedSpace.exp ((-y : ℝ) • regLog R ε)‖ ≤ M :=
    norm_exp_smul_regLog_le hR0 hR2 hε (by rwa [abs_neg, abs_of_nonneg hy0])
  have hn2 : ‖NormedSpace.exp (y • regLog R ε)‖ ≤ M :=
    norm_exp_smul_regLog_le hR0 hR2 hε (by rwa [abs_of_nonneg hy0])
  have hM0 : 0 ≤ M := div_nonneg (le_trans hε.le (le_max_right 2 ε)) hε.le
  calc ‖⟪uδ, regExp R ε ((x : ℂ) + (y : ℂ) * Complex.I)
          (A (regExp R ε (-((x : ℂ) + (y : ℂ) * Complex.I)) vδ))⟫_ℂ‖
      ≤ ‖uδ‖ * ‖regExp R ε ((x : ℂ) + (y : ℂ) * Complex.I)
          (A (regExp R ε (-((x : ℂ) + (y : ℂ) * Complex.I)) vδ))‖ :=
        norm_inner_le_norm _ _
    _ = ‖uδ‖ * ‖NormedSpace.exp ((-y : ℝ) • regLog R ε)
          (A (regExp R ε ((-x : ℝ) : ℂ) (NormedSpace.exp (y • regLog R ε) vδ)))‖ := by
        rw [hsplit1, hsplit2, mul_apply_eq_comp, regExp_real_isometry, mul_apply_eq_comp]
    _ ≤ ‖uδ‖ * (M * ‖A (regExp R ε ((-x : ℝ) : ℂ) (NormedSpace.exp (y • regLog R ε) vδ))‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))
    _ ≤ ‖uδ‖ * (M * (‖A‖ *
          ‖regExp R ε ((-x : ℝ) : ℂ) (NormedSpace.exp (y • regLog R ε) vδ)‖)) := by
        gcongr
        exact A.le_opNorm _
    _ ≤ ‖uδ‖ * (M * (‖A‖ * (M * ‖vδ‖))) := by
        rw [regExp_real_isometry]
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _))
    _ = ‖uδ‖ * ‖A‖ * ‖vδ‖ * (M * M) := by ring

private lemma regExp_conj_mid {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (A : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) (u v : H) :
    ⟪((2 : H →L[ℂ] H) - R) (cutoffG R δ u),
      regExp R (δ / 2) (Complex.I / 2)
        (A (regExp R (δ / 2) (-(Complex.I / 2)) (R (cutoffG R δ v))))⟫_ℂ =
      ⟪cutoffG R δ u, (CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) * A *
        CFC.sqrt (R * ((2 : H →L[ℂ] H) - R))) (cutoffG R δ v)⟫_ℂ := by
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (R * ((2 : H →L[ℂ] H) - R))) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint
  have hleft : regExp R (δ / 2) (Complex.I / 2) (((2 : H →L[ℂ] H) - R) (cutoffG R δ u)) =
      CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) (cutoffG R δ u) :=
    DFunLike.congr_fun (regExp_half_cutoff_left hR0 hR2 hδ) u
  have hright : regExp R (δ / 2) (-(Complex.I / 2)) (R (cutoffG R δ v)) =
      CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) (cutoffG R δ v) :=
    DFunLike.congr_fun (regExp_half_cutoff_right hR0 hR2 hδ) v
  have hst : star (regExp R (δ / 2) (Complex.I / 2)) = regExp R (δ / 2) (Complex.I / 2) := by
    rw [star_regExp]; congr 1; rw [map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hst,
    hleft, hright]
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hsqrt_sa.star_eq]

private lemma regExp_conj_bot {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) (u v : H) (t : ℝ) :
    ⟪((2 : H →L[ℂ] H) - R) (cutoffG R δ u),
      regExp R (δ / 2) t (A (regExp R (δ / 2) (-(t : ℂ)) (R (cutoffG R δ v))))⟫_ℂ =
      ⟪((2 : H →L[ℂ] H) - R) (cutoffG R δ u),
        modUnitary R hR0 hR2 hRinj h2Rinj t
          (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t) (R (cutoffG R δ v))))⟫_ℂ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hε : 0 < δ / 2 := by positivity
  have hv : regExp R (δ / 2) (-(t : ℂ)) (R (cutoffG R δ v)) =
      modUnitary R hR0 hR2 hRinj h2Rinj (-t) (R (cutoffG R δ v)) := by
    have hw : R (cutoffG R δ v) = cutoffG R δ (R v) :=
      DFunLike.congr_fun (comm_mul_cutoffG hRsa δ) v
    rw [← Complex.ofReal_neg, hw,
      modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl (-t) (R v)]
  have hu : regExp R (δ / 2) (-(t : ℂ)) (((2 : H →L[ℂ] H) - R) (cutoffG R δ u)) =
      modUnitary R hR0 hR2 hRinj h2Rinj (-t) (((2 : H →L[ℂ] H) - R) (cutoffG R δ u)) := by
    have hw : ((2 : H →L[ℂ] H) - R) (cutoffG R δ u) =
        cutoffG R δ (((2 : H →L[ℂ] H) - R) u) :=
      DFunLike.congr_fun (comm_two_sub_cutoffG hRsa δ) u
    rw [← Complex.ofReal_neg, hw,
      modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl (-t) _]
  have h1 : star (regExp R (δ / 2) t) = regExp R (δ / 2) (-(t : ℂ)) := by
    rw [star_regExp]; congr 1; rw [Complex.conj_ofReal]
  rw [hv, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h1, hu,
    ← star_modUnitary, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma regExp_conj_top {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) (u v : H) (t : ℝ) :
    ⟪((2 : H →L[ℂ] H) - R) (cutoffG R δ u),
      regExp R (δ / 2) ((t : ℂ) + Complex.I)
        (A (regExp R (δ / 2) (-((t : ℂ) + Complex.I)) (R (cutoffG R δ v))))⟫_ℂ =
      ⟪R (cutoffG R δ u), modUnitary R hR0 hR2 hRinj h2Rinj t
        (A (modUnitary R hR0 hR2 hRinj h2Rinj (-t)
          (((2 : H →L[ℂ] H) - R) (cutoffG R δ v))))⟫_ℂ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hε : 0 < δ / 2 := by positivity
  have hleft_one : regExp R (δ / 2) Complex.I (((2 : H →L[ℂ] H) - R) (cutoffG R δ u)) =
      R (cutoffG R δ u) := DFunLike.congr_fun (regExp_one_cutoff_left hR0 hR2 hδ) u
  have hright_one : regExp R (δ / 2) (-Complex.I) (R (cutoffG R δ v)) =
      ((2 : H →L[ℂ] H) - R) (cutoffG R δ v) :=
    DFunLike.congr_fun (regExp_one_cutoff_right hR0 hR2 hδ) v
  rw [regExp_add, neg_add, regExp_add, mul_apply_eq_comp, mul_apply_eq_comp, hright_one]
  have hst : star (regExp R (δ / 2) t) = regExp R (δ / 2) (-(t : ℂ)) := by
    rw [star_regExp]; congr 1; rw [Complex.conj_ofReal]
  have hstI : star (regExp R (δ / 2) Complex.I) = regExp R (δ / 2) Complex.I := by
    rw [star_regExp]; congr 1; rw [Complex.conj_I, neg_neg]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hst,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstI]
  have hcomm_tI : regExp R (δ / 2) Complex.I * regExp R (δ / 2) (-(t : ℂ)) =
      regExp R (δ / 2) (-(t : ℂ)) * regExp R (δ / 2) Complex.I := by
    rw [← regExp_add, ← regExp_add, add_comm]
  have hEq1 : regExp R (δ / 2) Complex.I
        (regExp R (δ / 2) (-(t : ℂ)) (((2 : H →L[ℂ] H) - R) (cutoffG R δ u))) =
      regExp R (δ / 2) (-(t : ℂ)) (R (cutoffG R δ u)) := by
    rw [← mul_apply_eq_comp, hcomm_tI, mul_apply_eq_comp, hleft_one]
  have hv : regExp R (δ / 2) (-(t : ℂ)) (((2 : H →L[ℂ] H) - R) (cutoffG R δ v)) =
      modUnitary R hR0 hR2 hRinj h2Rinj (-t) (((2 : H →L[ℂ] H) - R) (cutoffG R δ v)) := by
    have hw : ((2 : H →L[ℂ] H) - R) (cutoffG R δ v) =
        cutoffG R δ (((2 : H →L[ℂ] H) - R) v) :=
      DFunLike.congr_fun (comm_two_sub_cutoffG hRsa δ) v
    rw [← Complex.ofReal_neg, hw,
      modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl (-t) _]
  have hu : regExp R (δ / 2) (-(t : ℂ)) (R (cutoffG R δ u)) =
      modUnitary R hR0 hR2 hRinj h2Rinj (-t) (R (cutoffG R δ u)) := by
    have hw : R (cutoffG R δ u) = cutoffG R δ (R u) :=
      DFunLike.congr_fun (comm_mul_cutoffG hRsa δ) u
    rw [← Complex.ofReal_neg, hw,
      modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl (-t) (R u)]
  rw [hEq1, hv, hu, ← star_modUnitary,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma weakModIntegral_lyapunov_cutoff {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) (u v : H) :
    ⟪cutoffG R δ u, (((2 : H →L[ℂ] H) - R) * weakModIntegral R hR0 hR2 hRinj h2Rinj A * R +
        R * weakModIntegral R hR0 hR2 hRinj h2Rinj A * ((2 : H →L[ℂ] H) - R))
        (cutoffG R δ v)⟫_ℂ =
      ⟪cutoffG R δ u, (CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) * A *
        CFC.sqrt (R * ((2 : H →L[ℂ] H) - R))) (cutoffG R δ v)⟫_ℂ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have h2Rsa : IsSelfAdjoint ((2 : H →L[ℂ] H) - R) :=
    (show IsSelfAdjoint (2 : H →L[ℂ] H) from by
      rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
      exact (IsSelfAdjoint.one (H →L[ℂ] H)).add (IsSelfAdjoint.one (H →L[ℂ] H))).sub hRsa
  have hε : 0 < δ / 2 := by positivity
  let uδ : H := ((2 : H →L[ℂ] H) - R) (cutoffG R δ u)
  let vδ : H := R (cutoffG R δ v)
  let F : ℂ → ℂ := fun z ↦ ⟪uδ, regExp R (δ / 2) z (A (regExp R (δ / 2) (-z) vδ))⟫_ℂ
  have hF_diff : Differentiable ℂ F := differentiable_regExp_conj R A (δ / 2) uδ vδ
  let C : ℝ := ‖uδ‖ * ‖A‖ * ‖vδ‖ * ((max 2 (δ / 2) / (δ / 2)) * (max 2 (δ / 2) / (δ / 2)))
  have hF_bd : ∀ x y : ℝ, 0 ≤ y → y ≤ 1 → ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C :=
    fun x y hy0 hy1 ↦ norm_regExp_conj_strip_le hR0 hR2 A hε uδ vδ hy0 hy1
  have hcauchy := cauchy_strip_cosh_integral F hF_diff C hF_bd
  have hI_bot : ⟪cutoffG R δ u,
      (((2 : H →L[ℂ] H) - R) * weakModIntegral R hR0 hR2 hRinj h2Rinj A * R) (cutoffG R δ v)⟫_ℂ =
      ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F t := by
    simp only [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      h2Rsa.star_eq, inner_weakModIntegral_apply]
    congr 1; ext t; exact congrArg _ (regExp_conj_bot hR0 hR2 hRinj h2Rinj A hδ u v t).symm
  have hI_top : ⟪cutoffG R δ u,
      (R * weakModIntegral R hR0 hR2 hRinj h2Rinj A * ((2 : H →L[ℂ] H) - R)) (cutoffG R δ v)⟫_ℂ =
      ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F (t + Complex.I) := by
    simp only [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hRsa.star_eq, inner_weakModIntegral_apply]
    congr 1; ext t; exact congrArg _ (regExp_conj_top hR0 hR2 hRinj h2Rinj A hδ u v t).symm
  have hInt (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
      Integrable (fun t : ℝ ↦
        ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F ((t : ℂ) + (y : ℂ) * Complex.I)) := by
    refine (integrable_inv_two_mul_cosh_pi.const_mul C).mono'
      (continuous_inv_two_cosh_complex.mul (hF_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hpos : 0 ≤ (2 * Real.cosh (Real.pi * t))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg zero_le_two (Real.cosh_pos _).le)
    rw [norm_mul, norm_inv_two_cosh_complex, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hF_bd t y hy0 hy1) hpos
  have hInt1 : Integrable (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F t) := by
    simpa using hInt 0 le_rfl zero_le_one
  have hInt2 : Integrable (fun t : ℝ ↦
      ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F (t + Complex.I)) := by
    simpa using hInt 1 zero_le_one le_rfl
  rw [add_apply, inner_add_right, hI_bot, hI_top, ← integral_add hInt1 hInt2]
  have hsum : (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F t +
      ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F (t + Complex.I)) =
      fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * (F t + F (t + Complex.I)) := by
    ext t; ring
  rw [hsum, hcauchy]
  exact regExp_conj_mid hR0 hR2 A hδ u v

/-- **Lyapunov equation for the weak modular integral:** for every bounded operator $A \in B(H)$,
$$(2 - R) I_1(A) R + R I_1(A) (2 - R) = \sqrt{R(2 - R)}\, A\, \sqrt{R(2 - R)}.$$ -/
theorem weakModIntegral_lyapunov {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (A : H →L[ℂ] H) :
    ((2 : H →L[ℂ] H) - R) * weakModIntegral R hR0 hR2 hRinj h2Rinj A * R +
      R * weakModIntegral R hR0 hR2 hRinj h2Rinj A * ((2 : H →L[ℂ] H) - R) =
    CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) * A * CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  have hGu := tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj u
  have hGv := tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj v
  let I1 := weakModIntegral R hR0 hR2 hRinj h2Rinj A
  let S := CFC.sqrt (R * ((2 : H →L[ℂ] H) - R))
  let LHS := ((2 : H →L[ℂ] H) - R) * I1 * R + R * I1 * ((2 : H →L[ℂ] H) - R)
  let RHS := S * A * S
  have hL : Tendsto (fun n : ℕ ↦ ⟪cutoffG R ((n + 1 : ℝ)⁻¹) u,
      LHS (cutoffG R ((n + 1 : ℝ)⁻¹) v)⟫_ℂ) atTop (𝓝 ⟪u, LHS v⟫_ℂ) :=
    hGu.inner ((LHS.continuous.tendsto v).comp hGv)
  have hR : Tendsto (fun n : ℕ ↦ ⟪cutoffG R ((n + 1 : ℝ)⁻¹) u,
      RHS (cutoffG R ((n + 1 : ℝ)⁻¹) v)⟫_ℂ) atTop (𝓝 ⟪u, RHS v⟫_ℂ) :=
    hGu.inner ((RHS.continuous.tendsto v).comp hGv)
  exact tendsto_nhds_unique hL
    (hR.congr fun n ↦ (weakModIntegral_lyapunov_cutoff hR0 hR2 hRinj h2Rinj A (by positivity)
      u v).symm)

/-- **Lyapunov uniqueness:** if $(2 - R) Z R + R Z (2 - R) = 0$, then $Z = 0$. -/
theorem lyapunov_unique {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    {Z : H →L[ℂ] H}
    (hZ : ((2 : H →L[ℂ] H) - R) * Z * R + R * Z * ((2 : H →L[ℂ] H) - R) = 0) :
    Z = 0 := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hGZG (δ : ℝ) (hδ : 0 < δ) : cutoffG R δ * Z * cutoffG R δ = 0 := by
    let ε : ℝ := δ / 2
    have hε : 0 < ε := by positivity
    let G := cutoffG R δ
    let X := G * Z * G
    let dFn : ℝ → ℝ := fun r ↦ max (2 - r) ε / max r ε
    let invFn : ℝ → ℝ := fun r ↦ (max r ε)⁻¹
    have hdFn_cont : Continuous dFn :=
      (continuous_const.sub continuous_id |>.max continuous_const).div
        (continuous_id.max continuous_const) fun r ↦ (lt_of_lt_of_le hε (le_max_right r ε)).ne'
    have hinvFn_cont : Continuous invFn :=
      (continuous_id.max continuous_const).inv₀ fun r ↦
        (lt_of_lt_of_le hε (le_max_right r ε)).ne'
    let B : H →L[ℂ] H := cfc dFn R
    let Rinv : H →L[ℂ] H := cfc invFn R
    have hcomm_R_G : R * G = G * R := comm_mul_cutoffG hRsa δ
    have hcomm_2R_G : ((2 : H →L[ℂ] H) - R) * G = G * ((2 : H →L[ℂ] H) - R) :=
      comm_two_sub_cutoffG hRsa δ
    have hRinv_R_G : Rinv * R * G = G := by
      have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
      dsimp only [Rinv, G, cutoffG_eq_cfc]
      conv_lhs => arg 1; arg 2; rw [hRid]
      rw [← cfc_mul invFn (fun r : ℝ ↦ r) R hinvFn_cont.continuousOn continuous_id.continuousOn,
        ← cfc_mul (fun r : ℝ ↦ invFn r * r) (cutoffFn δ) R
          (hinvFn_cont.mul continuous_id).continuousOn
          (continuous_cutoffFn δ).continuousOn]
      refine cfc_congr fun r hr ↦ ?_
      obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
      by_cases hle : r * (2 - r) ≤ δ
      · simp [cutoffFn_eq_zero_of_le hδ hle]
      · push Not at hle
        have hr_gt : ε < r := by dsimp [ε]; nlinarith
        have hr_pos : 0 < r := hε.trans hr_gt
        simp [invFn, max_eq_left hr_gt.le, inv_mul_cancel₀ hr_pos.ne']
    have hG_R_Rinv : G * R * Rinv = G := by
      have hcomm1 : Rinv * (R * G) = (R * G) * Rinv := by
        have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
        dsimp only [Rinv, G, cutoffG_eq_cfc]
        conv_lhs => arg 2; arg 1; rw [hRid]
        conv_rhs => arg 1; arg 1; rw [hRid]
        rw [← cfc_mul (fun r : ℝ ↦ r) (cutoffFn δ) R
            continuous_id.continuousOn (continuous_cutoffFn δ).continuousOn,
          ← cfc_mul invFn (fun r : ℝ ↦ r * cutoffFn δ r) R hinvFn_cont.continuousOn
            (continuous_id.mul (continuous_cutoffFn δ)).continuousOn,
          ← cfc_mul (fun r : ℝ ↦ r * cutoffFn δ r) invFn R
            (continuous_id.mul (continuous_cutoffFn δ)).continuousOn
            hinvFn_cont.continuousOn]
        exact cfc_congr fun _ _ ↦ mul_comm _ _
      calc G * R * Rinv = R * G * Rinv := by rw [hcomm_R_G]
        _ = Rinv * (R * G) := hcomm1.symm
        _ = Rinv * R * G := by rw [mul_assoc]
        _ = G := hRinv_R_G
    have hRinv_2R_G : Rinv * ((2 : H →L[ℂ] H) - R) * G = B * G := by
      dsimp only [Rinv, B, G, cutoffG_eq_cfc]
      rw [two_sub_eq_cfc hRsa,
        ← cfc_mul invFn (fun r : ℝ ↦ 2 - r) R hinvFn_cont.continuousOn
          (continuous_const.sub continuous_id).continuousOn,
        ← cfc_mul (fun r : ℝ ↦ invFn r * (2 - r)) (cutoffFn δ) R
          (hinvFn_cont.mul (continuous_const.sub continuous_id)).continuousOn
          (continuous_cutoffFn δ).continuousOn,
        ← cfc_mul dFn (cutoffFn δ) R hdFn_cont.continuousOn (continuous_cutoffFn δ).continuousOn]
      refine cfc_congr fun r hr ↦ ?_
      obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
      by_cases hle : r * (2 - r) ≤ δ
      · simp [cutoffFn_eq_zero_of_le hδ hle]
      · push Not at hle
        have hr_gt : ε < r := by dsimp [ε]; nlinarith
        have h2r_gt : ε < 2 - r := by dsimp [ε]; nlinarith
        simp only [invFn, dFn, max_eq_left hr_gt.le, max_eq_left h2r_gt.le]
        ring
    have hG_2R_Rinv : G * ((2 : H →L[ℂ] H) - R) * Rinv = G * B := by
      dsimp only [Rinv, B, G, cutoffG_eq_cfc]
      rw [two_sub_eq_cfc hRsa,
        ← cfc_mul (cutoffFn δ) (fun r : ℝ ↦ 2 - r) R (continuous_cutoffFn δ).continuousOn
          (continuous_const.sub continuous_id).continuousOn,
        ← cfc_mul (fun r : ℝ ↦ cutoffFn δ r * (2 - r)) invFn R
          ((continuous_cutoffFn δ).mul (continuous_const.sub continuous_id)).continuousOn
          hinvFn_cont.continuousOn,
        ← cfc_mul (cutoffFn δ) dFn R (continuous_cutoffFn δ).continuousOn hdFn_cont.continuousOn]
      refine cfc_congr fun r hr ↦ ?_
      obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
      by_cases hle : r * (2 - r) ≤ δ
      · simp [cutoffFn_eq_zero_of_le hδ hle]
      · push Not at hle
        have hr_gt : ε < r := by dsimp [ε]; nlinarith
        have h2r_gt : ε < 2 - r := by dsimp [ε]; nlinarith
        simp only [invFn, dFn, max_eq_left hr_gt.le, max_eq_left h2r_gt.le]
        ring
    have hBX : B * X + X * B = 0 := by
      have h1 : Rinv * G * (((2 : H →L[ℂ] H) - R) * Z * R + R * Z * ((2 : H →L[ℂ] H) - R)) *
          G * Rinv = 0 := by rw [hZ]; simp
      have hT1 : Rinv * G * (((2 : H →L[ℂ] H) - R) * Z * R) * G * Rinv = B * X := by
        calc Rinv * G * (((2 : H →L[ℂ] H) - R) * Z * R) * G * Rinv
            = (Rinv * (G * ((2 : H →L[ℂ] H) - R))) * Z * (R * G * Rinv) := by noncomm_ring
          _ = (Rinv * (((2 : H →L[ℂ] H) - R) * G)) * Z * (G * R * Rinv) := by
              rw [hcomm_2R_G, hcomm_R_G]
          _ = (Rinv * ((2 : H →L[ℂ] H) - R) * G) * Z * (G * R * Rinv) := by noncomm_ring
          _ = (B * G) * Z * G := by rw [hRinv_2R_G, hG_R_Rinv]
          _ = B * X := by dsimp only [X]; noncomm_ring
      have hT2 : Rinv * G * (R * Z * ((2 : H →L[ℂ] H) - R)) * G * Rinv = X * B := by
        calc Rinv * G * (R * Z * ((2 : H →L[ℂ] H) - R)) * G * Rinv
            = (Rinv * (G * R)) * Z * (((2 : H →L[ℂ] H) - R) * G * Rinv) := by noncomm_ring
          _ = (Rinv * (R * G)) * Z * (G * ((2 : H →L[ℂ] H) - R) * Rinv) := by
              rw [hcomm_R_G, hcomm_2R_G]
          _ = (Rinv * R * G) * Z * (G * ((2 : H →L[ℂ] H) - R) * Rinv) := by noncomm_ring
          _ = G * Z * (G * B) := by rw [hRinv_R_G, hG_2R_Rinv]
          _ = X * B := by dsimp only [X]; noncomm_ring
      rw [mul_add, add_mul, add_mul, hT1, hT2] at h1
      exact h1
    let g : ℝ → (H →L[ℂ] H) :=
      fun s ↦ NormedSpace.exp ((-s) • B) * X * NormedSpace.exp ((-s) • B)
    have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • B))
          (NormedSpace.exp ((-s) • B) * (-B)) s := by
        have h := hasDerivAt_exp_smul_const (-B) s
        convert h using 1
        · ext t; simp [smul_neg, neg_smul]
        · simp [smul_neg, neg_smul]
      have h2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • B))
          ((-B) * NormedSpace.exp ((-s) • B)) s := by
        have h := hasDerivAt_exp_smul_const' (-B) s
        convert h using 1
        · ext t; simp [smul_neg, neg_smul]
        · simp [smul_neg, neg_smul]
      have hprod := (h1.mul_const X).mul h2
      convert hprod using 1
      calc (0 : H →L[ℂ] H) = -(NormedSpace.exp ((-s) • B) * (B * X + X * B) *
            NormedSpace.exp ((-s) • B)) := by rw [hBX]; simp
        _ = NormedSpace.exp ((-s) • B) * (-B) * X * NormedSpace.exp ((-s) • B) +
            NormedSpace.exp ((-s) • B) * X * ((-B) * NormedSpace.exp ((-s) • B)) := by
            noncomm_ring
    have hg_const (s : ℝ) : g s = X := by
      have h := is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
        (fun t ↦ (hg_deriv t).deriv) s 0
      simpa [g] using h
    let c : ℝ := ε / max 2 ε
    have hc_pos : 0 < c := div_pos hε (lt_of_lt_of_le (by norm_num) (le_max_left 2 ε))
    have hexp_norm (s : ℝ) (hs : 0 ≤ s) :
        ‖NormedSpace.exp ((-s) • B)‖ ≤ Real.exp (-(s * c)) := by
      have h1 : (-s) • B = cfc (fun r : ℝ ↦ (-s) * dFn r) R := by
        dsimp only [B]
        rw [← cfc_const_mul (-s) dFn R hdFn_cont.continuousOn]
      have hsa : IsSelfAdjoint ((-s) • B) := by rw [h1]; exact cfc_predicate _ R
      rw [← CFC.real_exp_eq_normedSpace_exp hsa, h1,
        ← cfc_comp' Real.exp (fun r : ℝ ↦ (-s) * dFn r) R
          Real.continuous_exp.continuousOn (continuous_const.mul hdFn_cont).continuousOn]
      refine norm_cfc_le (Real.exp_nonneg _) fun r hr ↦ ?_
      obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      have hd_ge : c ≤ dFn r := by
        dsimp only [c, dFn]
        refine div_le_div₀ (le_trans hε.le (le_max_right (2 - r) ε)) (le_max_right (2 - r) ε)
          (lt_of_lt_of_le hε (le_max_right r ε)) (max_le_max hr2 le_rfl)
      nlinarith
    have hX_le (s : ℝ) (hs : 0 ≤ s) : ‖X‖ ≤ Real.exp (-(2 * s * c)) * ‖X‖ := by
      have hEq : X = g s := (hg_const s).symm
      conv_lhs => rw [hEq]
      calc ‖NormedSpace.exp ((-s) • B) * X * NormedSpace.exp ((-s) • B)‖
          ≤ ‖NormedSpace.exp ((-s) • B) * X‖ * ‖NormedSpace.exp ((-s) • B)‖ :=
            norm_mul_le _ _
        _ ≤ (‖NormedSpace.exp ((-s) • B)‖ * ‖X‖) * ‖NormedSpace.exp ((-s) • B)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (Real.exp (-(s * c)) * ‖X‖) * Real.exp (-(s * c)) := by
            gcongr
            · exact hexp_norm s hs
            · exact hexp_norm s hs
        _ = (Real.exp (-(s * c)) * Real.exp (-(s * c))) * ‖X‖ := by ring
        _ = Real.exp (-(2 * s * c)) * ‖X‖ := by rw [← Real.exp_add]; congr 2; ring
    have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * s * c)) * ‖X‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ -(2 * s * c)) atTop atBot := by
        have hpos : 0 < 2 * c := by positivity
        have h2 : Tendsto (fun s : ℝ ↦ (2 * c) * s) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hpos tendsto_id
        have h3 : (fun s : ℝ ↦ -(2 * s * c)) = (fun x : ℝ ↦ -x) ∘ (fun s : ℝ ↦ (2 * c) * s) := by
          ext s; simp only [Function.comp_apply]; ring
        rw [h3]
        exact tendsto_neg_atTop_atBot.comp h2
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖X‖
    have hX0 : ‖X‖ ≤ 0 :=
      ge_of_tendsto hlim (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ hX_le s hs)
    exact norm_le_zero_iff.mp hX0
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  have hGu := tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj u
  have hGv := tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj v
  have hlim : Tendsto (fun n : ℕ ↦
      ⟪cutoffG R ((n + 1 : ℝ)⁻¹) u, Z (cutoffG R ((n + 1 : ℝ)⁻¹) v)⟫_ℂ)
      atTop (𝓝 ⟪u, Z v⟫_ℂ) :=
    hGu.inner ((Z.continuous.tendsto v).comp hGv)
  have hzero : ∀ n : ℕ,
      ⟪cutoffG R ((n + 1 : ℝ)⁻¹) u, Z (cutoffG R ((n + 1 : ℝ)⁻¹) v)⟫_ℂ = 0 := by
    intro n
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_cutoffG R _).star_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      hGZG _ (by positivity), zero_apply, inner_zero_right]
  simp only [hzero] at hlim
  rw [zero_apply, inner_zero_right]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Scaling law for the modular unitary group:** for $\lambda > 0$ and
$R_\lambda = \frac{2\lambda R}{(2 - R) + \lambda R}$, we have
$U_t(R_\lambda) = e^{-i t \log \lambda}\, U_t(R)$. -/
theorem modUnitary_scaling {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    {lam : ℝ} (hlam : 0 < lam)
    {Rlam : H →L[ℂ] H} (hRlam0 : 0 ≤ Rlam) (hRlam2 : Rlam ≤ 2)
    (hRlaminj : Function.Injective Rlam) (h2Rlaminj : Function.Injective ((2 : H →L[ℂ] H) - Rlam))
    (hRlam_eq : Rlam = cfc (fun r : ℝ ↦ (2 * lam * r) / max ((2 - r) + lam * r) (min 1 lam)) R)
    (t : ℝ) :
    modUnitary Rlam hRlam0 hRlam2 hRlaminj h2Rlaminj t =
      Complex.exp (-((t * Real.log lam : ℝ) : ℂ) * Complex.I) •
        modUnitary R hR0 hR2 hRinj h2Rinj t := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  let flam : ℝ → ℝ := fun r ↦ (2 * lam * r) / max ((2 - r) + lam * r) (min 1 lam)
  have hflam_cont : Continuous flam := by
    have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
    refine (continuous_const.mul continuous_id).div
      (((continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)).max
        continuous_const) fun r ↦ (lt_of_lt_of_le hmin_pos (le_max_right _ _)).ne'
  have hden_ge (r : ℝ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) : min 1 lam ≤ (2 - r) + lam * r := by
    by_cases h1 : lam ≤ 1
    · rw [min_eq_right h1]; nlinarith
    · push Not at h1; rw [min_eq_left h1.le]; nlinarith
  have hcutoff_eq (δ : ℝ) (hδ : 0 < δ) (x : H) :
      modUnitary Rlam hRlam0 hRlam2 hRlaminj h2Rlaminj t (cutoffG R δ x) =
        Complex.exp (-((t * Real.log lam : ℝ) : ℂ) * Complex.I) •
          modUnitary R hR0 hR2 hRinj h2Rinj t (cutoffG R δ x) := by
    let δ' : ℝ := 2 * lam * δ / (2 + 2 * lam) ^ 2
    have hδ' : 0 < δ' := by positivity
    let ε : ℝ := min (δ / 2) (δ' / 2)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hG_abs : cutoffG Rlam δ' * cutoffG R δ = cutoffG R δ := by
      rw [cutoffG_eq_cfc, cutoffG_eq_cfc, hRlam_eq,
        ← cfc_comp' (cutoffFn δ') flam R
            (continuous_cutoffFn δ').continuousOn hflam_cont.continuousOn,
        ← cfc_mul (fun r : ℝ ↦ cutoffFn δ' (flam r)) (cutoffFn δ) R
          ((continuous_cutoffFn δ').comp hflam_cont).continuousOn
          (continuous_cutoffFn δ).continuousOn]
      refine cfc_congr fun r hr ↦ ?_
      obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
      by_cases hle : r * (2 - r) ≤ δ
      · simp [cutoffFn_eq_zero_of_le hδ hle]
      · push Not at hle
        have hden_eq : max ((2 - r) + lam * r) (min 1 lam) = (2 - r) + lam * r :=
          max_eq_left (hden_ge r hr0 hr2)
        have hden_pos : 0 < (2 - r) + lam * r :=
          lt_of_lt_of_le (lt_min zero_lt_one hlam) (hden_ge r hr0 hr2)
        have hden_le : (2 - r) + lam * r ≤ 2 + 2 * lam := by nlinarith
        have hprod : flam r * (2 - flam r) =
            4 * lam * (r * (2 - r)) / ((2 - r) + lam * r) ^ 2 := by
          dsimp only [flam]; rw [hden_eq]
          field_simp [hden_pos.ne']
          ring
        have hge : 2 * δ' ≤ flam r * (2 - flam r) := by
          rw [hprod]
          have hnum : 2 * (2 * lam * δ) ≤ 4 * lam * (r * (2 - r)) := by nlinarith
          have hden_sq : ((2 - r) + lam * r) ^ 2 ≤ (2 + 2 * lam) ^ 2 :=
            pow_le_pow_left₀ hden_pos.le hden_le 2
          calc 2 * δ' = (4 * lam * δ) / (2 + 2 * lam) ^ 2 := by dsimp only [δ']; ring
            _ ≤ (4 * lam * (r * (2 - r))) / ((2 - r) + lam * r) ^ 2 :=
                div_le_div₀ (by positivity) (by linarith) (pow_pos hden_pos 2) hden_sq
        rw [cutoffFn_eq_one_of_ge hδ' hge, one_mul]
    have hLHS : modUnitary Rlam hRlam0 hRlam2 hRlaminj h2Rlaminj t (cutoffG R δ x) =
        (regExp Rlam ε t * cutoffG R δ) x := by
      have h1 : cutoffG R δ x = cutoffG Rlam δ' (cutoffG R δ x) := by
        simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hG_abs x).symm
      conv_lhs => rw [h1]
      rw [modUnitary_cutoffG_apply hRlam0 hRlam2 hRlaminj h2Rlaminj hδ' hε (min_le_right _ _) t _,
        ← h1, mul_apply_eq_comp]
    have hRHS : Complex.exp (-((t * Real.log lam : ℝ) : ℂ) * Complex.I) •
          modUnitary R hR0 hR2 hRinj h2Rinj t (cutoffG R δ x) =
        (Complex.exp (-((t * Real.log lam : ℝ) : ℂ) * Complex.I) •
          (regExp R ε t * cutoffG R δ)) x := by
      rw [modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε (min_le_left _ _) t x]
      rfl
    rw [hLHS, hRHS]
    congr 1
    have hGc : cutoffG R δ = cfc (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R :=
      cutoffG_eq_cfc_complex hR0 δ
    have hLlam : regLog Rlam ε = cfc (fun r : ℝ ↦ regLogFn ε (flam r)) R := by
      rw [regLog_eq_cfc, hRlam_eq,
        ← cfc_comp' (regLogFn ε) flam R
            (continuous_regLogFn hε).continuousOn hflam_cont.continuousOn]
    have hExplam : regExp Rlam ε t =
        cfc (fun w : ℂ ↦
          Complex.exp ((t : ℂ) * Complex.I * (regLogFn ε (flam w.re) : ℂ))) R := by
      have hLsa : IsSelfAdjoint (regLog Rlam ε) := cfc_predicate (regLogFn ε) Rlam
      have hLnorm : IsStarNormal (((t : ℂ) * Complex.I) • regLog Rlam ε) := by
        rw [isStarNormal_iff, commute_iff_eq, star_smul, hLsa.star_eq, smul_mul_smul_comm,
          smul_mul_smul_comm, mul_comm]
      rw [regExp_eq_exp, ← CFC.complex_exp_eq_normedSpace_exp hLnorm]
      have hLc : ((t : ℂ) * Complex.I) • regLog Rlam ε =
          cfc (fun w : ℂ ↦ ((t : ℂ) * Complex.I) * (regLogFn ε (flam w.re) : ℂ)) R := by
        have hLreal : regLog Rlam ε = cfc (fun w : ℂ ↦ (regLogFn ε (flam w.re) : ℂ)) R := by
          rw [hLlam]; exact cfc_real_eq_cfc_re hRsa (fun r : ℝ ↦ regLogFn ε (flam r))
        rw [hLreal, ← cfc_const_mul ((t : ℂ) * Complex.I)
          (fun w : ℂ ↦ (regLogFn ε (flam w.re) : ℂ)) R
          (Complex.continuous_ofReal.comp
            (((continuous_regLogFn hε).comp hflam_cont).comp Complex.continuous_re)).continuousOn]
      rw [hLc, ← cfc_comp' Complex.exp
        (fun w : ℂ ↦ ((t : ℂ) * Complex.I) * (regLogFn ε (flam w.re) : ℂ)) R
        Complex.continuous_exp.continuousOn
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_regLogFn hε).comp hflam_cont).comp Complex.continuous_re))).continuousOn]
    rw [hExplam, regExp_eq_cfc_complex hR0 hε t, hGc,
      ← cfc_mul
        (fun w : ℂ ↦ Complex.exp ((t : ℂ) * Complex.I * (regLogFn ε (flam w.re) : ℂ)))
        (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_regLogFn hε).comp hflam_cont).comp Complex.continuous_re)))).continuousOn
        (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
          Complex.continuous_re)).continuousOn,
      ← cfc_mul
        (fun w : ℂ ↦ Complex.exp ((t : ℂ) * Complex.I * (regLogFn ε w.re : ℂ)))
        (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_regLogFn hε).comp Complex.continuous_re)))).continuousOn
        (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
          Complex.continuous_re)).continuousOn,
      ← cfc_const_mul (Complex.exp (-((t * Real.log lam : ℝ) : ℂ) * Complex.I))
        (fun w : ℂ ↦ Complex.exp ((t : ℂ) * Complex.I * (regLogFn ε w.re : ℂ)) *
          (cutoffFn δ w.re : ℂ)) R
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_regLogFn hε).comp Complex.continuous_re)))).mul
          (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
            Complex.continuous_re))).continuousOn]
    refine cfc_congr fun w hw ↦ ?_
    have hwR : w.re ∈ spectrum ℝ R := by
      have hre := hRsa.mem_spectrum_eq_re hw
      have hmem : (w.re : ℂ) ∈ spectrum ℂ R := by rwa [hre] at hw
      exact (spectrum.algebraMap_mem_iff ℝ).mp hmem
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 w.re hwR
    by_cases hle : w.re * (2 - w.re) ≤ δ
    · simp [cutoffFn_eq_zero_of_le hδ hle]
    · push Not at hle
      have hr_gt : ε < w.re := lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
      have h2r_gt : ε < 2 - w.re := lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
      have hr_pos : 0 < w.re := hε.trans hr_gt
      have h2r_pos : 0 < 2 - w.re := hε.trans h2r_gt
      have hden_eq : max ((2 - w.re) + lam * w.re) (min 1 lam) = (2 - w.re) + lam * w.re :=
        max_eq_left (hden_ge w.re hr0 hr2)
      have hden_pos : 0 < (2 - w.re) + lam * w.re :=
        lt_of_lt_of_le (lt_min zero_lt_one hlam) (hden_ge w.re hr0 hr2)
      have hden_le : (2 - w.re) + lam * w.re ≤ 2 + 2 * lam := by nlinarith
      have hf_eq : flam w.re = 2 * lam * w.re / ((2 - w.re) + lam * w.re) := by
        dsimp only [flam]; rw [hden_eq]
      have h2f_eq : 2 - flam w.re = 2 * (2 - w.re) / ((2 - w.re) + lam * w.re) := by
        rw [hf_eq]; field_simp [hden_pos.ne']; ring
      have hf_pos : 0 < flam w.re := by rw [hf_eq]; positivity
      have h2f_pos : 0 < 2 - flam w.re := by rw [h2f_eq]; positivity
      have hf_le2 : flam w.re ≤ 2 := by linarith
      have hfprod : 2 * δ' ≤ flam w.re * (2 - flam w.re) := by
        rw [h2f_eq, hf_eq]
        have hprod : 2 * lam * w.re / ((2 - w.re) + lam * w.re) *
            (2 * (2 - w.re) / ((2 - w.re) + lam * w.re)) =
            4 * lam * (w.re * (2 - w.re)) / ((2 - w.re) + lam * w.re) ^ 2 := by
          rw [div_mul_div_comm, ← sq]; ring
        rw [hprod]
        have hden_sq : ((2 - w.re) + lam * w.re) ^ 2 ≤ (2 + 2 * lam) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hden_le 2
        calc 2 * δ' = (4 * lam * δ) / (2 + 2 * lam) ^ 2 := by dsimp only [δ']; ring
          _ ≤ (4 * lam * (w.re * (2 - w.re))) / ((2 - w.re) + lam * w.re) ^ 2 :=
              div_le_div₀ (by positivity) (by nlinarith) (pow_pos hden_pos 2) hden_sq
      have hf_gt : ε < flam w.re := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
      have h2f_gt : ε < 2 - flam w.re := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
      have hlog_eq : regLogFn ε (flam w.re) = regLogFn ε w.re - Real.log lam := by
        simp only [regLogFn_eq]
        rw [max_eq_left h2f_gt.le, max_eq_left hf_gt.le, max_eq_left h2r_gt.le,
          max_eq_left hr_gt.le, h2f_eq, hf_eq]
        have hfrac : (2 * (2 - w.re) / ((2 - w.re) + lam * w.re)) /
            (2 * lam * w.re / ((2 - w.re) + lam * w.re)) = ((2 - w.re) / w.re) / lam := by
          field_simp [hden_pos.ne', hlam.ne', hr_pos.ne']
        rw [hfrac, Real.log_div (div_pos h2r_pos hr_pos).ne' hlam.ne']
      simp only [hlog_eq, Complex.ofReal_sub]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
  ext x
  have hG := tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj x
  have hL := ((modUnitary Rlam hRlam0 hRlam2 hRlaminj h2Rlaminj t).continuous.tendsto x).comp hG
  have hR := ((Complex.exp (-((t * Real.log lam : ℝ) : ℂ) * Complex.I) •
    modUnitary R hR0 hR2 hRinj h2Rinj t).continuous.tendsto x).comp hG
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hcutoff_eq _ (by positivity) x).symm)

/-- **Key membership corollary:** for every $x' \in M'$, the weak modular integral
$I_1(J x'^* J)$ equals $\tfrac{1}{2}\Phi(x')$, and hence belongs to $M$. -/
theorem weakModIntegral_conjJ_star_mem {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) :
    weakModIntegral (opR M Ω) (opR_nonneg M Ω) (opR_le_two M Ω)
      (opR_injective hcyc) (two_sub_opR_injective hcyc hsep)
      ((conjJ M Ω hcyc hsep).comp ((star x').comp (conjJ M Ω hcyc hsep))) ∈ M := by
  let R := opR M Ω
  let A : H →L[ℂ] H := (conjJ M Ω hcyc hsep).comp ((star x').comp (conjJ M Ω hcyc hsep))
  let I1 := weakModIntegral R (opR_nonneg M Ω) (opR_le_two M Ω)
    (opR_injective hcyc) (two_sub_opR_injective hcyc hsep) A
  let x := (2⁻¹ : ℂ) • sakaiMap M Ω hcyc x'
  have hI1_lyap : ((2 : H →L[ℂ] H) - R) * I1 * R + R * I1 * ((2 : H →L[ℂ] H) - R) =
      modT M Ω * A * modT M Ω :=
    weakModIntegral_lyapunov (opR_nonneg M Ω) (opR_le_two M Ω)
      (opR_injective hcyc) (two_sub_opR_injective hcyc hsep) A
  have hx_lyap : ((2 : H →L[ℂ] H) - R) * x * R + R * x * ((2 : H →L[ℂ] H) - R) =
      modT M Ω * A * modT M Ω :=
    tomita_lyapunov_identity hcyc hsep hx'
  have hZ : ((2 : H →L[ℂ] H) - R) * (I1 - x) * R +
      R * (I1 - x) * ((2 : H →L[ℂ] H) - R) = 0 := by
    calc ((2 : H →L[ℂ] H) - R) * (I1 - x) * R + R * (I1 - x) * ((2 : H →L[ℂ] H) - R)
        = (((2 : H →L[ℂ] H) - R) * I1 * R + R * I1 * ((2 : H →L[ℂ] H) - R)) -
          (((2 : H →L[ℂ] H) - R) * x * R + R * x * ((2 : H →L[ℂ] H) - R)) := by noncomm_ring
      _ = 0 := by rw [hI1_lyap, hx_lyap, sub_self]
  have hEq : I1 = x := sub_eq_zero.mp (lyapunov_unique (opR_nonneg M Ω) (opR_le_two M Ω)
    (opR_injective hcyc) (two_sub_opR_injective hcyc hsep) hZ)
  rw [show weakModIntegral (opR M Ω) (opR_nonneg M Ω) (opR_le_two M Ω)
    (opR_injective hcyc) (two_sub_opR_injective hcyc hsep)
    ((conjJ M Ω hcyc hsep).comp ((star x').comp (conjJ M Ω hcyc hsep))) = I1 from rfl, hEq]
  exact SMulMemClass.smul_mem _ (sakaiMap_mem hcyc hx')

end ModularLyapunov

end VonNeumannAlgebra

end
