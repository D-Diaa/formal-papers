module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.FractionalHarmonic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Balakrishnan Pointwise Bounds, Isotropic Scaling, and Exact Inversion

This module develops the scaling and inversion calculus for the vertical Balakrishnan fractional
operators `balakrishnanNeg`, `balakrishnanPos`, and `balakrishnanOp` from `FractionalHarmonic`:

1. **Scaled Beta integral on `(0, ρ)` and pointwise gradient bounds**:
   for `β ∈ (0, 1)` and harmonic `u` with `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}`,
   `‖∇ (balakrishnanNeg β u)(x, t)‖ ≤ C t^{γ + β - 1}` (`γ < 1 - β`) and
   `‖∇ (balakrishnanPos β u)(x, t)‖ ≤ C t^{γ - β - 1}` (`γ < 1 + β`).
2. **Exact isotropic dilation scaling**:
   `∇ (balakrishnanOp α (D_c u))(x, t) = c ^ (1 - α) • ∇ (balakrishnanOp α u)(c • x, c * t)`
   for every `c > 0`, `α ∈ (-1, 1)`, and harmonic `u` with `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}`
   (`γ < 1 - α`).
3. **Exact left and right inversion modulo constants**:
   for `α ∈ (-1, 1)` and harmonic `u` with `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` (`γ < min 1 (1 - α)`),
   `fderiv (balakrishnanOp (-α) (balakrishnanOp α u)) = fderiv u` everywhere on `E × (0, ∞)`,
   hence `balakrishnanOp (-α) (balakrishnanOp α u) = u + const`.

## Main declarations

* `MeasureTheory.integral_rpow_mul_sub_rpow_Ioo`.
* `MeasureTheory.norm_fderiv_balakrishnanNeg_le_of_grad_bound`,
  `MeasureTheory.norm_fderiv_balakrishnanPos_le_of_grad_bound`.
* `MeasureTheory.fderiv_balakrishnanOp_isotropicDilation`,
  `MeasureTheory.totalGradNormSq_balakrishnanOp_isotropicDilation`.
* `MeasureTheory.fderiv_balakrishnanPos_balakrishnanNeg`,
  `MeasureTheory.fderiv_balakrishnanNeg_balakrishnanPos`,
  `MeasureTheory.fderiv_balakrishnanOp_neg_balakrishnanOp`,
  `MeasureTheory.exists_eq_add_const_balakrishnanOp_neg_balakrishnanOp`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_be {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-- Scaled Beta integral on `(0, ρ)`:
`∫_{s ∈ (0, ρ)} s^{a - 1} (ρ - s)^{b - 1} ds = ρ^{a + b - 1} Γ(a) Γ(b) / Γ(a + b)`. -/
theorem integral_rpow_mul_sub_rpow_Ioo {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) :
    ∫ s in Ioo (0 : ℝ) ρ, s ^ (a - 1) * (ρ - s) ^ (b - 1) =
      ρ ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ s ^ (a - 1) * (ρ - s) ^ (b - 1)) (a := 0) (b := 1) hρ.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have h1 : ∫ s in (0 : ℝ)..ρ, s ^ (a - 1) * (ρ - s) ^ (b - 1) =
      ρ * ∫ u in (0 : ℝ)..1, (ρ * u) ^ (a - 1) * (ρ - ρ * u) ^ (b - 1) := by
    have hρne : ρ ≠ 0 := hρ.ne'
    calc ∫ s in (0 : ℝ)..ρ, s ^ (a - 1) * (ρ - s) ^ (b - 1)
      _ = ρ * (ρ⁻¹ * ∫ s in (0 : ℝ)..ρ, s ^ (a - 1) * (ρ - s) ^ (b - 1)) := by field_simp
      _ = _ := by rw [← hsub]
  rw [h1]
  have hcongr : ∫ u in (0 : ℝ)..1, (ρ * u) ^ (a - 1) * (ρ - ρ * u) ^ (b - 1) =
      ∫ u in (0 : ℝ)..1, (ρ ^ (a - 1) * ρ ^ (b - 1)) * (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    rw [show ρ - ρ * u = ρ * (1 - u) by ring, Real.mul_rpow hρ.le hu0,
      Real.mul_rpow hρ.le hu1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb, ProbabilityTheory.beta, ← mul_assoc]
  congr 1
  calc ρ * (ρ ^ (a - 1) * ρ ^ (b - 1))
    _ = ρ ^ (1 : ℝ) * ρ ^ (a - 1) * ρ ^ (b - 1) := by rw [Real.rpow_one, mul_assoc]
    _ = ρ ^ (1 + (a - 1) + (b - 1)) := by rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    _ = ρ ^ (a + b - 1) := by congr 1; ring

/-! ### 1. Pointwise gradient bounds and exact isotropic dilation scaling -/

section ScalingAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_vertical_slice (x : E) (s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ WithLp.toLp 2 (x, σ)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) s := by
  let inrLp : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) s).fun_add
    (inrLp.hasFDerivAt (x := s))).hasDerivAt
  rw [show (fun σ : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + inrLp σ) = fun σ ↦ WithLp.toLp 2 (x, σ)
    from funext fun σ ↦ withLp_ext_be (by simp [inrLp]) (by simp [inrLp])] at h1
  simpa [inrLp] using h1

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_fderiv_of_isHarmonic {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) :
    ContinuousOn (fderiv ℝ (toUpperHalfSpace u)) (upperHalfSpaceSet E) :=
  (hu.contDiffOn : ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    |>.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma integrableOn_rpow_smul_fderiv {β γ A : ℝ} (hβ0 : 0 < β) (hγ : γ < 1 - β)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦
      r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + r))) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun r : ℝ ↦
      r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + r))) (Ioi 0) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (β - 1)) (Ioi 0) :=
      continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne'
    have h2 : ContinuousOn (fun r : ℝ ↦
        fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + r))) (Ioi 0) :=
      (continuousOn_fderiv_of_isHarmonic hu).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
        fun r hr ↦ show 0 < t + r by linarith [mem_Ioi.mp hr]
    exact h1.smul h2
  have hdom := (integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t)
    hβ0 (by linarith) ht).const_mul A
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
  have hr0 : 0 < r := hr
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  calc r ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + r))‖
    _ ≤ r ^ (β - 1) * (A * (t + r) ^ (γ - 1)) :=
        mul_le_mul_of_nonneg_left (hgrad x (by linarith)) (Real.rpow_nonneg hr0.le _)
    _ = A * ((t + r) ^ (-(β + (1 - γ - β))) * r ^ (β - 1)) := by
        rw [show -(β + (1 - γ - β)) = γ - 1 by ring]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise gradient bound for `balakrishnanNeg β u`:
if `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` with `γ < 1 - β`, then
`‖∇ (balakrishnanNeg β u)(x, t)‖ ≤ (Γ(1 - γ - β) / Γ(1 - γ)) * A * t^{γ + β - 1}`. -/
theorem norm_fderiv_balakrishnanNeg_le_of_grad_bound {β γ A : ℝ} (hβ0 : 0 < β) (hγ : γ < 1 - β)
    (hA : 0 ≤ A) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β u)) (WithLp.toLp 2 (x, t))‖ ≤
      (Real.Gamma (1 - γ - β) / Real.Gamma (1 - γ)) * A * t ^ (γ + β - 1) := by
  have hfd := (hasFDerivAt_balakrishnanNeg hβ0 hγ hA hu hgrad x ht).fderiv
  rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le)]
  have hb : 0 < 1 - γ - β := by linarith
  have hint : IntegrableOn (fun s : ℝ ↦ A * ((t + s) ^ (γ - 1) * s ^ (β - 1))) (Ioi 0) volume := by
    have h1 := integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t) hβ0 hb ht
    exact (h1.const_mul A).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
      rw [show -(β + (1 - γ - β)) = γ - 1 by ring])
  have hle : ‖∫ s in Ioi (0 : ℝ),
        s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + s))‖ ≤
      ∫ s in Ioi (0 : ℝ), A * ((t + s) ^ (γ - 1) * s ^ (β - 1)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    calc s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + s))‖
      _ ≤ s ^ (β - 1) * (A * (t + s) ^ (γ - 1)) :=
          mul_le_mul_of_nonneg_left (hgrad x (by linarith)) (Real.rpow_nonneg hs0.le _)
      _ = A * ((t + s) ^ (γ - 1) * s ^ (β - 1)) := by ring
  have heval : ∫ s in Ioi (0 : ℝ), A * ((t + s) ^ (γ - 1) * s ^ (β - 1)) =
      A * (t ^ (γ + β - 1) * (Real.Gamma β * Real.Gamma (1 - γ - β) / Real.Gamma (1 - γ))) := by
    rw [integral_const_mul]
    have h2 := integral_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t) hβ0 hb ht
    have h3 : (fun s : ℝ ↦ (t + s) ^ (γ - 1) * s ^ (β - 1)) =
        fun s : ℝ ↦ (t + s) ^ (-(β + (1 - γ - β))) * s ^ (β - 1) := by
      ext s; congr 2; ring
    rw [h3, h2]
    congr 1
    rw [show -(1 - γ - β) = γ + β - 1 by ring, show β + (1 - γ - β) = 1 - γ by ring]
  refine (mul_le_mul_of_nonneg_left (hle.trans_eq heval)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le)).trans_eq ?_
  have hGne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
  field_simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise gradient bound for `balakrishnanPos β u`:
if `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` with `γ < 1 + β`, then
`‖∇ (balakrishnanPos β u)(x, t)‖ ≤ C(E, β, γ) * A * t^{γ - β - 1}`. -/
theorem norm_fderiv_balakrishnanPos_le_of_grad_bound {β γ A : ℝ} (hβ1 : β < 1) (hγ : γ < 1 + β)
    (hA : 0 ≤ A) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (toUpperHalfSpace (balakrishnanPos β u)) (WithLp.toLp 2 (x, t))‖ ≤
      (Real.Gamma (1 + β - γ) / Real.Gamma (2 - γ) *
        (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
          max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)))) * A * t ^ (γ - β - 1) := by
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_harm : IsHarmonicOnUpperHalfSpace w := (isHarmonicOnUpperHalfSpace_timeDeriv hu).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hw_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ ((γ - 1) - 1) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace w = -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg, show γ - 1 - 1 = γ - 2 by ring]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hu hgrad y hτ
  have heq : balakrishnanPos β u = balakrishnanNeg (1 - β) w := by
    ext y τ; simp [balakrishnanPos_def, balakrishnanNeg_def, w]
  rw [heq]
  have h1 := norm_fderiv_balakrishnanNeg_le_of_grad_bound (β := 1 - β) (γ := γ - 1) (A := C_d * A)
    (by linarith) (by linarith) (mul_nonneg (by positivity) hA) hw_harm hw_grad x ht
  refine h1.trans_eq ?_
  rw [show 1 - (γ - 1) - (1 - β) = 1 + β - γ by ring, show 1 - (γ - 1) = 2 - γ by ring,
    show γ - 1 + (1 - β) - 1 = γ - β - 1 by ring]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_isotropicDilation_eq {u : E → ℝ → ℝ} {c : ℝ} {x : E} {t : ℝ}
    (hu : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t))) :
    fderiv ℝ (toUpperHalfSpace (fun y s ↦ u (c • y) (c * s))) (WithLp.toLp 2 (x, t)) =
      c • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t)) := by
  have hfun : toUpperHalfSpace (fun y s ↦ u (c • y) (c * s)) =
      toUpperHalfSpace u ∘ (fun z : WithLp 2 (E × ℝ) ↦ c • z) := by
    ext z; rfl
  rw [hfun]
  have hsmul : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ c • z)
      (c • ContinuousLinearMap.id ℝ (WithLp 2 (E × ℝ))) (WithLp.toLp 2 (x, t)) :=
    (hasFDerivAt_id _).const_smul c
  have hcz : c • WithLp.toLp 2 (x, t) = WithLp.toLp 2 (c • x, c * t) :=
    withLp_ext_be rfl (smul_eq_mul c t)
  have hcomp := (hcz ▸ hu.hasFDerivAt).comp (WithLp.toLp 2 (x, t)) hsmul
  rw [hcomp.fderiv, hcz]
  ext v; simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isHarmonicOnUpperHalfSpace_isotropicDilation {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) {c : ℝ} (hc : 0 < c) :
    IsHarmonicOnUpperHalfSpace (fun y s ↦ u (c • y) (c * s)) := by
  have hfun : toUpperHalfSpace (fun y s ↦ u (c • y) (c * s)) =
      fun z : WithLp 2 (E × ℝ) ↦ toUpperHalfSpace u (c • z) := by
    ext z; rfl
  rw [isHarmonicOnUpperHalfSpace_def, hfun]
  intro z hz
  exact (TauCeti.harmonicAt_comp_smul_right_iff c hc.ne').mpr (hu (c • z) (mul_pos hc hz))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Isotropic dilation scaling of `balakrishnanNeg`**:
`∇ (balakrishnanNeg β (D_c u))(x, t) = c^{1 - β} • ∇ (balakrishnanNeg β u)(c • x, c * t)`. -/
theorem fderiv_balakrishnanNeg_isotropicDilation {β γ A c : ℝ} (hβ0 : 0 < β) (hγ : γ < 1 - β)
    (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β (fun y s ↦ u (c • y) (c * s))))
        (WithLp.toLp 2 (x, t)) =
      c ^ (1 - β) •
        fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β u)) (WithLp.toLp 2 (c • x, c * t)) := by
  set uc : E → ℝ → ℝ := fun y s ↦ u (c • y) (c * s)
  have huc_harm : IsHarmonicOnUpperHalfSpace uc :=
    isHarmonicOnUpperHalfSpace_isotropicDilation hu hc
  have huc_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace uc) (WithLp.toLp 2 (y, τ))‖ ≤ (c ^ γ * A) * τ ^ (γ - 1) := by
    intro y τ hτ
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • y, c * τ)) :=
      (hu _ (mul_pos hc hτ)).1.differentiableAt (by simp)
    rw [fderiv_isotropicDilation_eq hdiff, norm_smul, Real.norm_of_nonneg hc.le]
    refine (mul_le_mul_of_nonneg_left (hgrad (c • y) (mul_pos hc hτ)) hc.le).trans_eq ?_
    rw [Real.mul_rpow hc.le hτ.le]
    have hcp : c * c ^ (γ - 1) = c ^ γ := by
      calc c * c ^ (γ - 1) = c ^ (1 : ℝ) * c ^ (γ - 1) := by rw [Real.rpow_one]
        _ = c ^ γ := by rw [← Real.rpow_add hc]; congr 1; ring
    calc c * (A * (c ^ (γ - 1) * τ ^ (γ - 1)))
      _ = (c * c ^ (γ - 1) * A) * τ ^ (γ - 1) := by ring
      _ = (c ^ γ * A) * τ ^ (γ - 1) := by rw [hcp]
  have hfd_lhs := (hasFDerivAt_balakrishnanNeg hβ0 hγ (by positivity) huc_harm huc_grad x ht).fderiv
  have hfd_rhs := (hasFDerivAt_balakrishnanNeg hβ0 hγ hA hu hgrad (c • x) (mul_pos hc ht)).fderiv
  rw [hfd_lhs, hfd_rhs]
  have hcongr : ∫ s in Ioi (0 : ℝ),
        s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace uc) (WithLp.toLp 2 (x, t + s)) =
      c • ∫ s in Ioi (0 : ℝ),
        s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t + c * s)) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hts : 0 < t + s := by linarith [mem_Ioi.mp hs]
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * (t + s))) :=
      (hu _ (mul_pos hc hts)).1.differentiableAt (by simp)
    rw [fderiv_isotropicDilation_eq hdiff, mul_add, smul_comm]
  rw [hcongr]
  have hsub := integral_comp_mul_left_Ioi
    (fun τ : ℝ ↦
      τ ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t + τ))) 0 hc
  rw [mul_zero] at hsub
  have hfactor : ∫ s in Ioi (0 : ℝ),
        s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t + c * s)) =
      c ^ (-β) • ∫ τ in Ioi (0 : ℝ),
        τ ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t + τ)) := by
    have hpull : ∫ s in Ioi (0 : ℝ),
          (c * s) ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t + c * s)) =
        c ^ (β - 1) • ∫ s in Ioi (0 : ℝ),
          s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • x, c * t + c * s)) := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.mul_rpow hc.le (mem_Ioi.mp hs).le, mul_smul]
    rw [hpull] at hsub
    have hcne : c ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have h1 := congrArg (fun L ↦ (c ^ (β - 1))⁻¹ • L) hsub
    simp only [smul_smul, inv_mul_cancel₀ hcne, one_smul] at h1
    rw [h1]
    congr 1
    rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
    congr 1; ring
  rw [hfactor, smul_smul, smul_smul, smul_smul]
  congr 1
  have hpow : c * c ^ (-β) = c ^ (1 - β) := by
    calc c * c ^ (-β) = c ^ (1 : ℝ) * c ^ (-β) := by rw [Real.rpow_one]
      _ = c ^ (1 - β) := by rw [← Real.rpow_add hc, sub_eq_add_neg]
  calc (Real.Gamma β)⁻¹ * c * c ^ (-β)
    _ = (Real.Gamma β)⁻¹ * (c * c ^ (-β)) := mul_assoc _ _ _
    _ = c ^ (1 - β) * (Real.Gamma β)⁻¹ := by rw [hpow, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Isotropic dilation scaling of `balakrishnanPos`**:
`∇ (balakrishnanPos β (D_c u))(x, t) = c^{1 + β} • ∇ (balakrishnanPos β u)(c • x, c * t)`. -/
theorem fderiv_balakrishnanPos_isotropicDilation {β γ A c : ℝ} (hβ1 : β < 1) (hγ : γ < 1 + β)
    (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanPos β (fun y s ↦ u (c • y) (c * s))))
        (WithLp.toLp 2 (x, t)) =
      c ^ (1 + β) •
        fderiv ℝ (toUpperHalfSpace (balakrishnanPos β u)) (WithLp.toLp 2 (c • x, c * t)) := by
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_harm : IsHarmonicOnUpperHalfSpace w := (isHarmonicOnUpperHalfSpace_timeDeriv hu).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hw_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ ((γ - 1) - 1) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace w = -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg, show γ - 1 - 1 = γ - 2 by ring]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hu hgrad y hτ
  have hderiv_dil (y : E) {s : ℝ} (hs : 0 < s) :
      -(deriv (fun σ ↦ u (c • y) (c * σ)) s) = c * w (c • y) (c * s) := by
    have hdiff : DifferentiableAt ℝ (fun σ ↦ u (c • y) σ) (c * s) := by
      have h1 : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (c • y, c * s)) :=
        (hu _ (mul_pos hc hs)).1.differentiableAt (by simp)
      exact (h1.hasFDerivAt.comp_hasDerivAt (c * s)
        (hasDerivAt_vertical_slice (c • y) (c * s))).differentiableAt
    have hmul : HasDerivAt (fun σ : ℝ ↦ c * σ) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have hcomp : HasDerivAt (fun σ ↦ u (c • y) (c * σ))
        (deriv (fun σ ↦ u (c • y) σ) (c * s) * c) s := hdiff.hasDerivAt.comp s hmul
    rw [hcomp.deriv]; dsimp [w]; ring
  have hlhs_eq : toUpperHalfSpace (balakrishnanPos β (fun y s ↦ u (c • y) (c * s))) =ᶠ[𝓝
        (WithLp.toLp 2 (x, t))]
      fun z ↦ c * toUpperHalfSpace (balakrishnanNeg (1 - β) (fun y s ↦ w (c • y) (c * s))) z := by
    filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (x, t) ∈ upperHalfSpaceSet E from ht)] with z hz
    simp only [toUpperHalfSpace_apply, balakrishnanPos_def, balakrishnanNeg_def,
      show (1 - β) - 1 = -β by ring]
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hzs : 0 < z.snd + s := by linarith [show 0 < z.snd from hz]
    have h1s : 0 < 1 + s := by linarith
    rw [hderiv_dil z.fst hzs, hderiv_dil 0 h1s]
    simp only [smul_zero]
    ring
  have hrhs_eq : balakrishnanPos β u = balakrishnanNeg (1 - β) w := by
    ext y τ; simp [balakrishnanPos_def, balakrishnanNeg_def, w]
  have hwc_diff : DifferentiableAt ℝ
      (toUpperHalfSpace (balakrishnanNeg (1 - β) (fun y s ↦ w (c • y) (c * s))))
      (WithLp.toLp 2 (x, t)) := by
    have hwc_harm : IsHarmonicOnUpperHalfSpace (fun y s ↦ w (c • y) (c * s)) :=
      isHarmonicOnUpperHalfSpace_isotropicDilation hw_harm hc
    have hwc_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
        ‖fderiv ℝ (toUpperHalfSpace (fun a b ↦ w (c • a) (c * b))) (WithLp.toLp 2 (y, τ))‖ ≤
          (c ^ (γ - 1) * (C_d * A)) * τ ^ ((γ - 1) - 1) := by
      intro y τ hτ
      have hdiff : DifferentiableAt ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (c • y, c * τ)) :=
        (hw_harm _ (mul_pos hc hτ)).1.differentiableAt (by simp)
      rw [fderiv_isotropicDilation_eq hdiff, norm_smul, Real.norm_of_nonneg hc.le]
      refine (mul_le_mul_of_nonneg_left (hw_grad (c • y) (mul_pos hc hτ)) hc.le).trans_eq ?_
      rw [Real.mul_rpow hc.le hτ.le]
      have hcp : c * c ^ (γ - 1 - 1) = c ^ (γ - 1) := by
        calc c * c ^ (γ - 1 - 1) = c ^ (1 : ℝ) * c ^ (γ - 1 - 1) := by rw [Real.rpow_one]
          _ = c ^ (γ - 1) := by rw [← Real.rpow_add hc]; congr 1; ring
      calc c * (C_d * A * (c ^ (γ - 1 - 1) * τ ^ (γ - 1 - 1)))
        _ = (c * c ^ (γ - 1 - 1) * (C_d * A)) * τ ^ (γ - 1 - 1) := by ring
        _ = (c ^ (γ - 1) * (C_d * A)) * τ ^ (γ - 1 - 1) := by rw [hcp]
    exact (hasFDerivAt_balakrishnanNeg (β := 1 - β) (γ := γ - 1) (A := c ^ (γ - 1) * (C_d * A))
      (by linarith) (by linarith) (by positivity) hwc_harm hwc_grad x ht).differentiableAt
  rw [hlhs_eq.fderiv_eq, fderiv_const_mul hwc_diff, hrhs_eq,
    fderiv_balakrishnanNeg_isotropicDilation (β := 1 - β) (γ := γ - 1) (A := C_d * A)
      (by linarith) (by linarith) (mul_nonneg (by positivity) hA) hc hw_harm hw_grad x ht,
    smul_smul]
  congr 1
  calc c * c ^ (1 - (1 - β)) = c ^ (1 : ℝ) * c ^ (1 - (1 - β)) := by rw [Real.rpow_one]
    _ = c ^ (1 + β) := by rw [← Real.rpow_add hc]; congr 1; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Unified isotropic dilation scaling of `balakrishnanOp α`** (`\label{lem:uhc-balakrishnan}`):
for `α ∈ (-1, 1)` and harmonic `u` with gradient decay `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` (`γ < 1 - α`),
`∇ (balakrishnanOp α (D_c u))(x, t) = c^{1 - α} • ∇ (balakrishnanOp α u)(c • x, c * t)`. -/
theorem fderiv_balakrishnanOp_isotropicDilation {α γ A c : ℝ} (hα_gt : -1 < α) (hγ : γ < 1 - α)
    (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanOp α (fun y s ↦ u (c • y) (c * s))))
        (WithLp.toLp 2 (x, t)) =
      c ^ (1 - α) •
        fderiv ℝ (toUpperHalfSpace (balakrishnanOp α u)) (WithLp.toLp 2 (c • x, c * t)) := by
  by_cases hpos : 0 < α
  · rw [balakrishnanOp_pos hpos, balakrishnanOp_pos hpos]
    exact fderiv_balakrishnanNeg_isotropicDilation hpos hγ hA hc hu hgrad x ht
  · by_cases hneg : α < 0
    · rw [balakrishnanOp_neg hneg, balakrishnanOp_neg hneg]
      have h1 := fderiv_balakrishnanPos_isotropicDilation (β := -α) (by linarith) (by linarith)
        hA hc hu hgrad x ht
      simpa [sub_eq_add_neg] using h1
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0
      simp only [balakrishnanOp_zero, sub_zero, Real.rpow_one]
      exact fderiv_isotropicDilation_eq ((hu _ (mul_pos hc ht)).1.differentiableAt (by simp))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Isotropic dilation scaling of `totalGradNormSq (balakrishnanOp α u)`. -/
theorem totalGradNormSq_balakrishnanOp_isotropicDilation {α γ A c : ℝ} (hα_gt : -1 < α)
    (hγ : γ < 1 - α) (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    totalGradNormSq (balakrishnanOp α (fun y s ↦ u (c • y) (c * s))) x t =
      c ^ (2 * (1 - α)) * totalGradNormSq (balakrishnanOp α u) (c • x) (c * t) := by
  rw [totalGradNormSq_def, totalGradNormSq_def,
    fderiv_balakrishnanOp_isotropicDilation hα_gt hγ hA hc hu hgrad x ht, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), mul_pow, ← Real.rpow_natCast (c ^ (1 - α)) 2,
    ← Real.rpow_mul hc.le]
  congr 2; ring

end ScalingAndBounds

/-! ### 2. Exact left and right inversion of `balakrishnanOp α` modulo constants -/

section BalakrishnanInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma deriv_fderiv_apply_eq_fderiv_timeDeriv {w : E → ℝ → ℝ}
    (hw : IsHarmonicOnUpperHalfSpace w) (x : E) {τ : ℝ} (hτ : 0 < τ) (v : WithLp 2 (E × ℝ)) :
    HasDerivAt (fun σ ↦ fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, σ)) v)
      (fderiv ℝ (toUpperHalfSpace (fun y σ ↦ deriv (fun s ↦ w y s) σ))
        (WithLp.toLp 2 (x, τ)) v) τ := by
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, τ)
  set e : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  have hc2 : ContDiffAt ℝ 2 (toUpperHalfSpace w) z₀ := (hw z₀ hτ).1.of_le (by simp)
  have hsymm := ContDiffAt.isSymmSndFDerivAt hc2 (by simp)
  have hd_fderiv : HasFDerivAt (fderiv ℝ (toUpperHalfSpace w))
      (fderiv ℝ (fderiv ℝ (toUpperHalfSpace w)) z₀) z₀ :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp : HasDerivAt (fun σ ↦ fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, σ)) v)
      ((fderiv ℝ (fderiv ℝ (toUpperHalfSpace w)) z₀ e) v) τ := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z₀ hd_fderiv).comp_hasDerivAt τ
      (hasDerivAt_vertical_slice x τ)
    simpa [Function.comp_def, e] using h1
  have heq_td : toUpperHalfSpace (fun y σ ↦ deriv (fun s ↦ w y s) σ) =ᶠ[𝓝 z₀]
      fun z ↦ fderiv ℝ (toUpperHalfSpace w) z e := by
    filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds hτ] with z hz
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := withLp_ext_be rfl rfl
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (z.fst, z.snd)) :=
      hz_eq.symm ▸ (hw z hz).1.differentiableAt (by simp)
    have hder : deriv (fun s ↦ w z.fst s) z.snd = fderiv ℝ (toUpperHalfSpace w) z e := by
      rw [show (fun s ↦ w z.fst s) = toUpperHalfSpace w ∘ fun s ↦ WithLp.toLp 2 (z.fst, s)
        from rfl, (hdiff.hasFDerivAt.comp_hasDerivAt z.snd
          (hasDerivAt_vertical_slice z.fst z.snd)).deriv, hz_eq]
    simpa [toUpperHalfSpace_apply] using hder
  have htd_fderiv : fderiv ℝ (toUpperHalfSpace (fun y σ ↦ deriv (fun s ↦ w y s) σ)) z₀ v =
      (fderiv ℝ (fderiv ℝ (toUpperHalfSpace w)) z₀ v) e := by
    rw [heq_td.fderiv_eq]
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z₀ hd_fderiv).fderiv
    change (fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ e) ∘ fderiv ℝ (toUpperHalfSpace w)) z₀) v = _
    rw [h1]; rfl
  rw [htd_fderiv, hsymm v e]
  exact hcomp

private lemma setIntegral_shift_Ioi (g : ℝ → ℝ) (s : ℝ) :
    ∫ r in Ioi (0 : ℝ), g (s + r) = ∫ ρ in Ioi s, g ρ := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun ρ ↦ (Ioi s).indicator g ρ) s]
  congr 1; ext r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr),
      indicator_of_mem (mem_Ioi.mpr (by linarith : s < s + r))]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) by simpa [mem_Ioi] using hr),
      indicator_of_notMem (show s + r ∉ Ioi s by simp [mem_Ioi]; linarith)]

private lemma doubleIntegral_beta_neg_timeDeriv_eq_fderiv {β γ A : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : γ < 1) (hA : 0 ≤ A)
    {w : E → ℝ → ℝ} (hw : IsHarmonicOnUpperHalfSpace w)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    (Real.Gamma β * Real.Gamma (1 - β))⁻¹ •
      ∫ s in Ioi (0 : ℝ), s ^ (-β) • ∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace (fun y τ ↦ -(deriv (fun σ ↦ w y σ) τ)))
          (WithLp.toLp 2 (x, t + s + r)) =
      fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t)) := by
  set w' : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ w y σ) τ)
  have hw'_harm : IsHarmonicOnUpperHalfSpace w' := (isHarmonicOnUpperHalfSpace_timeDeriv hw).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hCd : 0 ≤ C_d := by positivity
  have hw'_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ ((γ - 1) - 1) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace w' =
        -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ w a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg, show γ - 1 - 1 = γ - 2 by ring]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hw hgrad y hτ
  have hinner_int (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun r : ℝ ↦
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r)))
        (Ioi 0) volume :=
    integrableOn_rpow_smul_fderiv (β := β) (γ := γ - 1) (A := C_d * A) hβ0 (by linarith)
      hw'_harm hw'_grad x (by linarith)
  have houter_int :
      IntegrableOn (fun s : ℝ ↦ s ^ (-β) • ∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r)))
        (Ioi 0) volume := by
    have hbn := isHarmonicOnUpperHalfSpace_balakrishnanNeg (γ := γ - 1) (A := C_d * A)
      hβ0 (by linarith) (by positivity) hw'_harm hw'_grad
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (-β) • ∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r)))
        (volume.restrict (Ioi 0)) := by
      have h1 : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (-β)) (volume.restrict (Ioi 0)) :=
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').aestronglyMeasurable
          measurableSet_Ioi
      have h2 : ContinuousOn (fun s : ℝ ↦
          fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β w')) (WithLp.toLp 2 (x, t + s)))
          (Ioi 0) :=
        (continuousOn_fderiv_of_isHarmonic hbn).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
          fun s hs ↦ show 0 < t + s by linarith [mem_Ioi.mp hs]
      have h3 : AEStronglyMeasurable (fun s : ℝ ↦ ∫ r in Ioi (0 : ℝ),
          r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r)))
          (volume.restrict (Ioi 0)) := by
        refine ((h2.aestronglyMeasurable measurableSet_Ioi).const_smul (Real.Gamma β)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hfd := (hasFDerivAt_balakrishnanNeg (γ := γ - 1) (A := C_d * A) hβ0 (by linarith)
          (by positivity) hw'_harm hw'_grad x (show 0 < t + s by linarith [mem_Ioi.mp hs])).fderiv
        change Real.Gamma β •
          fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β w')) (WithLp.toLp 2 (x, t + s)) = _
        rw [hfd, smul_smul, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hβ0).ne', one_smul]
      exact h1.smul h3
    set K : ℝ := C_d * A * (Real.Gamma β * Real.Gamma (2 - γ - β) / Real.Gamma (2 - γ))
    have hdom := (integrableOn_rpow_mul_add_rpow_Ioi (a := 1 - β) (b := 1 - γ) (t := t)
      (by linarith) (by linarith) ht).const_mul K
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hfd := (hasFDerivAt_balakrishnanNeg (γ := γ - 1) (A := C_d * A) hβ0 (by linarith)
      (by positivity) hw'_harm hw'_grad x (show 0 < t + s by linarith)).fderiv
    have hbn_bd := norm_fderiv_balakrishnanNeg_le_of_grad_bound (γ := γ - 1) (A := C_d * A)
      hβ0 (by linarith) (by positivity) hw'_harm hw'_grad x (show 0 < t + s by linarith)
    rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le)]
      at hbn_bd
    have hinner_bd : ‖∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r))‖ ≤
        K * (t + s) ^ (γ + β - 2) := by
      have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
      have h1 := mul_le_mul_of_nonneg_left hbn_bd hG.le
      rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul] at h1
      refine h1.trans_eq ?_
      rw [show 1 - (γ - 1) - β = 2 - γ - β by ring, show 1 - (γ - 1) = 2 - γ by ring,
        show γ - 1 + β - 1 = γ + β - 2 by ring]
      dsimp [K]; ring
    calc s ^ (-β) * ‖∫ r in Ioi (0 : ℝ),
          r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r))‖
      _ ≤ s ^ (-β) * (K * (t + s) ^ (γ + β - 2)) :=
          mul_le_mul_of_nonneg_left hinner_bd (Real.rpow_nonneg hs0.le _)
      _ = K * ((t + s) ^ (-((1 - β) + (1 - γ))) * s ^ ((1 - β) - 1)) := by
          rw [show -((1 - β) + (1 - γ)) = γ + β - 2 by ring,
            show (1 - β) - 1 = -β by ring]; ring
  ext v
  simp only [smul_apply]
  rw [ContinuousLinearMap.integral_apply houter_int v]
  have hcongr_v : ∫ s in Ioi (0 : ℝ),
        (s ^ (-β) • ∫ r in Ioi (0 : ℝ),
          r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r))) v =
      ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        s ^ (-β) * r ^ (β - 1) *
          fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, t + s + r)) v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply (hinner_int s hs) v, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp [mul_assoc]
  rw [hcongr_v]
  set g : ℝ → ℝ := fun τ ↦ fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, τ)) v
  set f : ℝ → ℝ := fun τ ↦ fderiv ℝ (toUpperHalfSpace w') (WithLp.toLp 2 (x, τ)) v
  have h1 : ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), s ^ (-β) * r ^ (β - 1) * f (t + s + r) =
      ∫ s in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ),
        (Ioi s).indicator (fun ρ ↦ s ^ (-β) * (ρ - s) ^ (β - 1) * f (t + ρ)) ρ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsh := setIntegral_shift_Ioi (fun ρ ↦ s ^ (-β) * (ρ - s) ^ (β - 1) * f (t + ρ)) s
    have hsh' : ∫ r in Ioi (0 : ℝ), s ^ (-β) * r ^ (β - 1) * f (t + s + r) =
        ∫ ρ in Ioi s, s ^ (-β) * (ρ - s) ^ (β - 1) * f (t + ρ) := by
      rw [← hsh]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [add_sub_cancel_left, add_assoc]
    rw [hsh', integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi (mem_Ioi.mp hs).le)]
  rw [h1]
  set H : ℝ × ℝ → ℝ := fun p ↦
    (Ioi p.1).indicator (fun ρ ↦ p.1 ^ (-β) * (ρ - p.1) ^ (β - 1) * f (t + ρ)) p.2
  have hf_cont : ContinuousOn f (Ioi 0) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (continuousOn_fderiv_of_isHarmonic hw'_harm)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun τ hτ ↦ hτ
  have hf_int : IntegrableOn (fun ρ : ℝ ↦ f (t + ρ)) (Ioi 0) volume := by
    have hdom := (integrableOn_rpow_mul_add_rpow_Ioi (a := 1) (b := 1 - γ) (t := t)
      one_pos (by linarith) ht).const_mul (C_d * A * ‖v‖)
    refine hdom.mono' ((hf_cont.comp (continuousOn_const.add continuousOn_id)
      fun ρ hρ ↦ show 0 < t + ρ by linarith [mem_Ioi.mp hρ]).aestronglyMeasurable
      measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ ?_)
    have hρ0 : 0 < ρ := hρ
    have hfv : ‖f (t + ρ)‖ ≤ C_d * A * (t + ρ) ^ (γ - 2) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (by simpa [show γ - 1 - 1 = γ - 2 by ring] using hw'_grad x (by linarith)) (norm_nonneg v))
    refine hfv.trans_eq ?_
    rw [show -((1 : ℝ) + (1 - γ)) = γ - 2 by ring, sub_self, Real.rpow_zero, mul_one]; ring
  have hbeta_eval (ρ : ℝ) (hρ : 0 < ρ) :
      ∫ s in Ioo (0 : ℝ) ρ, s ^ (-β) * (ρ - s) ^ (β - 1) =
        Real.Gamma (1 - β) * Real.Gamma β := by
    have hev := integral_rpow_mul_sub_rpow_Ioo (a := 1 - β) (b := β) (ρ := ρ)
      (by linarith) hβ0 hρ
    simpa [show (1 - β) - 1 = -β by ring, show (1 - β) + β - 1 = 0 by ring,
      show (1 - β) + β = 1 by ring] using hev
  have hbeta_int (ρ : ℝ) (hρ : 0 < ρ) :
      IntegrableOn (fun s : ℝ ↦ s ^ (-β) * (ρ - s) ^ (β - 1)) (Ioo 0 ρ) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hbeta_eval ρ hρ]
    exact mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hβ0).ne'
  have hslice_eq (ρ : ℝ) (hρ : 0 < ρ) :
      ∀ s ∈ Ioi (0 : ℝ), H (s, ρ) =
        (Ioo 0 ρ).indicator (fun s : ℝ ↦ s ^ (-β) * (ρ - s) ^ (β - 1) * f (t + ρ)) s := by
    intro s hs
    by_cases hlt : s < ρ
    · simp [H, hlt, mem_Ioo.mpr ⟨mem_Ioi.mp hs, hlt⟩]
    · simp [H, hlt, show ¬ s ∈ Ioo 0 ρ from fun h ↦ hlt h.2]
  have hH_int : Integrable H ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hH_meas : AEStronglyMeasurable H
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hH_eq : H = {p : ℝ × ℝ | p.1 < p.2}.indicator
          (fun p : ℝ × ℝ ↦ p.1 ^ (-β) * (p.2 - p.1) ^ (β - 1) * f (t + p.2)) := by
        ext p; by_cases hp : p.1 < p.2 <;> simp [H, hp]
      rw [hH_eq, Measure.prod_restrict, aestronglyMeasurable_indicator_iff hset,
        Measure.restrict_restrict hset, inter_comm]
      have hbase_c : ContinuousOn (fun p : ℝ × ℝ ↦
          p.1 ^ (-β) * (p.2 - p.1) ^ (β - 1) * f (t + p.2))
          ((Ioi 0 ×ˢ Ioi 0) ∩ {p : ℝ × ℝ | p.1 < p.2}) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-β))
            ((Ioi 0 ×ˢ Ioi 0) ∩ {p : ℝ × ℝ | p.1 < p.2}) :=
          continuousOn_fst.rpow_const fun p hp ↦ Or.inl (mem_Ioi.mp hp.1.1).ne'
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (β - 1))
            ((Ioi 0 ×ˢ Ioi 0) ∩ {p : ℝ × ℝ | p.1 < p.2}) :=
          (continuousOn_snd.sub continuousOn_fst).rpow_const fun p hp ↦
            Or.inl (sub_pos.mpr hp.2).ne'
        have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ f (t + p.2))
            ((Ioi 0 ×ˢ Ioi 0) ∩ {p : ℝ × ℝ | p.1 < p.2}) :=
          hf_cont.comp (continuousOn_const.add continuousOn_snd) fun p hp ↦
            show 0 < t + p.2 by linarith [mem_Ioi.mp hp.1.2]
        exact (h1.mul h2).mul h3
      exact hbase_c.aestronglyMeasurable ((measurableSet_Ioi.prod measurableSet_Ioi).inter hset)
    rw [integrable_prod_iff' hH_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ ?_, ?_⟩
    · have h1 : IntegrableOn
          ((Ioo 0 ρ).indicator (fun s : ℝ ↦ s ^ (-β) * (ρ - s) ^ (β - 1) * f (t + ρ)))
          (Ioi 0) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        exact (hbeta_int ρ hρ).mul_const (f (t + ρ))
      exact h1.congr_fun (fun s hs ↦ (hslice_eq ρ hρ s hs).symm) measurableSet_Ioi
    · refine ((hf_int.norm).const_mul (Real.Gamma (1 - β) * Real.Gamma β)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ0 : 0 < ρ := hρ
      have hnorm_eq : ∫ s in Ioi (0 : ℝ), ‖H (s, ρ)‖ =
          ∫ s in Ioo (0 : ℝ) ρ, (s ^ (-β) * (ρ - s) ^ (β - 1)) * ‖f (t + ρ)‖ := by
        have h2 : ∫ s in Ioi (0 : ℝ), ‖H (s, ρ)‖ =
            ∫ s in Ioi (0 : ℝ),
              (Ioo 0 ρ).indicator (fun s : ℝ ↦ (s ^ (-β) * (ρ - s) ^ (β - 1)) * ‖f (t + ρ)‖) s := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [hslice_eq ρ hρ0 s hs]
          by_cases hmem : s ∈ Ioo 0 ρ
          · simp only [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg hmem.1.le _),
              abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hmem.2).le _)]
          · simp [indicator_of_notMem hmem]
        rw [h2, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
      rw [hnorm_eq, integral_mul_const, hbeta_eval ρ hρ0]
  rw [integral_integral_swap hH_int]
  have hinner_eval : ∫ ρ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), H (s, ρ) =
      (Real.Gamma (1 - β) * Real.Gamma β) * ∫ ρ in Ioi (0 : ℝ), f (t + ρ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ
    have h2 : ∫ s in Ioi (0 : ℝ), H (s, ρ) =
        ∫ s in Ioi (0 : ℝ),
          (Ioo 0 ρ).indicator (fun s : ℝ ↦ s ^ (-β) * (ρ - s) ^ (β - 1) * f (t + ρ)) s :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hslice_eq ρ hρ0 s hs
    rw [h2, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self, integral_mul_const, hbeta_eval ρ hρ0]
  rw [hinner_eval, smul_eq_mul, ← mul_assoc, mul_comm (Real.Gamma (1 - β)),
    inv_mul_cancel₀ (mul_ne_zero (Real.Gamma_pos_of_pos hβ0).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'), one_mul]
  have hderiv (ρ : ℝ) (hρ : ρ ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s : ℝ ↦ -g (t + s)) (f (t + ρ)) ρ := by
    have htr : 0 < t + ρ := by linarith [mem_Ici.mp hρ]
    have hd : HasDerivAt (fun s : ℝ ↦ g (t + s))
        (fderiv ℝ (toUpperHalfSpace (fun y σ ↦ deriv (fun s ↦ w y s) σ))
          (WithLp.toLp 2 (x, t + ρ)) v) ρ := by
      have h1 := (deriv_fderiv_apply_eq_fderiv_timeDeriv hw x htr v).comp ρ
        (show HasDerivAt (fun s : ℝ ↦ t + s) 1 ρ by simpa using (hasDerivAt_id ρ).const_add t)
      simpa [Function.comp_def, g] using h1
    have hneg : f (t + ρ) =
        -(fderiv ℝ (toUpperHalfSpace (fun y σ ↦ deriv (fun s ↦ w y s) σ))
          (WithLp.toLp 2 (x, t + ρ)) v) := by
      have hw'_eq : toUpperHalfSpace w' =
          -(toUpperHalfSpace (fun y σ ↦ deriv (fun s ↦ w y s) σ)) := rfl
      simp [f, hw'_eq, fderiv_neg]
    rw [hneg]
    exact hd.neg
  have htend : Tendsto (fun ρ : ℝ ↦ -g (t + ρ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ρ : ℝ ↦ A * ‖v‖ * (t + ρ) ^ (γ - 1)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      rw [norm_neg]
      calc ‖g (t + ρ)‖
        _ ≤ ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + ρ))‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ A * (t + ρ) ^ (γ - 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hgrad x (by linarith)) (norm_nonneg v)
        _ = A * ‖v‖ * (t + ρ) ^ (γ - 1) := by ring
    · have hadd : Tendsto (fun ρ : ℝ ↦ t + ρ) atTop atTop :=
        tendsto_atTop_add_const_left atTop t tendsto_id
      have hpow : Tendsto (fun ρ : ℝ ↦ (t + ρ) ^ (γ - 1)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ - 1))).comp hadd
        simpa [Function.comp_def, neg_neg] using h
      simpa using hpow.const_mul (A * ‖v‖)
  simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htend

/-- **Left inversion modulo constants for `balakrishnanNeg`**:
`∇ (balakrishnanPos β (balakrishnanNeg β u)) = ∇ u` on `E × (0, ∞)`. -/
theorem fderiv_balakrishnanPos_balakrishnanNeg {β γ A : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : γ < 1 - β) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanPos β (balakrishnanNeg β u))) (WithLp.toLp 2 (x, t)) =
      fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t)) := by
  set v : E → ℝ → ℝ := balakrishnanNeg β u
  have hv_harm : IsHarmonicOnUpperHalfSpace v :=
    isHarmonicOnUpperHalfSpace_balakrishnanNeg hβ0 hγ hA hu hgrad
  set K : ℝ := Real.Gamma (1 - γ - β) / Real.Gamma (1 - γ)
  have hK : 0 ≤ K := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hv_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, τ))‖ ≤ (K * A) * τ ^ ((γ + β) - 1) :=
    fun y τ hτ ↦ by
      simpa [v, K, add_sub_assoc] using
        norm_fderiv_balakrishnanNeg_le_of_grad_bound hβ0 hγ hA hu hgrad y hτ
  have hfd_pos := (hasFDerivAt_balakrishnanPos (β := β) (γ := γ + β) (A := K * A)
    hβ1 (by linarith) (mul_nonneg hK hA) hv_harm hv_grad x ht).fderiv
  rw [hfd_pos]
  set u' : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hu'_harm : IsHarmonicOnUpperHalfSpace u' := (isHarmonicOnUpperHalfSpace_timeDeriv hu).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hu'_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u') (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ ((γ - 1) - 1) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace u' =
        -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg, show γ - 1 - 1 = γ - 2 by ring]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hu hgrad y hτ
  have hcomm_deriv (y : E) {τ : ℝ} (hτ : 0 < τ) :
      -(deriv (fun σ ↦ v y σ) τ) =
        balakrishnanNeg β u' y τ +
          (Real.Gamma β)⁻¹ * ∫ r in Ioi (0 : ℝ), u' 0 (1 + r) * r ^ (β - 1) := by
    set e : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
    have hdv := ((hasFDerivAt_balakrishnanNeg hβ0 hγ hA hu hgrad y hτ).comp_hasDerivAt τ
      (hasDerivAt_vertical_slice y τ)).deriv
    have hdv' : deriv (fun σ ↦ v y σ) τ =
        (Real.Gamma β)⁻¹ * ∫ r in Ioi (0 : ℝ),
          r ^ (β - 1) * fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ + r)) e := by
      change deriv (toUpperHalfSpace v ∘ fun σ ↦ WithLp.toLp 2 (y, σ)) τ = _
      rw [hdv]
      simp only [smul_apply, smul_eq_mul]
      congr 1
      rw [ContinuousLinearMap.integral_apply (integrableOn_rpow_smul_fderiv hβ0 hγ hu hgrad y hτ) e]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ rfl
    have hpoint (a : E) {σ : ℝ} (hσ : 0 < σ) :
        u' a σ = -(fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (a, σ)) e) := by
      have hdiff : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (a, σ)) :=
        (hu _ hσ).1.differentiableAt (by simp)
      change -(deriv (toUpperHalfSpace u ∘ fun s ↦ WithLp.toLp 2 (a, s)) σ) = _
      exact congrArg Neg.neg
        (hdiff.hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_vertical_slice a σ)).deriv
    have hint_u' (a : E) {σ : ℝ} (hσ : 0 < σ) :
        IntegrableOn (fun r : ℝ ↦ u' a (σ + r) * r ^ (β - 1)) (Ioi 0) volume := by
      have hdom := (integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := σ)
        hβ0 (by linarith) hσ).const_mul A
      have hcont : ContinuousOn (fun r : ℝ ↦ u' a (σ + r) * r ^ (β - 1)) (Ioi 0) :=
        (hu'_harm.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
          fun r hr ↦ show 0 < σ + r by linarith [mem_Ioi.mp hr]).mul
          (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      have hr0 : 0 < r := hr
      have hnorm_e : ‖e‖ = 1 := by rw [WithLp.prod_norm_eq_of_L2]; simp [e]
      have hbd : |u' a (σ + r)| ≤ A * (σ + r) ^ (γ - 1) := by
        rw [hpoint a (by linarith), abs_neg, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (a, σ + r)) e‖
          _ ≤ ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (a, σ + r))‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ A * (σ + r) ^ (γ - 1) * 1 := by
              rw [hnorm_e]; exact mul_le_mul_of_nonneg_right (hgrad a (by linarith)) zero_le_one
          _ = A * (σ + r) ^ (γ - 1) := mul_one _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      calc |u' a (σ + r)| * r ^ (β - 1)
        _ ≤ (A * (σ + r) ^ (γ - 1)) * r ^ (β - 1) :=
            mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hr0.le _)
        _ = A * ((σ + r) ^ (-(β + (1 - γ - β))) * r ^ (β - 1)) := by
            rw [show -(β + (1 - γ - β)) = γ - 1 by ring]; ring
    have hsub_int : IntegrableOn (fun r : ℝ ↦ (u' y (τ + r) - u' 0 (1 + r)) * r ^ (β - 1))
        (Ioi 0) volume :=
      ((hint_u' y hτ).sub (hint_u' 0 one_pos)).congr_fun
        (fun r _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioi
    rw [balakrishnanNeg_def, ← mul_add, ← integral_add hsub_int (hint_u' 0 one_pos),
      hdv', ← mul_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [hpoint y (by linarith)]; ring
  have hfd_comm (s : ℝ) (hs : 0 < s) :
      fderiv ℝ (toUpperHalfSpace (fun y τ ↦ -(deriv (fun σ ↦ v y σ) τ)))
          (WithLp.toLp 2 (x, t + s)) =
        (Real.Gamma β)⁻¹ • ∫ r in Ioi (0 : ℝ),
          r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u') (WithLp.toLp 2 (x, t + s + r)) := by
    have heq : toUpperHalfSpace (fun y τ ↦ -(deriv (fun σ ↦ v y σ) τ)) =ᶠ[𝓝
          (WithLp.toLp 2 (x, t + s))]
        fun z ↦ toUpperHalfSpace (balakrishnanNeg β u') z +
          (Real.Gamma β)⁻¹ * ∫ r in Ioi (0 : ℝ), u' 0 (1 + r) * r ^ (β - 1) := by
      filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds
        (show 0 < t + s by linarith)] with z hz
      exact hcomm_deriv z.fst hz
    rw [heq.fderiv_eq, fderiv_add_const]
    exact (hasFDerivAt_balakrishnanNeg (β := β) (γ := γ - 1) (A := C_d * A)
      hβ0 (by linarith) (by positivity) hu'_harm hu'_grad x (by linarith)).fderiv
  have hcongr : ∫ s in Ioi (0 : ℝ),
        s ^ (-β) • fderiv ℝ (toUpperHalfSpace (fun y τ ↦ -(deriv (fun σ ↦ v y σ) τ)))
          (WithLp.toLp 2 (x, t + s)) =
      (Real.Gamma β)⁻¹ • ∫ s in Ioi (0 : ℝ), s ^ (-β) • ∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u') (WithLp.toLp 2 (x, t + s + r)) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hfd_comm s hs, smul_comm]
  rw [hcongr, smul_smul, ← mul_inv, mul_comm (Real.Gamma (1 - β))]
  exact doubleIntegral_beta_neg_timeDeriv_eq_fderiv hβ0 hβ1 (by linarith) hA hu hgrad x ht

/-- **Right inversion modulo constants for `balakrishnanPos`**:
`∇ (balakrishnanNeg β (balakrishnanPos β v)) = ∇ v` on `E × (0, ∞)`. -/
theorem fderiv_balakrishnanNeg_balakrishnanPos {β γ A : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : γ < 1) (hA : 0 ≤ A)
    {v : E → ℝ → ℝ} (hv : IsHarmonicOnUpperHalfSpace v)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β (balakrishnanPos β v))) (WithLp.toLp 2 (x, t)) =
      fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t)) := by
  set u : E → ℝ → ℝ := balakrishnanPos β v
  have hu_harm : IsHarmonicOnUpperHalfSpace u :=
    isHarmonicOnUpperHalfSpace_balakrishnanPos hβ1 (by linarith) hA hv hgrad
  set K : ℝ := Real.Gamma (1 + β - γ) / Real.Gamma (2 - γ) *
    (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
      max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)))
  have hK : 0 ≤ K := by
    have h1 : 0 < Real.Gamma (1 + β - γ) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (2 - γ) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hu_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ (K * A) * τ ^ ((γ - β) - 1) :=
    fun y τ hτ ↦ norm_fderiv_balakrishnanPos_le_of_grad_bound hβ1 (by linarith) hA hv hgrad y hτ
  have hfd_neg := (hasFDerivAt_balakrishnanNeg (β := β) (γ := γ - β) (A := K * A)
    hβ0 (by linarith) (mul_nonneg hK hA) hu_harm hu_grad x ht).fderiv
  rw [hfd_neg]
  set v' : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ v y σ) τ)
  have hv'_harm : IsHarmonicOnUpperHalfSpace v' := (isHarmonicOnUpperHalfSpace_timeDeriv hv).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hv'_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ (γ - 2) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace v' =
        -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ v a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hv hgrad y hτ
  have hcongr : ∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + r)) =
      (Real.Gamma (1 - β))⁻¹ • ∫ r in Ioi (0 : ℝ), r ^ (β - 1) • ∫ s in Ioi (0 : ℝ),
        s ^ (-β) • fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + r + s)) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hfd_pos := (hasFDerivAt_balakrishnanPos hβ1 (by linarith) hA hv hgrad x
      (show 0 < t + r by linarith [mem_Ioi.mp hr])).fderiv
    rw [hfd_pos, smul_comm]
  rw [hcongr, smul_smul, ← mul_inv]
  have hswap : ∫ r in Ioi (0 : ℝ), r ^ (β - 1) • ∫ s in Ioi (0 : ℝ),
        s ^ (-β) • fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + r + s)) =
      ∫ s in Ioi (0 : ℝ), s ^ (-β) • ∫ r in Ioi (0 : ℝ),
        r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + s + r)) := by
    set F : ℝ × ℝ → WithLp 2 (E × ℝ) →L[ℝ] ℝ := fun p ↦
      (p.1 ^ (β - 1) * p.2 ^ (-β)) • fderiv ℝ (toUpperHalfSpace v')
        (WithLp.toLp 2 (x, t + p.1 + p.2))
    have hF_int : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hF_cont : ContinuousOn F (Ioi 0 ×ˢ Ioi 0) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (β - 1) * p.2 ^ (-β)) (Ioi 0 ×ˢ Ioi 0) :=
          (continuousOn_fst.rpow_const fun (p : ℝ × ℝ) hp ↦
            Or.inl (mem_Ioi.mp (mem_prod.mp hp).1).ne').mul
            (continuousOn_snd.rpow_const fun (p : ℝ × ℝ) hp ↦
              Or.inl (mem_Ioi.mp (mem_prod.mp hp).2).ne')
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
            fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + p.1 + p.2)))
            (Ioi 0 ×ˢ Ioi 0) :=
          (continuousOn_fderiv_of_isHarmonic hv'_harm).comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_const.prodMk
                ((continuous_const.add continuous_fst).add continuous_snd))).continuousOn
            fun (p : ℝ × ℝ) hp ↦ show 0 < t + p.1 + p.2 by
              linarith [mem_Ioi.mp (mem_prod.mp hp).1, mem_Ioi.mp (mem_prod.mp hp).2]
        exact h1.smul h2
      have hF_meas : AEStronglyMeasurable F
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
        rw [Measure.prod_restrict]
        exact hF_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      rw [integrable_prod_iff hF_meas]
      have hslice_dom (r : ℝ) (hr : 0 < r) :
          IntegrableOn (fun s : ℝ ↦ (C_d * A * r ^ (β - 1)) *
            ((t + r + s) ^ (-((1 - β) + (1 - γ + β))) * s ^ ((1 - β) - 1))) (Ioi 0) volume :=
        (integrableOn_rpow_mul_add_rpow_Ioi (a := 1 - β) (b := 1 - γ + β) (t := t + r)
          (by linarith) (by linarith) (by linarith)).const_mul _
      have hslice_bd (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s) :
          ‖F (r, s)‖ ≤ (C_d * A * r ^ (β - 1)) *
            ((t + r + s) ^ (-((1 - β) + (1 - γ + β))) * s ^ ((1 - β) - 1)) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
          (Real.rpow_nonneg hs.le _))]
        calc r ^ (β - 1) * s ^ (-β) *
              ‖fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + r + s))‖
          _ ≤ r ^ (β - 1) * s ^ (-β) * ((C_d * A) * (t + r + s) ^ (γ - 2)) :=
              mul_le_mul_of_nonneg_left (hv'_grad x (by linarith))
                (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hs.le _))
          _ = C_d * A * r ^ (β - 1) *
                ((t + r + s) ^ (-((1 - β) + (1 - γ + β))) * s ^ ((1 - β) - 1)) := by
              rw [show -((1 - β) + (1 - γ + β)) = γ - 2 by ring,
                show (1 - β) - 1 = -β by ring]; ring
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        (hslice_dom r hr).mono' ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hr, hs⟩).aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hslice_bd r hr s hs), ?_⟩
      set M : ℝ := C_d * A * (Real.Gamma (1 - β) * Real.Gamma (1 - γ + β) / Real.Gamma (2 - γ))
      have hdom_r := (integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ) (t := t)
        hβ0 (by linarith) ht).const_mul M
      refine hdom_r.mono' (hF_meas.norm.integral_prod_right')
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      have hr0 : 0 < r := hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hbd_r : ∫ s in Ioi (0 : ℝ), ‖F (r, s)‖ ≤
          ∫ s in Ioi (0 : ℝ), (C_d * A * r ^ (β - 1)) *
            ((t + r + s) ^ (-((1 - β) + (1 - γ + β))) * s ^ ((1 - β) - 1)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hslice_dom r hr0)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hslice_bd r hr0 s hs)
      refine hbd_r.trans_eq ?_
      rw [integral_const_mul, integral_rpow_mul_add_rpow_Ioi (a := 1 - β) (b := 1 - γ + β)
        (t := t + r) (by linarith) (by linarith) (by linarith)]
      rw [show (1 - β) + (1 - γ + β) = 2 - γ by ring, show -(1 - γ + β) = -(β + (1 - γ)) by ring]
      dsimp [M]; ring
    have h1 : ∫ r in Ioi (0 : ℝ), r ^ (β - 1) • ∫ s in Ioi (0 : ℝ),
          s ^ (-β) • fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + r + s)) =
        ∫ r in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F (r, s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp [F, mul_smul]
    have h2 : ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F (r, s) =
        ∫ s in Ioi (0 : ℝ), s ^ (-β) • ∫ r in Ioi (0 : ℝ),
          r ^ (β - 1) • fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + s + r)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp only [F, mul_smul]
      rw [smul_comm, show t + r + s = t + s + r by ring]
    rw [h1, integral_integral_swap hF_int, h2]
  rw [hswap]
  exact doubleIntegral_beta_neg_timeDeriv_eq_fderiv hβ0 hβ1 hγ hA hv hgrad x ht

/-- **Unified exact left/right inversion modulo constants**: for `α ∈ (-1, 1)` and harmonic `u`
with gradient decay `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` where `γ < min 1 (1 - α)`,
`fderiv (balakrishnanOp (-α) (balakrishnanOp α u)) = fderiv u` everywhere on `E × (0, ∞)`. -/
theorem fderiv_balakrishnanOp_neg_balakrishnanOp {α γ A : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) (hγ1 : γ < 1) (hγ2 : γ < 1 - α) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanOp (-α) (balakrishnanOp α u))) (WithLp.toLp 2 (x, t)) =
      fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t)) := by
  by_cases hpos : 0 < α
  · rw [balakrishnanOp_pos hpos, balakrishnanOp_neg (neg_lt_zero.mpr hpos), neg_neg]
    exact fderiv_balakrishnanPos_balakrishnanNeg hpos hα_lt hγ2 hA hu hgrad x ht
  · by_cases hneg : α < 0
    · rw [balakrishnanOp_neg hneg, balakrishnanOp_pos (neg_pos.mpr hneg)]
      exact fderiv_balakrishnanNeg_balakrishnanPos (neg_pos.mpr hneg) (by linarith) hγ1 hA hu
        hgrad x ht
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0; simp

/-- **Exact inversion modulo an additive constant**: for `α ∈ (-1, 1)` and harmonic `u` with
gradient decay `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` (`γ < min 1 (1 - α)`), there exists `c : ℝ` such that
`balakrishnanOp (-α) (balakrishnanOp α u) x t = u x t + c` for all `(x, t) ∈ E × (0, ∞)`. -/
theorem exists_eq_add_const_balakrishnanOp_neg_balakrishnanOp {α γ A : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) (hγ1 : γ < 1) (hγ2 : γ < 1 - α) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1)) :
    ∃ c : ℝ, ∀ (x : E) {t : ℝ}, 0 < t →
      balakrishnanOp (-α) (balakrishnanOp α u) x t = u x t + c := by
  set w : E → ℝ → ℝ := fun x t ↦ balakrishnanOp (-α) (balakrishnanOp α u) x t - u x t
  have hconv : Convex ℝ (upperHalfSpaceSet E) := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change 0 < (a • z₁ + b • z₂).snd
    have : (a • z₁ + b • z₂).snd = a * z₁.snd + b * z₂.snd := rfl
    rw [this]
    have h1 : 0 < z₁.snd := hz₁
    have h2 : 0 < z₂.snd := hz₂
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using h2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hdiff_bal : DifferentiableOn ℝ (toUpperHalfSpace (balakrishnanOp (-α) (balakrishnanOp α u)))
      (upperHalfSpaceSet E) := by
    have hharm_outer : IsHarmonicOnUpperHalfSpace (balakrishnanOp (-α) (balakrishnanOp α u)) := by
      by_cases hpos : 0 < α
      · rw [balakrishnanOp_pos hpos, balakrishnanOp_neg (neg_lt_zero.mpr hpos), neg_neg]
        set K : ℝ := Real.Gamma (1 - γ - α) / Real.Gamma (1 - γ)
        refine isHarmonicOnUpperHalfSpace_balakrishnanPos (γ := γ + α) (A := K * A) hα_lt
          (by linarith) (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
            (Real.Gamma_pos_of_pos (by linarith)).le) hA)
          (isHarmonicOnUpperHalfSpace_balakrishnanNeg hpos hγ2 hA hu hgrad) fun y τ hτ ↦ by
            simpa [K, add_sub_assoc] using
              norm_fderiv_balakrishnanNeg_le_of_grad_bound hpos hγ2 hA hu hgrad y hτ
      · by_cases hneg : α < 0
        · rw [balakrishnanOp_neg hneg, balakrishnanOp_pos (neg_pos.mpr hneg)]
          set K : ℝ := Real.Gamma (1 + (-α) - γ) / Real.Gamma (2 - γ) *
            (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
              max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)))
          refine isHarmonicOnUpperHalfSpace_balakrishnanNeg (γ := γ - (-α)) (A := K * A)
            (neg_pos.mpr hneg) (by linarith) (by
              have h1 : 0 < Real.Gamma (1 + (-α) - γ) := Real.Gamma_pos_of_pos (by linarith)
              have h2 : 0 < Real.Gamma (2 - γ) := Real.Gamma_pos_of_pos (by linarith)
              positivity)
            (isHarmonicOnUpperHalfSpace_balakrishnanPos (by linarith) (by linarith) hA hu hgrad)
            fun y τ hτ ↦
              norm_fderiv_balakrishnanPos_le_of_grad_bound (by linarith) (by linarith) hA hu
                hgrad y hτ
        · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          subst h0; simpa using hu
    exact fun z hz ↦ (hharm_outer z hz).1.differentiableAt (by simp) |>.differentiableWithinAt
  have hdiff_u : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E) :=
    fun z hz ↦ (hu z hz).1.differentiableAt (by simp) |>.differentiableWithinAt
  have hdiff_w : DifferentiableOn ℝ (toUpperHalfSpace w) (upperHalfSpaceSet E) :=
    hdiff_bal.sub hdiff_u
  have hzero : ∀ z ∈ upperHalfSpaceSet E, fderivWithin ℝ (toUpperHalfSpace w)
      (upperHalfSpaceSet E) z = 0 := fun z hz ↦ by
    rw [fderivWithin_of_isOpen (isOpen_upperHalfSpaceSet E) hz]
    have hdb : DifferentiableAt ℝ (toUpperHalfSpace (balakrishnanOp (-α) (balakrishnanOp α u))) z :=
      hdiff_bal.differentiableAt ((isOpen_upperHalfSpaceSet E).mem_nhds hz)
    have hdu : DifferentiableAt ℝ (toUpperHalfSpace u) z :=
      hdiff_u.differentiableAt ((isOpen_upperHalfSpaceSet E).mem_nhds hz)
    have hsub : fderiv ℝ (toUpperHalfSpace w) z =
        fderiv ℝ (toUpperHalfSpace (balakrishnanOp (-α) (balakrishnanOp α u))) z -
          fderiv ℝ (toUpperHalfSpace u) z := fderiv_sub hdb hdu
    rw [hsub]
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := withLp_ext_be rfl rfl
    rw [← hz_eq, fderiv_balakrishnanOp_neg_balakrishnanOp hα_gt hα_lt hγ1 hγ2 hA hu hgrad z.fst hz,
      sub_self]
  refine ⟨w 0 1, fun x t ht ↦ ?_⟩
  have hconst := hconv.is_const_of_fderivWithin_eq_zero hdiff_w hzero
    (show WithLp.toLp 2 (x, t) ∈ upperHalfSpaceSet E from ht)
    ((mem_upperHalfSpaceSet_iff (z := WithLp.toLp 2 ((0 : E), (1 : ℝ)))).mpr zero_lt_one)
  change w x t = w 0 1 at hconst
  dsimp only [w] at hconst
  linarith

end BalakrishnanInversion

end MeasureTheory
