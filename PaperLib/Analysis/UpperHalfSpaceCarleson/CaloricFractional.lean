module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricShift
public import PaperLib.Analysis.UpperHalfSpaceCarleson.FractionalHarmonic

import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Parabolic Balakrishnan Fractional Calculus on Caloric Functions

This module develops the parabolic Balakrishnan fractional operators `(-Δ)^{-α/2}` and `(-Δ)^{α/2}`
for `α ∈ (-1, 1)` on caloric functions on the upper half-space `E × (0, ∞)`
(`\label{thm:uhc-caloric-trace}`(ii)):

1. **Parabolic Balakrishnan operators**:
   - For `β > 0`: `caloricBalakrishnanNeg β u x t` equals
     `(Γ (β / 2))⁻¹ ∫_{s > 0} (u(x, t + s) - u(0, 1 + s)) s^{β/2 - 1} ds`
     (`(-Δ)^{-β/2} u` on the heat semigroup, matching
     `∫_0^∞ e^{-4π² s |ξ|²} s^{β/2 - 1} ds = Γ(β/2) (2π|ξ|)^{-β}`).
   - For `β ∈ (0, 2)`:
     `caloricBalakrishnanPos β u x t` equals
     `(Γ (1 - β / 2))⁻¹ ∫_{s > 0} (-∂_t u(x, t + s) + ∂_t u(0, 1 + s)) s^{-β/2} ds`
     (`(-Δ)^{β/2} u`, using `-∂_t u = -Δ_x u` for caloric `u`).
   - Unified operator `caloricBalakrishnanOp α u` (`(-Δ)^{-α/2} u` for `α ∈ (-1, 1)`), with inverse
     `caloricBalakrishnanOp (-α) u`.
2. **Smoothness, differentiation under the integral sign, and parabolic rescaling**:
   for every caloric `u` satisfying a parabolic spatial-gradient bound
   `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, `caloric_hessian_and_timeDeriv_le_of_grad_bound` yields
   uniform Hessian and time-derivative bounds, `hasFDerivAt_caloricBalakrishnanNeg_spatial`
   computes the spatial Fréchet derivative of `caloricBalakrishnanNeg β u`, and
   `fderiv_caloricBalakrishnanNeg_parabolicRescale` proves exact `c ^ (1 - β)` dilation scaling.

Caloricness preservation, inversion, and the two-sided `𝒯^{α, 2}` equivalence are completed in
`CaloricBalakrishnan`.

## Main declarations

* `MeasureTheory.caloricBalakrishnanNeg`, `MeasureTheory.caloricBalakrishnanPos`,
  `MeasureTheory.caloricBalakrishnanOp`, `MeasureTheory.caloricBalakrishnanSeminorm`.
* `MeasureTheory.caloric_hessian_and_timeDeriv_le_of_grad_bound`.
* `MeasureTheory.hasFDerivAt_caloricBalakrishnanNeg_spatial`,
  `MeasureTheory.norm_fderiv_caloricBalakrishnanNeg_le`,
  `MeasureTheory.fderiv_caloricBalakrishnanNeg_parabolicRescale`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_cf {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-! ### 1. Parabolic Balakrishnan Operators and Auxiliary Seminorm -/

section CaloricBalakrishnanDefs

variable {E : Type*} [Zero E]

/-- **Parabolic Balakrishnan Riesz integral** `(-Δ)^{-β/2} u` for `β > 0`, normalized modulo
additive constants by subtracting `u(0, 1 + s)` for absolute convergence on `CB(E × (0, ∞))`:
`(Γ (β / 2))⁻¹ ∫_{s > 0} (u x (t + s) - u 0 (1 + s)) s^{β/2 - 1} ds`. -/
def caloricBalakrishnanNeg (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  (Real.Gamma (β / 2))⁻¹ * ∫ s in Ioi (0 : ℝ), (u x (t + s) - u 0 (1 + s)) * s ^ (β / 2 - 1)

theorem caloricBalakrishnanNeg_def (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanNeg β u x t =
      (Real.Gamma (β / 2))⁻¹ *
        ∫ s in Ioi (0 : ℝ), (u x (t + s) - u 0 (1 + s)) * s ^ (β / 2 - 1) := rfl

@[simp] theorem caloricBalakrishnanNeg_zero_fun (β : ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanNeg β (0 : E → ℝ → ℝ) x t = 0 := by
  simp [caloricBalakrishnanNeg_def]

@[simp] theorem caloricBalakrishnanNeg_const (β c : ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanNeg β (fun (_ : E) (_ : ℝ) ↦ c) x t = 0 := by
  simp [caloricBalakrishnanNeg_def]

/-- **Parabolic Balakrishnan fractional derivative** `(-Δ)^{β/2} u` for `β ∈ (0, 2)`, normalized
modulo additive constants by subtracting `-∂_t u(0, 1 + s)`:
`(Γ (1 - β / 2))⁻¹ ∫_{s > 0} (-∂_t u(x, t + s) + ∂_t u(0, 1 + s)) s^{-β/2} ds`. -/
def caloricBalakrishnanPos (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - β / 2))⁻¹ *
    ∫ s in Ioi (0 : ℝ),
      (-(deriv (fun τ ↦ u x τ) (t + s)) - (-(deriv (fun τ ↦ u 0 τ) (1 + s)))) * s ^ (-(β / 2))

theorem caloricBalakrishnanPos_def (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanPos β u x t =
      (Real.Gamma (1 - β / 2))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          (-(deriv (fun τ ↦ u x τ) (t + s)) - (-(deriv (fun τ ↦ u 0 τ) (1 + s)))) *
            s ^ (-(β / 2)) := rfl

@[simp] theorem caloricBalakrishnanPos_zero_fun (β : ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanPos β (0 : E → ℝ → ℝ) x t = 0 := by
  simp [caloricBalakrishnanPos_def]

@[simp] theorem caloricBalakrishnanPos_const (β c : ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanPos β (fun (_ : E) (_ : ℝ) ↦ c) x t = 0 := by
  simp [caloricBalakrishnanPos_def]

/-- **Unified parabolic Balakrishnan fractional operator** `(-Δ)^{-α/2} u` for `α ∈ (-1, 1)`:
equals `caloricBalakrishnanNeg α u` for `α > 0`, `u` for `α = 0`, and
`caloricBalakrishnanPos (-α) u` for `α < 0`. Its inverse `(-Δ)^{α/2} u` is
`caloricBalakrishnanOp (-α) u`. -/
def caloricBalakrishnanOp (α : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  if 0 < α then caloricBalakrishnanNeg α u x t
  else if α < 0 then caloricBalakrishnanPos (-α) u x t
  else u x t

theorem caloricBalakrishnanOp_def (α : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanOp α u x t =
      if 0 < α then caloricBalakrishnanNeg α u x t
      else if α < 0 then caloricBalakrishnanPos (-α) u x t
      else u x t := rfl

theorem caloricBalakrishnanOp_pos {α : ℝ} (hα : 0 < α) (u : E → ℝ → ℝ) :
    caloricBalakrishnanOp α u = caloricBalakrishnanNeg α u := by
  ext x t; simp [caloricBalakrishnanOp_def, hα]

@[simp] theorem caloricBalakrishnanOp_zero (u : E → ℝ → ℝ) : caloricBalakrishnanOp 0 u = u := by
  ext x t; simp [caloricBalakrishnanOp_def]

theorem caloricBalakrishnanOp_neg {α : ℝ} (hα : α < 0) (u : E → ℝ → ℝ) :
    caloricBalakrishnanOp α u = caloricBalakrishnanPos (-α) u := by
  ext x t; simp [caloricBalakrishnanOp_def, hα, not_lt.mpr hα.le]

@[simp] theorem caloricBalakrishnanOp_zero_fun (α : ℝ) (x : E) (t : ℝ) :
    caloricBalakrishnanOp α (0 : E → ℝ → ℝ) x t = 0 := by
  rw [caloricBalakrishnanOp_def]; split_ifs <;> simp

end CaloricBalakrishnanDefs

section CaloricBalakrishnanSeminormDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Auxiliary caloric Balakrishnan Carleson seminorm**
`‖u‖_{α, 2, †} := ‖(-Δ)^{-α/2} u‖_{T^{α, 2}}` (`\label{thm:uhc-caloric-trace}`(ii)). -/
def caloricBalakrishnanSeminorm (α : ℝ) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  caloricCarlesonSeminorm α (caloricBalakrishnanOp α u)

theorem caloricBalakrishnanSeminorm_def (α : ℝ) (u : E → ℝ → ℝ) :
    caloricBalakrishnanSeminorm α u = caloricCarlesonSeminorm α (caloricBalakrishnanOp α u) := rfl

@[simp] theorem caloricBalakrishnanSeminorm_zero_param (u : E → ℝ → ℝ) :
    caloricBalakrishnanSeminorm 0 u = caloricCarlesonSeminorm 0 u := by
  simp [caloricBalakrishnanSeminorm_def]

@[simp] theorem caloricBalakrishnanSeminorm_zero (α : ℝ) :
    caloricBalakrishnanSeminorm α (0 : E → ℝ → ℝ) = 0 := by
  have h : caloricBalakrishnanOp α (0 : E → ℝ → ℝ) = 0 := by
    funext x t; exact caloricBalakrishnanOp_zero_fun α x t
  rw [caloricBalakrishnanSeminorm_def, h, caloricCarlesonSeminorm_zero]

@[simp] theorem caloricBalakrishnanSeminorm_const (α c : ℝ) :
    caloricBalakrishnanSeminorm α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
  rw [caloricBalakrishnanSeminorm_def]
  by_cases hpos : 0 < α
  · have h : caloricBalakrishnanOp α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
      funext x t; rw [caloricBalakrishnanOp_pos hpos]; simp
    rw [h, caloricCarlesonSeminorm_zero]
  · by_cases hneg : α < 0
    · have h : caloricBalakrishnanOp α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
        funext x t; rw [caloricBalakrishnanOp_neg hneg]; simp
      rw [h, caloricCarlesonSeminorm_zero]
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0; simp

end CaloricBalakrishnanSeminormDef

/-! ### 2. Interior Higher-Order Parabolic Bounds for Caloric Functions -/

section CaloricInteriorHigher

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Spatial `C²` regularity of any time slice of a caloric function. -/
private lemma contDiff_spatial_slice_cf {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (fun y : E ↦ u y t) :=
  hu.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Parabolic oscillation bound along a horizontal-then-vertical path: if `u` is `C²` on
`E × (0, ∞)` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}` and `|∂_t u(y, τ)| ≤ B τ^{γ/2 - 1}`, then for
`‖x‖ ≤ R` and `t ∈ [t₀, t₁]` (`0 < t₀ ≤ 1 ≤ t₁`), `|u(x, t + s) - u(0, 1 + s)|` is bounded by
the sum of the horizontal and vertical path variations. -/
private lemma abs_sub_shifted_caloric_le {u : E → ℝ → ℝ} {γ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (htime : ∀ (y : E) {τ : ℝ}, 0 < τ → |deriv (fun σ ↦ u y σ) τ| ≤ B * τ ^ (γ / 2 - 1))
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (ht₁ : 1 ≤ t₁)
    {x : E} (hx : ‖x‖ ≤ R) {t : ℝ} (ht_lo : t₀ ≤ t) (ht_hi : t ≤ t₁) {s : ℝ} (hs : 0 < s) :
    |u x (t + s) - u 0 (1 + s)| ≤
      A * R * max ((t₀ + s) ^ ((γ - 1) / 2)) ((t₁ + s) ^ ((γ - 1) / 2)) +
      B * (t₁ - t₀) * max ((t₀ + s) ^ (γ / 2 - 1)) ((t₁ + s) ^ (γ / 2 - 1)) := by
  have hts : 0 < t + s := by linarith
  have hcd_x : ContDiff ℝ 2 (fun y : E ↦ u y (t + s)) :=
    hu.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t + s from hts
  have hhoriz : |u x (t + s) - u 0 (t + s)| ≤
      A * R * max ((t₀ + s) ^ ((γ - 1) / 2)) ((t₁ + s) ^ ((γ - 1) / 2)) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun y : E ↦ u y (t + s)) (s := univ) (C := A * (t + s) ^ ((γ - 1) / 2))
      (fun y _ ↦ (hcd_x.differentiable (by norm_num) y))
      (fun y _ ↦ hgrad y hts) convex_univ (mem_univ (0 : E)) (mem_univ x)
    rw [Real.norm_eq_abs, sub_zero] at hmvt
    have hpow : (t + s) ^ ((γ - 1) / 2) ≤
        max ((t₀ + s) ^ ((γ - 1) / 2)) ((t₁ + s) ^ ((γ - 1) / 2)) := by
      rcases le_or_gt ((γ - 1) / 2) 0 with h | h
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hts.le (by linarith) h.le).trans (le_max_right _ _)
    calc |u x (t + s) - u 0 (t + s)|
      _ ≤ A * (t + s) ^ ((γ - 1) / 2) * ‖x‖ := hmvt
      _ ≤ A * max ((t₀ + s) ^ ((γ - 1) / 2)) ((t₁ + s) ^ ((γ - 1) / 2)) * R :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hx (norm_nonneg x)
            (mul_nonneg hA (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _)))
      _ = _ := by ring
  have hvert : |u 0 (t + s) - u 0 (1 + s)| ≤
      B * (t₁ - t₀) * max ((t₀ + s) ^ (γ / 2 - 1)) ((t₁ + s) ^ (γ / 2 - 1)) := by
    have hcd_t : ContDiffOn ℝ 2 (fun τ : ℝ ↦ u 0 τ) (Ioi 0) :=
      hu.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id)).contDiffOn fun τ hτ ↦ show 0 < τ from hτ
    set M := B * max ((t₀ + s) ^ (γ / 2 - 1)) ((t₁ + s) ^ (γ / 2 - 1))
    have hM0 : 0 ≤ M :=
      mul_nonneg hB (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
    have hseg : Icc (t₀ + s) (t₁ + s) ⊆ Ioi (0 : ℝ) := fun τ hτ ↦
      show (0 : ℝ) < τ by linarith [hτ.1]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ : ℝ ↦ u 0 τ)
      (s := Icc (t₀ + s) (t₁ + s)) (C := M)
      (fun τ hτ ↦ (hcd_t.contDiffAt (isOpen_Ioi.mem_nhds (hseg hτ))).differentiableAt (by norm_num))
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        refine (htime 0 (hseg hτ)).trans (mul_le_mul_of_nonneg_left ?_ hB)
        rcases le_or_gt (γ / 2 - 1) 0 with h | h
        · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hτ.1 h).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow (hseg hτ).le hτ.2 h.le).trans (le_max_right _ _))
      (convex_Icc _ _) (show 1 + s ∈ Icc (t₀ + s) (t₁ + s) from ⟨by linarith, by linarith⟩)
      (show t + s ∈ Icc (t₀ + s) (t₁ + s) from ⟨by linarith, by linarith⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have habs : |(t + s) - (1 + s)| ≤ t₁ - t₀ := by
      rw [show t + s - (1 + s) = t - 1 by ring]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |u 0 (t + s) - u 0 (1 + s)|
      _ ≤ M * |(t + s) - (1 + s)| := hmvt
      _ ≤ M * (t₁ - t₀) := mul_le_mul_of_nonneg_left habs hM0
      _ = _ := by dsimp [M]; ring
  calc |u x (t + s) - u 0 (1 + s)|
    _ ≤ |u x (t + s) - u 0 (t + s)| + |u 0 (t + s) - u 0 (1 + s)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hhoriz hvert

/-- Interior spatial-Hessian and time-derivative bounds for a caloric function obeying
`‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`:
`‖D²_x u(x, t)‖ ≤ C * A * t^{γ/2 - 1}` and `|∂_t u(x, t)| ≤ (finrank ℝ E) * C * A * t^{γ/2 - 1}`
for every `x : E` and `t > 0`. -/
theorem caloric_hessian_and_timeDeriv_le_of_grad_bound [Nontrivial E] (γ : ℝ) :
    ∃ C > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      (∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) →
      ∀ (x : E) {t : ℝ}, 0 < t →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x‖ ≤ C * A * t ^ (γ / 2 - 1) ∧
          |deriv (fun s ↦ u x s) t| ≤ (finrank ℝ E : ℝ) * C * A * t ^ (γ / 2 - 1) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ωE : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ωE := ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne
  obtain ⟨C₀, hC₀, hgrad0⟩ := caloric_interior_grad_l2_bound (E := E)
  set Wγ : ℝ := max ((3 / 4 : ℝ) ^ ((γ - 1) / 2)) 1
  have hWγ : 0 < Wγ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C : ℝ := Real.sqrt (4 * C₀ * ωE) * Wγ
  refine ⟨C, by positivity, fun {A} hA {u} hu hbd x {t} ht ↦ ?_⟩
  set ρ : ℝ := Real.sqrt t / 2
  have hρ : 0 < ρ := by positivity
  have hρsq : ρ ^ 2 = t / 4 := by dsimp [ρ]; rw [div_pow, Real.sq_sqrt ht.le]; norm_num
  have hρt : ρ ^ 2 < t := by linarith
  have hlo : 0 < t - ρ ^ 2 := by linarith
  have hdir (v : E) (hv : ‖v‖ = 1) :
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x v‖ ≤ C * A * t ^ (γ / 2 - 1) := by
    have hcd := contDiff_spatial_slice_cf hu ht
    have hfd_v : HasDerivAt (fun h : ℝ ↦ fderiv ℝ (fun z ↦ u z t) (x + h • v))
        (fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x v) (0 : ℝ) := by
      have hline : HasDerivAt (fun h : ℝ ↦ x + h • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have h1 : HasFDerivAt (fderiv ℝ (fun z ↦ u z t))
          (fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x) (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using
          ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline
    refine le_of_tendsto (by simpa [smul_eq_mul] using hfd_v.tendsto_slope_zero_right.norm) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    set w : E → ℝ → ℝ := fun y s ↦ h⁻¹ * (u (y + h • v) s - u y s)
    have hw_cal : IsCaloricOnUpperHalfSpace w := by
      have htr : IsCaloricOnUpperHalfSpace (fun y s ↦ u (y + h • v) s) := by
        have heq : toUpperHalfSpace (fun y s ↦ u (y + h • v) s) =
            fun z ↦ toUpperHalfSpace u (z + WithLp.toLp 2 (h • v, (0 : ℝ))) := by
          ext z; simp [toUpperHalfSpace_apply]
        refine ⟨?_, fun y {s} hs ↦ ?_⟩
        · rw [heq]; exact hu.1.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦
            show 0 < z.snd + 0 by linarith [show 0 < z.snd from hz]
        · rw [TauCeti.laplacian_comp_add_right (fun z ↦ u z s) (h • v)]; exact hu.2 _ hs
      exact (htr.sub hu).const_mul h⁻¹
    have hfd_w : fderiv ℝ (fun y ↦ w y t) x =
        h⁻¹ • (fderiv ℝ (fun z ↦ u z t) (x + h • v) - fderiv ℝ (fun z ↦ u z t) x) := by
      have hd1 : HasFDerivAt (fun y ↦ u (y + h • v) t)
          (fderiv ℝ (fun z ↦ u z t) (x + h • v)) x :=
        (((hcd.differentiable (by norm_num) _).hasFDerivAt).comp x
          ((hasFDerivAt_id x).add_const (h • v))).congr_fderiv (by ext z; simp)
      have hd2 := (hd1.fun_sub (hcd.differentiable (by norm_num) x).hasFDerivAt).const_mul h⁻¹
      simpa [w, smul_sub] using hd2.fderiv
    have hbase := hgrad0 hw_cal x hρ hρt
    rw [spatialGradNormSq_def, hfd_w] at hbase
    have hpt (y : E) {s : ℝ} (hs : s ∈ Ioo (t - ρ ^ 2) t) :
        |w y s| ^ 2 ≤ (A * Wγ * t ^ ((γ - 1) / 2)) ^ 2 := by
      have hs0 : 0 < s := by linarith [hs.1]
      have hus := contDiff_spatial_slice_cf hu hs0
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z : E ↦ u z s)
        (s := univ) (C := A * s ^ ((γ - 1) / 2))
        (fun z _ ↦ hus.differentiable (by norm_num) z)
        (fun z _ ↦ hbd z hs0) convex_univ (mem_univ y) (mem_univ (y + h • v))
      rw [Real.norm_eq_abs, show y + h • v - y = h • v by abel, norm_smul,
        Real.norm_of_nonneg hh.1.le, hv, mul_one] at hmvt
      have hs_pow : s ^ ((γ - 1) / 2) ≤ Wγ * t ^ ((γ - 1) / 2) := by
        have hs_lo : (3 / 4 : ℝ) * t ≤ s := by linarith [hs.1, hρsq]
        have h1 : s ^ ((γ - 1) / 2) ≤
            max (((3 / 4 : ℝ) * t) ^ ((γ - 1) / 2)) (t ^ ((γ - 1) / 2)) := by
          rcases le_or_gt ((γ - 1) / 2) 0 with hγ | hγ
          · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hs_lo hγ).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow hs0.le hs.2.le hγ.le).trans (le_max_right _ _)
        refine h1.trans (max_le ?_ ?_)
        · rw [Real.mul_rpow (by positivity) ht.le]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)
        · exact (one_mul _).symm.trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))
      have hw_abs : |w y s| ≤ A * Wγ * t ^ ((γ - 1) / 2) := by
        dsimp [w]; rw [abs_mul, abs_inv, abs_of_pos hh.1]
        calc h⁻¹ * |u (y + h • v) s - u y s|
          _ ≤ h⁻¹ * (A * s ^ ((γ - 1) / 2) * h) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hh.1.le)
          _ = A * s ^ ((γ - 1) / 2) := by field_simp [hh.1.ne']
          _ ≤ A * (Wγ * t ^ ((γ - 1) / 2)) := mul_le_mul_of_nonneg_left hs_pow hA
          _ = _ := by ring
      exact pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
    have hcyl : ∫ s in Ioo (t - ρ ^ 2) t, ∫ y in ball x ρ, |w y s| ^ 2 ≤
        ρ ^ 2 * (ωE * ρ ^ n) * (A * Wγ * t ^ ((γ - 1) / 2)) ^ 2 := by
      have hw_cont : ContinuousOn (fun p : E × ℝ ↦ |w p.1 p.2| ^ 2)
          (closedBall x ρ ×ˢ Icc (t - ρ ^ 2) t) :=
        ((hw_cal.1.continuousOn.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
          fun p hp ↦ show 0 < p.2 by linarith [hp.2.1]).abs).pow 2
      have hslice (s : ℝ) (hs : s ∈ Ioo (t - ρ ^ 2) t) :
          ∫ y in ball x ρ, |w y s| ^ 2 ≤ ωE * ρ ^ n * (A * Wγ * t ^ ((γ - 1) / 2)) ^ 2 := by
        have hint_y : IntegrableOn (fun y : E ↦ |w y s| ^ 2) (ball x ρ) volume :=
          ((hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y hy ↦ ⟨hy, Ioo_subset_Icc_self hs⟩).integrableOn_compact
            (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
        refine (setIntegral_mono_on hint_y (integrableOn_const measure_ball_lt_top.ne)
          measurableSet_ball fun y _ ↦ hpt y hs).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def,
          Measure.addHaar_ball_of_pos volume x hρ, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ← measureReal_def, Real.rpow_natCast]
        dsimp only [ωE]; ring
      have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ y in ball x ρ, |w y s| ^ 2)
          (Ioo (t - ρ ^ 2) t) volume := by
        have hp : IntegrableOn (fun p : E × ℝ ↦ |w p.1 p.2| ^ 2)
            (ball x ρ ×ˢ Ioo (t - ρ ^ 2) t) (volume.prod volume) :=
          (hw_cont.integrableOn_compact ((isCompact_closedBall x ρ).prod isCompact_Icc)
            ).mono_set (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
        exact (by rw [Measure.prod_restrict]; exact hp.swap :
          Integrable ((fun p : E × ℝ ↦ |w p.1 p.2| ^ 2) ∘ Prod.swap)
            ((volume.restrict (Ioo (t - ρ ^ 2) t)).prod (volume.restrict (ball x ρ)))
          ).integral_prod_left
      refine (setIntegral_mono_on hint_s (integrableOn_const measure_Ioo_lt_top.ne)
        measurableSet_Ioo hslice).trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), sub_sub_cancel, smul_eq_mul]
      ring
    have hsq_le : ‖h⁻¹ • (fderiv ℝ (fun z ↦ u z t) (x + h • v) - fderiv ℝ (fun z ↦ u z t) x)‖ ^ 2 ≤
        (C * A * t ^ (γ / 2 - 1)) ^ 2 := by
      refine hbase.trans ((mul_le_mul_of_nonneg_left hcyl (by positivity)).trans_eq ?_)
      have hρ_cancel : ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n)) = ωE * ρ ^ (-2 : ℝ) := by
        have h1 : ρ ^ (-(n + 4)) * ρ ^ 2 * ρ ^ n = ρ ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
          congr 1; push_cast; ring
        calc ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n))
          _ = ωE * (ρ ^ (-(n + 4)) * ρ ^ 2 * ρ ^ n) := by ring
          _ = ωE * ρ ^ (-2 : ℝ) := by rw [h1]
      have hρ2 : ρ ^ (-2 : ℝ) = 4 * t ^ (-1 : ℝ) := by
        rw [Real.rpow_neg hρ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          hρsq, Real.rpow_neg ht.le, Real.rpow_one]
        field_simp
      have ht_pow : t ^ (-1 : ℝ) * (t ^ ((γ - 1) / 2)) ^ 2 = (t ^ (γ / 2 - 1)) ^ 2 := by
        rw [← Real.rpow_natCast (t ^ ((γ - 1) / 2)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
          ← Real.rpow_natCast (t ^ (γ / 2 - 1)) 2, ← Real.rpow_mul ht.le]
        congr 1; push_cast; ring
      have hC_sq : C ^ 2 = 4 * C₀ * ωE * Wγ ^ 2 := by
        dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc C₀ * ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n) * (A * Wγ * t ^ ((γ - 1) / 2)) ^ 2)
        _ = C₀ * (ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n))) *
              (A ^ 2 * Wγ ^ 2 * (t ^ ((γ - 1) / 2)) ^ 2) := by ring
        _ = C₀ * (ωE * (4 * t ^ (-1 : ℝ))) * (A ^ 2 * Wγ ^ 2 * (t ^ ((γ - 1) / 2)) ^ 2) := by
              rw [hρ_cancel, hρ2]
        _ = (4 * C₀ * ωE * Wγ ^ 2) * A ^ 2 * (t ^ (-1 : ℝ) * (t ^ ((γ - 1) / 2)) ^ 2) := by ring
        _ = C ^ 2 * A ^ 2 * (t ^ (γ / 2 - 1)) ^ 2 := by rw [← hC_sq, ht_pow]
        _ = (C * A * t ^ (γ / 2 - 1)) ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (by positivity : 0 ≤ C * A * t ^ (γ / 2 - 1))]
    exact Real.sqrt_le_sqrt hsq_le
  have hhess : ‖fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x‖ ≤ C * A * t ^ (γ / 2 - 1) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have h1 := hdir (‖w‖⁻¹ • w) hunit
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hw)] at h1
    linarith
  refine ⟨hhess, ?_⟩
  rw [hu.2 x ht, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  calc |∑ i : Fin (finrank ℝ E),
          fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x (stdOrthonormalBasis ℝ E i)
            (stdOrthonormalBasis ℝ E i)|
    _ ≤ ∑ i : Fin (finrank ℝ E),
          |fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x (stdOrthonormalBasis ℝ E i)
            (stdOrthonormalBasis ℝ E i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), C * A * t ^ (γ / 2 - 1) := Finset.sum_le_sum fun i _ ↦ by
        have hni := (stdOrthonormalBasis ℝ E).norm_eq_one i
        calc |fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x (stdOrthonormalBasis ℝ E i)
                (stdOrthonormalBasis ℝ E i)|
          _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x (stdOrthonormalBasis ℝ E i)‖ *
                ‖stdOrthonormalBasis ℝ E i‖ :=
              (fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x (stdOrthonormalBasis ℝ E i)).le_opNorm _
          _ ≤ (‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x‖ * ‖stdOrthonormalBasis ℝ E i‖) *
                ‖stdOrthonormalBasis ℝ E i‖ :=
              mul_le_mul_of_nonneg_right
                ((fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x).le_opNorm _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x‖ := by rw [hni, mul_one, mul_one]
          _ ≤ C * A * t ^ (γ / 2 - 1) := hhess
    _ = (finrank ℝ E : ℝ) * C * A * t ^ (γ / 2 - 1) := by simp [mul_assoc]

end CaloricInteriorHigher

/-! ### 3. Differentiation Under the Integral Sign and Caloricness Preservation -/

section CaloricBalakrishnanRegularity

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper: `s ↦ max ((t₀ + s) ^ p) ((t₁ + s) ^ p) * s ^ (a - 1)` is integrable on `(0, ∞)` when
`a > 0` and `p + a < 0`. -/
private lemma integrableOn_max_add_rpow_mul_rpow {a p t₀ t₁ : ℝ} (ha : 0 < a) (hp : p + a < 0)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    IntegrableOn (fun s : ℝ ↦ max ((t₀ + s) ^ p) ((t₁ + s) ^ p) * s ^ (a - 1)) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun s : ℝ ↦ (t₀ + s) ^ p * s ^ (a - 1)) (Ioi 0) volume := by
    simpa [show -(a + (-(p + a))) = p by ring] using
      integrableOn_rpow_mul_add_rpow_Ioi (a := a) (b := -(p + a)) (t := t₀) ha (by linarith) ht₀
  have h2 : IntegrableOn (fun s : ℝ ↦ (t₁ + s) ^ p * s ^ (a - 1)) (Ioi 0) volume := by
    simpa [show -(a + (-(p + a))) = p by ring] using
      integrableOn_rpow_mul_add_rpow_Ioi (a := a) (b := -(p + a)) (t := t₁) ha (by linarith) ht₁
  have hcont : ContinuousOn (fun s : ℝ ↦ max ((t₀ + s) ^ p) ((t₁ + s) ^ p) * s ^ (a - 1))
      (Ioi 0) :=
    (((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (show (0 : ℝ) < t₀ + s by linarith [mem_Ioi.mp hs]).ne').sup
      ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (show (0 : ℝ) < t₁ + s by linarith [mem_Ioi.mp hs]).ne')).mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')
  refine (h1.add h2).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
  have hs0 : 0 < s := hs
  have hnn1 : 0 ≤ (t₀ + s) ^ p := Real.rpow_nonneg (by linarith) _
  have hnn2 : 0 ≤ (t₁ + s) ^ p := Real.rpow_nonneg (by linarith) _
  have hmax : max ((t₀ + s) ^ p) ((t₁ + s) ^ p) ≤ (t₀ + s) ^ p + (t₁ + s) ^ p :=
    max_le (le_add_of_nonneg_right hnn2) (le_add_of_nonneg_left hnn1)
  rw [Real.norm_of_nonneg (mul_nonneg (le_trans hnn1 (le_max_left _ _))
    (Real.rpow_nonneg hs0.le _))]
  calc max ((t₀ + s) ^ p) ((t₁ + s) ^ p) * s ^ (a - 1)
    _ ≤ ((t₀ + s) ^ p + (t₁ + s) ^ p) * s ^ (a - 1) :=
        mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hs0.le _)
    _ = (t₀ + s) ^ p * s ^ (a - 1) + (t₁ + s) ^ p * s ^ (a - 1) := by ring

/-- **Spatial Fréchet derivative of `caloricBalakrishnanNeg`**: for `β > 0`, `γ < 1 - β`, and
caloric `u` satisfying `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`,
`fderiv (caloricBalakrishnanNeg β u · t) x = (Γ (β/2))⁻¹ ∫ s^{β/2 - 1} • fderiv (u · (t+s)) x`. -/
theorem hasFDerivAt_caloricBalakrishnanNeg_spatial [Nontrivial E] {β γ A : ℝ}
    (hβ0 : 0 < β) (hγ : γ < 1 - β) (hA : 0 ≤ A) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) x)
        (Ioi 0) volume ∧
      HasFDerivAt (fun y : E ↦ caloricBalakrishnanNeg β u y t)
        ((Real.Gamma (β / 2))⁻¹ • ∫ s in Ioi (0 : ℝ),
          s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) x) x := by
  obtain ⟨C_h, hC_h, hhess⟩ := caloric_hessian_and_timeDeriv_le_of_grad_bound (E := E) γ
  set B : ℝ := (finrank ℝ E : ℝ) * C_h * A
  have hB : 0 ≤ B := by positivity
  have htime : ∀ (y : E) {τ : ℝ}, 0 < τ → |deriv (fun σ ↦ u y σ) τ| ≤ B * τ ^ (γ / 2 - 1) :=
    fun y {_} hτ ↦ (hhess hA hu hgrad y hτ).2
  set t₀ : ℝ := min 1 t; set t₁ : ℝ := max 1 t; set R : ℝ := ‖x‖ + 1
  have ht₀ : 0 < t₀ := lt_min one_pos ht
  have ht₁ : 0 < t₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hp1 : (γ - 1) / 2 + β / 2 < 0 := by linarith
  have hp2 : (γ / 2 - 1) + β / 2 < 0 := by linarith
  -- Integrability of `s ↦ (u y (t + s) - u 0 (1 + s)) s^{β/2 - 1}` for `y ∈ ball x 1`.
  have hF_meas (y : E) : AEStronglyMeasurable
      (fun s : ℝ ↦ (u y (t + s) - u 0 (1 + s)) * s ^ (β / 2 - 1)) (volume.restrict (Ioi 0)) := by
    have hc1 : ContinuousOn (fun s : ℝ ↦ u y (t + s)) (Ioi 0) :=
      hu.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
        fun s hs ↦ show 0 < t + s by linarith [mem_Ioi.mp hs]
    have hc2 : ContinuousOn (fun s : ℝ ↦ u 0 (1 + s)) (Ioi 0) :=
      hu.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
        fun s hs ↦ show 0 < 1 + s by linarith [mem_Ioi.mp hs]
    exact ((hc1.sub hc2).mul (continuousOn_id.rpow_const fun s hs ↦
      Or.inl (mem_Ioi.mp hs).ne')).aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (fun s : ℝ ↦ (u x (t + s) - u 0 (1 + s)) * s ^ (β / 2 - 1))
      (Ioi 0) volume := by
    have hdom1 := (integrableOn_max_add_rpow_mul_rpow (a := β / 2) (p := (γ - 1) / 2)
      (by linarith) hp1 ht₀ ht₁).const_mul (A * R)
    have hdom2 := (integrableOn_max_add_rpow_mul_rpow (a := β / 2) (p := γ / 2 - 1)
      (by linarith) hp2 ht₀ ht₁).const_mul (B * (t₁ - t₀))
    refine (hdom1.add hdom2).mono' (hF_meas x)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hsub := abs_sub_shifted_caloric_le hA hB hu.1 hgrad htime ht₀
      (show t₀ ≤ 1 from min_le_left _ _) (show (1 : ℝ) ≤ t₁ from le_max_left _ _)
      (show ‖x‖ ≤ R by dsimp [R]; linarith) (show t₀ ≤ t from min_le_right _ _)
      (show t ≤ t₁ from le_max_right _ _) hs0
    calc |u x (t + s) - u 0 (1 + s)| * s ^ (β / 2 - 1)
      _ ≤ (A * R * max ((t₀ + s) ^ ((γ - 1) / 2)) ((t₁ + s) ^ ((γ - 1) / 2)) +
            B * (t₁ - t₀) * max ((t₀ + s) ^ (γ / 2 - 1)) ((t₁ + s) ^ (γ / 2 - 1))) *
            s ^ (β / 2 - 1) := mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hs0.le _)
      _ = A * R * (max ((t₀ + s) ^ ((γ - 1) / 2)) ((t₁ + s) ^ ((γ - 1) / 2)) * s ^ (β / 2 - 1)) +
            B * (t₁ - t₀) *
              (max ((t₀ + s) ^ (γ / 2 - 1)) ((t₁ + s) ^ (γ / 2 - 1)) * s ^ (β / 2 - 1)) := by ring
  -- Measurability and domination of the spatial Fréchet derivative integrand.
  have hF'_meas : AEStronglyMeasurable
      (fun s : ℝ ↦ s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) x)
      (volume.restrict (Ioi 0)) := by
    let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
      |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hfd_eq : ∀ s ∈ Ioi (0 : ℝ), fderiv ℝ (fun z ↦ u z (t + s)) x =
        (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + s))).comp jx := fun s hs ↦ by
      have hmem : WithLp.toLp 2 (x, t + s) ∈ upperHalfSpaceSet E :=
        show 0 < t + s by linarith [mem_Ioi.mp hs]
      have hd := (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds hmem)
        ).differentiableAt (by norm_num)
      have hslice : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, t + s)) jx x := by
        have h1 := (jx.hasFDerivAt (x := x)).fun_add
          (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t + s)) x)
        have hf : (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), t + s)) =
            fun y ↦ WithLp.toLp 2 (y, t + s) :=
          funext fun y ↦ withLp_ext_cf (by simp [jx]) (by simp [jx])
        rw [hf] at h1; simpa using h1
      simpa only [Function.comp_def, toUpperHalfSpace_apply, WithLp.toLp_fst, WithLp.toLp_snd]
        using (hd.hasFDerivAt.comp x hslice).fderiv
    have hc : ContinuousOn (fun s : ℝ ↦
        s ^ (β / 2 - 1) • ((fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + s))).comp jx))
        (Ioi 0) :=
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').smul
        ((((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous
          ).comp_continuousOn
          ((hu.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)).comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
            fun s hs ↦ show 0 < t + s by linarith [mem_Ioi.mp hs]))
    exact (hc.congr fun s hs ↦ by rw [hfd_eq s hs]).aestronglyMeasurable measurableSet_Ioi
  have hdom_bd : IntegrableOn (fun s : ℝ ↦ A * ((t + s) ^ ((γ - 1) / 2) * s ^ (β / 2 - 1)))
      (Ioi 0) volume := by
    have h1 := integrableOn_rpow_mul_add_rpow_Ioi (a := β / 2) (b := (1 - γ - β) / 2) (t := t)
      (by linarith) (by linarith) ht
    exact (h1.const_mul A).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
      rw [show -(β / 2 + (1 - γ - β) / 2) = (γ - 1) / 2 by ring])
  have hbd : ∀ᵐ s ∂volume.restrict (Ioi 0), ∀ y ∈ ball x 1,
      ‖s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) y‖ ≤
        A * ((t + s) ^ ((γ - 1) / 2) * s ^ (β / 2 - 1)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs y _ ↦ by
      have hs0 : 0 < s := hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      calc s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ u z (t + s)) y‖
        _ ≤ s ^ (β / 2 - 1) * (A * (t + s) ^ ((γ - 1) / 2)) :=
            mul_le_mul_of_nonneg_left (hgrad y (by linarith)) (Real.rpow_nonneg hs0.le _)
        _ = _ := by ring
  have hint_F' : IntegrableOn (fun s : ℝ ↦ s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) x)
      (Ioi 0) volume :=
    hdom_bd.mono' hF'_meas (hbd.mono fun _ h ↦ h x (mem_ball_self one_pos))
  refine ⟨hint_F', ?_⟩
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun y s ↦ (u y (t + s) - u 0 (1 + s)) * s ^ (β / 2 - 1))
    (F' := fun y s ↦ s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) y)
    (ball_mem_nhds x one_pos) (.of_forall hF_meas) hF_int hF'_meas hbd hdom_bd
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs y _ ↦ by
      have hd := ((contDiff_spatial_slice_cf hu (show 0 < t + s by linarith [mem_Ioi.mp hs])
        ).differentiable (by norm_num) y).hasFDerivAt
      simpa [mul_comm] using (hd.sub_const (u 0 (1 + s))).mul_const (s ^ (β / 2 - 1)))
  simpa only [caloricBalakrishnanNeg_def, smul_eq_mul] using
    hdiff.const_mul (Real.Gamma (β / 2))⁻¹

/-- **Pointwise spatial-gradient bound for `caloricBalakrishnanNeg`**:
for `β > 0`, `γ < 1 - β`, and caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`,
`‖∇_x (caloricBalakrishnanNeg β u)(x, t)‖ ≤
  (Γ((1 - γ - β)/2) / Γ((1 - γ)/2)) * A * t^{(γ + β - 1)/2}`. -/
theorem norm_spatialGrad_caloricBalakrishnanNeg_le [Nontrivial E] {β γ A : ℝ}
    (hβ0 : 0 < β) (hγ : γ < 1 - β) (hA : 0 ≤ A) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β u y t) x‖ ≤
      (Real.Gamma ((1 - γ - β) / 2) / Real.Gamma ((1 - γ) / 2)) * A * t ^ ((γ + β - 1) / 2) := by
  have hfd := (hasFDerivAt_caloricBalakrishnanNeg_spatial hβ0 hγ hA hu hgrad x ht).2.fderiv
  rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)]
  have hb : 0 < (1 - γ - β) / 2 := by linarith
  have hint : IntegrableOn (fun s : ℝ ↦ A * ((t + s) ^ ((γ - 1) / 2) * s ^ (β / 2 - 1)))
      (Ioi 0) volume := by
    have h1 := integrableOn_rpow_mul_add_rpow_Ioi (a := β / 2) (b := (1 - γ - β) / 2) (t := t)
      (by linarith) hb ht
    exact (h1.const_mul A).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
      rw [show -(β / 2 + (1 - γ - β) / 2) = (γ - 1) / 2 by ring])
  have hle : ‖∫ s in Ioi (0 : ℝ), s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + s)) x‖ ≤
      ∫ s in Ioi (0 : ℝ), A * ((t + s) ^ ((γ - 1) / 2) * s ^ (β / 2 - 1)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    calc s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ u z (t + s)) x‖
      _ ≤ s ^ (β / 2 - 1) * (A * (t + s) ^ ((γ - 1) / 2)) :=
          mul_le_mul_of_nonneg_left (hgrad x (by linarith)) (Real.rpow_nonneg hs0.le _)
      _ = _ := by ring
  have heval : ∫ s in Ioi (0 : ℝ), A * ((t + s) ^ ((γ - 1) / 2) * s ^ (β / 2 - 1)) =
      A * (t ^ ((γ + β - 1) / 2) *
        (Real.Gamma (β / 2) * Real.Gamma ((1 - γ - β) / 2) / Real.Gamma ((1 - γ) / 2))) := by
    rw [integral_const_mul]
    have h2 := integral_rpow_mul_add_rpow_Ioi (a := β / 2) (b := (1 - γ - β) / 2) (t := t)
      (by linarith) hb ht
    have h3 : (fun s : ℝ ↦ (t + s) ^ ((γ - 1) / 2) * s ^ (β / 2 - 1)) =
        fun s : ℝ ↦ (t + s) ^ (-(β / 2 + (1 - γ - β) / 2)) * s ^ (β / 2 - 1) := by
      ext s; congr 2; ring
    rw [h3, h2]
    congr 1
    rw [show -((1 - γ - β) / 2) = (γ + β - 1) / 2 by ring,
      show β / 2 + (1 - γ - β) / 2 = (1 - γ) / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (hle.trans_eq heval)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)).trans_eq ?_
  have hGne : Real.Gamma (β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

/-- **Exact parabolic dilation scaling of `caloricBalakrishnanNeg`**:
for `β > 0`, `γ < 1 - β`, `c > 0`, and caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`,
`fderiv (caloricBalakrishnanNeg β (fun y s ↦ u (c • y) (c ^ 2 * s)) · t) x =
  c ^ (1 - β) • fderiv (caloricBalakrishnanNeg β u · (c ^ 2 * t)) (c • x)`. -/
theorem fderiv_caloricBalakrishnanNeg_parabolicRescale [Nontrivial E] {β γ A c : ℝ}
    (hβ0 : 0 < β) (hγ : γ < 1 - β) (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β (fun z s ↦ u (c • z) (c ^ 2 * s)) y t) x =
      c ^ (1 - β) • fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β u y (c ^ 2 * t)) (c • x) := by
  set uc : E → ℝ → ℝ := fun z s ↦ u (c • z) (c ^ 2 * s)
  have huc_cal : IsCaloricOnUpperHalfSpace uc := by
    let Φ : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (((c • ContinuousLinearMap.id ℝ E).comp (WithLp.fstL 2 ℝ E ℝ)).prod
          ((c ^ 2 • ContinuousLinearMap.id ℝ ℝ).comp (WithLp.sndL 2 ℝ E ℝ)))
    have hcd : ContDiffOn ℝ 2 (toUpperHalfSpace uc) (upperHalfSpaceSet E) := by
      have heq : toUpperHalfSpace uc = toUpperHalfSpace u ∘ Φ := by
        ext z; simp [uc, Φ, toUpperHalfSpace_apply, smul_eq_mul]
      rw [heq]
      exact hu.1.comp Φ.contDiff.contDiffOn fun z hz ↦ by
        change 0 < c ^ 2 * z.snd; exact mul_pos (sq_pos_of_pos hc) hz
    refine ⟨hcd, fun y {s} hs ↦ ?_⟩
    have hdt : HasDerivAt (fun τ ↦ u (c • y) (c ^ 2 * τ))
        (deriv (fun σ ↦ u (c • y) σ) (c ^ 2 * s) * c ^ 2) s := by
      have hcd_t : ContDiffOn ℝ 2 (fun σ : ℝ ↦ u (c • y) σ) (Ioi 0) :=
        hu.1.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
          (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hσ ↦ hσ
      have hd := (hcd_t.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos (sq_pos_of_pos hc) hs))
        ).differentiableAt (by norm_num) |>.hasDerivAt
      have hc2 : HasDerivAt (fun τ : ℝ ↦ c ^ 2 * τ) (c ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (c ^ 2)
      exact hd.comp s hc2
    have hlap : Δ (fun z ↦ u (c • z) (c ^ 2 * s)) y =
        c ^ 2 * Δ (fun z ↦ u z (c ^ 2 * s)) (c • y) := by
      have h1 := congrFun (TauCeti.laplacian_comp_smul_right c (fun z ↦ u z (c ^ 2 * s))) y
      simpa [smul_eq_mul] using h1
    rw [hdt.deriv, hu.2 (c • y) (mul_pos (sq_pos_of_pos hc) hs), hlap, mul_comm]
  have huc_fderiv (y : E) {τ : ℝ} (hτ : 0 < τ) :
      fderiv ℝ (fun z ↦ uc z τ) y = c • fderiv ℝ (fun z ↦ u z (c ^ 2 * τ)) (c • y) := by
    have hd := ((contDiff_spatial_slice_cf hu (mul_pos (sq_pos_of_pos hc) hτ)
      ).differentiable (by norm_num) (c • y)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_id y).const_smul c)
    simpa only [uc, Function.comp_def, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id] using hcomp.fderiv
  have huc_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ uc z τ) y‖ ≤ (c ^ γ * A) * τ ^ ((γ - 1) / 2) := fun y {τ} hτ ↦ by
    rw [huc_fderiv y hτ, norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖fderiv ℝ (fun z ↦ u z (c ^ 2 * τ)) (c • y)‖
      _ ≤ c * (A * (c ^ 2 * τ) ^ ((γ - 1) / 2)) :=
          mul_le_mul_of_nonneg_left (hgrad (c • y) (mul_pos (sq_pos_of_pos hc) hτ)) hc.le
      _ = (c ^ γ * A) * τ ^ ((γ - 1) / 2) := by
          rw [Real.mul_rpow (sq_nonneg c) hτ.le, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
          have hcp : c * c ^ (((2 : ℕ) : ℝ) * ((γ - 1) / 2)) = c ^ γ := by
            conv_lhs => arg 1; rw [← Real.rpow_one c]
            rw [← Real.rpow_add hc]; congr 1; push_cast; ring
          calc c * (A * (c ^ (((2 : ℕ) : ℝ) * ((γ - 1) / 2)) * τ ^ ((γ - 1) / 2)))
            _ = (c * c ^ (((2 : ℕ) : ℝ) * ((γ - 1) / 2))) * A * τ ^ ((γ - 1) / 2) := by ring
            _ = _ := by rw [hcp]
  have hfd_c := (hasFDerivAt_caloricBalakrishnanNeg_spatial hβ0 hγ (by positivity) huc_cal
    huc_grad x ht).2.fderiv
  have hfd_u := (hasFDerivAt_caloricBalakrishnanNeg_spatial hβ0 hγ hA hu hgrad (c • x)
    (mul_pos (sq_pos_of_pos hc) ht)).2.fderiv
  rw [hfd_c, hfd_u]
  have hcongr : ∫ s in Ioi (0 : ℝ), s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ uc z (t + s)) x =
      c ^ (1 - β) • ∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (c ^ 2 * t + r)) (c • x) := by
    have hsub := integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (c ^ 2 * t + r)) (c • x))
      0 (sq_pos_of_pos hc)
    rw [mul_zero] at hsub
    have hlhs : ∫ s in Ioi (0 : ℝ), s ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ uc z (t + s)) x =
        c ^ (3 - β) • ∫ s in Ioi (0 : ℝ),
          (c ^ 2 * s) ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (c ^ 2 * t + c ^ 2 * s)) (c • x) := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      rw [huc_fderiv x (by linarith), show c ^ 2 * (t + s) = c ^ 2 * t + c ^ 2 * s by ring,
        smul_smul, smul_smul, Real.mul_rpow (sq_nonneg c) hs0.le, ← Real.rpow_natCast c 2,
        ← Real.rpow_mul hc.le]
      congr 1
      have hcp : c ^ (3 - β) * c ^ (((2 : ℕ) : ℝ) * (β / 2 - 1)) = c := by
        rw [← Real.rpow_add hc, show 3 - β + ((2 : ℕ) : ℝ) * (β / 2 - 1) = 1 by push_cast; ring,
          Real.rpow_one]
      calc s ^ (β / 2 - 1) * c = c * s ^ (β / 2 - 1) := by ring
        _ = (c ^ (3 - β) * c ^ (((2 : ℕ) : ℝ) * (β / 2 - 1))) * s ^ (β / 2 - 1) := by rw [hcp]
        _ = _ := by ring
    rw [hlhs, hsub, smul_smul]
    congr 1
    rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
    congr 1; push_cast; ring
  rw [hcongr, smul_comm]

end CaloricBalakrishnanRegularity

/-! ### 3. Heat-Shift Representation and Time-Derivative Caloricity -/

section CaloricTimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiffOn_time_slice_cf {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u) (x : E) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ u x s) (Ioi 0) :=
  hu.1.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hs ↦ hs

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCaloricOnUpperHalfSpace_of_timeShift_rep_cf {v : E → ℝ → ℝ}
    (hrep : ∀ δ : ℝ, 0 < δ → ∃ w : E → ℝ → ℝ, IsCaloricOnUpperHalfSpace w ∧
      ∀ (x : E) {t : ℝ}, 0 < t → v x (t + δ) = w x t) :
    IsCaloricOnUpperHalfSpace v := by
  refine ⟨?_, fun x {t} ht ↦ ?_⟩
  · intro z₀ hz₀
    set δ : ℝ := z₀.snd / 2
    obtain ⟨w, hw, heq⟩ := hrep δ (half_pos hz₀)
    have hU : {z : WithLp 2 (E × ℝ) | δ < z.snd} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).mem_nhds
        (show δ < z₀.snd by dsimp [δ]; linarith [show 0 < z₀.snd from hz₀])
    have hev : toUpperHalfSpace v =ᶠ[𝓝 z₀]
        fun z ↦ toUpperHalfSpace w (z - WithLp.toLp 2 ((0 : E), δ)) := by
      filter_upwards [hU] with z hz
      have h1 := heq z.fst (sub_pos.mpr hz); rw [sub_add_cancel] at h1
      simpa [toUpperHalfSpace_apply] using h1
    exact (((hw.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show 0 < z₀.snd - δ by dsimp [δ]; linarith [show 0 < z₀.snd from hz₀]))).comp z₀
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hev).contDiffWithinAt
  · set δ : ℝ := t / 2
    obtain ⟨w, hw, heq⟩ := hrep δ (half_pos ht)
    have hdt : (fun s ↦ v x s) =ᶠ[𝓝 t] fun s ↦ w x (s - δ) := by
      filter_upwards [Ioi_mem_nhds (show δ < t by dsimp [δ]; linarith)] with s hs
      have h1 := heq x (sub_pos.mpr hs); rwa [sub_add_cancel] at h1
    have hdx : (fun y ↦ v y t) = fun y ↦ w y (t - δ) := by
      ext y; have h1 := heq y (show 0 < t - δ by dsimp [δ]; linarith); rwa [sub_add_cancel] at h1
    rw [hdt.deriv_eq, deriv_comp_sub_const (fun s ↦ w x s) δ t, hdx]
    exact hw.2 x (show 0 < t - δ by dsimp [δ]; linarith)

private lemma integrable_heatKernel_sub_mul_slice_cf {γ A : ℝ}
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * u y σ) volume := by
  set Kσ : ℝ≥0 := (A * σ ^ ((γ - 1) / 2)).toNNReal
  have hlipσ : LipschitzWith Kσ (fun y ↦ u y σ) :=
    lipschitzWith_of_nnNorm_fderiv_le
      ((contDiff_spatial_slice_cf hu hσ).differentiable (by norm_num)) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hgrad y hσ).trans (Real.le_coe_toNNReal _)
  have htr := integrable_heatKernel_mul_of_linearGrowth
    (f := fun z ↦ u (x - z) σ)
    (hlipσ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (A := |u 0 σ| + Kσ * ‖x‖) (B := Kσ) (fun z ↦ by
      have h := hlipσ.dist_le_mul (x - z) 0; rw [Real.dist_eq, dist_zero_right] at h
      have hnn : (0 : ℝ) ≤ Kσ := Kσ.coe_nonneg
      linarith [abs_sub_abs_le_abs_sub (u (x - z) σ) (u 0 σ),
        mul_le_mul_of_nonneg_left (norm_sub_le x z) hnn]) ht
  exact (((Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding
    (g := fun z ↦ TauCeti.heatKernel t z * u (x - z) σ)).mpr htr).congr
    (.of_forall fun y ↦ by simp)

/-- **Parabolic shift representation under any spatial-gradient growth bound**:
if `u` is caloric and `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, then for every `δ > 0`, `t > 0`, `x : E`,
`u x (t + δ) = heatExtension (fun y ↦ u y δ) x t`. -/
theorem heatExtension_timeShift_eq_of_grad_bound {γ A : ℝ} (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    {δ : ℝ} (hδ : 0 < δ) (x : E) {t : ℝ} (ht : 0 < t) :
    u x (t + δ) = heatExtension (fun y ↦ u y δ) x t := by
  set g : E → ℝ := fun y ↦ u y δ
  set K : ℝ≥0 := (A * δ ^ ((γ - 1) / 2)).toNNReal
  have hlip : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_fderiv_le
      ((contDiff_spatial_slice_cf hu hδ).differentiable (by norm_num)) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hgrad y hδ).trans (Real.le_coe_toNNReal _)
  have hgc : Continuous g := hlip.continuous
  have hgauss : ∀ {s : ℝ}, 0 < s → Integrable (fun y : E ↦ TauCeti.heatKernel s y * g y) volume :=
    fun {s} hs ↦ integrable_heatKernel_mul_of_linearGrowth hgc.aestronglyMeasurable
      (A := |g 0|) (B := K) (fun y ↦ by
        have h1 := hlip.dist_le_mul y 0; rw [Real.dist_eq, dist_zero_right] at h1
        linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]) hs
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  set T : ℝ := t + 1
  set U₁ : ℝ → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun s ξ ↦ u (e.symm ξ) (s + δ)
  set V₁ : ℝ → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun s ξ ↦ TauCeti.heatCauchyPotential g s (e.symm ξ)
  have hU₁_cont : ContinuousOn (Function.uncurry U₁) (Icc 0 T ×ˢ univ) :=
    hu.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
      ((e.symm.continuous.comp continuous_snd).prodMk (continuous_fst.add continuous_const))
      ).continuousOn fun p hp ↦ show 0 < p.1 + δ by linarith [hp.1.1]
  have hV₁_cont : ContinuousOn (Function.uncurry V₁) (Icc 0 T ×ˢ univ) := by
    have hhold := TauCeti.holderWith_heatCauchyPotential hlip.holderWith hgc
    exact ((hhold.continuous one_pos).comp (TauCeti.ParabolicSpaceTime.continuous_ofCoords.comp
      ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst))).continuousOn.congr
      fun p _ ↦ by simp [V₁, g, Function.uncurry, TauCeti.ParabolicSpaceTime.space_ofCoords,
        TauCeti.ParabolicSpaceTime.time_ofCoords]
  have hexp_1 (ξ : EuclideanSpace ℝ (Fin (finrank ℝ E))) : (1 : ℝ) ≤ Real.exp (1 * ‖ξ‖ ^ 2) := by
    rw [one_mul]; exact Real.one_le_exp (sq_nonneg _)
  have hexp_ξ (ξ : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ‖ξ‖ ≤ Real.exp (1 * ‖ξ‖ ^ 2) := by
    rw [one_mul]
    exact (show ‖ξ‖ ≤ ‖ξ‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖ξ‖ - 1)]).trans
      (Real.add_one_le_exp (‖ξ‖ ^ 2))
  have hU₁_grow : TauCeti.PDE.HasTychonoffGrowthOn U₁ T := by
    rw [TauCeti.PDE.hasTychonoffGrowthOn_iff]
    have h0_cont : ContinuousOn (fun s : ℝ ↦ |u 0 (s + δ)|) (Icc 0 T) :=
      ((contDiffOn_time_slice_cf hu 0).continuousOn.comp (continuousOn_id.add continuousOn_const)
        fun s hs ↦ show 0 < s + δ by linarith [hs.1]).abs
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h0_cont
    set M0 : ℝ := max M₀ 0 + 1
    set W_s : ℝ := max (δ ^ ((γ - 1) / 2)) ((T + δ) ^ ((γ - 1) / 2))
    set L : ℝ := A * W_s
    have hLnn : 0 ≤ L := mul_nonneg hA (le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _))
    refine ⟨M0 + L, by positivity, 1, zero_le_one, fun {s} hs ξ ↦ ?_⟩
    have hsδ : 0 < s + δ := by linarith [hs.1]
    have hpow : (s + δ) ^ ((γ - 1) / 2) ≤ W_s := by
      rcases le_or_gt 0 ((γ - 1) / 2) with hγ | hγ
      · exact (Real.rpow_le_rpow hsδ.le (by linarith [hs.2]) hγ).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hδ (by linarith [hs.1]) hγ.le).trans (le_max_left _ _)
    have hlip_s : LipschitzWith L.toNNReal (fun y : E ↦ u y (s + δ)) :=
      lipschitzWith_of_nnNorm_fderiv_le
        ((contDiff_spatial_slice_cf hu hsδ).differentiable (by norm_num)) fun y ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact ((hgrad y hsδ).trans (mul_le_mul_of_nonneg_left hpow hA)).trans
          (Real.le_coe_toNNReal L)
    have hdiff := hlip_s.dist_le_mul (e.symm ξ) 0
    rw [Real.dist_eq, dist_zero_right, LinearIsometryEquiv.norm_map,
      Real.coe_toNNReal L hLnn] at hdiff
    have hu0 : |u 0 (s + δ)| ≤ M0 := by
      have h := hM₀ s hs; rw [Real.norm_of_nonneg (abs_nonneg _)] at h
      linarith [le_max_left M₀ 0]
    have hlin : |U₁ s ξ| ≤ M0 + L * ‖ξ‖ := by
      dsimp only [U₁]; linarith [abs_sub_abs_le_abs_sub (u (e.symm ξ) (s + δ)) (u 0 (s + δ))]
    have hM0nn : 0 ≤ M0 := by dsimp [M0]; positivity
    nlinarith [hexp_1 ξ, hexp_ξ ξ]
  have hV₁_grow : TauCeti.PDE.HasTychonoffGrowthOn V₁ T := by
    rw [TauCeti.PDE.hasTychonoffGrowthOn_iff]
    have hhold := TauCeti.holderWith_heatCauchyPotential hlip.holderWith hgc
    set C_h : ℝ := ((K * (1 + TauCeti.heatKernelMoment E 1) : ℝ≥0) : ℝ)
    refine ⟨|g 0| + C_h * (1 + Real.sqrt T), by positivity, 1, zero_le_one, fun {s} hs ξ ↦ ?_⟩
    have hdist := hhold.dist_le (TauCeti.ParabolicSpaceTime.ofCoords (e.symm ξ) s)
      (TauCeti.ParabolicSpaceTime.ofCoords 0 0)
    rw [Real.dist_eq, TauCeti.ParabolicSpaceTime.dist_ofCoords,
      TauCeti.ParabolicSpaceTime.space_ofCoords, TauCeti.ParabolicSpaceTime.time_ofCoords,
      TauCeti.ParabolicSpaceTime.space_ofCoords, TauCeti.ParabolicSpaceTime.time_ofCoords,
      TauCeti.heatCauchyPotential_of_nonpos g le_rfl 0, dist_zero_right,
      LinearIsometryEquiv.norm_map, sub_zero, abs_of_nonneg hs.1, NNReal.coe_one,
      Real.rpow_one] at hdist
    have hCnn : 0 ≤ C_h := NNReal.coe_nonneg _
    have hval : |V₁ s ξ| ≤ |g 0| + C_h * (‖ξ‖ + Real.sqrt T) := by
      dsimp only [V₁, g]
      have htri := abs_sub_abs_le_abs_sub (TauCeti.heatCauchyPotential g s (e.symm ξ)) (g 0)
      have h1 : C_h * (‖ξ‖ + Real.sqrt s) ≤ C_h * (‖ξ‖ + Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hs.2]) hCnn
      dsimp only [g] at htri; dsimp only [C_h] at h1 ⊢; linarith
    have h1 := le_mul_of_one_le_right (abs_nonneg (g 0)) (hexp_1 ξ)
    have h2 := mul_le_mul_of_nonneg_left (hexp_ξ ξ) hCnn
    have h3 := le_mul_of_one_le_right (mul_nonneg hCnn (Real.sqrt_nonneg T)) (hexp_1 ξ)
    linarith
  have hV_cal : IsCaloricOnUpperHalfSpace (heatExtension g) :=
    isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail hgc.aestronglyMeasurable hgauss
  have hV₁_eq_he (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      V₁ s ξ = heatExtension g (e.symm ξ) s := by
    dsimp only [V₁]
    rw [TauCeti.heatCauchyPotential_eq_convolution g hs (e.symm ξ), heatExtension_eq_convolution]
  have hU₁_cd : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, ContDiffAt ℝ 2 (U₁ s) ξ := fun s hs ξ ↦
    ((contDiff_spatial_slice_cf hu (by linarith [hs.1])).comp
      e.symm.toContinuousLinearMap.contDiff).contDiffAt
  have hV₁_cd : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, ContDiffAt ℝ 2 (V₁ s) ξ := fun s hs ξ ↦ by
    rw [show V₁ s = (fun y ↦ heatExtension g y s) ∘ e.symm from funext (hV₁_eq_he s hs.1)]
    exact ((contDiff_spatial_slice_cf hV_cal hs.1).comp
      e.symm.toContinuousLinearMap.contDiff).contDiffAt
  have hU₁_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, DifferentiableAt ℝ (fun r ↦ U₁ r ξ) s := fun s hs ξ ↦
    (((contDiffOn_time_slice_cf hu (e.symm ξ)).contDiffAt (isOpen_Ioi.mem_nhds
      (show 0 < s + δ by linarith [hs.1]))).differentiableAt (by norm_num)).comp
      s (differentiableAt_id.add (differentiableAt_const δ))
  have hV₁_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, DifferentiableAt ℝ (fun r ↦ V₁ r ξ) s := fun s hs ξ ↦
    ((((contDiffOn_time_slice_cf hV_cal (e.symm ξ)).contDiffAt
      (isOpen_Ioi.mem_nhds hs.1)).differentiableAt (by norm_num))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦ hV₁_eq_he r hr ξ)
  have hU₁_heat : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, deriv (fun r ↦ U₁ r ξ) s = Δ (U₁ s) ξ := fun s hs ξ ↦ by
    dsimp only [U₁]
    rw [deriv_comp_add_const (fun r ↦ u (e.symm ξ) r) δ s, hu.2 (e.symm ξ) (by linarith [hs.1])]
    exact (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm
      (fun y ↦ u y (s + δ))) ξ).symm
  have hV₁_heat : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, deriv (fun r ↦ V₁ r ξ) s = Δ (V₁ s) ξ := fun s hs ξ ↦ by
    have hev : (fun r ↦ V₁ r ξ) =ᶠ[𝓝 s] fun r ↦ heatExtension g (e.symm ξ) r :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦ hV₁_eq_he r hr ξ
    rw [hev.deriv_eq, hV_cal.2 (e.symm ξ) hs.1,
      show V₁ s = (fun y ↦ heatExtension g y s) ∘ e.symm from funext (hV₁_eq_he s hs.1)]
    exact (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm
      (fun y ↦ heatExtension g y s)) ξ).symm
  have heq := TauCeti.PDE.eq_of_deriv_eq_laplacian_of_hasTychonoffGrowthOn
    hU₁_cont hV₁_cont hU₁_grow hV₁_grow hU₁_cd hV₁_cd hU₁_diff hV₁_diff hU₁_heat hV₁_heat
    (fun ξ ↦ by simp [U₁, V₁, g]) (show t ∈ Icc 0 T from ⟨ht.le, by linarith⟩) (e x)
  simpa [U₁, V₁, hV₁_eq_he t ht (e x)] using heq

/-- **Caloricity of the time derivative `∂_t u`** under a parabolic spatial-gradient bound:
if `u` is caloric on `E × (0, ∞)` and `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, then
`fun x t ↦ deriv (fun s ↦ u x s) t` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound [Nontrivial E] {γ A : ℝ} (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) :
    IsCaloricOnUpperHalfSpace (fun x t ↦ deriv (fun s ↦ u x s) t) := by
  obtain ⟨C_h, _, hhess⟩ := caloric_hessian_and_timeDeriv_le_of_grad_bound (E := E) γ
  refine isCaloricOnUpperHalfSpace_of_timeShift_rep_cf fun δ hδ ↦ ?_
  set g : E → ℝ := fun y ↦ deriv (fun s ↦ u y s) δ
  have hg_cont : Continuous g := by
    have hfd := hu.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)
    have he : Continuous (fun y : E ↦
        fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, δ))
          (WithLp.toLp 2 ((0 : E), (1 : ℝ)))) :=
      (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : E), (1 : ℝ)))).continuous.comp
        (hfd.comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)) fun _ ↦ show 0 < δ from hδ)
    refine he.congr fun y ↦ ?_
    have hd := (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (y, δ) ∈ _ from hδ))).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (y, s))
        (WithLp.toLp 2 ((0 : E), (1 : ℝ))) δ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt δ ((hasDerivAt_const δ y).prodMk (hasDerivAt_id δ))
    exact (hd.hasFDerivAt.comp_hasDerivAt δ hline).deriv.symm
  set M_g : ℝ := (finrank ℝ E : ℝ) * C_h * A * δ ^ (γ / 2 - 1)
  have hcal_he : IsCaloricOnUpperHalfSpace (heatExtension g) :=
    isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail hg_cont.aestronglyMeasurable
      fun {s} hs ↦ integrable_heatKernel_mul_of_linearGrowth hg_cont.aestronglyMeasurable
        (A := M_g) (B := 0) (fun y ↦ by simpa using (hhess hA hu hgrad y hδ).2) hs
  refine ⟨heatExtension g, hcal_he, fun x {t} ht ↦ ?_⟩
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ u x (t + δ + s)) (deriv (fun s ↦ u x s) (t + δ)) 0 := by
    have hd := (((contDiffOn_time_slice_cf hu x).contDiffAt
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) < t + δ by linarith))).differentiableAt
      (by norm_num)).hasDerivAt
    have hcomp := (show HasDerivAt (fun s : ℝ ↦ u x s) (deriv (fun s ↦ u x s) (t + δ))
      (t + δ + 0) by simpa using hd).comp (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (t + δ))
    simpa [Function.comp_def] using hcomp
  have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ * (u x (t + δ + h) - u x (t + δ))) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ u x s) (t + δ))) := by
    simpa [smul_eq_mul] using hd_lhs.tendsto_slope_zero_right
  have hdq_eq (h : ℝ) (hh : 0 < h) :
      h⁻¹ * (u x (t + δ + h) - u x (t + δ)) =
        ∫ y : E, TauCeti.heatKernel t (x - y) * (h⁻¹ * (u y (δ + h) - u y δ)) := by
    have h1 := heatExtension_timeShift_eq_of_grad_bound hA hu hgrad (by linarith : 0 < δ + h) x ht
    have h2 := heatExtension_timeShift_eq_of_grad_bound hA hu hgrad hδ x ht
    rw [show t + δ + h = t + (δ + h) by ring, h1, h2, heatExtension_def, heatExtension_def,
      ← integral_sub (integrable_heatKernel_sub_mul_slice_cf hu hgrad x ht (by linarith))
        (integrable_heatKernel_sub_mul_slice_cf hu hgrad x ht hδ), ← integral_const_mul]
    congr 1; ext y; ring
  have hlim_rhs : Tendsto (fun h : ℝ ↦
        ∫ y : E, TauCeti.heatKernel t (x - y) * (h⁻¹ * (u y (δ + h) - u y δ))) (𝓝[>] 0)
      (𝓝 (heatExtension g x t)) := by
    rw [heatExtension_def]
    set W : ℝ := max (δ ^ (γ / 2 - 1)) ((δ + 1) ^ (γ / 2 - 1))
    set B_dom : ℝ := (finrank ℝ E : ℝ) * C_h * A * W
    have hB_nn : 0 ≤ B_dom :=
      mul_nonneg (by positivity) (le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _))
    have hK_int : Integrable (fun y : E ↦ B_dom * TauCeti.heatKernel t (x - y)) volume :=
      ((Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
        (Homeomorph.subLeft x).measurableEmbedding
        (g := fun z ↦ B_dom * TauCeti.heatKernel t z)).mpr
        ((TauCeti.integrable_heatKernel (E := E) ht).const_mul B_dom)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y ↦ B_dom * TauCeti.heatKernel t (x - y)) ?_ ?_ hK_int ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      exact (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        (continuous_const.mul (((contDiff_spatial_slice_cf hu (by linarith [hh.1])).continuous).sub
          (contDiff_spatial_slice_cf hu hδ).continuous))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      refine .of_forall fun y ↦ ?_
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun σ : ℝ ↦ u y σ)
        (s := Icc δ (δ + h)) (C := B_dom)
        (fun σ hσ ↦ (((contDiffOn_time_slice_cf hu y).contDiffAt (isOpen_Ioi.mem_nhds
          (show (0 : ℝ) < σ by linarith [hσ.1]))).differentiableAt (by norm_num)))
        (fun σ hσ ↦ by
          rw [Real.norm_eq_abs]
          refine (hhess hA hu hgrad y (by linarith [hσ.1])).2.trans
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rcases le_or_gt (γ / 2 - 1) 0 with hγ | hγ
          · exact (Real.rpow_le_rpow_of_nonpos hδ hσ.1 hγ).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (by linarith [hσ.1]) (by linarith [hσ.2, hh.2]) hγ.le).trans
              (le_max_right _ _))
        (convex_Icc _ _) (left_mem_Icc.mpr (by linarith [hh.1]))
        (right_mem_Icc.mpr (by linarith [hh.1]))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh.1] at hmvt
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _), abs_mul, abs_inv,
        abs_of_pos hh.1]
      have hq : h⁻¹ * |u y (δ + h) - u y δ| ≤ B_dom :=
        (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hh.1.le)).trans_eq
          (by field_simp [hh.1.ne'])
      exact (mul_le_mul_of_nonneg_left hq (TauCeti.heatKernel_pos ht _).le).trans_eq (mul_comm _ _)
    · refine .of_forall fun y ↦ ?_
      have hd := (((contDiffOn_time_slice_cf hu y).contDiffAt (isOpen_Ioi.mem_nhds hδ)
        ).differentiableAt (by norm_num)).hasDerivAt
      have hd0 : HasDerivAt (fun h : ℝ ↦ u y (δ + h)) (g y) 0 := by
        have hcomp := (show HasDerivAt (fun σ : ℝ ↦ u y σ) (deriv (fun σ ↦ u y σ) δ)
          (δ + 0) by simpa using hd).comp (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_add δ)
        simpa [g, Function.comp_def] using hcomp
      exact (show Tendsto (fun h : ℝ ↦ h⁻¹ * (u y (δ + h) - u y δ)) (𝓝[>] 0) (𝓝 (g y)) by
        simpa [smul_eq_mul] using hd0.tendsto_slope_zero_right).const_mul
        (TauCeti.heatKernel t (x - y))
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (eventually_of_mem self_mem_nhdsWithin fun h hh ↦ (hdq_eq h hh).symm))

/-- **Pointwise spatial-gradient bound for `∂_t u`** under a parabolic spatial-gradient bound on
`u`: if `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, then
`‖∇_x (∂_t u)(x, t)‖ ≤ C(E, γ) A t^{(γ - 3)/2}`. -/
theorem norm_spatialGrad_timeDeriv_le_of_grad_bound [Nontrivial E] (γ : ℝ) :
    ∃ C > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      (∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) →
      ∀ (x : E) {t : ℝ}, 0 < t →
        ‖fderiv ℝ (fun z ↦ deriv (fun s ↦ u z s) t) x‖ ≤ C * A * t ^ (((γ - 2) - 1) / 2) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ωE : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ωE := ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne
  obtain ⟨C₀, hC₀, hgrad0⟩ := caloric_interior_grad_l2_bound (E := E)
  obtain ⟨C_h, hC_h, hhess⟩ := caloric_hessian_and_timeDeriv_le_of_grad_bound (E := E) γ
  set W : ℝ := max ((3 / 4 : ℝ) ^ (γ / 2 - 1)) 1
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C : ℝ := Real.sqrt (4 * C₀ * ωE) * ((finrank ℝ E : ℝ) * C_h * W)
  have hn_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨C, by positivity, fun {A} hA {u} hu hgrad x {t} ht ↦ ?_⟩
  set w : E → ℝ → ℝ := fun y s ↦ deriv (fun σ ↦ u y σ) s
  have hw_cal : IsCaloricOnUpperHalfSpace w :=
    isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hu hgrad
  set ρ : ℝ := Real.sqrt t / 2
  have hρ : 0 < ρ := by positivity
  have hρsq : ρ ^ 2 = t / 4 := by dsimp [ρ]; rw [div_pow, Real.sq_sqrt ht.le]; norm_num
  have hbase := hgrad0 hw_cal x (t₀ := t) (ρ := ρ) hρ (by linarith)
  rw [spatialGradNormSq_def] at hbase
  set M : ℝ := (finrank ℝ E : ℝ) * C_h * A * W * t ^ (γ / 2 - 1)
  have hpt (y : E) {s : ℝ} (hs : s ∈ Ioo (t - ρ ^ 2) t) : |w y s| ^ 2 ≤ M ^ 2 := by
    have hs0 : 0 < s := by linarith [hs.1, hρsq]
    have hs_pow : s ^ (γ / 2 - 1) ≤ W * t ^ (γ / 2 - 1) := by
      have h1 : s ^ (γ / 2 - 1) ≤ max (((3 / 4 : ℝ) * t) ^ (γ / 2 - 1)) (t ^ (γ / 2 - 1)) := by
        rcases le_or_gt (γ / 2 - 1) 0 with hγ | hγ
        · exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.1, hρsq]) hγ).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow hs0.le hs.2.le hγ.le).trans (le_max_right _ _)
      refine h1.trans (max_le ?_ ?_)
      · rw [Real.mul_rpow (by positivity) ht.le]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)
      · exact (one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((hhess hA hu hgrad y hs0).2.trans
        ((mul_le_mul_of_nonneg_left hs_pow (by positivity)).trans_eq (by dsimp [M]; ring))) 2
  have hcyl : ∫ s in Ioo (t - ρ ^ 2) t, ∫ y in ball x ρ, |w y s| ^ 2 ≤
      ρ ^ 2 * (ωE * ρ ^ n) * M ^ 2 := by
    have hw_cont : ContinuousOn (fun p : E × ℝ ↦ |w p.1 p.2| ^ 2)
        (closedBall x ρ ×ˢ Icc (t - ρ ^ 2) t) :=
      ((hw_cal.1.continuousOn.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
        fun p hp ↦ show 0 < p.2 by linarith [hp.2.1, hρsq]).abs).pow 2
    have hslice (s : ℝ) (hs : s ∈ Ioo (t - ρ ^ 2) t) :
        ∫ y in ball x ρ, |w y s| ^ 2 ≤ ωE * ρ ^ n * M ^ 2 := by
      have hint_y : IntegrableOn (fun y : E ↦ |w y s| ^ 2) (ball x ρ) volume :=
        ((hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y hy ↦ ⟨hy, Ioo_subset_Icc_self hs⟩).integrableOn_compact
          (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
      refine (setIntegral_mono_on hint_y (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun y _ ↦ hpt y hs).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, measureReal_def,
        Measure.addHaar_ball_of_pos volume x hρ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def, Real.rpow_natCast]
      dsimp only [ωE]; ring
    have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ y in ball x ρ, |w y s| ^ 2)
        (Ioo (t - ρ ^ 2) t) volume := by
      have hp : IntegrableOn (fun p : E × ℝ ↦ |w p.1 p.2| ^ 2)
          (ball x ρ ×ˢ Ioo (t - ρ ^ 2) t) (volume.prod volume) :=
        (hw_cont.integrableOn_compact ((isCompact_closedBall x ρ).prod isCompact_Icc)).mono_set
          (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
      exact (by rw [Measure.prod_restrict]; exact hp.swap :
        Integrable ((fun p : E × ℝ ↦ |w p.1 p.2| ^ 2) ∘ Prod.swap)
          ((volume.restrict (Ioo (t - ρ ^ 2) t)).prod (volume.restrict (ball x ρ)))
        ).integral_prod_left
    refine (setIntegral_mono_on hint_s (integrableOn_const measure_Ioo_lt_top.ne)
      measurableSet_Ioo hslice).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), sub_sub_cancel, smul_eq_mul]
    ring
  have hsq : ‖fderiv ℝ (fun z ↦ w z t) x‖ ^ 2 ≤ (C * A * t ^ (((γ - 2) - 1) / 2)) ^ 2 := by
    refine hbase.trans ((mul_le_mul_of_nonneg_left hcyl (by positivity)).trans_eq ?_)
    have hρ_cancel : ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n)) = ωE * ρ ^ (-2 : ℝ) := by
      have h1 : ρ ^ (-(n + 4)) * ρ ^ 2 * ρ ^ n = ρ ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1; push_cast; ring
      linear_combination ωE * h1
    have hρ2 : ρ ^ (-2 : ℝ) = 4 * t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hρ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        hρsq, Real.rpow_neg ht.le, Real.rpow_one]
      field_simp
    have ht_pow : t ^ (-1 : ℝ) * (t ^ (γ / 2 - 1)) ^ 2 = (t ^ (((γ - 2) - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (t ^ (γ / 2 - 1)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
        ← Real.rpow_natCast (t ^ (((γ - 2) - 1) / 2)) 2, ← Real.rpow_mul ht.le]
      congr 1; push_cast; ring
    have hC_sq : C ^ 2 = 4 * C₀ * ωE * ((finrank ℝ E : ℝ) * C_h * W) ^ 2 := by
      dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc C₀ * ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n) * M ^ 2)
      _ = C₀ * (ρ ^ (-(n + 4)) * (ρ ^ 2 * (ωE * ρ ^ n))) *
            (((finrank ℝ E : ℝ) * C_h * W) ^ 2 * A ^ 2 * (t ^ (γ / 2 - 1)) ^ 2) := by
          dsimp [M]; ring
      _ = (4 * C₀ * ωE * ((finrank ℝ E : ℝ) * C_h * W) ^ 2) * A ^ 2 *
            (t ^ (-1 : ℝ) * (t ^ (γ / 2 - 1)) ^ 2) := by rw [hρ_cancel, hρ2]; ring
      _ = (C * A * t ^ (((γ - 2) - 1) / 2)) ^ 2 := by rw [← hC_sq, ht_pow]; ring
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (by positivity : 0 ≤ C * A * t ^ (((γ - 2) - 1) / 2))]
  exact Real.sqrt_le_sqrt hsq

end CaloricTimeDeriv

end MeasureTheory

