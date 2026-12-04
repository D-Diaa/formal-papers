module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Density-Based Stein Operators, Canonical Solutions, and Comparison Identities

Score-based Stein differential operators `scoreSteinOp`, canonical Stein solutions
`densitySteinSol` on `(0, ∞)`, forward Stein expectation vanishing, the Ley--Reinert--Swan
continuous density comparison identity, and a discrete-to-continuous standardized Stein
comparison bound, together with an exponential-density specialization.

## Main declarations

* `ProbabilityTheory.scoreSteinOp`, `ProbabilityTheory.scoreSteinOp_def`,
  `ProbabilityTheory.scoreSteinOp_apply`, `ProbabilityTheory.scoreSteinOp_zero`,
  `ProbabilityTheory.scoreSteinOp_const`, `ProbabilityTheory.scoreSteinOp_const_mul`,
  `ProbabilityTheory.scoreSteinOp_add`: score-based Stein differential operator and linearity.
* `ProbabilityTheory.densitySteinSol`, `ProbabilityTheory.densitySteinSol_def`,
  `ProbabilityTheory.densitySteinSol_apply`, `ProbabilityTheory.densitySteinSol_nonpos`,
  `ProbabilityTheory.densitySteinSol_of_pos`, `ProbabilityTheory.densitySteinSol_eq_neg_div_Ioi`:
  canonical Stein solution on `(0, ∞)` and its upper-tail representation.
* `ProbabilityTheory.hasDerivAt_densitySteinSol`, `ProbabilityTheory.scoreSteinOp_densitySteinSol`:
  pointwise differentiability and exact Stein ODE for `densitySteinSol`.
* `ProbabilityTheory.integral_scoreSteinOp_eq_zero`: forward Stein expectation vanishing on
  `(0, ∞)`.
* `ProbabilityTheory.integral_density_sub_eq_integral_densitySteinSol`: Ley--Reinert--Swan
  density comparison identity for two smooth positive densities on `(0, ∞)` and bounded
  measurable test functions.
* `ProbabilityTheory.abs_tsum_sub_le_standardized_stein`: discrete-to-continuous standardized
  Stein comparison inequality via telescoping summation.
* `ProbabilityTheory.hasDerivAt_exponentialPDFReal`,
  `ProbabilityTheory.abs_densitySteinSol_exponentialPDFReal_le`,
  `ProbabilityTheory.integral_exponentialPDFReal_sub_eq`: non-vacuity witness and Stein
  comparison identity for exponential densities.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Score-Based Stein Operator and Canonical Density Stein Solution -/

section Definitions

/-- The score-based Stein differential operator `𝒜_ρ f(x) = f'(x) + ρ(x) f(x)` associated with
a smooth positive density `p` on `(0, ∞)` having score function `ρ = p' / p`. -/
@[expose] def scoreSteinOp (ρ : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x + ρ x * f x

/-- Definitional equation for `scoreSteinOp`. -/
lemma scoreSteinOp_def (ρ : ℝ → ℝ) (f : ℝ → ℝ) :
    scoreSteinOp ρ f = fun x ↦ deriv f x + ρ x * f x := rfl

/-- Pointwise evaluation of `scoreSteinOp ρ f` at `x : ℝ`. -/
@[simp, grind =] theorem scoreSteinOp_apply (ρ : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scoreSteinOp ρ f x = deriv f x + ρ x * f x := rfl

/-- The score-based Stein operator annihilates the zero function. -/
@[simp] theorem scoreSteinOp_zero (ρ : ℝ → ℝ) :
    scoreSteinOp ρ 0 = 0 := by
  ext x; simp [scoreSteinOp_apply]

/-- Action of `scoreSteinOp ρ` on a constant function `fun _ ↦ c`. -/
@[simp] theorem scoreSteinOp_const (ρ : ℝ → ℝ) (c : ℝ) :
    scoreSteinOp ρ (fun _ ↦ c) = fun x ↦ ρ x * c := by
  ext x; simp [scoreSteinOp_apply]

/-- The score-based Stein operator commutes with scalar multiplication. -/
theorem scoreSteinOp_const_mul (ρ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scoreSteinOp ρ (fun y ↦ c * f y) x = c * scoreSteinOp ρ f x := by
  simp only [scoreSteinOp_apply, deriv_const_mul_field']; ring

/-- The score-based Stein operator is additive at differentiable points. -/
theorem scoreSteinOp_add (ρ : ℝ → ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    scoreSteinOp ρ (fun y ↦ f y + g y) x =
      scoreSteinOp ρ f x + scoreSteinOp ρ g x := by
  simp only [scoreSteinOp_apply, ← Pi.add_def, deriv_add hf hg, Pi.add_apply]; ring

/-- The canonical Stein solution `f_h(x)` on `(0, ∞)` for a positive probability density `p` on
`(0, ∞)` and test function `h : ℝ → ℝ`, extended by `0` on `(-∞, 0]`. -/
@[expose] def densitySteinSol (p : ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then
    (p x)⁻¹ * ∫ t in Ioo 0 x, (h t - ∫ u in Ioi 0, h u * p u) * p t
  else 0

/-- Definitional equation for `densitySteinSol`. -/
lemma densitySteinSol_def (p : ℝ → ℝ) (h : ℝ → ℝ) :
    densitySteinSol p h = fun x ↦
      if 0 < x then
        (p x)⁻¹ * ∫ t in Ioo 0 x, (h t - ∫ u in Ioi 0, h u * p u) * p t
      else 0 := rfl

/-- Pointwise evaluation of `densitySteinSol p h` at `x : ℝ`. -/
@[simp, grind =] theorem densitySteinSol_apply (p : ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) :
    densitySteinSol p h x =
      if 0 < x then
        (p x)⁻¹ * ∫ t in Ioo 0 x, (h t - ∫ u in Ioi 0, h u * p u) * p t
      else 0 := rfl

/-- On `(-∞, 0]`, `densitySteinSol p h` vanishes identically. -/
theorem densitySteinSol_nonpos (p : ℝ → ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    densitySteinSol p h x = 0 := by
  simp [densitySteinSol_apply, not_lt.mpr hx]

/-- For `x > 0`, `densitySteinSol p h x` equals `(p x)⁻¹` times the lower-tail integral of the
centered integrand `(h t - μ) * p t` over `(0, x)`. -/
theorem densitySteinSol_of_pos (p : ℝ → ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    densitySteinSol p h x =
      (p x)⁻¹ * ∫ t in Ioo 0 x, (h t - ∫ u in Ioi 0, h u * p u) * p t := by
  simp [densitySteinSol_apply, hx]

end Definitions

/-! ### Tail Representation, Stein ODE, and Forward Expectation Vanishing -/

section TailODEAndForward

private lemma integrableOn_mul_of_bdd_Ioi {p h : ℝ → ℝ}
    (hp_int : IntegrableOn p (Ioi 0))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) :
    IntegrableOn (fun t ↦ h t * p t) (Ioi 0) := by
  obtain ⟨B, hB⟩ := hh_bdd
  refine (hp_int.norm.const_mul B).mono' (hh_meas.mul hp_int.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg (p t))

private lemma integrableOn_centered_Ioi {p h : ℝ → ℝ}
    (hp_int : IntegrableOn p (Ioi 0))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) (c : ℝ) :
    IntegrableOn (fun t ↦ (h t - c) * p t) (Ioi 0) := by
  have h1 := integrableOn_mul_of_bdd_Ioi hp_int hh_meas hh_bdd
  have h2 : IntegrableOn (fun t ↦ c * p t) (Ioi 0) := hp_int.const_mul c
  refine (h1.sub h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]
  ring

private lemma integral_centered_Ioi_eq_zero {p h : ℝ → ℝ}
    (hp_int : IntegrableOn p (Ioi 0)) (hp_norm : ∫ u in Ioi 0, p u = 1)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) :
    ∫ t in Ioi 0, (h t - ∫ u in Ioi 0, h u * p u) * p t = 0 := by
  set μ := ∫ u in Ioi 0, h u * p u
  have h1 := integrableOn_mul_of_bdd_Ioi hp_int hh_meas hh_bdd
  have h2 : IntegrableOn (fun t ↦ μ * p t) (Ioi 0) := hp_int.const_mul μ
  have heq : (∫ t in Ioi 0, (h t - μ) * p t) =
      (∫ t in Ioi 0, h t * p t) - ∫ t in Ioi 0, μ * p t := by
    rw [← integral_sub h1 h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [heq, integral_const_mul, hp_norm, mul_one, sub_self]

private lemma aecover_Ioc_dyadic_Ioi :
    AECover (volume.restrict (Ioi (0 : ℝ))) atTop
      fun n : ℕ ↦ Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb_tendsto : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine aecover_restrict_of_ae_imp measurableSet_Ioi ?_ fun _ ↦ measurableSet_Ioc
  refine ae_of_all _ fun x (hx : 0 < x) ↦ ?_
  have h1 : ∀ᶠ n : ℕ in atTop, a n < x := (tendsto_order.mp ha_tendsto).2 x hx
  have h2 : ∀ᶠ n : ℕ in atTop, x ≤ b n := (tendsto_atTop.mp hb_tendsto) x
  exact (h1.and h2).mono fun n ⟨hn1, hn2⟩ ↦ ⟨hn1, hn2⟩

private lemma tendsto_intervalIntegral_Ioi_dyadic {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ x in ((n : ℝ) + 2)⁻¹..((n : ℝ) + 2), g x) atTop
      (𝓝 (∫ x in Ioi 0, g x)) := by
  have hcov := aecover_Ioc_dyadic_Ioi.integral_tendsto_of_countably_generated hg
  refine hcov.congr fun n ↦ ?_
  have ha_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
  have hab : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      _ ≤ (n : ℝ) + 2 := by linarith
  have hsub : Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ⊆ Ioi 0 :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le)
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
    ← intervalIntegral.integral_of_le hab]

/-- Upper-tail representation of `densitySteinSol p h` on `(0, ∞)` when `p` integrates to `1`
on `(0, ∞)` and `h` is strongly measurable and bounded on `(0, ∞)`. -/
theorem densitySteinSol_eq_neg_div_Ioi {p h : ℝ → ℝ}
    (hp_int : IntegrableOn p (Ioi 0)) (hp_norm : ∫ u in Ioi 0, p u = 1)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) {x : ℝ} (hx : 0 < x) :
    densitySteinSol p h x =
      -(p x)⁻¹ * ∫ t in Ioi x, (h t - ∫ u in Ioi 0, h u * p u) * p t := by
  set μ := ∫ u in Ioi 0, h u * p u
  set g : ℝ → ℝ := fun t ↦ (h t - μ) * p t
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_centered_Ioi hp_int hh_meas hh_bdd μ
  have hunion : Ioo 0 x ∪ Ici x = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
    constructor
    · rintro (⟨ht0, _⟩ | hxt)
      · exact ht0
      · exact hx.trans_le hxt
    · intro ht0
      rcases lt_or_ge t x with htx | hxt
      · exact Or.inl ⟨ht0, htx⟩
      · exact Or.inr hxt
  have hdisj : Disjoint (Ioo 0 x) (Ici x) :=
    Set.disjoint_left.mpr fun _ ⟨_, htx⟩ hxt ↦ not_lt_of_ge hxt htx
  have hsplit : (∫ t in Ioo 0 x, g t) + (∫ t in Ioi x, g t) = 0 := by
    rw [← integral_Ici_eq_integral_Ioi,
      ← setIntegral_union hdisj measurableSet_Ici
        (hg_int.mono_set Ioo_subset_Ioi_self)
        (hg_int.mono_set (Ici_subset_Ioi.mpr hx)),
      hunion]
    exact integral_centered_Ioi_eq_zero hp_int hp_norm hh_meas hh_bdd
  rw [densitySteinSol_of_pos p h hx]
  have hneg : (∫ t in Ioo 0 x, g t) = -∫ t in Ioi x, g t := by linarith
  rw [hneg]
  ring

/-- Pointwise differentiability of `densitySteinSol p h` at `x > 0` where `p` has derivative
`ρ x * p x`, `p x ≠ 0`, and `h` is continuous at `x` and bounded strongly measurable on `(0, ∞)`. -/
theorem hasDerivAt_densitySteinSol {p ρ h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hp_deriv : HasDerivAt p (ρ x * p x) x) (hp_ne : p x ≠ 0)
    (hp_int : IntegrableOn p (Ioi 0))
    (hh_cont : ContinuousAt h x)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) :
    HasDerivAt (densitySteinSol p h)
      ((h x - ∫ u in Ioi 0, h u * p u) - ρ x * densitySteinSol p h x) x := by
  set μ := ∫ u in Ioi 0, h u * p u
  set g : ℝ → ℝ := fun t ↦ (h t - μ) * p t
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_centered_Ioi hp_int hh_meas hh_bdd μ
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := hg_int.aestronglyMeasurable
  have hx2 : 0 < x / 2 := half_pos hx
  have hxx2 : x / 2 < x := half_lt_self hx
  have hg_ab : IntervalIntegrable g volume (x / 2) x := by
    refine (hg_int.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le hxx2.le]
    exact fun _ hz ↦ hx2.trans_le hz.1
  have hg_ftc : HasDerivAt (fun y ↦ ∫ t in x / 2..y, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right hg_ab
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hg_meas (Ioi_mem_nhds hx))
      ((hh_cont.sub continuousAt_const).mul hp_deriv.continuousAt)
  have hIoo_eq : (fun y ↦ ∫ t in Ioo 0 y, g t) =ᶠ[𝓝 x]
      (fun y ↦ (∫ t in Ioo 0 (x / 2), g t) + ∫ t in x / 2..y, g t) := by
    filter_upwards [Ioi_mem_nhds hxx2] with y (hy : x / 2 < y)
    have hunion : Ioo 0 (x / 2) ∪ Ico (x / 2) y = Ioo 0 y := by
      ext t
      simp only [mem_union, mem_Ioo, mem_Ico]
      constructor
      · rintro (⟨ht0, htx⟩ | ⟨hxt, hty⟩)
        · exact ⟨ht0, htx.trans hy⟩
        · exact ⟨hx2.trans_le hxt, hty⟩
      · intro ⟨ht0, hty⟩
        rcases lt_or_ge t (x / 2) with htx | hxt
        · exact Or.inl ⟨ht0, htx⟩
        · exact Or.inr ⟨hxt, hty⟩
    have hdisj : Disjoint (Ioo 0 (x / 2)) (Ico (x / 2) y) :=
      Set.disjoint_left.mpr fun _ ⟨_, htx⟩ ⟨hxt, _⟩ ↦ not_lt_of_ge hxt htx
    have hIco_sub : Ico (x / 2) y ⊆ Ioi 0 := fun _ hz ↦ hx2.trans_le hz.1
    rw [intervalIntegral.integral_of_le hy.le, ← integral_Ico_eq_integral_Ioc,
      ← setIntegral_union hdisj measurableSet_Ico
        (hg_int.mono_set Ioo_subset_Ioi_self)
        (hg_int.mono_set hIco_sub),
      hunion]
  have hIoo_hd : HasDerivAt (fun y ↦ ∫ t in Ioo 0 y, g t) (g x) x :=
    (hg_ftc.const_add (∫ t in Ioo 0 (x / 2), g t)).congr_of_eventuallyEq hIoo_eq
  have hprod_hd := (hp_deriv.inv hp_ne).mul hIoo_hd
  have hsol_eq : densitySteinSol p h =ᶠ[𝓝 x] (fun y ↦ (p y)⁻¹ * ∫ t in Ioo 0 y, g t) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact densitySteinSol_of_pos p h hy
  refine (hprod_hd.congr_of_eventuallyEq hsol_eq).congr_deriv ?_
  rw [densitySteinSol_of_pos p h hx]
  dsimp only [g, μ]
  simp only [Pi.inv_apply]
  set m := ∫ u in Ioi 0, h u * p u
  set I := ∫ t in Ioo 0 x, (h t - m) * p t
  have h_alg : (-(ρ x * p x) / p x ^ 2 * I) + (p x)⁻¹ * ((h x - m) * p x) =
      (h x - m) - ρ x * ((p x)⁻¹ * I) := by
    clear_value I m
    field_simp [hp_ne]
    ring
  rw [h_alg]

/-- The canonical Stein solution `densitySteinSol p h` solves the score Stein equation
`𝒜_ρ f(x) = h(x) - ∫_0^∞ h(u) p(u) du` at every `x > 0` where `p` is differentiable with
`p'(x) = ρ(x) p(x)`, `p(x) ≠ 0`, and `h` is continuous at `x`. -/
theorem scoreSteinOp_densitySteinSol {p ρ h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hp_deriv : HasDerivAt p (ρ x * p x) x) (hp_ne : p x ≠ 0)
    (hp_int : IntegrableOn p (Ioi 0))
    (hh_cont : ContinuousAt h x)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) :
    scoreSteinOp ρ (densitySteinSol p h) x = h x - ∫ u in Ioi 0, h u * p u := by
  have hd := hasDerivAt_densitySteinSol hx hp_deriv hp_ne hp_int hh_cont hh_meas hh_bdd
  rw [scoreSteinOp_apply, hd.deriv, sub_add_cancel]

/-- Forward Stein expectation vanishing: if `p` is differentiable on `(0, ∞)` with
`p'(x) = ρ(x) p(x)`, `f` is differentiable on `(0, ∞)` with `f(x) p(x) → 0` as `x → 0⁺` and
`x → +∞`, and `(𝒜_ρ f) · p` is integrable on `(0, ∞)`, then `∫_0^∞ (𝒜_ρ f)(x) p(x) dx = 0`. -/
theorem integral_scoreSteinOp_eq_zero {p ρ f : ℝ → ℝ}
    (hp_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt p (ρ x * p x) x)
    (hf_deriv : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hlim_zero : Tendsto (fun x ↦ f x * p x) (𝓝[>] 0) (𝓝 0))
    (hlim_top : Tendsto (fun x ↦ f x * p x) atTop (𝓝 0))
    (hint : IntegrableOn (fun x ↦ scoreSteinOp ρ f x * p x) (Ioi 0)) :
    ∫ x in Ioi 0, scoreSteinOp ρ f x * p x = 0 := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
  have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
    dsimp only [a, b]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      _ < (n : ℝ) + 2 := by linarith
  have ha_zero : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall ha_pos)
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hftc : ∀ n : ℕ,
      ∫ x in a n..b n, scoreSteinOp ρ f x * p x = f (b n) * p (b n) - f (a n) * p (a n) := by
    intro n
    have hsub_Ioi : Icc (a n) (b n) ⊆ Ioi 0 := fun x hx ↦ (ha_pos n).trans_le hx.1
    have hprod_hd : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t ↦ f t * p t) (scoreSteinOp ρ f x * p x) x := by
      intro x hx
      refine ((hf_deriv x hx).hasDerivAt.mul (hp_deriv x hx)).congr_deriv ?_
      rw [scoreSteinOp_apply]
      ring
    have hint_ab : IntervalIntegrable (fun x ↦ scoreSteinOp ρ f x * p x) volume (a n) (b n) := by
      refine (hint.mono_set ?_).intervalIntegrable
      rw [uIcc_of_le (hab n).le]
      exact hsub_Ioi
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab n).le
      (fun x hx ↦ (hprod_hd x (hsub_Ioi hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hprod_hd x (hsub_Ioi (Ioo_subset_Icc_self hx)))
      hint_ab
  have hlim_rhs : Tendsto (fun n ↦ f (b n) * p (b n) - f (a n) * p (a n)) atTop (𝓝 0) := by
    have hsub := (hlim_top.comp hb_top).sub (hlim_zero.comp ha_zero)
    simpa only [Function.comp_apply, sub_self] using hsub
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in a n..b n, scoreSteinOp ρ f x * p x) atTop (𝓝 0) :=
    hlim_rhs.congr fun n ↦ (hftc n).symm
  exact tendsto_nhds_unique (tendsto_intervalIntegral_Ioi_dyadic hint) hlim_lhs

end TailODEAndForward

/-! ### Ley--Reinert--Swan Density Comparison Identity -/

section DensityComparison

/-- **Ley--Reinert--Swan continuous density comparison identity** on `(0, ∞)`:
for two smooth strictly positive probability densities `p₁, p₂` on `(0, ∞)` with score functions
`ρ₁, ρ₂` and any bounded strongly measurable test function `h` on `(0, ∞)`, letting
`f = densitySteinSol p₁ h`,
`∫_0^∞ h(x) p₂(x) dx - ∫_0^∞ h(x) p₁(x) dx = ∫_0^∞ f(x) (ρ₁(x) - ρ₂(x)) p₂(x) dx`. -/
theorem integral_density_sub_eq_integral_densitySteinSol {p₁ p₂ ρ₁ ρ₂ h : ℝ → ℝ}
    (hp₁_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < p₁ x)
    (hp₁_int : IntegrableOn p₁ (Ioi 0)) (hp₂_int : IntegrableOn p₂ (Ioi 0))
    (hp₂_norm : ∫ u in Ioi 0, p₂ u = 1)
    (hp₁_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt p₁ (ρ₁ x * p₁ x) x)
    (hp₂_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt p₂ (ρ₂ x * p₂ x) x)
    (hρ₁_cont : ContinuousOn ρ₁ (Ioi 0)) (hρ₂_cont : ContinuousOn ρ₂ (Ioi 0))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B)
    (hlim_zero : Tendsto (fun x ↦ densitySteinSol p₁ h x * p₂ x) (𝓝[>] 0) (𝓝 0))
    (hlim_top : Tendsto (fun x ↦ densitySteinSol p₁ h x * p₂ x) atTop (𝓝 0))
    (hint_rhs : IntegrableOn
      (fun x ↦ densitySteinSol p₁ h x * (ρ₁ x - ρ₂ x) * p₂ x) (Ioi 0)) :
    (∫ x in Ioi 0, h x * p₂ x) - (∫ x in Ioi 0, h x * p₁ x) =
      ∫ x in Ioi 0, densitySteinSol p₁ h x * (ρ₁ x - ρ₂ x) * p₂ x := by
  set μ₁ := ∫ u in Ioi 0, h u * p₁ u
  set g : ℝ → ℝ := fun t ↦ (h t - μ₁) * p₁ t
  set w : ℝ → ℝ := fun x ↦ p₂ x / p₁ x
  set w' : ℝ → ℝ := fun x ↦ w x * (ρ₂ x - ρ₁ x)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_centered_Ioi hp₁_int hh_meas hh_bdd μ₁
  have hw_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w (w' x) x := by
    intro x hx
    have hp₁_ne : p₁ x ≠ 0 := (hp₁_pos x hx).ne'
    refine ((hp₂_deriv x hx).div (hp₁_deriv x hx) hp₁_ne).congr_deriv ?_
    dsimp only [w', w]
    field_simp [hp₁_ne]
  have hw'_cont : ContinuousOn w' (Ioi 0) := by
    have hp₁_cont : ContinuousOn p₁ (Ioi 0) :=
      fun x hx ↦ (hp₁_deriv x hx).continuousAt.continuousWithinAt
    have hp₂_cont : ContinuousOn p₂ (Ioi 0) :=
      fun x hx ↦ (hp₂_deriv x hx).continuousAt.continuousWithinAt
    exact (hp₂_cont.div hp₁_cont fun x hx ↦ (hp₁_pos x hx).ne').mul (hρ₂_cont.sub hρ₁_cont)
  have hfinite : ∀ {a b : ℝ}, 0 < a → a < b →
      ∫ x in a..b, densitySteinSol p₁ h x * (ρ₂ x - ρ₁ x) * p₂ x =
        densitySteinSol p₁ h b * p₂ b - densitySteinSol p₁ h a * p₂ a -
          ∫ t in a..b, (h t - μ₁) * p₂ t := by
    intro a b ha hab
    have hb : 0 < b := ha.trans hab
    have hw'_int_ab : IntervalIntegrable w' volume a b :=
      (hw'_cont.mono fun x hx ↦ ha.trans_le (uIcc_of_le hab.le ▸ hx).1).intervalIntegrable
    have hw_ftc : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b →
        ∫ x in c..d, w' x = w d - w c := by
      intro c d hac hcd hdb
      have hsub : Icc c d ⊆ Ioi 0 := fun x hx ↦ ha.trans_le (hac.trans hx.1)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
        (fun x hx ↦ (hw_deriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hw_deriv x (hsub (Ioo_subset_Icc_self hx)))
        (hw'_int_ab.mono_set (by
          rw [uIcc_of_le hcd, uIcc_of_le hab.le]
          exact Icc_subset_Icc hac hdb))
    have hg_int_0b : IntegrableOn g (Ioo 0 b) := hg_int.mono_set Ioo_subset_Ioi_self
    let Φ : ℝ → ℝ → ℝ := fun x t ↦ if t < x then w' x * g t else 0
    have hΦ_meas : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hΦ_int : Integrable (Function.uncurry Φ)
        ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioo 0 b))) := by
      have hw'_Ioc : IntegrableOn w' (uIoc a b) := by
        rw [uIoc_of_le hab.le]
        exact hw'_int_ab.1
      have hprod := hw'_Ioc.mul_prod hg_int_0b
      refine (hprod.indicator hΦ_meas).congr (ae_of_all _ fun z ↦ ?_)
      simp only [Φ, Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq]
    have hswap := MeasureTheory.intervalIntegral_integral_swap (a := a) (b := b)
      (μ := volume.restrict (Ioo 0 b)) hΦ_int
    have hlhs_eq : (∫ x in a..b, ∫ t in Ioo 0 b, Φ x t) =
        ∫ x in a..b, densitySteinSol p₁ h x * (ρ₂ x - ρ₁ x) * p₂ x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      have hx0 : 0 < x := ha.trans_le hx.1
      have hxb : x ≤ b := hx.2
      have h_inner : (∫ t in Ioo 0 b, Φ x t) = w' x * ∫ t in Ioo 0 x, g t := by
        have h_ind : (∫ t in Ioo 0 b, Φ x t) =
            ∫ t in Ioo 0 b, (Ioo 0 x).indicator (fun t ↦ w' x * g t) t := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          dsimp only [Φ]
          by_cases htx : t < x
          · simp [htx, ht.1]
          · simp [htx]
        rw [h_ind, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_right hxb), integral_const_mul]
      rw [h_inner, densitySteinSol_of_pos p₁ h hx0]
      have hp₁_ne : p₁ x ≠ 0 := (hp₁_pos x hx0).ne'
      set Ix := ∫ t in Ioo 0 x, g t
      dsimp only [w', w, g, μ₁]
      field_simp [hp₁_ne]
    have h_inner_t : ∀ t ∈ Ioo 0 b,
        (∫ x in a..b, Φ x t) = (w b - w (max a t)) * g t := by
      intro t ht
      rcases le_or_gt t a with hta | hat
      · rw [max_eq_left hta]
        have h_congr : ∀ᵐ x ∂volume, x ∈ uIoc a b → Φ x t = w' x * g t := by
          refine ae_of_all _ fun x hx ↦ ?_
          rw [uIoc_of_le hab.le] at hx
          dsimp only [Φ]
          split_ifs with htx
          · rfl
          · exact (htx (hta.trans_lt hx.1)).elim
        rw [intervalIntegral.integral_congr_ae h_congr, intervalIntegral.integral_mul_const,
          hw_ftc (le_refl a) hab.le (le_refl b)]
      · rw [max_eq_right hat.le]
        have htb : t < b := ht.2
        have hΦ_at : IntervalIntegrable (fun x ↦ Φ x t) volume a t := by
          refine ⟨integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc,
            integrableOn_zero.congr_fun
              (fun x hx ↦ (not_lt_of_gt hat (hx.1.trans_le hx.2)).elim) measurableSet_Ioc⟩
          dsimp only [Φ]
          split_ifs with htx
          · exact (not_lt_of_ge hx.2 htx).elim
          · rfl
        have hΦ_tb : IntervalIntegrable (fun x ↦ Φ x t) volume t b := by
          have hw'_tb : IntegrableOn (fun x ↦ w' x * g t) (Ioc t b) :=
            (hw'_int_ab.1.mono_set (Ioc_subset_Ioc hat.le (le_refl b))).mul_const (g t)
          refine ⟨hw'_tb.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc,
            integrableOn_zero.congr_fun
              (fun x hx ↦ (not_lt_of_gt htb (hx.1.trans_le hx.2)).elim) measurableSet_Ioc⟩
          dsimp only [Φ]
          split_ifs with htx
          · rfl
          · exact (htx hx.1).elim
        rw [← intervalIntegral.integral_add_adjacent_intervals hΦ_at hΦ_tb]
        have h1 : (∫ x in a..t, Φ x t) = 0 := by
          have h_zero : ∀ᵐ x ∂volume, x ∈ uIoc a t → Φ x t = 0 := by
            refine ae_of_all _ fun x hx ↦ ?_
            rw [uIoc_of_le hat.le] at hx
            dsimp only [Φ]
            split_ifs with htx
            · exact (not_lt_of_ge hx.2 htx).elim
            · rfl
          rw [intervalIntegral.integral_congr_ae h_zero, intervalIntegral.integral_zero]
        have h2 : (∫ x in t..b, Φ x t) = (w b - w t) * g t := by
          have h_congr : ∀ᵐ x ∂volume, x ∈ uIoc t b → Φ x t = w' x * g t := by
            refine ae_of_all _ fun x hx ↦ ?_
            rw [uIoc_of_le htb.le] at hx
            dsimp only [Φ]
            split_ifs with htx
            · rfl
            · exact (htx hx.1).elim
          rw [intervalIntegral.integral_congr_ae h_congr, intervalIntegral.integral_mul_const,
            hw_ftc hat.le htb.le (le_refl b)]
        rw [h1, h2, zero_add]
    have hunion_t : Ioc 0 a ∪ Ioo a b = Ioo 0 b := by
      ext t
      simp only [mem_union, mem_Ioc, mem_Ioo]
      constructor
      · rintro (⟨ht0, hta⟩ | ⟨hat, htb⟩)
        · exact ⟨ht0, hta.trans_lt hab⟩
        · exact ⟨ha.trans hat, htb⟩
      · intro ⟨ht0, htb⟩
        rcases le_or_gt t a with hta | hat
        · exact Or.inl ⟨ht0, hta⟩
        · exact Or.inr ⟨hat, htb⟩
    have hdisj_t : Disjoint (Ioc 0 a) (Ioo a b) :=
      Set.disjoint_left.mpr fun _ ⟨_, hta⟩ ⟨hat, _⟩ ↦ not_lt_of_ge hta hat
    have h_int1 : IntegrableOn (fun t ↦ (w b - w a) * g t) (Ioc 0 a) :=
      (hg_int.mono_set Ioc_subset_Ioi_self).const_mul (w b - w a)
    have h_int2a : IntegrableOn (fun t ↦ w b * g t) (Ioo a b) :=
      (hg_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))).const_mul (w b)
    have h_int2b : IntegrableOn (fun t ↦ w t * g t) (Ioo a b) := by
      have hp₂_ab : IntegrableOn (fun t ↦ (h t - μ₁) * p₂ t) (Ioo a b) :=
        (integrableOn_centered_Ioi hp₂_int hh_meas hh_bdd μ₁).mono_set
          (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))
      refine hp₂_ab.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have ht0 : 0 < t := ha.trans ht.1
      have hp₁_ne : p₁ t ≠ 0 := (hp₁_pos t ht0).ne'
      dsimp only [w, g]
      field_simp [hp₁_ne]
    have h_int2 : IntegrableOn (fun t ↦ (w b - w t) * g t) (Ioo a b) := by
      refine (h_int2a.sub h_int2b).congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      ring
    have hrhs_eq : (∫ t in Ioo 0 b, ∫ x in a..b, Φ x t) =
        densitySteinSol p₁ h b * p₂ b - densitySteinSol p₁ h a * p₂ a -
          ∫ t in a..b, (h t - μ₁) * p₂ t := by
      have h_congr_t : (∫ t in Ioo 0 b, ∫ x in a..b, Φ x t) =
          ∫ t in Ioo 0 b, (w b - w (max a t)) * g t :=
        setIntegral_congr_fun measurableSet_Ioo h_inner_t
      rw [h_congr_t, ← hunion_t, setIntegral_union hdisj_t measurableSet_Ioo
        (h_int1.congr_fun (fun t ht ↦ by rw [max_eq_left ht.2]) measurableSet_Ioc)
        (h_int2.congr_fun (fun t ht ↦ by rw [max_eq_right ht.1.le]) measurableSet_Ioo)]
      have h_piece1 : (∫ t in Ioc 0 a, (w b - w (max a t)) * g t) =
          w b * (∫ t in Ioc 0 a, g t) - w a * (∫ t in Ioc 0 a, g t) := by
        rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by rw [max_eq_left ht.2]),
          integral_const_mul, sub_mul]
      have h_piece2 : (∫ t in Ioo a b, (w b - w (max a t)) * g t) =
          w b * (∫ t in Ioo a b, g t) - ∫ t in Ioo a b, w t * g t := by
        rw [setIntegral_congr_fun measurableSet_Ioo
              (fun t ht ↦ by rw [max_eq_right ht.1.le, sub_mul]),
          integral_sub h_int2a h_int2b, integral_const_mul]
      have h_sum_g : (∫ t in Ioc 0 a, g t) + (∫ t in Ioo a b, g t) = ∫ t in Ioo 0 b, g t := by
        rw [← setIntegral_union hdisj_t measurableSet_Ioo
          (hg_int.mono_set Ioc_subset_Ioi_self)
          (hg_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))), hunion_t]
      have h_wb : w b * ∫ t in Ioo 0 b, g t = densitySteinSol p₁ h b * p₂ b := by
        rw [densitySteinSol_of_pos p₁ h hb]
        have hp₁_ne : p₁ b ≠ 0 := (hp₁_pos b hb).ne'
        set Ib := ∫ t in Ioo 0 b, g t
        dsimp only [w, g, μ₁]
        field_simp [hp₁_ne]
      have h_wa : w a * ∫ t in Ioc 0 a, g t = densitySteinSol p₁ h a * p₂ a := by
        rw [integral_Ioc_eq_integral_Ioo, densitySteinSol_of_pos p₁ h ha]
        have hp₁_ne : p₁ a ≠ 0 := (hp₁_pos a ha).ne'
        set Ia := ∫ t in Ioo 0 a, g t
        dsimp only [w, g, μ₁]
        field_simp [hp₁_ne]
      have h_wt : (∫ t in Ioo a b, w t * g t) = ∫ t in a..b, (h t - μ₁) * p₂ t := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht0 : 0 < t := ha.trans ht.1
        have hp₁_ne : p₁ t ≠ 0 := (hp₁_pos t ht0).ne'
        dsimp only [w, g]
        field_simp [hp₁_ne]
      rw [h_piece1, h_piece2]
      linear_combination w b * h_sum_g + h_wb - h_wa - h_wt
    rw [← hlhs_eq, hswap, hrhs_eq]
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
  have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
    dsimp only [a, b]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      _ < (n : ℝ) + 2 := by linarith
  have ha_zero : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall ha_pos)
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_int2_centered : IntegrableOn (fun t ↦ (h t - μ₁) * p₂ t) (Ioi 0) :=
    integrableOn_centered_Ioi hp₂_int hh_meas hh_bdd μ₁
  have hint_neg : IntegrableOn
      (fun x ↦ densitySteinSol p₁ h x * (ρ₂ x - ρ₁ x) * p₂ x) (Ioi 0) := by
    refine hint_rhs.neg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.neg_apply]
    ring
  have hlim_rhs : Tendsto (fun n ↦
      densitySteinSol p₁ h (b n) * p₂ (b n) - densitySteinSol p₁ h (a n) * p₂ (a n) -
        ∫ t in a n..b n, (h t - μ₁) * p₂ t) atTop
      (𝓝 (-∫ t in Ioi 0, (h t - μ₁) * p₂ t)) := by
    have h1 := ((hlim_top.comp hb_top).sub (hlim_zero.comp ha_zero)).sub
      (tendsto_intervalIntegral_Ioi_dyadic h_int2_centered)
    simpa only [Function.comp_apply, sub_self, zero_sub] using h1
  have hlim_lhs : Tendsto (fun n ↦
      ∫ x in a n..b n, densitySteinSol p₁ h x * (ρ₂ x - ρ₁ x) * p₂ x) atTop
      (𝓝 (-∫ t in Ioi 0, (h t - μ₁) * p₂ t)) :=
    hlim_rhs.congr fun n ↦ (hfinite (ha_pos n) (hab n)).symm
  have h_eq1 : (∫ x in Ioi 0, densitySteinSol p₁ h x * (ρ₂ x - ρ₁ x) * p₂ x) =
      -∫ t in Ioi 0, (h t - μ₁) * p₂ t :=
    tendsto_nhds_unique (tendsto_intervalIntegral_Ioi_dyadic hint_neg) hlim_lhs
  have h_eq2 : (∫ t in Ioi 0, (h t - μ₁) * p₂ t) = (∫ t in Ioi 0, h t * p₂ t) - μ₁ := by
    have h1 := integrableOn_mul_of_bdd_Ioi hp₂_int hh_meas hh_bdd
    have h2 : IntegrableOn (fun t ↦ μ₁ * p₂ t) (Ioi 0) := hp₂_int.const_mul μ₁
    have hsub : (∫ t in Ioi 0, (h t - μ₁) * p₂ t) =
        (∫ t in Ioi 0, h t * p₂ t) - ∫ t in Ioi 0, μ₁ * p₂ t := by
      rw [← integral_sub h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hsub, integral_const_mul, hp₂_norm, mul_one]
  have h_rhs_neg : (∫ x in Ioi 0, densitySteinSol p₁ h x * (ρ₁ x - ρ₂ x) * p₂ x) =
      -(∫ x in Ioi 0, densitySteinSol p₁ h x * (ρ₂ x - ρ₁ x) * p₂ x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  rw [h_rhs_neg, h_eq1, h_eq2]
  dsimp only [μ₁]
  ring

end DensityComparison

/-! ### Discrete-to-Continuous Standardized Stein Comparison Inequality -/

section DiscreteStandardizedStein

/-- **Discrete-to-continuous standardized Stein comparison inequality**:
for a probability mass function `q` on `ℕ` supported on `ℕ_{\ge 1}` (`q 0 = 0`) with discrete
score `q(y + 1) - q(y) = ρ_d(y) q(y)`, scaling map `s : ℕ → ℝ` (`s 0 = 0`), continuous density
score `ρ_c`, standardizations `d_std` and `(c_std, c_deriv)`, and test function `h` with
standardized Stein solution `(g, g_deriv)` (`g 0 = 0`) solving
`c_std(s y) g'(s y) + (c_std(s y) ρ_c(s y) + c_deriv(s y)) g(s y) = h(s y) - μ_X` for `y ≥ 1`,
telescoping summation bounds `|∑_{y=0}^∞ h(s y) q(y) - μ_X|` by the sum of derivative-difference
and score-standardization remainder series. -/
theorem abs_tsum_sub_le_standardized_stein
    {q : ℕ → ℝ} (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : HasSum q 1) (hq_zero : q 0 = 0)
    {ρ_d : ℕ → ℝ} (hρ_d : ∀ y ≥ 1, q (y + 1) - q y = ρ_d y * q y)
    {s : ℕ → ℝ} (hs_zero : s 0 = 0)
    (ρ_c : ℝ → ℝ) (d_std : ℕ → ℝ) (c_std c_deriv : ℝ → ℝ)
    (h : ℝ → ℝ) (μ_X : ℝ) (g g_deriv : ℝ → ℝ) (hg_zero : g 0 = 0)
    (hlim : Tendsto (fun y ↦ d_std y * g (s y) * q (y + 1)) atTop (𝓝 0))
    (hstein : ∀ y ≥ 1,
      c_std (s y) * g_deriv (s y) + (c_std (s y) * ρ_c (s y) + c_deriv (s y)) * g (s y) =
        h (s y) - μ_X)
    (hsumm_h : Summable (fun y ↦ h (s y) * q y))
    (hsumm_err₁ : Summable (fun y : ℕ ↦
      if 1 ≤ y then
        |d_std (y - 1) * (g (s y) - g (s (y - 1))) - c_std (s y) * g_deriv (s y)| * q y
      else 0))
    (hsumm_err₂ : Summable (fun y : ℕ ↦
      if 1 ≤ y then
        |d_std y * ρ_d y - c_std (s y) * ρ_c (s y) + (d_std y - d_std (y - 1)) - c_deriv (s y)| *
          |g (s y)| * q y
      else 0)) :
    |∑' y, h (s y) * q y - μ_X| ≤
      (∑' y : ℕ, (if 1 ≤ y then
        |d_std (y - 1) * (g (s y) - g (s (y - 1))) - c_std (s y) * g_deriv (s y)| * q y
      else 0)) +
      (∑' y : ℕ, (if 1 ≤ y then
        |d_std y * ρ_d y - c_std (s y) * ρ_c (s y) + (d_std y - d_std (y - 1)) - c_deriv (s y)| *
          |g (s y)| * q y
      else 0)) := by
  let A : ℕ → ℝ := fun y ↦
    if 1 ≤ y then
      (d_std (y - 1) * (g (s y) - g (s (y - 1))) +
        (d_std y * ρ_d y + (d_std y - d_std (y - 1))) * g (s y)) * q y
    else 0
  let B : ℕ → ℝ := fun y ↦
    if 1 ≤ y then
      (c_std (s y) * g_deriv (s y) + (c_std (s y) * ρ_c (s y) + c_deriv (s y)) * g (s y)) * q y
    else 0
  let C : ℕ → ℝ := fun y ↦ (h (s y) - μ_X) * q y
  let E₁ : ℕ → ℝ := fun y ↦
    if 1 ≤ y then
      (d_std (y - 1) * (g (s y) - g (s (y - 1))) - c_std (s y) * g_deriv (s y)) * q y
    else 0
  let E₂ : ℕ → ℝ := fun y ↦
    if 1 ≤ y then
      (d_std y * ρ_d y - c_std (s y) * ρ_c (s y) + (d_std y - d_std (y - 1)) - c_deriv (s y)) *
        g (s y) * q y
    else 0
  let M₁ : ℕ → ℝ := fun y ↦
    if 1 ≤ y then
      |d_std (y - 1) * (g (s y) - g (s (y - 1))) - c_std (s y) * g_deriv (s y)| * q y
    else 0
  let M₂ : ℕ → ℝ := fun y ↦
    if 1 ≤ y then
      |d_std y * ρ_d y - c_std (s y) * ρ_c (s y) + (d_std y - d_std (y - 1)) - c_deriv (s y)| *
        |g (s y)| * q y
    else 0
  have hE₁_bound : ∀ y, ‖E₁ y‖ ≤ M₁ y := by
    intro y
    dsimp only [E₁, M₁]
    split_ifs with hy
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nonneg y)]
    · simp
  have hE₂_bound : ∀ y, ‖E₂ y‖ ≤ M₂ y := by
    intro y
    dsimp only [E₂, M₂]
    split_ifs with hy
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hq_nonneg y)]
    · simp
  have hsumm_E₁ : Summable E₁ := hsumm_err₁.of_norm_bounded hE₁_bound
  have hsumm_E₂ : Summable E₂ := hsumm_err₂.of_norm_bounded hE₂_bound
  have hAB_eq : ∀ y, A y - B y = E₁ y + E₂ y := by
    intro y
    dsimp only [A, B, E₁, E₂]
    split_ifs with hy
    · ring
    · ring
  have hBC_eq : ∀ y, B y = C y := by
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [B, C, hq_zero]
    · have hy1 : 1 ≤ y := hy
      simp only [B, C, hy1, ↓reduceIte, hstein y hy1]
  have hsumm_C : Summable C := by
    have hsub : (fun y ↦ h (s y) * q y - μ_X * q y) = C := funext fun y ↦ by dsimp only [C]; ring
    rw [← hsub]
    exact hsumm_h.sub (hq_sum.summable.mul_left μ_X)
  have htsum_C : ∑' y, C y = (∑' y, h (s y) * q y) - μ_X := by
    have hsub : (fun y ↦ h (s y) * q y - μ_X * q y) = C := funext fun y ↦ by dsimp only [C]; ring
    rw [← hsub, hsumm_h.tsum_sub (hq_sum.summable.mul_left μ_X), tsum_mul_left, hq_sum.tsum_eq,
      mul_one]
  have hsumm_A : Summable A := by
    have hdecomp : (fun y ↦ (E₁ y + E₂ y) + C y) = A := funext fun y ↦ by
      rw [← hAB_eq y, ← hBC_eq y]; ring
    rw [← hdecomp]
    exact (hsumm_E₁.add hsumm_E₂).add hsumm_C
  let F : ℕ → ℝ := fun k ↦ d_std k * g (s k) * q (k + 1)
  have hA_succ : ∀ k : ℕ, A (k + 1) = F (k + 1) - F k := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    simp only [A, F, hk1, ↓reduceIte, Nat.add_sub_cancel]
    have hq_step := hρ_d (k + 1) hk1
    linear_combination -(d_std (k + 1) * g (s (k + 1))) * hq_step
  have hsum_A : ∀ N : ℕ, ∑ y ∈ Finset.range (N + 1), A y = F N := by
    intro N
    rw [Finset.sum_range_succ']
    have hA0 : A 0 = 0 := by simp [A]
    have hF0 : F 0 = 0 := by simp [F, hs_zero, hg_zero]
    simp_rw [hA_succ]
    rw [Finset.sum_range_sub F N, hA0, add_zero, hF0, sub_zero]
  have htsum_A : ∑' y, A y = 0 := by
    have ht1 : Tendsto (fun N : ℕ ↦ ∑ y ∈ Finset.range (N + 1), A y) atTop (𝓝 (∑' y, A y)) :=
      hsumm_A.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun N : ℕ ↦ ∑ y ∈ Finset.range (N + 1), A y) atTop (𝓝 0) :=
      hlim.congr fun N ↦ (hsum_A N).symm
    exact tendsto_nhds_unique ht1 ht2
  have hC_tsum_eq : ∑' y, C y = -((∑' y, E₁ y) + (∑' y, E₂ y)) := by
    have hsub : (fun y ↦ A y - (E₁ y + E₂ y)) = C := funext fun y ↦ by
      rw [← hAB_eq y, ← hBC_eq y]; ring
    rw [← hsub, hsumm_A.tsum_sub (hsumm_E₁.add hsumm_E₂), htsum_A, hsumm_E₁.tsum_add hsumm_E₂,
      zero_sub]
  rw [← htsum_C, hC_tsum_eq, abs_neg]
  calc |(∑' y, E₁ y) + (∑' y, E₂ y)|
      ≤ |∑' y, E₁ y| + |∑' y, E₂ y| := abs_add_le _ _
    _ ≤ (∑' y, ‖E₁ y‖) + (∑' y, ‖E₂ y‖) :=
        add_le_add (norm_tsum_le_tsum_norm hsumm_E₁.norm)
          (norm_tsum_le_tsum_norm hsumm_E₂.norm)
    _ ≤ (∑' y, M₁ y) + (∑' y, M₂ y) :=
        add_le_add (hsumm_E₁.norm.tsum_le_tsum hE₁_bound hsumm_err₁)
          (hsumm_E₂.norm.tsum_le_tsum hE₂_bound hsumm_err₂)

end DiscreteStandardizedStein

/-! ### Exponential-Density Non-Vacuity Witness -/

section ExponentialWitness

private lemma exponentialPDFReal_eq_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * exp (-(r * x)) := by
  simp only [exponentialPDFReal, gammaPDFReal, hx, ↓reduceIte, Real.rpow_one, Gamma_one, div_one,
    sub_self, Real.rpow_zero, mul_one]

private lemma integrableOn_exponentialPDFReal_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (exponentialPDFReal r) (Ioi 0) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [exponentialPDFReal_eq_of_nonneg hx.le, smul_eq_mul, mul_one]

private lemma integral_exponentialPDFReal_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi 0, exponentialPDFReal r u = 1 := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ exponentialPDFReal_eq_of_nonneg hu.le,
    ← h]

/-- On `(0, ∞)`, `exponentialPDFReal r` is differentiable with constant score `-r`, i.e.,
`HasDerivAt (exponentialPDFReal r) (-r * exponentialPDFReal r x) x`. -/
theorem hasDerivAt_exponentialPDFReal {r x : ℝ} (hx : 0 < x) :
    HasDerivAt (exponentialPDFReal r) (-r * exponentialPDFReal r x) x := by
  have hd : HasDerivAt (fun t ↦ r * exp (-(r * t))) (-r * (r * exp (-(r * x)))) x := by
    have h1 : HasDerivAt (fun t ↦ -(r * t)) (-r) x :=
      (((hasDerivAt_id x).const_mul r).fun_neg).congr_deriv (by ring)
    convert (h1.exp.const_mul r) using 1
    ring
  have heq : exponentialPDFReal r =ᶠ[𝓝 x] (fun t ↦ r * exp (-(r * t))) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact exponentialPDFReal_eq_of_nonneg ht.le
  rw [exponentialPDFReal_eq_of_nonneg hx.le]
  exact hd.congr_of_eventuallyEq heq

/-- Uniform bound on `densitySteinSol (exponentialPDFReal r) h` for any bounded strongly
measurable test function `h` on `(0, ∞)` with `|h t| ≤ B`. -/
theorem abs_densitySteinSol_exponentialPDFReal_le {r B : ℝ} (hr : 0 < r) {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) (x : ℝ) :
    |densitySteinSol (exponentialPDFReal r) h x| ≤ 2 * B / r := by
  have hB0 : 0 ≤ B := (abs_nonneg (h 1)).trans (hh_bdd 1 zero_lt_one)
  rcases le_or_gt x 0 with hx | hx
  · rw [densitySteinSol_nonpos _ _ hx, abs_zero]
    positivity
  · have hp_int := integrableOn_exponentialPDFReal_Ioi hr
    have hp_norm := integral_exponentialPDFReal_Ioi hr
    set μ := ∫ u in Ioi 0, h u * exponentialPDFReal r u
    have hμ_le : |μ| ≤ B := by
      have h1 : |μ| ≤ ∫ u in Ioi 0, ‖h u * exponentialPDFReal r u‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      have h2 : (∫ u in Ioi 0, ‖h u * exponentialPDFReal r u‖) ≤
          ∫ u in Ioi 0, B * exponentialPDFReal r u := by
        refine setIntegral_mono_on (integrableOn_mul_of_bdd_Ioi hp_int hh_meas ⟨B, hh_bdd⟩).norm
          (hp_int.const_mul B) measurableSet_Ioi fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg hr u)]
        exact mul_le_mul_of_nonneg_right (hh_bdd u hu) (exponentialPDFReal_nonneg hr u)
      rw [integral_const_mul, hp_norm, mul_one] at h2
      exact h1.trans h2
    have htail : (∫ t in Ioi x, exponentialPDFReal r t) = exp (-(r * x)) := by
      have hcond : (expMeasure r).real (Ioi x) = exp (-(r * x)) := by
        simp only [TauCeti.Probability.measureReal_Ioi_expMeasure hr, hx.le, ↓reduceIte]
      rw [measureReal_def, TauCeti.Probability.expMeasure_eq_withDensity,
        withDensity_apply _ measurableSet_Ioi] at hcond
      have h_lin : (∫⁻ t in Ioi x, exponentialPDF r t) =
          ∫⁻ t in Ioi x, ENNReal.ofReal (exponentialPDFReal r t) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
        rw [exponentialPDF_of_nonneg (hx.trans ht).le,
          exponentialPDFReal_eq_of_nonneg (hx.trans ht).le]
      rw [h_lin, ← ofReal_integral_eq_lintegral_ofReal (hp_int.mono_set (Ioi_subset_Ioi hx.le))
        (ae_of_all _ (exponentialPDFReal_nonneg hr)),
        ENNReal.toReal_ofReal (integral_nonneg (exponentialPDFReal_nonneg hr))] at hcond
      exact hcond
    have h_abs_tail : |∫ t in Ioi x, (h t - μ) * exponentialPDFReal r t| ≤
        2 * B * exp (-(r * x)) := by
      have h1 : |∫ t in Ioi x, (h t - μ) * exponentialPDFReal r t| ≤
          ∫ t in Ioi x, ‖(h t - μ) * exponentialPDFReal r t‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      have h2 : (∫ t in Ioi x, ‖(h t - μ) * exponentialPDFReal r t‖) ≤
          ∫ t in Ioi x, (2 * B) * exponentialPDFReal r t := by
        refine setIntegral_mono_on
          ((integrableOn_centered_Ioi hp_int hh_meas ⟨B, hh_bdd⟩ μ).mono_set
            (Ioi_subset_Ioi hx.le)).norm
          ((hp_int.mono_set (Ioi_subset_Ioi hx.le)).const_mul (2 * B)) measurableSet_Ioi
          fun t ht ↦ ?_
        have ht0 : 0 < t := hx.trans ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg hr t)]
        have hdiff : |h t - μ| ≤ 2 * B := by
          calc |h t - μ| ≤ |h t| + |μ| := abs_sub _ _
            _ ≤ B + B := add_le_add (hh_bdd t ht0) hμ_le
            _ = 2 * B := by ring
        exact mul_le_mul_of_nonneg_right hdiff (exponentialPDFReal_nonneg hr t)
      rw [integral_const_mul, htail] at h2
      exact h1.trans h2
    rw [densitySteinSol_eq_neg_div_Ioi hp_int hp_norm hh_meas ⟨B, hh_bdd⟩ hx,
      abs_mul, abs_neg, abs_inv, abs_of_pos (exponentialPDFReal_pos hr hx),
      exponentialPDFReal_eq_of_nonneg hx.le]
    calc (r * exp (-(r * x)))⁻¹ * |∫ t in Ioi x, (h t - μ) * exponentialPDFReal r t|
        ≤ (r * exp (-(r * x)))⁻¹ * (2 * B * exp (-(r * x))) :=
          mul_le_mul_of_nonneg_left h_abs_tail (by positivity)
      _ = 2 * B / r := by
          have hexp_ne : exp (-(r * x)) ≠ 0 := (exp_pos _).ne'
          field_simp [hr.ne', hexp_ne]

/-- **Exponential-density Stein comparison identity** (non-vacuity witness):
for any two positive rates `r₁, r₂ > 0` and any bounded strongly measurable `h` on `(0, ∞)`,
`∫_0^∞ h(x) p_{r₂}(x) dx - ∫_0^∞ h(x) p_{r₁}(x) dx =
  (r₂ - r₁) ∫_0^∞ densitySteinSol p_{r₁} h(x) p_{r₂}(x) dx`. -/
theorem integral_exponentialPDFReal_sub_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_bdd : ∃ B, ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ B) :
    (∫ x in Ioi 0, h x * exponentialPDFReal r₂ x) -
        (∫ x in Ioi 0, h x * exponentialPDFReal r₁ x) =
      (r₂ - r₁) *
        ∫ x in Ioi 0, densitySteinSol (exponentialPDFReal r₁) h x * exponentialPDFReal r₂ x := by
  obtain ⟨B, hB⟩ := hh_bdd
  have hB0 : 0 ≤ B := (abs_nonneg (h 1)).trans (hB 1 zero_lt_one)
  have hp₁_int := integrableOn_exponentialPDFReal_Ioi hr₁
  have hp₂_int := integrableOn_exponentialPDFReal_Ioi hr₂
  have hp₁_norm := integral_exponentialPDFReal_Ioi hr₁
  have hp₂_norm := integral_exponentialPDFReal_Ioi hr₂
  set f := densitySteinSol (exponentialPDFReal r₁) h
  have hf_bdd : ∀ x, |f x| ≤ 2 * B / r₁ :=
    abs_densitySteinSol_exponentialPDFReal_le hr₁ hh_meas hB
  set μ₁ := ∫ u in Ioi 0, h u * exponentialPDFReal r₁ u
  have hμ₁_le : |μ₁| ≤ B := by
    have h1 : |μ₁| ≤ ∫ u in Ioi 0, ‖h u * exponentialPDFReal r₁ u‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have h2 : (∫ u in Ioi 0, ‖h u * exponentialPDFReal r₁ u‖) ≤
        ∫ u in Ioi 0, B * exponentialPDFReal r₁ u := by
      refine setIntegral_mono_on (integrableOn_mul_of_bdd_Ioi hp₁_int hh_meas ⟨B, hB⟩).norm
        (hp₁_int.const_mul B) measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg hr₁ u)]
      exact mul_le_mul_of_nonneg_right (hB u hu) (exponentialPDFReal_nonneg hr₁ u)
    rw [integral_const_mul, hp₁_norm, mul_one] at h2
    exact h1.trans h2
  have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨min (r₁⁻¹ * Real.log 2) (ε / (4 * B + 1)), by positivity,
      fun x (hx : 0 < x) hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx] at hdist
    dsimp only [f]
    rw [Real.dist_eq, sub_zero, densitySteinSol_of_pos _ _ hx, abs_mul, abs_inv,
      abs_of_pos (exponentialPDFReal_pos hr₁ hx), exponentialPDFReal_eq_of_nonneg hx.le]
    have h_int_le : |∫ t in Ioo 0 x, (h t - μ₁) * exponentialPDFReal r₁ t| ≤
        (2 * B * r₁) * x := by
      have h1 : |∫ t in Ioo 0 x, (h t - μ₁) * exponentialPDFReal r₁ t| ≤
          ∫ t in Ioo 0 x, ‖(h t - μ₁) * exponentialPDFReal r₁ t‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      have h2 : (∫ t in Ioo 0 x, ‖(h t - μ₁) * exponentialPDFReal r₁ t‖) ≤
          ∫ _t in Ioo 0 x, 2 * B * r₁ := by
        refine setIntegral_mono_on
          ((integrableOn_centered_Ioi hp₁_int hh_meas ⟨B, hB⟩ μ₁).mono_set
            Ioo_subset_Ioi_self).norm
          (integrableOn_const (by simp)) measurableSet_Ioo fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg hr₁ t),
          exponentialPDFReal_eq_of_nonneg ht.1.le]
        have hdiff : |h t - μ₁| ≤ 2 * B := by
          calc |h t - μ₁| ≤ |h t| + |μ₁| := abs_sub _ _
            _ ≤ B + B := add_le_add (hB t ht.1) hμ₁_le
            _ = 2 * B := by ring
        have hexp_le : r₁ * exp (-(r₁ * t)) ≤ r₁ := by
          have : exp (-(r₁ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
          nlinarith
        calc |h t - μ₁| * (r₁ * exp (-(r₁ * t)))
            ≤ (2 * B) * r₁ := mul_le_mul hdiff hexp_le (by positivity) (by positivity)
          _ = 2 * B * r₁ := by ring
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hx.le] at h2
      linarith
    have hx1 : x < r₁⁻¹ * Real.log 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hx2 : x < ε / (4 * B + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hexp_up : exp (r₁ * x) ≤ 2 := by
      have hle : r₁ * x ≤ Real.log 2 := by
        calc r₁ * x ≤ r₁ * (r₁⁻¹ * Real.log 2) := mul_le_mul_of_nonneg_left hx1.le hr₁.le
          _ = Real.log 2 := by field_simp [hr₁.ne']
      calc exp (r₁ * x) ≤ exp (Real.log 2) := Real.exp_le_exp.mpr hle
        _ = 2 := Real.exp_log two_pos
    have hexp_ge : 1 ≤ 2 * exp (-(r₁ * x)) := by
      have h1 : exp (r₁ * x) * exp (-(r₁ * x)) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      nlinarith [exp_pos (-(r₁ * x))]
    have hpos_den : 0 < r₁ * exp (-(r₁ * x)) := by positivity
    rw [inv_mul_lt_iff₀ hpos_den]
    have h4B : x * (4 * B + 1) < ε := (lt_div_iff₀ (by positivity)).mp hx2
    calc |∫ t in Ioo 0 x, (h t - μ₁) * exponentialPDFReal r₁ t|
        ≤ (2 * B * r₁) * x := h_int_le
      _ = (2 * B * x) * r₁ * 1 := by ring
      _ ≤ (2 * B * x) * r₁ * (2 * exp (-(r₁ * x))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = (r₁ * exp (-(r₁ * x))) * (2 * (2 * B * x)) := by ring
      _ < (r₁ * exp (-(r₁ * x))) * ε :=
          mul_lt_mul_of_pos_left (by nlinarith) hpos_den
  have hp₂_zero : Tendsto (exponentialPDFReal r₂) (𝓝[>] 0) (𝓝 r₂) := by
    have hcont : ContinuousAt (fun x ↦ r₂ * exp (-(r₂ * x))) 0 := by fun_prop
    have heq : exponentialPDFReal r₂ =ᶠ[𝓝[>] 0] (fun x ↦ r₂ * exp (-(r₂ * x))) :=
      eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ exponentialPDFReal_eq_of_nonneg hx.le
    have h0 : Tendsto (fun x ↦ r₂ * exp (-(r₂ * x))) (𝓝[>] 0) (𝓝 r₂) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact h0.congr' heq.symm
  have hlim_zero : Tendsto (fun x ↦ f x * exponentialPDFReal r₂ x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hf_zero.mul hp₂_zero
  have hlim_top : Tendsto (fun x ↦ f x * exponentialPDFReal r₂ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ (2 * B / r₁) * (r₂ * exp (-(r₂ * x)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg hr₂ x),
        exponentialPDFReal_eq_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right (hf_bdd x) (by positivity)
    · have hexp_bot : Tendsto (fun x : ℝ ↦ exp (-(r₂ * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr₂))
      simpa [mul_assoc] using (tendsto_const_nhds (x := (2 * B / r₁) * r₂)).mul hexp_bot
  have hf_cont : ContinuousOn f (Ioi 0) := by
    let g_full : ℝ → ℝ :=
      (Ioi (0 : ℝ)).indicator fun t ↦ (h t - μ₁) * exponentialPDFReal r₁ t
    have hg_full_int : Integrable g_full :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_centered_Ioi hp₁_int hh_meas ⟨B, hB⟩ μ₁)
    have h_prim : Continuous fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g_full t :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hg_full_int.intervalIntegrable) 0
    have hp₁_cont : ContinuousOn (exponentialPDFReal r₁) (Ioi 0) :=
      fun x hx ↦ (hasDerivAt_exponentialPDFReal hx).continuousAt.continuousWithinAt
    have h_eq : EqOn f
        (fun x ↦ (exponentialPDFReal r₁ x)⁻¹ * ∫ t in (0 : ℝ)..x, g_full t) (Ioi 0) := by
      intro x (hx : 0 < x)
      dsimp only [f]
      rw [densitySteinSol_of_pos _ _ hx, intervalIntegral.integral_of_le hx.le,
        integral_Ioc_eq_integral_Ioo]
      congr 1
      dsimp only [g_full, μ₁]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [indicator_of_mem ht.1]
    exact ((hp₁_cont.inv₀ fun x hx ↦ (exponentialPDFReal_pos hr₁ hx).ne').mul
      h_prim.continuousOn).congr h_eq
  have hint_rhs : IntegrableOn
      (fun x ↦ f x * (-r₁ - -r₂) * exponentialPDFReal r₂ x) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ f x * (-r₁ - -r₂) * exponentialPDFReal r₂ x) (volume.restrict (Ioi 0)) :=
      ((hf_cont.aestronglyMeasurable measurableSet_Ioi).mul_const (-r₁ - -r₂)).mul hp₂_int.1
    refine (hp₂_int.const_mul ((2 * B / r₁) * |-r₁ - -r₂|)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (exponentialPDFReal_nonneg hr₂ x)]
    have h1 : |f x| * |-r₁ - -r₂| ≤ (2 * B / r₁) * |-r₁ - -r₂| :=
      mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _)
    calc |f x| * |-r₁ - -r₂| * exponentialPDFReal r₂ x
        ≤ ((2 * B / r₁) * |-r₁ - -r₂|) * exponentialPDFReal r₂ x :=
          mul_le_mul_of_nonneg_right h1 (exponentialPDFReal_nonneg hr₂ x)
      _ = (2 * B / r₁) * |-r₁ - -r₂| * exponentialPDFReal r₂ x := by ring
  have h_main := integral_density_sub_eq_integral_densitySteinSol
    (fun x hx ↦ exponentialPDFReal_pos hr₁ hx)
    hp₁_int hp₂_int hp₂_norm
    (fun _ hx ↦ hasDerivAt_exponentialPDFReal hx)
    (fun _ hx ↦ hasDerivAt_exponentialPDFReal hx)
    continuousOn_const continuousOn_const
    hh_meas ⟨B, hB⟩ hlim_zero hlim_top hint_rhs
  rw [h_main, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  dsimp only [f]
  ring

end ExponentialWitness

end ProbabilityTheory
