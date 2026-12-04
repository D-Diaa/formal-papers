/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Convex Envelopes and Monge–Ampère Contact-Set Bounds

Let `E` be a real vector space or finite-dimensional real inner product space. This module defines
the pointwise convex envelope operator `AlexandrovDirichlet.convexEnvelopeOn` on subsets `K ⊆ E`
and proves that the Aleksandrov Monge–Ampère measure of the convex envelope of `w ∈ C(closure Ω)`
on a nonempty bounded open convex domain `Ω ⊆ E` vanishes outside the interior contact set
`{x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}` and, when `w` and `∇ w` are differentiable on
`Ω`, is bounded above by the Lebesgue integral of `det D²w` over the contact set:

1. **Convex envelope operator**: `AlexandrovDirichlet.convexEnvelopeOn K w` is the pointwise
   supremum of all convex minorants of `w` on `K`. When `K` is convex and `w` is bounded below on
   `K`, it satisfies `Convex.IsConvexEnvelopeOn K w (convexEnvelopeOn K w)` and enjoys
   self-envelope, nonnegative scaling, and monotonicity identities.
2. **Vanishing off the contact set**: for `w` continuous on `closure Ω`, the non-contact locus
   `Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}` is open and carries zero Aleksandrov
   Monge–Ampère measure, because every supporting affine hyperplane at an interior non-contact
   point also touches `w` and `convexEnvelopeOn (closure Ω) w` at a distinct point of `closure Ω`.
3. **Contact-set gradient and Hessian determinant bound**: when `w` and `∇ w` are differentiable on
   `Ω`, at every contact point `x ∈ Ω` the subdifferential of `convexEnvelopeOn (closure Ω) w`
   reduces to `{∇ w x}`, the Hessian `fderiv ℝ (∇ w) x` is a positive operator with nonnegative
   determinant, and the area formula yields
   `MA_{w_*}(s) ≤ ∫⁻ x in s ∩ {x ∈ Ω | w_* x = w x}, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume`.
4. **Sharpness and non-vacuity witnesses**: explicit `EuclideanSpace ℝ (Fin 2)` witnesses on the
   unit disk `ball 0 1` for the convex paraboloid `(1 / 2) * ‖x‖ ^ 2` (where equality holds with
   positive finite mass) and the non-convex quartic `(‖x‖ ^ 2 - 1) ^ 2` (where the convex envelope
   vanishes identically and `0 = MA_{w_*}(ball 0 1) < ∫⁻ x in ball 0 1, det D²w`, showing that
   restricting the integral to the contact set is sharp).

## Main declarations

* `AlexandrovDirichlet.convexEnvelopeOn`, `AlexandrovDirichlet.convexEnvelopeOn_def`,
  `AlexandrovDirichlet.convexEnvelopeOn_apply`.
* `AlexandrovDirichlet.le_convexEnvelopeOn`, `AlexandrovDirichlet.convexEnvelopeOn_le_self`,
  `AlexandrovDirichlet.convexOn_convexEnvelopeOn`,
  `AlexandrovDirichlet.isConvexEnvelopeOn_convexEnvelopeOn`,
  `AlexandrovDirichlet.convexEnvelopeOn_eq_self_of_convexOn`,
  `AlexandrovDirichlet.convexEnvelopeOn_smul`, `AlexandrovDirichlet.convexEnvelopeOn_mono`.
* `AlexandrovDirichlet.continuousOn_convexEnvelopeOn_of_isOpen`,
  `AlexandrovDirichlet.isOpen_sdiff_contactSet_convexEnvelopeOn`,
  `AlexandrovDirichlet.measurableSet_contactSet_convexEnvelopeOn`,
  `AlexandrovDirichlet.mongeAmpereMeasure_convexEnvelopeOn_sdiff_contactSet_eq_zero`.
* `AlexandrovDirichlet.eq_gradient_of_convexEnvelopeOn_eq`,
  `AlexandrovDirichlet.subdifferential_convexEnvelopeOn_eq_singleton_gradient`,
  `AlexandrovDirichlet.isPositive_fderiv_gradient_of_convexEnvelopeOn_eq`,
  `AlexandrovDirichlet.det_fderiv_gradient_nonneg_of_convexEnvelopeOn_eq`.
* `AlexandrovDirichlet.mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det`,
  `AlexandrovDirichlet.mongeAmpereMeasure_convexEnvelopeOn_le_withDensity_det`,
  `AlexandrovDirichlet.mongeAmpereMeasure_convexEnvelopeOn_le_withDensity_of_det_le`.
* `AlexandrovDirichlet.witness_paraboloid_convexEnvelopeOn_mongeAmpere_eq`,
  `AlexandrovDirichlet.witness_quartic_convexEnvelopeOn_mongeAmpere_strict_lt`.
-/

public section

noncomputable section

namespace AlexandrovDirichlet

open TauCeti MeasureTheory Measure Set Filter Metric Module Bornology Function
open scoped Topology ENNReal Gradient InnerProductSpace

/-! ### 1. Pointwise convex envelope operator -/

section ConvexEnvelopeOperator

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The **convex envelope** (greatest convex minorant) of `w : E → ℝ` on `K : Set E`, defined at
`x : E` as the supremum of `h x` over all functions `h : E → ℝ` that are convex on `K` and satisfy
`h y ≤ w y` for every `y ∈ K`. -/
def convexEnvelopeOn (K : Set E) (w : E → ℝ) (x : E) : ℝ :=
  sSup {v : ℝ | ∃ h : E → ℝ, ConvexOn ℝ K h ∧ (∀ y ∈ K, h y ≤ w y) ∧ v = h x}

/-- Function-level definitional expansion of `AlexandrovDirichlet.convexEnvelopeOn`. -/
theorem convexEnvelopeOn_def (K : Set E) (w : E → ℝ) :
    convexEnvelopeOn K w = fun x ↦
      sSup {v : ℝ | ∃ h : E → ℝ, ConvexOn ℝ K h ∧ (∀ y ∈ K, h y ≤ w y) ∧ v = h x} := by
  ext x
  rw [convexEnvelopeOn]

@[simp, grind =]
lemma convexEnvelopeOn_apply (K : Set E) (w : E → ℝ) (x : E) :
    convexEnvelopeOn K w x =
      sSup {v : ℝ | ∃ h : E → ℝ, ConvexOn ℝ K h ∧ (∀ y ∈ K, h y ≤ w y) ∧ v = h x} := by
  rw [convexEnvelopeOn]

/-- Every convex minorant `h` of `w` on `K` lies below `convexEnvelopeOn K w` at each `x ∈ K`. -/
theorem le_convexEnvelopeOn {K : Set E} {w h : E → ℝ} (hh : ConvexOn ℝ K h)
    (hle : ∀ y ∈ K, h y ≤ w y) {x : E} (hx : x ∈ K) :
    h x ≤ convexEnvelopeOn K w x := by
  rw [convexEnvelopeOn_apply]
  refine le_csSup ⟨w x, ?_⟩ ⟨h, hh, hle, rfl⟩
  rintro _ ⟨h', -, hh'w, rfl⟩
  exact hh'w x hx

/-- When `K` is convex and `w` is bounded below on `K`, `convexEnvelopeOn K w x ≤ w x` for every
`x ∈ K`. -/
theorem convexEnvelopeOn_le_self {K : Set E} {w : E → ℝ} (hK : Convex ℝ K)
    (hbdd : ∃ m : ℝ, ∀ y ∈ K, m ≤ w y) {x : E} (hx : x ∈ K) :
    convexEnvelopeOn K w x ≤ w x := by
  obtain ⟨m, hm⟩ := hbdd
  rw [convexEnvelopeOn_apply]
  refine csSup_le ⟨m, fun _ ↦ m, convexOn_const m hK, hm, rfl⟩ ?_
  rintro _ ⟨h, -, hhw, rfl⟩
  exact hhw x hx

/-- When `K` is convex and `w` is bounded below on `K`, `convexEnvelopeOn K w` is convex on `K`. -/
theorem convexOn_convexEnvelopeOn {K : Set E} {w : E → ℝ} (hK : Convex ℝ K)
    (hbdd : ∃ m : ℝ, ∀ y ∈ K, m ≤ w y) :
    ConvexOn ℝ K (convexEnvelopeOn K w) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [convexEnvelopeOn_apply]
  refine csSup_le ⟨m, fun _ ↦ m, convexOn_const m hK, hm, rfl⟩ ?_
  rintro _ ⟨h, hh_conv, hh_le, rfl⟩
  calc
    h (a • x + b • y) ≤ a • h x + b • h y := hh_conv.2 hx hy ha hb hab
    _ = a * h x + b * h y := by simp only [smul_eq_mul]
    _ ≤ a * convexEnvelopeOn K w x + b * convexEnvelopeOn K w y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_convexEnvelopeOn hh_conv hh_le hx) ha)
        (mul_le_mul_of_nonneg_left (le_convexEnvelopeOn hh_conv hh_le hy) hb)
    _ = a • convexEnvelopeOn K w x + b • convexEnvelopeOn K w y := by simp only [smul_eq_mul]

/-- When `K` is convex and `w` is bounded below on `K`, `convexEnvelopeOn K w` satisfies
`Convex.IsConvexEnvelopeOn K w (convexEnvelopeOn K w)`. -/
theorem isConvexEnvelopeOn_convexEnvelopeOn {K : Set E} {w : E → ℝ} (hK : Convex ℝ K)
    (hbdd : ∃ m : ℝ, ∀ y ∈ K, m ≤ w y) :
    Convex.IsConvexEnvelopeOn K w (convexEnvelopeOn K w) := by
  rw [Convex.isConvexEnvelopeOn_iff]
  exact ⟨⟨convexOn_convexEnvelopeOn hK hbdd, fun _ hx ↦ convexEnvelopeOn_le_self hK hbdd hx⟩,
    fun _ hh_conv hh_le _ hx ↦ le_convexEnvelopeOn hh_conv hh_le hx⟩

/-- If `w` is already convex on `K`, then `convexEnvelopeOn K w` agrees with `w` at every
`x ∈ K`. -/
theorem convexEnvelopeOn_eq_self_of_convexOn {K : Set E} {w : E → ℝ} (hw : ConvexOn ℝ K w)
    {x : E} (hx : x ∈ K) :
    convexEnvelopeOn K w x = w x := by
  rw [convexEnvelopeOn_apply]
  have hmax : IsGreatest
      {v : ℝ | ∃ h : E → ℝ, ConvexOn ℝ K h ∧ (∀ y ∈ K, h y ≤ w y) ∧ v = h x} (w x) :=
    ⟨⟨w, hw, fun _ _ ↦ le_rfl, rfl⟩, by rintro _ ⟨h, -, hhw, rfl⟩; exact hhw x hx⟩
  exact hmax.csSup_eq

/-- Nonnegative homogeneity of `convexEnvelopeOn`: for `0 ≤ c` and `x ∈ K`, scaling `w` by `c`
scales `convexEnvelopeOn K w x` by `c` whenever `K` is convex and `w` is bounded below on `K`. -/
theorem convexEnvelopeOn_smul {K : Set E} {w : E → ℝ} (hK : Convex ℝ K)
    (hbdd : ∃ m : ℝ, ∀ y ∈ K, m ≤ w y) {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : x ∈ K) :
    convexEnvelopeOn K (fun y ↦ c * w y) x = c * convexEnvelopeOn K w x := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_c : ∃ m' : ℝ, ∀ y ∈ K, m' ≤ c * w y :=
    ⟨c * m, fun y hy ↦ mul_le_mul_of_nonneg_left (hm y hy) hc⟩
  exact (isConvexEnvelopeOn_convexEnvelopeOn hK hbdd_c).eqOn
    ((isConvexEnvelopeOn_convexEnvelopeOn hK ⟨m, hm⟩).smul hc) hx

/-- Pointwise monotonicity of `convexEnvelopeOn`: if `w₁ ≤ w₂` on `K`, then
`convexEnvelopeOn K w₁ x ≤ convexEnvelopeOn K w₂ x` for every `x ∈ K` whenever `K` is convex and
`w₁` is bounded below on `K`. -/
theorem convexEnvelopeOn_mono {K : Set E} {w₁ w₂ : E → ℝ} (hK : Convex ℝ K)
    (hbdd : ∃ m : ℝ, ∀ y ∈ K, m ≤ w₁ y) (hle : ∀ y ∈ K, w₁ y ≤ w₂ y) {x : E} (hx : x ∈ K) :
    convexEnvelopeOn K w₁ x ≤ convexEnvelopeOn K w₂ x := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd₂ : ∃ m' : ℝ, ∀ y ∈ K, m' ≤ w₂ y := ⟨m, fun y hy ↦ (hm y hy).trans (hle y hy)⟩
  exact (isConvexEnvelopeOn_convexEnvelopeOn hK ⟨m, hm⟩).mono
    (isConvexEnvelopeOn_convexEnvelopeOn hK hbdd₂) hle x hx

end ConvexEnvelopeOperator

/-! ### 2. Vanishing of Monge–Ampère measure off the contact set -/

section VanishingOffContactSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Midpoint extension of subgradient inequalities from an open convex set `Ω` to `closure Ω`: if
`u` is convex on `closure Ω` and `u x₀ + ⟪z - x₀, p⟫_ℝ ≤ u z` holds for every `z ∈ Ω` around an
interior point `x₀ ∈ Ω`, then the same inequality holds for every `y ∈ closure Ω`. -/
private lemma add_inner_le_of_mem_closure_of_forall_mem {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {u : E → ℝ} (hu : ConvexOn ℝ (closure Ω) u) {x₀ p : E} (hx₀ : x₀ ∈ Ω)
    (hp : ∀ z ∈ Ω, u x₀ + ⟪z - x₀, p⟫_ℝ ≤ u z) {y : E} (hy : y ∈ closure Ω) :
    u x₀ + ⟪y - x₀, p⟫_ℝ ≤ u y := by
  set mid : E := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y
  have hmid : mid ∈ Ω := interior_subset <|
    hΩc.combo_interior_closure_mem_interior (hΩo.interior_eq.symm ▸ hx₀) hy
      (by norm_num) (by norm_num) (by norm_num)
  have hsub : mid - x₀ = (1 / 2 : ℝ) • (y - x₀) := by
    simp only [mid]
    module
  have h1 : u x₀ + (1 / 2 : ℝ) * ⟪y - x₀, p⟫_ℝ ≤ u mid := by
    have h := hp mid hmid
    rwa [hsub, real_inner_smul_left] at h
  have h2 : u mid ≤ (1 / 2 : ℝ) * u x₀ + (1 / 2 : ℝ) * u y := by
    simpa only [smul_eq_mul] using
      hu.2 (subset_closure hx₀) hy (by norm_num) (by norm_num) (by norm_num)
  linarith

variable [FiniteDimensional ℝ E]

/-- A continuous function on the closure of a nonempty bounded set is bounded below there. -/
private lemma exists_lower_bound_on_closure {Ω : Set E} (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) :
    ∃ m : ℝ, ∀ y ∈ closure Ω, m ≤ w y := by
  obtain ⟨z, _, hz⟩ := hb.isCompact_closure.exists_isMinOn hne.closure hw
  exact ⟨w z, fun y hy ↦ isMinOn_iff.mp hz y hy⟩

/-- For a nonempty bounded open convex set `Ω` and `w` continuous on `closure Ω`, the convex
envelope `convexEnvelopeOn (closure Ω) w` is continuous on `Ω`. -/
theorem continuousOn_convexEnvelopeOn_of_isOpen {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) :
    ContinuousOn (convexEnvelopeOn (closure Ω) w) Ω :=
  ((convexOn_convexEnvelopeOn hΩc.closure
    (exists_lower_bound_on_closure hb hne hw)).subset subset_closure hΩc).continuousOn hΩo

/-- For a nonempty bounded open convex set `Ω` and `w` continuous on `closure Ω`, the interior
non-contact set `Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}` is open. -/
theorem isOpen_sdiff_contactSet_convexEnvelopeOn {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) :
    IsOpen (Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}) := by
  have hcont : ContinuousOn (fun x ↦ convexEnvelopeOn (closure Ω) w x - w x) Ω :=
    (continuousOn_convexEnvelopeOn_of_isOpen hΩo hΩc hb hne hw).sub (hw.mono subset_closure)
  have heq : Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x} =
      Ω ∩ (fun x ↦ convexEnvelopeOn (closure Ω) w x - w x) ⁻¹' {(0 : ℝ)}ᶜ := by
    ext x
    simp only [Set.mem_sdiff, mem_sep_iff, not_and, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, sub_eq_zero]
    exact ⟨fun ⟨hx, hne'⟩ ↦ ⟨hx, hne' hx⟩, fun ⟨hx, hne'⟩ ↦ ⟨hx, fun _ ↦ hne'⟩⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage hΩo isOpen_compl_singleton

/-- For a nonempty bounded open convex set `Ω` and `w` continuous on `closure Ω`, the interior
contact set `{x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}` is Borel measurable. -/
theorem measurableSet_contactSet_convexEnvelopeOn [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) :
    MeasurableSet {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x} := by
  have heq : {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x} =
      Ω \ (Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun ⟨_, hne'⟩ ↦ hne' ⟨hx, h⟩⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, Classical.byContradiction fun hne' ↦ h ⟨hx, fun ⟨_, heq'⟩ ↦ hne' heq'⟩⟩
  rw [heq]
  exact hΩo.measurableSet.diff
    (isOpen_sdiff_contactSet_convexEnvelopeOn hΩo hΩc hb hne hw).measurableSet

/-- **Vanishing of the Monge–Ampère measure of the convex envelope off the contact set.** Let
`Ω ⊆ E` be a nonempty bounded open convex subset of a finite-dimensional real inner product space,
and let `w : E → ℝ` be continuous on `closure Ω`. Then the Aleksandrov Monge–Ampère measure of
`convexEnvelopeOn (closure Ω) w` (extended by `⊤` off `Ω`) assigns zero mass to the non-contact set
`Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}`. -/
theorem mongeAmpereMeasure_convexEnvelopeOn_sdiff_contactSet_eq_zero
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) w x : EReal) else ⊤)
      (Ω \ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}) = 0 := by
  classical
  set wEnv := convexEnvelopeOn (closure Ω) w
  set S := Ω \ {x ∈ Ω | wEnv x = w x}
  have hbdd : ∃ m : ℝ, ∀ y ∈ closure Ω, m ≤ w y := exists_lower_bound_on_closure hb hne hw
  have hw_conv : ConvexOn ℝ (closure Ω) wEnv := convexOn_convexEnvelopeOn hΩc.closure hbdd
  have hw_le : ∀ y ∈ closure Ω, wEnv y ≤ w y := fun _ hy ↦
    convexEnvelopeOn_le_self hΩc.closure hbdd hy
  have hS_meas : MeasurableSet S :=
    (isOpen_sdiff_contactSet_convexEnvelopeOn hΩo hΩc hb hne hw).measurableSet
  rw [mongeAmpereMeasure_ite_apply volume hΩo (hw_conv.subset subset_closure hΩc)
    AbsolutelyContinuous.rfl hS_meas, inter_eq_left.mpr sdiff_subset]
  let fBar : E → EReal := fun x ↦ if x ∈ closure Ω then (wEnv x : EReal) else ⊤
  refine measure_mono_null ?_ (measure_setOf_exists_ne_mem_subdifferential_eq_zero volume fBar)
  intro p hpU
  obtain ⟨x₀, hx₀S, hp⟩ := mem_iUnion₂.mp hpU
  have hx₀ : x₀ ∈ Ω := hx₀S.1
  have hne_w : wEnv x₀ ≠ w x₀ := fun h ↦ hx₀S.2 ⟨hx₀, h⟩
  have hp_cl : ∀ y ∈ closure Ω, wEnv x₀ + ⟪y - x₀, p⟫_ℝ ≤ wEnv y := fun y hy ↦
    add_inner_le_of_mem_closure_of_forall_mem hΩo hΩc hw_conv hx₀ hp hy
  have hp_x₀ : p ∈ subdifferential (innerₗ E) fBar x₀ :=
    (mem_subdifferential_ite_iff (innerₗ E) (subset_closure hx₀)).mpr fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hp_cl y hy
  let ℓ : E → ℝ := fun y ↦ wEnv x₀ + ⟪y - x₀, p⟫_ℝ
  have hℓ_cont : Continuous ℓ :=
    continuous_const.add ((continuous_id.sub continuous_const).inner continuous_const)
  obtain ⟨y₀, hy₀, hmin⟩ := hb.isCompact_closure.exists_isMinOn hne.closure
    (hw.sub hℓ_cont.continuousOn)
  set ε : ℝ := w y₀ - ℓ y₀
  have hε_nonneg : 0 ≤ ε := sub_nonneg.mpr ((hp_cl y₀ hy₀).trans (hw_le y₀ hy₀))
  have haff_conv : ConvexOn ℝ (closure Ω) (fun y ↦ ℓ y + ε) := by
    refine ⟨hΩc.closure, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [ℓ, smul_eq_mul]
    have hsub : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
      calc
        a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (u - x₀) + b • (v - x₀) := by module
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : wEnv x₀ + ε = a * (wEnv x₀ + ε) + b * (wEnv x₀ + ε) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have haff_le : ∀ y ∈ closure Ω, ℓ y + ε ≤ w y := fun y hy ↦ by
    have h := isMinOn_iff.mp hmin y hy
    simp only [Pi.sub_apply, ε] at h ⊢
    linarith
  have hε_nonpos : ε ≤ 0 := by
    have h := le_convexEnvelopeOn haff_conv haff_le (subset_closure hx₀)
    have hℓx₀ : ℓ x₀ = wEnv x₀ := by simp [ℓ]
    linarith
  have hε_eq : ε = 0 := le_antisymm hε_nonpos hε_nonneg
  have hℓy₀_eq_w : ℓ y₀ = w y₀ := by dsimp only [ε] at hε_eq; linarith
  have hwEnv_y₀ : wEnv y₀ = ℓ y₀ := le_antisymm (hℓy₀_eq_w ▸ hw_le y₀ hy₀) (hp_cl y₀ hy₀)
  have hy₀_ne : x₀ ≠ y₀ := by
    rintro rfl
    exact hne_w (hwEnv_y₀.trans hℓy₀_eq_w)
  have hp_y₀ : p ∈ subdifferential (innerₗ E) fBar y₀ := by
    refine (mem_subdifferential_ite_iff (innerₗ E) hy₀).mpr fun z hz ↦ ?_
    simp only [innerₗ_apply_apply]
    have hlin : ⟪y₀ - x₀, p⟫_ℝ + ⟪z - y₀, p⟫_ℝ = ⟪z - x₀, p⟫_ℝ := by
      rw [← inner_add_left]
      congr 1
      abel
    have h := hp_cl z hz
    dsimp only [ℓ] at hwEnv_y₀
    linarith
  exact ⟨x₀, y₀, hy₀_ne, hp_x₀, hp_y₀⟩

end VanishingOffContactSet

/-! ### 3. Contact-set gradient, Hessian positivity, and Monge–Ampère bound -/

section ContactSetBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Second-order nonnegativity at a local minimum of a one-dimensional primitive: if `Φ` has a
local minimum at `0`, `HasDerivAt Φ (g t) t` near `0` with `g 0 = 0`, and `HasDerivAt g L 0`, then
`0 ≤ L`. -/
private lemma deriv2_nonneg_of_isLocalMin {Φ g : ℝ → ℝ} {L : ℝ} (hmin : IsLocalMin Φ 0)
    (hd₁ : ∀ᶠ t in 𝓝 0, HasDerivAt Φ (g t) t) (hg0 : g 0 = 0) (hd₂ : HasDerivAt g L 0) :
    0 ≤ L := by
  by_contra! hL
  have hsl : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
    hd₂.tendsto_slope_zero_right.eventually (gt_mem_nhds hL)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hmin.and hd₁)
  obtain ⟨δ₁, hδ₁, hsl'⟩ := hsl
  set r := min δ δ₁ / 2
  have hr : 0 < r := half_pos (lt_min hδ hδ₁)
  have hrδ : ∀ t ∈ Icc 0 r, dist t 0 < δ := fun t ht ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((half_lt_self (lt_min hδ hδ₁)).trans_le (min_le_left _ _))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ g hr
    (fun t ht ↦ (hball (hrδ t ht)).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hball (hrδ t ⟨ht.1.le, ht.2.le⟩)).2)
  have hcδ₁ : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans ((half_lt_self (lt_min hδ hδ₁)).trans_le (min_le_right _ _))
  have hgc_neg : g c < 0 := by
    have h := hsl' hcδ₁ hc.1
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at h
    rcases mul_neg_iff.mp h with ⟨_, hneg⟩ | ⟨hneg_inv, _⟩
    · exact hneg
    · exfalso; linarith [inv_pos.mpr hc.1]
  have hΦ_le : Φ 0 ≤ Φ r := (hball (hrδ r ⟨hr.le, le_rfl⟩)).1
  have hgc_nonneg : 0 ≤ g c := by
    rw [hslope, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hΦ_le) hr.le
  linarith

/-- At any interior contact point `x ∈ Ω` (`convexEnvelopeOn (closure Ω) w x = w x`) where `w` is
differentiable, every supporting slope `p` of `convexEnvelopeOn (closure Ω) w` relative to `Ω` at
`x` equals `∇ w x`. -/
theorem eq_gradient_of_convexEnvelopeOn_eq {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {w : E → ℝ} (hw : ContinuousOn w (closure Ω))
    (hd : DifferentiableOn ℝ w Ω) {x p : E} (hx : x ∈ Ω)
    (hcontact : convexEnvelopeOn (closure Ω) w x = w x)
    (hp : ∀ y ∈ Ω, convexEnvelopeOn (closure Ω) w x + ⟪y - x, p⟫_ℝ ≤
      convexEnvelopeOn (closure Ω) w y) :
    p = ∇ w x := by
  have hbdd : ∃ m : ℝ, ∀ y ∈ closure Ω, m ≤ w y := exists_lower_bound_on_closure hb hne hw
  have hdx : DifferentiableAt ℝ w x := (hd x hx).differentiableAt (hΩo.mem_nhds hx)
  have hle : ∀ y ∈ Ω, (-w) y ≤ (-w) x + ⟪-p, y - x⟫_ℝ := fun y hy ↦ by
    have h1 := hp y hy
    have h2 := convexEnvelopeOn_le_self hΩc.closure hbdd (subset_closure hy)
    rw [hcontact] at h1
    rw [inner_neg_left, real_inner_comm]
    simp only [Pi.neg_apply]
    linarith
  have hneg : -p = ∇ (-w) x := eq_gradient_of_forall_le (hΩo.mem_nhds hx) hdx.neg hle
  rw [gradient_neg, neg_inj] at hneg
  exact hneg

/-- At every interior contact point `x ∈ Ω` (`convexEnvelopeOn (closure Ω) w x = w x`) of a
differentiable function `w`, the set of supporting slopes of `convexEnvelopeOn (closure Ω) w`
relative to `Ω` at `x` is the singleton `{∇ w x}`. -/
theorem subdifferential_convexEnvelopeOn_eq_singleton_gradient {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {w : E → ℝ}
    (hw : ContinuousOn w (closure Ω)) (hd : DifferentiableOn ℝ w Ω) {x : E} (hx : x ∈ Ω)
    (hcontact : convexEnvelopeOn (closure Ω) w x = w x) :
    {p : E | ∀ y ∈ Ω, convexEnvelopeOn (closure Ω) w x + ⟪y - x, p⟫_ℝ ≤
      convexEnvelopeOn (closure Ω) w y} = {∇ w x} := by
  have hbdd : ∃ m : ℝ, ∀ y ∈ closure Ω, m ≤ w y := exists_lower_bound_on_closure hb hne hw
  have hw_conv : ConvexOn ℝ Ω (convexEnvelopeOn (closure Ω) w) :=
    (convexOn_convexEnvelopeOn hΩc.closure hbdd).subset subset_closure hΩc
  obtain ⟨p₀, hp₀⟩ := hw_conv.exists_forall_add_inner_le hΩo hx
  have hp₀_eq : p₀ = ∇ w x :=
    eq_gradient_of_convexEnvelopeOn_eq hΩo hΩc hb hne hw hd hx hcontact hp₀
  ext p
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨eq_gradient_of_convexEnvelopeOn_eq hΩo hΩc hb hne hw hd hx hcontact,
    fun hp ↦ hp ▸ hp₀_eq ▸ hp₀⟩

/-- At every interior contact point `x ∈ Ω` (`convexEnvelopeOn (closure Ω) w x = w x`), if `w` and
`∇ w` are differentiable on `Ω`, then the Hessian endomorphism `fderiv ℝ (∇ w) x` is a positive
operator (`IsPositive`). -/
theorem isPositive_fderiv_gradient_of_convexEnvelopeOn_eq {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {w : E → ℝ}
    (hw : ContinuousOn w (closure Ω)) (hd : DifferentiableOn ℝ w Ω)
    (hd₂ : DifferentiableOn ℝ (∇ w) Ω) {x : E} (hx : x ∈ Ω)
    (hcontact : convexEnvelopeOn (closure Ω) w x = w x) :
    ((fderiv ℝ (∇ w) x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive := by
  have hbdd : ∃ m : ℝ, ∀ y ∈ closure Ω, m ≤ w y := exists_lower_bound_on_closure hb hne hw
  have hgrad_mem : ∇ w x ∈ {p : E | ∀ y ∈ Ω,
      convexEnvelopeOn (closure Ω) w x + ⟪y - x, p⟫_ℝ ≤ convexEnvelopeOn (closure Ω) w y} := by
    rw [subdifferential_convexEnvelopeOn_eq_singleton_gradient hΩo hΩc hb hne hw hd hx hcontact]
    exact mem_singleton _
  have hd_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
    eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦ (hd y hy).differentiableAt (hΩo.mem_nhds hy)
  have hH : HasFDerivAt (∇ w) (fderiv ℝ (∇ w) x) x :=
    ((hd₂ x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  refine (LinearMap.isPositive_iff _).mpr ⟨isSymmetric_of_hasFDerivAt_gradient hd_nhds hH,
    fun v ↦ ?_⟩
  let Φ : ℝ → ℝ := fun t ↦ w (x + t • v) - ⟪x + t • v, ∇ w x⟫_ℝ
  let g : ℝ → ℝ := fun t ↦ ⟪∇ w (x + t • v) - ∇ w x, v⟫_ℝ
  have hline_cont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_Ω : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := by
    have ht0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) :=
      hline_cont.tendsto' 0 x (by simp)
    exact ht0.eventually (hΩo.mem_nhds hx)
  have hmin : IsLocalMin Φ 0 := by
    filter_upwards [hev_Ω] with t ht
    have h1 := hgrad_mem (x + t • v) ht
    have h2 := convexEnvelopeOn_le_self hΩc.closure hbdd (subset_closure ht)
    rw [hcontact] at h1
    simp only [Φ, zero_smul, add_zero]
    have hinner : ⟪x + t • v - x, ∇ w x⟫_ℝ = ⟪x + t • v, ∇ w x⟫_ℝ - ⟪x, ∇ w x⟫_ℝ :=
      inner_sub_left _ _ _
    linarith
  have hd₁ : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt Φ (g t) t := by
    filter_upwards [hev_Ω] with t ht
    have hlin_t : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hdw_t : HasFDerivAt w (InnerProductSpace.toDual ℝ E (∇ w (x + t • v))) (x + t • v) :=
      hasGradientAt_iff_hasFDerivAt.mp ((hd _ ht).differentiableAt (hΩo.mem_nhds ht)).hasGradientAt
    have h1 : HasDerivAt (fun s : ℝ ↦ w (x + s • v)) ⟪∇ w (x + t • v), v⟫_ℝ t :=
      (HasFDerivAt.comp_hasDerivAt t hdw_t hlin_t).congr_deriv InnerProductSpace.toDual_apply_apply
    have h2 : HasDerivAt (fun s : ℝ ↦ ⟪x + s • v, ∇ w x⟫_ℝ) ⟪v, ∇ w x⟫_ℝ t := by
      have := (innerSL ℝ (∇ w x)).hasFDerivAt.comp_hasDerivAt t hlin_t
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (∇ w x)] using this
    refine (h1.sub h2).congr_deriv ?_
    simp only [g, inner_sub_left, real_inner_comm v (∇ w x)]
  have hg0 : g 0 = 0 := by simp [g]
  have hd₂_g : HasDerivAt g ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ 0 := by
    have hlin0 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hsub : HasDerivAt (fun s : ℝ ↦ ∇ w (x + s • v) - ∇ w x) (fderiv ℝ (∇ w) x v) 0 := by
      simpa using (HasFDerivAt.comp_hasDerivAt_of_eq 0 hH hlin0 (by simp)).sub_const (∇ w x)
    have hcomp := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hsub
    simpa only [g, Function.comp_def, innerSL_apply_apply, real_inner_comm v] using hcomp
  exact deriv2_nonneg_of_isLocalMin hmin hd₁ hg0 hd₂_g

/-- At every interior contact point `x ∈ Ω` (`convexEnvelopeOn (closure Ω) w x = w x`), if `w` and
`∇ w` are differentiable on `Ω`, then `0 ≤ (fderiv ℝ (∇ w) x).det`. -/
theorem det_fderiv_gradient_nonneg_of_convexEnvelopeOn_eq {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {w : E → ℝ}
    (hw : ContinuousOn w (closure Ω)) (hd : DifferentiableOn ℝ w Ω)
    (hd₂ : DifferentiableOn ℝ (∇ w) Ω) {x : E} (hx : x ∈ Ω)
    (hcontact : convexEnvelopeOn (closure Ω) w x = w x) :
    0 ≤ (fderiv ℝ (∇ w) x).det :=
  (isPositive_fderiv_gradient_of_convexEnvelopeOn_eq hΩo hΩc hb hne hw hd hd₂
    hx hcontact).det_nonneg

/-- **Contact-set Monge–Ampère integral upper bound for the convex envelope.** Let `Ω ⊆ E` be a
nonempty bounded open convex subset of a finite-dimensional real inner product space, and let
`w : E → ℝ` be continuous on `closure Ω` with both `w` and `∇ w` differentiable on `Ω`. Then for
every Borel measurable set `s : Set E`,
`MA_{w_*}(s) ≤ ∫⁻ x in s ∩ {x ∈ Ω | w_* x = w x}, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume`,
where `w_* = convexEnvelopeOn (closure Ω) w`. -/
theorem mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) (hd : DifferentiableOn ℝ w Ω)
    (hd₂ : DifferentiableOn ℝ (∇ w) Ω) {s : Set E} (hs : MeasurableSet s) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) w x : EReal) else ⊤) s ≤
      ∫⁻ x in s ∩ {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x},
        ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume := by
  set wEnv := convexEnvelopeOn (closure Ω) w
  set f : E → EReal := fun x ↦ if x ∈ Ω then (wEnv x : EReal) else ⊤
  set C := {x ∈ Ω | wEnv x = w x}
  have hbdd : ∃ m : ℝ, ∀ y ∈ closure Ω, m ≤ w y := exists_lower_bound_on_closure hb hne hw
  have hw_conv : ConvexOn ℝ Ω wEnv :=
    (convexOn_convexEnvelopeOn hΩc.closure hbdd).subset subset_closure hΩc
  have hC_meas : MeasurableSet C := measurableSet_contactSet_convexEnvelopeOn hΩo hΩc hb hne hw
  have hcompl : mongeAmpereMeasure (volume : Measure E) f Ωᶜ = 0 := by
    simpa [f, setOf_ite_ne_top, hΩo.interior_eq] using
      mongeAmpereMeasure_compl_interior (μ := (volume : Measure E)) (f := f)
  have hsdiff : mongeAmpereMeasure (volume : Measure E) f (Ω \ C) = 0 :=
    mongeAmpereMeasure_convexEnvelopeOn_sdiff_contactSet_eq_zero hΩo hΩc hb hne hw
  have hs_cov : s ⊆ (s ∩ C) ∪ (Ω \ C) ∪ Ωᶜ := fun x hxs ↦ by
    by_cases hxΩ : x ∈ Ω
    · by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl ⟨hxs, hxC⟩)
      · exact Or.inl (Or.inr ⟨hxΩ, hxC⟩)
    · exact Or.inr hxΩ
  have hMA_le_sC : mongeAmpereMeasure (volume : Measure E) f s ≤
      mongeAmpereMeasure (volume : Measure E) f (s ∩ C) := by
    calc
      mongeAmpereMeasure (volume : Measure E) f s
          ≤ mongeAmpereMeasure (volume : Measure E) f ((s ∩ C) ∪ (Ω \ C) ∪ Ωᶜ) :=
            measure_mono hs_cov
      _ ≤ mongeAmpereMeasure (volume : Measure E) f ((s ∩ C) ∪ (Ω \ C)) +
            mongeAmpereMeasure (volume : Measure E) f Ωᶜ := measure_union_le _ _
      _ ≤ mongeAmpereMeasure (volume : Measure E) f (s ∩ C) +
            mongeAmpereMeasure (volume : Measure E) f (Ω \ C) +
            mongeAmpereMeasure (volume : Measure E) f Ωᶜ := by gcongr; exact measure_union_le _ _
      _ = mongeAmpereMeasure (volume : Measure E) f (s ∩ C) := by
            rw [hsdiff, hcompl, add_zero, add_zero]
  set T := s ∩ C
  have hT_meas : MeasurableSet T := hs.inter hC_meas
  have hT_sub_C : T ⊆ C := inter_subset_right
  have hC_sub_Ω : C ⊆ Ω := sep_subset _ _
  have hT_sub_Ω : T ⊆ Ω := hT_sub_C.trans hC_sub_Ω
  have hMA_T : mongeAmpereMeasure (volume : Measure E) f T = volume ((∇ w) '' T) := by
    rw [mongeAmpereMeasure_ite_apply volume hΩo hw_conv AbsolutelyContinuous.rfl hT_meas,
      inter_eq_left.mpr hT_sub_Ω]
    congr 1
    ext p
    simp only [mem_iUnion, exists_prop, mem_image]
    refine exists_congr fun x ↦ and_congr_right fun hxT ↦ ?_
    have hxC := hT_sub_C hxT
    change p ∈ {q : E | ∀ x' ∈ Ω, wEnv x + ⟪x' - x, q⟫_ℝ ≤ wEnv x'} ↔ ∇ w x = p
    rw [subdifferential_convexEnvelopeOn_eq_singleton_gradient hΩo hΩc hb hne hw hd hxC.1 hxC.2,
      mem_singleton_iff, eq_comm]
  set Z := {x : E | (fderiv ℝ (∇ w) x).normDet ≠ 0}
  have hZ_meas : MeasurableSet Z :=
    (measurableSet_eq_fun (ContinuousLinearMap.continuous_normDet.measurable.comp
      (measurable_fderiv ℝ (∇ w))) measurable_const).compl
  set Tpos := T ∩ Z
  set Tzero := T \ Z
  have hTpos_meas : MeasurableSet Tpos := hT_meas.inter hZ_meas
  have hd_T : ∀ x ∈ T, DifferentiableAt ℝ (∇ w) x := fun x hx ↦
    (hd₂ x (hT_sub_Ω hx)).differentiableAt (hΩo.mem_nhds (hT_sub_Ω hx))
  have hvol_Tzero : volume ((∇ w) '' Tzero) = 0 := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
      (fun x hx ↦ hd_T x hx.1) (fun x hx ↦ not_not.mp hx.2)
  have hinj_Tpos : ∀ x ∈ Tpos, Injective (fderiv ℝ (∇ w) x) := fun x hx ↦
    LinearMap.ker_eq_bot.mp (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hx.2))
  let mult : E → ℝ≥0∞ := fun y ↦ ∑' x : ↥(Tpos ∩ (∇ w) ⁻¹' {y}), (1 : ℝ≥0∞)
  have hmult_meas : Measurable mult :=
    measurable_tsum_fiber_of_injective_fderiv hTpos_meas (fun x hx ↦ hd_T x hx.1) hinj_Tpos
      measurable_const
  let U : Set E := {y : E | 1 ≤ mult y}
  have hU_meas : MeasurableSet U := measurableSet_le measurable_const hmult_meas
  have himg_sub_U : (∇ w) '' Tpos ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    change (1 : ℝ≥0∞) ≤ ∑' z : ↥(Tpos ∩ (∇ w) ⁻¹' {∇ w x}), (1 : ℝ≥0∞)
    exact le_tsum (fun _ : ↥(Tpos ∩ (∇ w) ⁻¹' {∇ w x}) ↦ (1 : ℝ≥0∞)) ⟨x, hx, rfl⟩
  have hvol_Tpos : volume ((∇ w) '' Tpos) ≤
      ∫⁻ x in Tpos, ENNReal.ofReal (fderiv ℝ (∇ w) x).normDet ∂volume := by
    have harea := lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv
      hTpos_meas (fun x hx ↦ hd_T x hx.1) hinj_Tpos (g := fun _ : E ↦ (1 : ℝ≥0∞)) measurable_const
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at harea
    calc
      volume ((∇ w) '' Tpos) ≤ volume U := measure_mono himg_sub_U
      _ = ∫⁻ y, U.indicator 1 y ∂volume := (lintegral_indicator_one hU_meas).symm
      _ ≤ ∫⁻ y, mult y ∂volume := lintegral_mono fun y ↦ by
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy, Pi.one_apply]; exact hy
        · rw [indicator_of_notMem hy]; exact zero_le
      _ = ∫⁻ x in Tpos, ENNReal.ofReal (fderiv ℝ (∇ w) x).normDet * 1 ∂volume := harea.symm
      _ = ∫⁻ x in Tpos, ENNReal.ofReal (fderiv ℝ (∇ w) x).normDet ∂volume := by simp only [mul_one]
  have hnormDet_eq : ∀ x ∈ Tpos, (fderiv ℝ (∇ w) x).normDet = (fderiv ℝ (∇ w) x).det :=
    fun x hx ↦ by
      have hxC := hT_sub_C hx.1
      have hdet0 := det_fderiv_gradient_nonneg_of_convexEnvelopeOn_eq hΩo hΩc hb hne hw hd hd₂
        hxC.1 hxC.2
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs, abs_of_nonneg hdet0]
  calc
    mongeAmpereMeasure (volume : Measure E) f s
        ≤ mongeAmpereMeasure (volume : Measure E) f T := hMA_le_sC
    _ = volume ((∇ w) '' T) := hMA_T
    _ = volume ((∇ w) '' (Tpos ∪ Tzero)) := by rw [inter_union_sdiff]
    _ ≤ volume ((∇ w) '' Tpos) + volume ((∇ w) '' Tzero) := by
          rw [image_union]; exact measure_union_le _ _
    _ = volume ((∇ w) '' Tpos) := by rw [hvol_Tzero, add_zero]
    _ ≤ ∫⁻ x in Tpos, ENNReal.ofReal (fderiv ℝ (∇ w) x).normDet ∂volume := hvol_Tpos
    _ = ∫⁻ x in Tpos, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume :=
          setLIntegral_congr_fun hTpos_meas fun x hx ↦ by rw [hnormDet_eq x hx]
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume :=
          lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl

/-- Measure-level contact-set Monge–Ampère bound: under the hypotheses of
`mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det`, the Monge–Ampère measure of
`convexEnvelopeOn (closure Ω) w` is dominated by `volume` restricted to the interior contact set
with density `ENNReal.ofReal (fderiv ℝ (∇ w) x).det`. -/
theorem mongeAmpereMeasure_convexEnvelopeOn_le_withDensity_det
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) (hd : DifferentiableOn ℝ w Ω)
    (hd₂ : DifferentiableOn ℝ (∇ w) Ω) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) w x : EReal) else ⊤) ≤
      (volume.restrict {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ (∇ w) x).det := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  exact mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det hΩo hΩc hb hne hw hd hd₂ hs

/-- Constant-density Monge–Ampère bound for the convex envelope: if `(fderiv ℝ (∇ w) x).det ≤ M`
throughout `Ω`, then the Monge–Ampère measure of `convexEnvelopeOn (closure Ω) w` is bounded above
by `(volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal M)`. -/
theorem mongeAmpereMeasure_convexEnvelopeOn_le_withDensity_of_det_le
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hw : ContinuousOn w (closure Ω)) (hd : DifferentiableOn ℝ w Ω)
    (hd₂ : DifferentiableOn ℝ (∇ w) Ω) {M : ℝ} (hM : ∀ x ∈ Ω, (fderiv ℝ (∇ w) x).det ≤ M) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) w x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal M) := by
  set C := {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x}
  refine (mongeAmpereMeasure_convexEnvelopeOn_le_withDensity_det hΩo hΩc hb hne hw hd hd₂).trans ?_
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    Measure.restrict_restrict hs]
  calc
    ∫⁻ x in s ∩ C, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume
        ≤ ∫⁻ _ in s ∩ C, ENNReal.ofReal M ∂volume :=
          setLIntegral_mono measurable_const fun x hx ↦ ENNReal.ofReal_le_ofReal (hM x hx.2.1)
    _ ≤ ∫⁻ _ in s ∩ Ω, ENNReal.ofReal M ∂volume :=
          lintegral_mono' (Measure.restrict_mono (inter_subset_inter_right s (sep_subset _ _))
            le_rfl) le_rfl

end ContactSetBound

/-! ### 4. Concrete non-vacuity and sharpness witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Equality witness on `EuclideanSpace ℝ (Fin 2)`.** On `Ω = ball 0 1`, the convex paraboloid
`q x = (1 / 2) * ‖x‖ ^ 2` equals its own convex envelope on `closure Ω`, has contact set `Ω`, and
satisfies equality in `mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det` with positive
finite mass `volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)`. -/
theorem witness_paraboloid_convexEnvelopeOn_mongeAmpere_eq
    {dec : DecidablePred (· ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    EqOn (convexEnvelopeOn (closure Ω) q) q (closure Ω) ∧
      {x ∈ Ω | convexEnvelopeOn (closure Ω) q x = q x} = Ω ∧
      mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) q x : EReal) else ⊤) Ω =
        ∫⁻ x in Ω ∩ {x ∈ Ω | convexEnvelopeOn (closure Ω) q x = q x},
          ENNReal.ofReal (fderiv ℝ (∇ q) x).det ∂volume ∧
      0 < mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) q x : EReal) else ⊤) Ω := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hq_eq : q = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; simp [q]
  have hq_grad : ∇ q = id := by
    ext x
    rw [hq_eq, gradient_mul_norm_sq_add]
    simp
  have hq_diff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ q x := fun x ↦ by
    rw [hq_eq]
    exact (hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x).differentiableAt
  have hq_conv : ConvexOn ℝ (closure Ω) q := by
    refine (convexOn_of_hasFDerivAt_gradient
      (H := fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) convex_univ isOpen_univ
      (fun x _ ↦ hq_diff x) (fun x _ ↦ ?_) (fun x _ _ ↦ ?_)).subset
      (subset_univ _) (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).closure
    · rw [hq_grad]; exact hasFDerivAt_id x
    · simp
  have hC_eq : {x ∈ Ω | convexEnvelopeOn (closure Ω) q x = q x} = Ω := by
    ext x
    simp only [mem_sep_iff, and_iff_left_iff_imp]
    exact fun hx ↦ convexEnvelopeOn_eq_self_of_convexOn hq_conv (subset_closure hx)
  have hite_eq : (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) q x : EReal) else ⊤) =
      fun x ↦ if x ∈ Ω then (q x : EReal) else ⊤ := by
    ext x
    split_ifs with hx
    · rw [convexEnvelopeOn_eq_self_of_convexOn hq_conv (subset_closure hx)]
    · rfl
  have hMA_eq : mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) q x : EReal) else ⊤) Ω =
      ∫⁻ x in Ω, ENNReal.ofReal (fderiv ℝ (∇ q) x).det ∂volume := by
    rw [hite_eq,
      mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball
        (hq_conv.subset subset_closure (convex_ball 0 1))
        (fun x _ ↦ (hq_diff x).differentiableWithinAt)
        (by rw [hq_grad]; exact differentiableOn_id),
      withDensity_apply _ isOpen_ball.measurableSet,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_self]
  refine ⟨fun x hx ↦ convexEnvelopeOn_eq_self_of_convexOn hq_conv hx, hC_eq, ?_, ?_⟩
  · rw [hC_eq, inter_self, hMA_eq]
  · rw [hMA_eq]
    have hdet1 : ∀ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (fderiv ℝ (∇ q) x).det = 1 :=
      fun x ↦ by
        rw [hq_grad, fderiv_id]
        exact ENNReal.ofReal_one ▸ congrArg ENNReal.ofReal LinearMap.det_id
    simp_rw [hdet1]
    rw [setLIntegral_one]
    exact measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one

/-- **Contact-set sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** On `Ω = ball 0 1`, the smooth
non-convex quartic `w x = (‖x‖ ^ 2 - 1) ^ 2` satisfies all hypotheses of
`mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det`, has identically zero convex envelope on
`closure Ω` and empty interior contact set, so its Monge–Ampère mass on `Ω` is `0`, whereas the
unrestricted integral `∫⁻ x in Ω, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume` is strictly
positive (and `fderiv ℝ (∇ w) 0` is not positive semidefinite). -/
theorem witness_quartic_convexEnvelopeOn_mongeAmpere_strict_lt
    {dec : DecidablePred (· ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
    ContinuousOn w (closure Ω) ∧
      DifferentiableOn ℝ w Ω ∧
      DifferentiableOn ℝ (∇ w) Ω ∧
      EqOn (convexEnvelopeOn (closure Ω) w) 0 (closure Ω) ∧
      {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x} = ∅ ∧
      ¬ ((fderiv ℝ (∇ w) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive ∧
      mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ if x ∈ Ω then (convexEnvelopeOn (closure Ω) w x : EReal) else ⊤) Ω = 0 ∧
      0 < ∫⁻ x in Ω, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
  have hnsq_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x := fun x ↦ by
    rw [← hasGradientAt_iff_hasFDerivAt]
    simpa using hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
  have hw_grad_at : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt w ((4 * (‖x‖ ^ 2 - 1)) • x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x :=
      (hnsq_fderiv x).sub_const 1
    have hw_mul : w = fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 - 1) := by
      ext y; exact sq _
    rw [hw_mul]
    refine (hsub.mul hsub).congr_fderiv ?_
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, map_smul,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  have hw_grad : ∇ w = fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 * (‖x‖ ^ 2 - 1)) • x := by
    ext1 x
    exact (hw_grad_at x).gradient
  have hw_diff : Differentiable ℝ w := fun x ↦ (hw_grad_at x).differentiableAt
  have hscalar_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * (‖y‖ ^ 2 - 1))
        ((8 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := fun x ↦ by
    refine (((hnsq_fderiv x).sub_const 1).const_mul 4).congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, map_smul, smul_eq_mul]
    ring
  have hgrad_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (∇ w)
        ((4 * (‖x‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          ((8 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x).smulRight x) x :=
    fun x ↦ by
      rw [hw_grad]
      exact (hscalar_fderiv x).smul (hasFDerivAt_id x)
  have hcl : closure Ω = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := closure_ball 0 one_ne_zero
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, e₀]
  have hw_env_zero : EqOn (convexEnvelopeOn (closure Ω) w) 0 (closure Ω) := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa [hcl] using hx
    refine le_antisymm ?_ ?_
    · rw [convexEnvelopeOn_apply]
      refine csSup_le ⟨0, 0,
        convexOn_const 0 (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).closure,
        fun y _ ↦ sq_nonneg _, rfl⟩ ?_
      rintro _ ⟨h, hh_conv, hh_le, rfl⟩
      obtain ⟨u, t, hu_norm, ht0, ht1, hxt⟩ :
          ∃ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ), ‖u‖ = 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ x = t • u := by
        rcases eq_or_ne x 0 with rfl | hx0
        · exact ⟨e₀, 0, he₀_norm, le_rfl, zero_le_one, by simp⟩
        · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          refine ⟨‖x‖⁻¹ • x, ‖x‖, ?_, hpos.le, hx_norm, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
              inv_mul_cancel₀ hpos.ne']
          · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hu_mem : u ∈ closure Ω := by simp [hcl, hu_norm]
      have hnu_mem : -u ∈ closure Ω := by simp [hcl, hu_norm]
      have hwu : w u = 0 := by simp [w, hu_norm]
      have hwnu : w (-u) = 0 := by simp [w, hu_norm]
      have hcomb : x = ((1 + t) / 2 : ℝ) • u + ((1 - t) / 2 : ℝ) • (-u) := by
        rw [hxt, smul_neg, ← sub_eq_add_neg, ← sub_smul]
        congr 1
        ring
      have hconv_ineq := hh_conv.2 hu_mem hnu_mem
        (by linarith : (0 : ℝ) ≤ (1 + t) / 2) (by linarith : (0 : ℝ) ≤ (1 - t) / 2) (by ring)
      rw [← hcomb] at hconv_ineq
      have hhu : h u ≤ 0 := (hh_le u hu_mem).trans_eq hwu
      have hhnu : h (-u) ≤ 0 := (hh_le (-u) hnu_mem).trans_eq hwnu
      simp only [smul_eq_mul, Pi.zero_apply] at hconv_ineq ⊢
      nlinarith
    · exact le_convexEnvelopeOn
        (convexOn_const 0 (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).closure)
        (fun y _ ↦ sq_nonneg _) hx
  have hC_empty : {x ∈ Ω | convexEnvelopeOn (closure Ω) w x = w x} = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hxΩ, hx_eq⟩ ↦ ?_
    have hx_lt : ‖x‖ < 1 := by simpa [Ω] using hxΩ
    have hw_pos : 0 < w x := by
      have hsq_lt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      exact sq_pos_of_ne_zero (by linarith)
    have h0 : convexEnvelopeOn (closure Ω) w x = 0 := hw_env_zero (subset_closure hxΩ)
    linarith
  have hfderiv0 : fderiv ℝ (∇ w) 0 =
      (-4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simpa using (hgrad_fderiv 0).fderiv
  refine ⟨hw_diff.continuous.continuousOn, hw_diff.differentiableOn,
    fun x _ ↦ (hgrad_fderiv x).differentiableAt.differentiableWithinAt,
    hw_env_zero, hC_empty, ?_, ?_, ?_⟩
  · intro hpos
    have h0 := hpos.inner_nonneg_left e₀
    change 0 ≤ ⟪fderiv ℝ (∇ w) 0 e₀, e₀⟫_ℝ at h0
    rw [hfderiv0] at h0
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one] at h0
    linarith
  · have hle := mongeAmpereMeasure_convexEnvelopeOn_le_setLIntegral_det (s := Ω) isOpen_ball
      (convex_ball 0 1) isBounded_ball (nonempty_ball.mpr zero_lt_one)
      hw_diff.continuous.continuousOn hw_diff.differentiableOn
      (fun x _ ↦ (hgrad_fderiv x).differentiableAt.differentiableWithinAt)
      isOpen_ball.measurableSet
    rw [hC_empty, inter_empty, setLIntegral_empty] at hle
    exact le_antisymm hle zero_le
  · have hfderiv_eq : fderiv ℝ (∇ w) = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (4 * (‖x‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          ((8 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x).smulRight x := by
      ext1 x
      exact (hgrad_fderiv x).fderiv
    have hcont_H : Continuous (fderiv ℝ (∇ w)) := by
      rw [hfderiv_eq]
      have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (8 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) :=
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (8 : ℝ)).smul
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous
      have h2 : Continuous
          (fun p : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin 2) ↦
            p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).continuous₂
      have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (4 * (‖x‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
        (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).smul continuous_const
      exact h3.add (h2.comp (h1.prodMk continuous_id))
    have hcont_det : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (fderiv ℝ (∇ w) x).det) :=
      ContinuousLinearMap.continuous_det.comp hcont_H
    have hdet0 : (fderiv ℝ (∇ w) 0).det = 16 := by
      rw [hfderiv0]
      change LinearMap.det ((-4 : ℝ) •
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = 16
      rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
      norm_num
    obtain ⟨δ, hδ, hball_det⟩ := Metric.continuousAt_iff.mp hcont_det.continuousAt 8 (by norm_num)
    set r : ℝ := min δ 1 / 2
    have hr : 0 < r := half_pos (lt_min hδ zero_lt_one)
    have hr_sub : ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Ω :=
      ball_subset_ball ((half_lt_self (lt_min hδ zero_lt_one)).le.trans (min_le_right _ _))
    have hr_det : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        (8 : ℝ) ≤ (fderiv ℝ (∇ w) x).det := fun x hx ↦ by
      have hxδ : dist x 0 < δ :=
        (mem_ball.mp hx).trans ((half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _))
      have h := hball_det hxδ
      rw [Real.dist_eq, hdet0] at h
      linarith [(abs_lt.mp h).1]
    have hpos_ball : 0 < ENNReal.ofReal 8 * volume (ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) hr).ne'
    calc
      0 < ENNReal.ofReal 8 * volume (ball (0 : EuclideanSpace ℝ (Fin 2)) r) := hpos_ball
      _ = ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal 8 ∂volume :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume :=
            setLIntegral_mono (ENNReal.measurable_ofReal.comp hcont_det.measurable)
              fun x hx ↦ ENNReal.ofReal_le_ofReal (hr_det x hx)
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (fderiv ℝ (∇ w) x).det ∂volume :=
            lintegral_mono' (Measure.restrict_mono hr_sub le_rfl) le_rfl

end Witnesses

end AlexandrovDirichlet
