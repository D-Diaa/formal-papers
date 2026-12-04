module

public import PaperLib.MeasureTheory.Function.MusielakOrlicz.Defs
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Musielak–Orlicz Modular, Luxemburg Gauge, and Unit Ball Property

This module develops the modular functional, the Luxemburg gauge (quasinorm),
Musielak–Orlicz space membership `MemMusielakOrlicz`, the quasi-triangle and convex triangle
inequalities, the unit ball property, and concrete consistency and sharpness witnesses for
generalized `Φ`-functions.

## Main definitions

* `PaperLib.MeasureTheory.musielakModular`: the Musielak–Orlicz modular
  `ϱ_{φ, ν}(f) = ∫⁻ x, extendGenPhi φ x ‖f x‖ₑ ∂ν` for a map `f : α → F` into a space equipped
  with an extended norm `[ENorm F]`.
* `PaperLib.MeasureTheory.musielakNorm`: the Luxemburg gauge
  `‖f‖_{L^φ(ν)} = sInf {r ∈ (0, ∞) : ∫⁻ x, extendGenPhi φ x (‖f x‖ₑ / r) ∂ν ≤ 1}`.
* `PaperLib.MeasureTheory.MemMusielakOrlicz`: Musielak–Orlicz space membership `L^φ(ν)` requiring
  `AEStronglyMeasurable f ν` and `musielakNorm ν φ f < ∞`.
* `PaperLib.MeasureTheory.rightContStepPhi`: right-continuous piecewise-linear profile
  demonstrating sharpness of left-continuity in the closed unit ball equivalence.

## Main results

* `PaperLib.MeasureTheory.MemMusielakOrlicz.congr_ae`,
  `PaperLib.MeasureTheory.MemMusielakOrlicz.zero`,
  `PaperLib.MeasureTheory.MemMusielakOrlicz.add`,
  `PaperLib.MeasureTheory.MemMusielakOrlicz.neg`,
  `PaperLib.MeasureTheory.MemMusielakOrlicz.sub`,
  `PaperLib.MeasureTheory.MemMusielakOrlicz.const_smul`,
  `PaperLib.MeasureTheory.MemMusielakOrlicz.of_musielakModular_lt_top`: vector-space closure and
  modular finiteness criterion for `MemMusielakOrlicz`.
* `PaperLib.MeasureTheory.musielakNorm_zero`, `PaperLib.MeasureTheory.musielakNorm_mono_ae`,
  `PaperLib.MeasureTheory.musielakNorm_smul`,
  `PaperLib.MeasureTheory.IsGenPhiPrefunction.musielakNorm_eq_zero_iff`,
  `PaperLib.MeasureTheory.musielakNorm_eq_zero_iff`: zero, monotonicity, scalar homogeneity, and
  `ν`-almost-everywhere nullity of the Luxemburg gauge.
* `PaperLib.MeasureTheory.musielakNorm_le_mul_of_musielakModular_le`: quantitative modular-to-norm
  scaling `musielakNorm ν φ f ≤ a * C` whenever `musielakModular ν φ f ≤ C` with `1 ≤ C` under
  `(aInc)_1` constant `a`.
* `PaperLib.MeasureTheory.musielakNorm_add_le`,
  `PaperLib.MeasureTheory.IsGenConvexPhiFunction.musielakNorm_add_le`: quasi-triangle inequality
  with constant `2 * a` for generalized weak `Φ`-functions and sharp triangle inequality with
  constant `1` for generalized convex `Φ`-functions.
* `PaperLib.MeasureTheory.musielakModular_le_one_of_musielakNorm_lt_one`,
  `PaperLib.MeasureTheory.musielakNorm_le_one_of_musielakModular_le_one`,
  `PaperLib.MeasureTheory.musielakNorm_le_one_iff_musielakModular_le_one`,
  `PaperLib.MeasureTheory.IsGenConvexPhiFunction.musielakNorm_le_one_iff_musielakModular_le_one`:
  open and closed unit ball correspondence under left-continuity and measurability.
* `PaperLib.MeasureTheory.isConvexPhiFunction_rpow`,
  `PaperLib.MeasureTheory.isGenConvexPhiFunction_rpow`,
  `PaperLib.MeasureTheory.musielakNorm_rpow`,
  `PaperLib.MeasureTheory.isWeakPhiFunction_rightContStepPhi`,
  `PaperLib.MeasureTheory.musielakModular_rightContStepPhi_one_Icc`,
  `PaperLib.MeasureTheory.musielakNorm_rightContStepPhi_one_Icc`: classical `L^p` norm recovery
  and a right-continuous piecewise-linear sharpness witness where `musielakNorm = 1` while
  `musielakModular = 2 > 1`.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, `doi:10.1007/978-3-030-15100-3`.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, `doi:10.1007/bfb0072210`.
* L. Diening, P. Harjulehto, P. Hästö, and M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, `doi:10.1007/978-3-642-18363-8`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section Definitions

/-- The *Musielak–Orlicz modular* `ϱ_{φ, ν}(f) = ∫⁻ x, extendGenPhi φ x ‖f x‖ₑ ∂ν` of a map
`f : α → F` with respect to a bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` and measure `ν`. -/
@[expose] def musielakModular {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) : ℝ≥0∞ :=
  ∫⁻ x, extendGenPhi φ x ‖f x‖ₑ ∂ν

/-- Definitional unfolding of `PaperLib.MeasureTheory.musielakModular`. -/
theorem musielakModular_def {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) :
    musielakModular ν φ f = ∫⁻ x, extendGenPhi φ x ‖f x‖ₑ ∂ν := rfl

/-- Evaluating `musielakModular` on `x ↦ ‖f x‖ₑ` agrees with `musielakModular ν φ f`. -/
theorem musielakModular_enorm {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) :
    musielakModular ν φ (fun x ↦ ‖f x‖ₑ) = musielakModular ν φ f := by
  simp only [musielakModular_def, eNorm_eq_self]

/-- Congruence of `musielakModular` under `ν`-almost-everywhere equality of extended norms. -/
theorem musielakModular_congr_ae {α F G : Type*} [MeasurableSpace α] [ENorm F] [ENorm G]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {g : α → G}
    (h : ∀ᵐ x ∂ν, ‖f x‖ₑ = ‖g x‖ₑ) :
    musielakModular ν φ f = musielakModular ν φ g :=
  lintegral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Monotonicity of `musielakModular` in the extended norm when `φ x` is `ν`-almost-everywhere
monotone. -/
theorem musielakModular_mono_ae {α F G : Type*} [MeasurableSpace α] [ENorm F] [ENorm G]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {g : α → G}
    (hmono : ∀ᵐ x ∂ν, Monotone (φ x)) (hfg : ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    musielakModular ν φ f ≤ musielakModular ν φ g :=
  lintegral_mono_ae ((hmono.and hfg).mono fun _ ⟨hx, hle⟩ ↦ Monotone.extendGenPhi hx hle)

/-- Monotonicity of `musielakModular` with respect to pointwise dominance of profiles. -/
theorem musielakModular_mono_profile_ae {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ ψ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hφψ : ∀ᵐ x ∂ν, ∀ t : ℝ≥0, φ x t ≤ ψ x t) :
    musielakModular ν φ f ≤ musielakModular ν ψ f := by
  refine lintegral_mono_ae (hφψ.mono fun x hx ↦ ?_)
  rcases eq_top_or_lt_top ‖f x‖ₑ with htop | hlt
  · simp [htop]
  · lift ‖f x‖ₑ to ℝ≥0 using hlt.ne with t
    simpa using hx t

/-- Vanishing of `musielakModular` when `‖f x‖ₑ = 0` and `φ x 0 = 0` hold `ν`-almost everywhere. -/
theorem musielakModular_of_enorm_eq_zero {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hf0 : ∀ᵐ x ∂ν, ‖f x‖ₑ = 0) (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) :
    musielakModular ν φ f = 0 := by
  rw [musielakModular_def]
  have hae : (fun x ↦ extendGenPhi φ x ‖f x‖ₑ) =ᵐ[ν] fun _ ↦ 0 :=
    (hf0.and hφ0).mono fun x ⟨hfx, hφx⟩ ↦ by simp [hfx, hφx]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Vanishing of `musielakModular` on the zero function when `‖(0 : F)‖ₑ = 0` and `φ x 0 = 0`
holds `ν`-almost everywhere. -/
theorem musielakModular_zero {α F : Type*} [MeasurableSpace α] [Zero F] [ENorm F]
    (h0 : ‖(0 : F)‖ₑ = 0) (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞)
    (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) :
    musielakModular ν φ (0 : α → F) = 0 :=
  musielakModular_of_enorm_eq_zero (Eventually.of_forall fun _ ↦ h0) hφ0

/-- The *Luxemburg gauge* (or *Luxemburg quasinorm*)
`‖f‖_{L^φ(ν)} = sInf {r ∈ (0, ∞) : ∫⁻ x, extendGenPhi φ x (‖f x‖ₑ / r) ∂ν ≤ 1}` of a map
`f : α → F` with respect to a bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` and measure `ν`. -/
@[expose] def musielakNorm {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ r : ℝ≥0, 0 < r ∧ c = (r : ℝ≥0∞) ∧
    musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1}

/-- Definitional unfolding of `PaperLib.MeasureTheory.musielakNorm`. -/
theorem musielakNorm_def {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) :
    musielakNorm ν φ f =
      sInf {c : ℝ≥0∞ | ∃ r : ℝ≥0, 0 < r ∧ c = (r : ℝ≥0∞) ∧
        musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1} := rfl

/-- Evaluating `musielakNorm` on `x ↦ ‖f x‖ₑ` agrees with `musielakNorm ν φ f`. -/
theorem musielakNorm_enorm {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) :
    musielakNorm ν φ (fun x ↦ ‖f x‖ₑ) = musielakNorm ν φ f := by
  simp only [musielakNorm_def, eNorm_eq_self]

/-- Any positive scale `r : ℝ≥0` whose scaled modular is at most `1` bounds `musielakNorm ν φ f`
from above by `(r : ℝ≥0∞)`. -/
theorem musielakNorm_le_coe_of_musielakModular_le {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {r : ℝ≥0} (hr : 0 < r)
    (hmod : musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1) :
    musielakNorm ν φ f ≤ (r : ℝ≥0∞) :=
  sInf_le ⟨r, hr, rfl, hmod⟩

/-- Strict upper bound characterization of `musielakNorm`: `musielakNorm ν φ f < c` if and only if
some positive `r : ℝ≥0` with `(r : ℝ≥0∞) < c` satisfies
`musielakModular ν φ (fun x ↦ ‖f x‖ₑ / r) ≤ 1`. -/
theorem musielakNorm_lt_iff {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {c : ℝ≥0∞} :
    musielakNorm ν φ f < c ↔
      ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < c ∧
        musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1 := by
  rw [musielakNorm_def, sInf_lt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, hr, rfl, hmod⟩, hrc⟩
    exact ⟨r, hr, hrc, hmod⟩
  · rintro ⟨r, hr, hrc, hmod⟩
    exact ⟨(r : ℝ≥0∞), ⟨r, hr, rfl, hmod⟩, hrc⟩

/-- If `φ x` is `ν`-almost-everywhere monotone and `musielakNorm ν φ f < (r : ℝ≥0∞)`, then `0 < r`
and `musielakModular ν φ (fun x ↦ ‖f x‖ₑ / r) ≤ 1`. -/
theorem musielakModular_div_le_one_of_musielakNorm_lt {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {r : ℝ≥0}
    (hmono : ∀ᵐ x ∂ν, Monotone (φ x)) (hn : musielakNorm ν φ f < (r : ℝ≥0∞)) :
    0 < r ∧ musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1 := by
  obtain ⟨r₀, hr₀, hr₀r, hmod₀⟩ := musielakNorm_lt_iff.1 hn
  have hr₀_le : r₀ ≤ r := ENNReal.coe_le_coe.1 hr₀r.le
  refine ⟨hr₀.trans_le hr₀_le, (musielakModular_mono_ae hmono ?_).trans hmod₀⟩
  refine Eventually.of_forall fun x ↦ ?_
  simp only [eNorm_eq_self]
  exact ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 hr₀_le) _

/-- Congruence of `musielakNorm` under `ν`-almost-everywhere equality of extended norms. -/
theorem musielakNorm_congr_ae {α F G : Type*} [MeasurableSpace α] [ENorm F] [ENorm G]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {g : α → G}
    (h : ∀ᵐ x ∂ν, ‖f x‖ₑ = ‖g x‖ₑ) :
    musielakNorm ν φ f = musielakNorm ν φ g := by
  simp only [musielakNorm_def]
  congr 1 with c
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmod : musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) =
      musielakModular ν φ (fun x ↦ ‖g x‖ₑ / (r : ℝ≥0∞)) :=
    musielakModular_congr_ae (h.mono fun x hx ↦ by simp [hx])
  rw [hmod]

/-- Monotonicity of `musielakNorm` with respect to pointwise dominance of profiles. -/
theorem musielakNorm_mono_profile_ae {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ ψ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hφψ : ∀ᵐ x ∂ν, ∀ t : ℝ≥0, φ x t ≤ ψ x t) :
    musielakNorm ν φ f ≤ musielakNorm ν ψ f := by
  simp only [musielakNorm_def]
  refine sInf_le_sInf ?_
  rintro c ⟨r, hr, rfl, hmod⟩
  exact ⟨r, hr, rfl, (musielakModular_mono_profile_ae hφψ).trans hmod⟩

/-- Musielak–Orlicz membership: `f : α → F` belongs to the Musielak–Orlicz space `L^φ(ν)` if
`f` is `ν`-almost-everywhere strongly measurable and `musielakNorm ν φ f < ∞`. -/
@[expose] def MemMusielakOrlicz {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ENorm F] (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) : Prop :=
  AEStronglyMeasurable f ν ∧ musielakNorm ν φ f < ∞

/-- Equivalence characterization of `PaperLib.MeasureTheory.MemMusielakOrlicz`. -/
@[grind =] theorem memMusielakOrlicz_iff {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} :
    MemMusielakOrlicz ν φ f ↔ AEStronglyMeasurable f ν ∧ musielakNorm ν φ f < ∞ := Iff.rfl

/-- Almost-everywhere strong measurability extracted from `MemMusielakOrlicz`. -/
theorem MemMusielakOrlicz.aestronglyMeasurable {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (h : MemMusielakOrlicz ν φ f) : AEStronglyMeasurable f ν := h.1

/-- Almost-everywhere measurability of `x ↦ ‖f x‖ₑ` extracted from `MemMusielakOrlicz`. -/
theorem MemMusielakOrlicz.aemeasurable_enorm {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ContinuousENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (h : MemMusielakOrlicz ν φ f) : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν :=
  h.1.eNorm

/-- Finiteness of the Luxemburg gauge extracted from `MemMusielakOrlicz`. -/
theorem MemMusielakOrlicz.musielakNorm_lt_top {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (h : MemMusielakOrlicz ν φ f) : musielakNorm ν φ f < ∞ := h.2

/-- Non-top property of the Luxemburg gauge extracted from `MemMusielakOrlicz`. -/
theorem MemMusielakOrlicz.musielakNorm_ne_top {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (h : MemMusielakOrlicz ν φ f) : musielakNorm ν φ f ≠ ∞ := h.2.ne

/-- Membership in `MemMusielakOrlicz ν φ` is invariant under `ν`-almost-everywhere equality. -/
theorem MemMusielakOrlicz.congr_ae {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f g : α → F}
    (hf : MemMusielakOrlicz ν φ f) (hfg : f =ᵐ[ν] g) :
    MemMusielakOrlicz ν φ g :=
  ⟨hf.1.congr hfg, (musielakNorm_congr_ae (hfg.mono fun _ hx ↦ by rw [hx])).symm.trans_lt hf.2⟩

end Definitions

section GaugeProperties

private lemma aemeasurable_extendGenPhi_of_comp {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hmeas : ∀ g : α → ℝ≥0, AEMeasurable g ν → AEMeasurable (fun x ↦ φ x (g x)) ν)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    AEMeasurable (fun x ↦ extendGenPhi φ x (g x)) ν := by
  let g' : α → ℝ≥0∞ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  let S : Set α := {x : α | g' x = ∞}
  have hS : MeasurableSet S := hg'_meas (measurableSet_singleton ∞)
  have hfin_meas : AEMeasurable (fun x ↦ φ x (g' x).toNNReal) ν :=
    hmeas (fun x ↦ (g' x).toNNReal) (ENNReal.measurable_toNNReal.comp hg'_meas).aemeasurable
  have hpw : Measurable (fun x ↦ if x ∈ S then (∞ : ℝ≥0∞) else hfin_meas.mk _ x) :=
    measurable_const.ite hS hfin_meas.measurable_mk
  refine hpw.aemeasurable.congr ?_
  filter_upwards [hg.ae_eq_mk, hfin_meas.ae_eq_mk] with x hx hxfin
  rw [hx]
  change (if x ∈ S then (∞ : ℝ≥0∞) else hfin_meas.mk _ x) = extendGenPhi φ x (g' x)
  by_cases hxS : x ∈ S
  · have htop : g' x = ∞ := hxS
    simp only [hxS, ↓reduceIte, htop, extendGenPhi_top]
  · have hne : g' x ≠ ∞ := hxS
    simp only [hxS, ↓reduceIte]
    rw [← hxfin, extendGenPhi_apply]
    conv_rhs => rw [← ENNReal.coe_toNNReal hne, extendPhi_coe]

/-- Vanishing of `musielakNorm` when `‖f x‖ₑ = 0` and `φ x 0 = 0` hold `ν`-almost everywhere. -/
theorem musielakNorm_of_enorm_eq_zero {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hf0 : ∀ᵐ x ∂ν, ‖f x‖ₑ = 0) (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) :
    musielakNorm ν φ f = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  refine musielakNorm_le_coe_of_musielakModular_le hε ?_
  refine (musielakModular_of_enorm_eq_zero (F := ℝ≥0∞) ?_ hφ0).le.trans zero_le_one
  exact hf0.mono fun x hx ↦ by simp [hx]

/-- Vanishing of `musielakNorm` on the zero function when `‖(0 : F)‖ₑ = 0` and `φ x 0 = 0`
holds `ν`-almost everywhere. -/
theorem musielakNorm_zero {α F : Type*} [MeasurableSpace α] [Zero F] [ENorm F]
    (h0 : ‖(0 : F)‖ₑ = 0) (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞)
    (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) :
    musielakNorm ν φ (0 : α → F) = 0 :=
  musielakNorm_of_enorm_eq_zero (Eventually.of_forall fun _ ↦ h0) hφ0

/-- Vanishing of `musielakNorm` on the zero function for any `ESeminormedAddMonoid` codomain
when `φ x 0 = 0` holds `ν`-almost everywhere. -/
theorem musielakNorm_zero' {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F] (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞)
    (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) :
    musielakNorm ν φ (0 : α → F) = 0 :=
  musielakNorm_zero eNorm_zero ν φ hφ0

/-- Monotonicity of `musielakNorm` in the extended norm when `φ x` is `ν`-almost-everywhere
monotone. -/
theorem musielakNorm_mono_ae {α F G : Type*} [MeasurableSpace α] [ENorm F] [ENorm G]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} {g : α → G}
    (hmono : ∀ᵐ x ∂ν, Monotone (φ x)) (hfg : ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    musielakNorm ν φ f ≤ musielakNorm ν φ g := by
  simp only [musielakNorm_def]
  refine sInf_le_sInf ?_
  rintro c ⟨r, hr, rfl, hmod⟩
  refine ⟨r, hr, rfl, (musielakModular_mono_ae hmono ?_).trans hmod⟩
  exact hfg.mono fun x hx ↦ by
    simp only [eNorm_eq_self]
    exact ENNReal.div_le_div_right hx _

/-- Positive scaling of the Luxemburg gauge by a nonzero `NNReal` factor:
`musielakNorm ν φ (fun x ↦ (s : ℝ≥0∞) * ‖f x‖ₑ) = (s : ℝ≥0∞) * musielakNorm ν φ f` for `0 < s`. -/
theorem musielakNorm_nnreal_mul_enorm_of_pos {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → F) {s : ℝ≥0} (hs : 0 < s) :
    musielakNorm ν φ (fun x ↦ (s : ℝ≥0∞) * ‖f x‖ₑ) = (s : ℝ≥0∞) * musielakNorm ν φ f := by
  have hs_ne0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
  have hs_top : (s : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  refine le_antisymm ?_ ?_
  · rw [mul_comm (s : ℝ≥0∞), ← ENNReal.div_le_iff_le_mul (Or.inl hs_ne0) (Or.inl hs_top),
      ENNReal.div_eq_inv_mul, musielakNorm_def (f := f), le_sInf_iff]
    rintro c ⟨r, hr, rfl, hmod⟩
    have hsr_pos : 0 < s * r := mul_pos hs hr
    have hmod' : musielakModular ν φ (fun x ↦ ‖(fun y ↦ (s : ℝ≥0∞) * ‖f y‖ₑ) x‖ₑ /
        ((s * r : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
      refine (musielakModular_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans_le hmod
      simp only [eNorm_eq_self, ENNReal.coe_mul, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hs_ne0) (Or.inl hs_top)]
      calc (s : ℝ≥0∞) * ‖f x‖ₑ * ((s : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞)⁻¹)
          = ((s : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹) * (‖f x‖ₑ * (r : ℝ≥0∞)⁻¹) := by ring
        _ = ‖f x‖ₑ * (r : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hs_ne0 hs_top, one_mul]
    calc (s : ℝ≥0∞)⁻¹ * musielakNorm ν φ (fun x ↦ (s : ℝ≥0∞) * ‖f x‖ₑ)
        ≤ (s : ℝ≥0∞)⁻¹ * ((s * r : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left (musielakNorm_le_coe_of_musielakModular_le hsr_pos hmod')
            zero_le
      _ = (r : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hs_ne0 hs_top, one_mul]
  · rw [musielakNorm_def (f := fun x ↦ (s : ℝ≥0∞) * ‖f x‖ₑ), le_sInf_iff]
    rintro c ⟨r, hr, rfl, hmod⟩
    have hrs_pos : 0 < r / s := div_pos hr hs
    have hmod' : musielakModular ν φ (fun x ↦ ‖f x‖ₑ / ((r / s : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
      refine (musielakModular_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans_le hmod
      simp only [eNorm_eq_self]
      rw [ENNReal.coe_div hs.ne', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (a := (r : ℝ≥0∞)) (b := (s : ℝ≥0∞)⁻¹)
          (Or.inr (ENNReal.inv_ne_top.2 hs_ne0))
          (Or.inr (ENNReal.inv_ne_zero.2 hs_top)), inv_inv]
      ac_rfl
    calc (s : ℝ≥0∞) * musielakNorm ν φ f
        ≤ (s : ℝ≥0∞) * ((r / s : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left (musielakNorm_le_coe_of_musielakModular_le hrs_pos hmod')
            zero_le
      _ = (r : ℝ≥0∞) := by
          rw [ENNReal.coe_div hs.ne', div_eq_mul_inv, mul_left_comm,
            ENNReal.mul_inv_cancel hs_ne0 hs_top, mul_one]

/-- Homogeneity of `musielakNorm` under scalar multiplication by a nonzero element of a normed
division ring. -/
theorem musielakNorm_smul_of_ne_zero {α 𝕜 F : Type*} [MeasurableSpace α]
    [NormedDivisionRing 𝕜] [ENorm F] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) {c : 𝕜} (hc : c ≠ 0) (f : α → F) :
    musielakNorm ν φ (c • f) = ‖c‖ₑ * musielakNorm ν φ f := by
  have hc_pos : 0 < ‖c‖₊ := nnNorm_pos.2 hc
  have hcongr : musielakNorm ν φ (c • f) =
      musielakNorm ν φ (fun x ↦ ((‖c‖₊ : ℝ≥0) : ℝ≥0∞) * ‖f x‖ₑ) :=
    musielakNorm_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, eNorm_smul, eNorm_eq_self, eNorm_eq_nnNorm])
  rw [hcongr, musielakNorm_nnreal_mul_enorm_of_pos ν φ f hc_pos, eNorm_eq_nnNorm]

/-- Homogeneity of `musielakNorm` under scalar multiplication over a normed division ring when
`φ x 0 = 0` holds `ν`-almost everywhere. -/
theorem musielakNorm_smul {α 𝕜 F : Type*} [MeasurableSpace α]
    [NormedDivisionRing 𝕜] [ENorm F] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0)
    (c : 𝕜) (f : α → F) :
    musielakNorm ν φ (c • f) = ‖c‖ₑ * musielakNorm ν φ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [eNorm_zero, zero_mul]
    refine musielakNorm_of_enorm_eq_zero (Eventually.of_forall fun x ↦ ?_) hφ0
    simp [eNorm_smul]
  · exact musielakNorm_smul_of_ne_zero ν φ hc f

/-- **`ν`-almost-everywhere nullity** for generalized `Φ`-prefunctions: if `φ` is a generalized
`Φ`-prefunction on `(α, ν)` and `x ↦ ‖f x‖ₑ` is `ν`-almost-everywhere measurable, then
`musielakNorm ν φ f = 0` if and only if `‖f x‖ₑ = 0` for `ν`-almost every `x`. -/
theorem IsGenPhiPrefunction.musielakNorm_eq_zero_iff {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenPhiPrefunction ν φ)
    {f : α → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) :
    musielakNorm ν φ f = 0 ↔ ∀ᵐ x ∂ν, ‖f x‖ₑ = 0 := by
  refine ⟨fun hn ↦ ?_, fun h0 ↦
    musielakNorm_of_enorm_eq_zero h0 (hφ.1.mono fun _ hx ↦ hx.map_zero)⟩
  let g : ℕ → α → ℝ≥0∞ := fun n x ↦
    extendGenPhi φ x (((n + 1 : ℕ) : ℝ≥0∞) * ‖f x‖ₑ)
  have hg_meas : ∀ n : ℕ, AEMeasurable (g n) ν := fun n ↦
    hφ.aemeasurable_extendGenPhi (hf.const_mul ((n + 1 : ℕ) : ℝ≥0∞))
  have hg_int : ∀ n : ℕ, ∫⁻ x, g n x ∂ν ≤ 1 := by
    intro n
    have hn1_pos : (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0)⁻¹ := by positivity
    have hlt : musielakNorm ν φ f < ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [hn]
      exact ENNReal.coe_pos.2 hn1_pos
    obtain ⟨r, _, hr_lt, hmod⟩ := musielakNorm_lt_iff.1 hlt
    have hr_le : (r : ℝ≥0∞) ≤ (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0∞) := by
      simpa [ENNReal.coe_inv (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))] using hr_lt.le
    have hdiv_ge : ∀ x : α, ((n + 1 : ℕ) : ℝ≥0∞) * ‖f x‖ₑ ≤ ‖f x‖ₑ / (r : ℝ≥0∞) := by
      intro x
      rw [div_eq_mul_inv, mul_comm ((n + 1 : ℕ) : ℝ≥0∞)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← inv_inv ((n + 1 : ℕ) : ℝ≥0∞)]
      exact ENNReal.inv_le_inv.2 hr_le
    refine (lintegral_mono_ae (hφ.1.mono fun x hx ↦ ?_)).trans hmod
    exact Monotone.extendGenPhi hx.monotone (hdiv_ge x)
  have hfatou : ∫⁻ x, liminf (fun n ↦ g n x) atTop ∂ν ≤ 1 := by
    refine (lintegral_liminf_le' hg_meas).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hbn, hn1⟩ := (hb.and (Eventually.of_forall hg_int)).exists
    exact hbn.trans hn1
  have hlim_fin : ∀ᵐ x ∂ν, liminf (fun n ↦ g n x) atTop < ∞ :=
    ae_lt_top' (AEMeasurable.liminf hg_meas) (hfatou.trans_lt ENNReal.one_lt_top).ne
  filter_upwards [hφ.1, hlim_fin] with x hxφ hxlim
  by_contra hfx0
  have hfx_pos : 0 < ‖f x‖ₑ := pos_iff_ne_zero.2 hfx0
  have hnat_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
  have harg_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) * ‖f x‖ₑ) atTop (𝓝 ∞) := by
    have hm := ENNReal.Tendsto.mul_const (b := ‖f x‖ₑ) hnat_top (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hfx_pos.ne'] at hm
  have hext_top : Tendsto (extendPhi (φ x)) (𝓝 ∞) (𝓝 ∞) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hxφ.tendsto_atTop M)
    filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.1 tendsto_id T] with u hu
    rcases eq_top_or_lt_top u with rfl | hlt
    · simp
    · lift u to ℝ≥0 using hlt.ne with t
      exact hT t (ENNReal.coe_lt_coe.1 hu).le
  have hg_top : Tendsto (fun n ↦ g n x) atTop (𝓝 ∞) := hext_top.comp harg_top
  rw [hg_top.liminf_eq] at hxlim
  exact (lt_self_iff_false ∞).1 hxlim

/-- **`ν`-almost-everywhere nullity** for generalized weak `Φ`-functions. -/
theorem musielakNorm_eq_zero_iff {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenWeakPhiFunction ν φ)
    {f : α → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) :
    musielakNorm ν φ f = 0 ↔ ∀ᵐ x ∂ν, ‖f x‖ₑ = 0 :=
  hφ.isGenPhiPrefunction.musielakNorm_eq_zero_iff hf

end GaugeProperties

section ModularToNormAndTriangle

private lemma enorm_lt_top_of_div_lt_top {u : ℝ≥0∞} {r : ℝ≥0} (hr : 0 < r)
    (h : u / (r : ℝ≥0∞) < ∞) : u < ∞ := by
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  have heq : u = (u / (r : ℝ≥0∞)) * (r : ℝ≥0∞) := by
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hr_ne0 ENNReal.coe_ne_top, mul_one]
  rw [heq]
  exact ENNReal.mul_lt_top h ENNReal.coe_lt_top

/-- **Modular-to-norm scaling** for functions with `ν`-almost-everywhere finite extended norm:
if `φ x 0 = 0` for `ν`-almost every `x`, `φ` satisfies `(aInc)_1` on `(α, ν)` with constant
`a ≥ 1`, and `‖f x‖ₑ < ∞` for `ν`-almost every `x`, then `musielakModular ν φ f ≤ C` with
`1 ≤ C` implies `musielakNorm ν φ f ≤ (a : ℝ≥0∞) * C`. -/
theorem musielakNorm_le_mul_of_musielakModular_le_of_ae_lt_top {α F : Type*}
    [MeasurableSpace α] [ENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {a : ℝ≥0} {f : α → F}
    {C : ℝ≥0∞} (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) (hainc : HasAlmostIncQuotientOnWith ν 1 a φ)
    (hae_fin : ∀ᵐ x ∂ν, ‖f x‖ₑ < ∞) (hC : 1 ≤ C) (hmod : musielakModular ν φ f ≤ C) :
    musielakNorm ν φ f ≤ (a : ℝ≥0∞) * C := by
  have ha_pos : 0 < a := zero_lt_one.trans_le hainc.1
  rcases eq_top_or_lt_top C with rfl | hC_lt
  · rw [ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha_pos.ne')]
    exact le_top
  lift C to ℝ≥0 using hC_lt.ne with c
  have hc1 : 1 ≤ c := ENNReal.coe_le_coe.1 hC
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  let r : ℝ≥0 := a * c
  have hr_pos : 0 < r := mul_pos ha_pos hc_pos
  have hr1 : 1 ≤ r := one_le_mul hainc.1 hc1
  have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hae_bound : ∀ᵐ x ∂ν,
      extendGenPhi φ x (‖f x‖ₑ / (r : ℝ≥0∞)) ≤
        ((c : ℝ≥0∞))⁻¹ * extendGenPhi φ x ‖f x‖ₑ := by
    filter_upwards [hφ0, (hasAlmostIncQuotientOnWith_iff_ae.1 hainc).2, hae_fin] with
      x hx0 hxainc hfx
    lift ‖f x‖ₑ to ℝ≥0 using hfx.ne with t
    have hdiv : ((t : ℝ≥0∞) / (r : ℝ≥0∞)) = ((r⁻¹ * t : ℝ≥0) : ℝ≥0∞) := by
      rw [div_eq_mul_inv, mul_comm, ← ENNReal.coe_inv hr_pos.ne', ← ENNReal.coe_mul]
    rw [hdiv, extendGenPhi_coe, extendGenPhi_coe]
    have hdil := hxainc.map_mul_le hx0 hrinv_le t
    simp only [ENNReal.rpow_one] at hdil
    refine hdil.trans_eq ?_
    have har_eq : (a : ℝ≥0∞) * ((r⁻¹ : ℝ≥0) : ℝ≥0∞) = (c : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.coe_inv hr_pos.ne', ENNReal.coe_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.2 ha_pos.ne')) (Or.inl ENNReal.coe_ne_top),
        ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 ha_pos.ne') ENNReal.coe_ne_top,
        one_mul]
    rw [har_eq]
  have hmod_r : musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1 := by
    have hmul := lintegral_mono_ae hae_bound
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hc_pos.ne'))] at hmul
    calc musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞))
        ≤ (c : ℝ≥0∞)⁻¹ * musielakModular ν φ f := hmul
      _ ≤ (c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) := mul_le_mul_of_nonneg_left hmod zero_le
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc_pos.ne') ENNReal.coe_ne_top
  exact (musielakNorm_le_coe_of_musielakModular_le hr_pos hmod_r).trans_eq (ENNReal.coe_mul a c)

/-- **Modular-to-norm scaling**: if `φ` is a generalized `Φ`-prefunction on `(α, ν)` satisfying
`(aInc)_1` on `(α, ν)` with constant `a ≥ 1`, and `x ↦ ‖f x‖ₑ` is `ν`-almost-everywhere
measurable, then `musielakModular ν φ f ≤ C` with `1 ≤ C` implies
`musielakNorm ν φ f ≤ (a : ℝ≥0∞) * C`. -/
theorem musielakNorm_le_mul_of_musielakModular_le {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {a : ℝ≥0}
    (hφ : IsGenPhiPrefunction ν φ) (hainc : HasAlmostIncQuotientOnWith ν 1 a φ)
    {f : α → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν)
    {C : ℝ≥0∞} (hC : 1 ≤ C) (hmod : musielakModular ν φ f ≤ C) :
    musielakNorm ν φ f ≤ (a : ℝ≥0∞) * C := by
  have ha_pos : 0 < a := zero_lt_one.trans_le hainc.1
  rcases eq_top_or_lt_top C with rfl | hC_lt
  · rw [ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha_pos.ne')]
    exact le_top
  have hmod_lt : musielakModular ν φ f < ∞ := hmod.trans_lt hC_lt
  have hae_fin : ∀ᵐ x ∂ν, ‖f x‖ₑ < ∞ :=
    (ae_lt_top' (hφ.aemeasurable_extendGenPhi hf) hmod_lt.ne).mono fun _ hx ↦
      lt_top_of_extendPhi_lt_top hx
  exact musielakNorm_le_mul_of_musielakModular_le_of_ae_lt_top
    (hφ.1.mono fun _ hx ↦ hx.map_zero) hainc hae_fin hC hmod

private lemma ennreal_div_add_le_max {u v : ℝ≥0∞} {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (u + v) / ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) ≤
      max (u / (r₁ : ℝ≥0∞)) (v / (r₂ : ℝ≥0∞)) := by
  set r : ℝ≥0 := r₁ + r₂
  have hr : 0 < r := add_pos hr₁ hr₂
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  have hr_top : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hr₁_ne0 : (r₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr₁.ne'
  have hr₂_ne0 : (r₂ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr₂.ne'
  set m : ℝ≥0∞ := max (u / (r₁ : ℝ≥0∞)) (v / (r₂ : ℝ≥0∞))
  have hu : u ≤ (r₁ : ℝ≥0∞) * m := by
    have h1 : u / (r₁ : ℝ≥0∞) ≤ m := le_max_left _ _
    rw [ENNReal.div_le_iff hr₁_ne0 ENNReal.coe_ne_top, mul_comm] at h1
    exact h1
  have hv : v ≤ (r₂ : ℝ≥0∞) * m := by
    have h2 : v / (r₂ : ℝ≥0∞) ≤ m := le_max_right _ _
    rw [ENNReal.div_le_iff hr₂_ne0 ENNReal.coe_ne_top, mul_comm] at h2
    exact h2
  rw [ENNReal.div_le_iff hr_ne0 hr_top]
  calc u + v
      ≤ (r₁ : ℝ≥0∞) * m + (r₂ : ℝ≥0∞) * m := add_le_add hu hv
    _ = ((r₁ : ℝ≥0∞) + (r₂ : ℝ≥0∞)) * m := (add_mul _ _ _).symm
    _ = m * (r : ℝ≥0∞) := by rw [ENNReal.coe_add, mul_comm]

/-- **Quasi-triangle inequality** for generalized weak `Φ`-functions: if `φ` satisfies
`IsGenWeakPhiFunctionWith ν a φ` and `x ↦ ‖f x‖ₑ`, `x ↦ ‖g x‖ₑ` are `ν`-almost-everywhere
measurable, then
`musielakNorm ν φ (f + g) ≤ 2 * (a : ℝ≥0∞) * (musielakNorm ν φ f + musielakNorm ν φ g)`. -/
theorem musielakNorm_add_le {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F] {ν : Measure α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenWeakPhiFunctionWith ν a φ) {f g : α → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) ν) :
    musielakNorm ν φ (f + g) ≤
      2 * (a : ℝ≥0∞) * (musielakNorm ν φ f + musielakNorm ν φ g) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le hφ.2.1
  have h2a_ne0 : 2 * (a : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 ha_pos.ne')
  rcases eq_top_or_lt_top (musielakNorm ν φ f) with hft | hft
  · rw [hft, top_add, ENNReal.mul_top h2a_ne0]
    exact le_top
  rcases eq_top_or_lt_top (musielakNorm ν φ g) with hgt | hgt
  · rw [hgt, add_top, ENNReal.mul_top h2a_ne0]
    exact le_top
  have hmono : ∀ᵐ x ∂ν, Monotone (φ x) := hφ.1.1.mono fun _ hx ↦ hx.monotone
  have hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0 := hφ.1.1.mono fun _ hx ↦ hx.map_zero
  suffices hstep : ∀ (r₁ r₂ : ℝ≥0),
      musielakNorm ν φ f < (r₁ : ℝ≥0∞) → musielakNorm ν φ g < (r₂ : ℝ≥0∞) →
      musielakNorm ν φ (f + g) ≤ 2 * (a : ℝ≥0∞) * ((r₁ : ℝ≥0∞) + (r₂ : ℝ≥0∞)) by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set δ : ℝ≥0 := ε / (4 * a)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hδ_pos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) := ENNReal.coe_pos.2 hδ
    obtain ⟨u₁, hfu₁, hu₁_lt⟩ := exists_between (ENNReal.lt_add_right hft.ne hδ_pos.ne')
    obtain ⟨u₂, hgu₂, hu₂_lt⟩ := exists_between (ENNReal.lt_add_right hgt.ne hδ_pos.ne')
    have hu₁_top : u₁ < ∞ := hu₁_lt.trans (ENNReal.add_lt_top.2 ⟨hft, ENNReal.coe_lt_top⟩)
    have hu₂_top : u₂ < ∞ := hu₂_lt.trans (ENNReal.add_lt_top.2 ⟨hgt, ENNReal.coe_lt_top⟩)
    lift u₁ to ℝ≥0 using hu₁_top.ne with r₁
    lift u₂ to ℝ≥0 using hu₂_top.ne with r₂
    have h2aδ : 2 * (a : ℝ≥0∞) * ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) = (ε : ℝ≥0∞) := by
      have hnn : 2 * a * (δ + δ) = ε := by
        dsimp [δ]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        field_simp [ha_ne]
        ring
      calc 2 * (a : ℝ≥0∞) * ((δ : ℝ≥0∞) + (δ : ℝ≥0∞))
          = ((2 * a * (δ + δ) : ℝ≥0) : ℝ≥0∞) := by
            simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat]
        _ = (ε : ℝ≥0∞) := by rw [hnn]
    calc musielakNorm ν φ (f + g)
        ≤ 2 * (a : ℝ≥0∞) * ((r₁ : ℝ≥0∞) + (r₂ : ℝ≥0∞)) := hstep r₁ r₂ hfu₁ hgu₂
      _ ≤ 2 * (a : ℝ≥0∞) *
            ((musielakNorm ν φ f + (δ : ℝ≥0∞)) + (musielakNorm ν φ g + (δ : ℝ≥0∞))) :=
          mul_le_mul_of_nonneg_left (add_le_add hu₁_lt.le hu₂_lt.le) zero_le
      _ = 2 * (a : ℝ≥0∞) *
            ((musielakNorm ν φ f + musielakNorm ν φ g) + ((δ : ℝ≥0∞) + (δ : ℝ≥0∞))) := by
          congr 1; ac_rfl
      _ = 2 * (a : ℝ≥0∞) * (musielakNorm ν φ f + musielakNorm ν φ g) +
            2 * (a : ℝ≥0∞) * ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) := by
          rw [mul_add]
      _ = 2 * (a : ℝ≥0∞) * (musielakNorm ν φ f + musielakNorm ν φ g) + (ε : ℝ≥0∞) := by
          rw [h2aδ]
  intro r₁ r₂ hfr₁ hgr₂
  obtain ⟨hr₁, hmod₁⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono hfr₁
  obtain ⟨hr₂, hmod₂⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono hgr₂
  have hfin₁ : ∀ᵐ x ∂ν, ‖f x‖ₑ < ∞ :=
    (ae_lt_top' (hφ.1.aemeasurable_extendGenPhi (hf.div_const _))
      (hmod₁.trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ enorm_lt_top_of_div_lt_top hr₁ (lt_top_of_extendPhi_lt_top hx)
  have hfin₂ : ∀ᵐ x ∂ν, ‖g x‖ₑ < ∞ :=
    (ae_lt_top' (hφ.1.aemeasurable_extendGenPhi (hg.div_const _))
      (hmod₂.trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ enorm_lt_top_of_div_lt_top hr₂ (lt_top_of_extendPhi_lt_top hx)
  set r : ℝ≥0 := r₁ + r₂
  have hr : 0 < r := add_pos hr₁ hr₂
  have hfin_sum : ∀ᵐ x ∂ν, ‖‖(f + g) x‖ₑ / (r : ℝ≥0∞)‖ₑ < ∞ := by
    filter_upwards [hfin₁, hfin₂] with x hfx hgx
    simp only [eNorm_eq_self]
    have hsum_top : ‖(f + g) x‖ₑ < ∞ :=
      (ESeminormedAddMonoid.eNorm_add_le (f x) (g x)).trans_lt (ENNReal.add_lt_top.2 ⟨hfx, hgx⟩)
    exact ENNReal.div_lt_top hsum_top.ne (ENNReal.coe_ne_zero.2 hr.ne')
  have hmod_sum :
      musielakModular ν φ (fun x ↦ ‖(f + g) x‖ₑ / (r : ℝ≥0∞)) ≤ 2 := by
    have hae_le : ∀ᵐ x ∂ν,
        extendGenPhi φ x (‖(f + g) x‖ₑ / (r : ℝ≥0∞)) ≤
          extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            extendGenPhi φ x (‖g x‖ₑ / (r₂ : ℝ≥0∞)) := by
      filter_upwards [hmono] with x hx
      have harg : ‖(f + g) x‖ₑ / (r : ℝ≥0∞) ≤
          max (‖f x‖ₑ / (r₁ : ℝ≥0∞)) (‖g x‖ₑ / (r₂ : ℝ≥0∞)) := by
        calc ‖(f + g) x‖ₑ / (r : ℝ≥0∞)
            ≤ (‖f x‖ₑ + ‖g x‖ₑ) / (r : ℝ≥0∞) :=
              ENNReal.div_le_div_right (ESeminormedAddMonoid.eNorm_add_le (f x) (g x)) _
          _ ≤ max (‖f x‖ₑ / (r₁ : ℝ≥0∞)) (‖g x‖ₑ / (r₂ : ℝ≥0∞)) :=
              ennreal_div_add_le_max hr₁ hr₂
      calc extendGenPhi φ x (‖(f + g) x‖ₑ / (r : ℝ≥0∞))
          ≤ extendGenPhi φ x (max (‖f x‖ₑ / (r₁ : ℝ≥0∞)) (‖g x‖ₑ / (r₂ : ℝ≥0∞))) :=
            Monotone.extendGenPhi hx harg
        _ = max (extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)))
              (extendGenPhi φ x (‖g x‖ₑ / (r₂ : ℝ≥0∞))) :=
            (Monotone.extendGenPhi hx).map_max
        _ ≤ extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
              extendGenPhi φ x (‖g x‖ₑ / (r₂ : ℝ≥0∞)) :=
            max_le_add_of_nonneg zero_le zero_le
    have hm₁ : AEMeasurable (fun x ↦ extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞))) ν :=
      hφ.1.aemeasurable_extendGenPhi (hf.div_const _)
    calc musielakModular ν φ (fun x ↦ ‖(f + g) x‖ₑ / (r : ℝ≥0∞))
        ≤ ∫⁻ x, (extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            extendGenPhi φ x (‖g x‖ₑ / (r₂ : ℝ≥0∞))) ∂ν := lintegral_mono_ae hae_le
      _ = musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            musielakModular ν φ (fun x ↦ ‖g x‖ₑ / (r₂ : ℝ≥0∞)) := by
          rw [lintegral_add_left' hm₁]
          simp only [musielakModular_def, eNorm_eq_self]
      _ ≤ 1 + 1 := add_le_add hmod₁ hmod₂
      _ = 2 := one_add_one_eq_two
  have hscaled :=
    musielakNorm_le_mul_of_musielakModular_le_of_ae_lt_top hφ0 hφ.2 hfin_sum one_le_two hmod_sum
  have hnorm_div :
      musielakNorm ν φ (fun x ↦ ‖(f + g) x‖ₑ / (r : ℝ≥0∞)) =
        (r : ℝ≥0∞)⁻¹ * musielakNorm ν φ (f + g) := by
    have hcongr : musielakNorm ν φ (fun x ↦ ‖(f + g) x‖ₑ / (r : ℝ≥0∞)) =
        musielakNorm ν φ (fun x ↦ ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖(f + g) x‖ₑ) :=
      musielakNorm_congr_ae (Eventually.of_forall fun x ↦ by
        simp [div_eq_mul_inv, mul_comm, ENNReal.coe_inv hr.ne'])
    rw [hcongr, musielakNorm_nnreal_mul_enorm_of_pos ν φ (f + g) (inv_pos.2 hr),
      ENNReal.coe_inv hr.ne']
  rw [hnorm_div, ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hr.ne') ENNReal.coe_ne_top]
    at hscaled
  refine hscaled.trans_eq ?_
  rw [ENNReal.coe_add]
  ring

/-- Existential **quasi-triangle inequality** for generalized weak `Φ`-functions. -/
theorem IsGenWeakPhiFunction.exists_musielakNorm_add_le {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ESeminormedAddMonoid F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenWeakPhiFunction ν φ) :
    ∃ a : ℝ≥0, 1 ≤ a ∧ ∀ {f g : α → F},
      AEMeasurable (fun x ↦ ‖f x‖ₑ) ν → AEMeasurable (fun x ↦ ‖g x‖ₑ) ν →
      musielakNorm ν φ (f + g) ≤ 2 * (a : ℝ≥0∞) * (musielakNorm ν φ f + musielakNorm ν φ g) :=
  let ⟨a, ha⟩ := hφ
  ⟨a, ha.2.1, fun hf hg ↦ musielakNorm_add_le ha hf hg⟩

/-- **Sharp triangle inequality** for generalized convex `Φ`-functions: if `φ` is a generalized
convex `Φ`-function on `(α, ν)` and `x ↦ ‖f x‖ₑ`, `x ↦ ‖g x‖ₑ` are `ν`-almost-everywhere
measurable, then `musielakNorm ν φ (f + g) ≤ musielakNorm ν φ f + musielakNorm ν φ g`. -/
theorem IsGenConvexPhiFunction.musielakNorm_add_le {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ESeminormedAddMonoid F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenConvexPhiFunction ν φ) {f g : α → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) ν) :
    musielakNorm ν φ (f + g) ≤ musielakNorm ν φ f + musielakNorm ν φ g := by
  rcases eq_top_or_lt_top (musielakNorm ν φ f) with hft | hft
  · rw [hft, top_add]; exact le_top
  rcases eq_top_or_lt_top (musielakNorm ν φ g) with hgt | hgt
  · rw [hgt, add_top]; exact le_top
  have hmono : ∀ᵐ x ∂ν, Monotone (φ x) := hφ.1.isGenPhiPrefunction.1.mono fun _ hx ↦ hx.monotone
  suffices hstep : ∀ (r₁ r₂ : ℝ≥0),
      musielakNorm ν φ f < (r₁ : ℝ≥0∞) → musielakNorm ν φ g < (r₂ : ℝ≥0∞) →
      musielakNorm ν φ (f + g) ≤ (r₁ : ℝ≥0∞) + (r₂ : ℝ≥0∞) by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_pos.2 (half_pos hε)
    obtain ⟨u₁, hfu₁, hu₁_lt⟩ := exists_between (ENNReal.lt_add_right hft.ne hε2.ne')
    obtain ⟨u₂, hgu₂, hu₂_lt⟩ := exists_between (ENNReal.lt_add_right hgt.ne hε2.ne')
    have hu₁_top : u₁ < ∞ := hu₁_lt.trans (ENNReal.add_lt_top.2 ⟨hft, ENNReal.coe_lt_top⟩)
    have hu₂_top : u₂ < ∞ := hu₂_lt.trans (ENNReal.add_lt_top.2 ⟨hgt, ENNReal.coe_lt_top⟩)
    lift u₁ to ℝ≥0 using hu₁_top.ne with r₁
    lift u₂ to ℝ≥0 using hu₂_top.ne with r₂
    refine (hstep r₁ r₂ hfu₁ hgu₂).trans ?_
    calc (r₁ : ℝ≥0∞) + (r₂ : ℝ≥0∞)
        ≤ (musielakNorm ν φ f + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) +
            (musielakNorm ν φ g + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) :=
          add_le_add hu₁_lt.le hu₂_lt.le
      _ = musielakNorm ν φ f + musielakNorm ν φ g + (((ε / 2 + ε / 2 : ℝ≥0) : ℝ≥0∞)) := by
          rw [ENNReal.coe_add]; ac_rfl
      _ = musielakNorm ν φ f + musielakNorm ν φ g + (ε : ℝ≥0∞) := by
          rw [add_halves]
  intro r₁ r₂ hfr₁ hgr₂
  obtain ⟨hr₁, hmod₁⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono hfr₁
  obtain ⟨hr₂, hmod₂⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono hgr₂
  have hfin₁ : ∀ᵐ x ∂ν, ‖f x‖ₑ < ∞ :=
    (ae_lt_top' (hφ.1.isGenPhiPrefunction.aemeasurable_extendGenPhi (hf.div_const _))
      (hmod₁.trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ enorm_lt_top_of_div_lt_top hr₁ (lt_top_of_extendPhi_lt_top hx)
  have hfin₂ : ∀ᵐ x ∂ν, ‖g x‖ₑ < ∞ :=
    (ae_lt_top' (hφ.1.isGenPhiPrefunction.aemeasurable_extendGenPhi (hg.div_const _))
      (hmod₂.trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ enorm_lt_top_of_div_lt_top hr₂ (lt_top_of_extendPhi_lt_top hx)
  set r : ℝ≥0 := r₁ + r₂
  have hr : 0 < r := add_pos hr₁ hr₂
  set θ₁ : ℝ≥0 := r₁ / r
  set θ₂ : ℝ≥0 := r₂ / r
  have hθ : θ₁ + θ₂ = 1 := by
    dsimp [θ₁, θ₂]
    rw [← add_div]
    exact div_self hr.ne'
  have hae_conv : ∀ᵐ x ∂ν,
      extendGenPhi φ x (‖(f + g) x‖ₑ / (r : ℝ≥0∞)) ≤
        (θ₁ : ℝ≥0∞) * extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
          (θ₂ : ℝ≥0∞) * extendGenPhi φ x (‖g x‖ₑ / (r₂ : ℝ≥0∞)) := by
    filter_upwards [hφ.ae_isConvexPhiFunction, hfin₁, hfin₂] with x hxconv hfx hgx
    lift ‖f x‖ₑ to ℝ≥0 using hfx.ne with tf htf
    lift ‖g x‖ₑ to ℝ≥0 using hgx.ne with tg htg
    let u₁ : ℝ≥0 := tf / r₁
    let u₂ : ℝ≥0 := tg / r₂
    have hcomb : θ₁ * u₁ + θ₂ * u₂ = (tf + tg) / r := by
      dsimp [θ₁, θ₂, u₁, u₂, r]
      have h1 : (r₁ / (r₁ + r₂)) * (tf / r₁) = tf / (r₁ + r₂) := by
        rw [mul_comm, div_mul_div_cancel₀ hr₁.ne']
      have h2 : (r₂ / (r₁ + r₂)) * (tg / r₂) = tg / (r₁ + r₂) := by
        rw [mul_comm, div_mul_div_cancel₀ hr₂.ne']
      rw [h1, h2, ← add_div]
    have harg : ‖(f + g) x‖ₑ / (r : ℝ≥0∞) ≤ ((θ₁ * u₁ + θ₂ * u₂ : ℝ≥0) : ℝ≥0∞) := by
      rw [hcomb, ENNReal.coe_div hr.ne', ENNReal.coe_add tf tg, ENNReal.coe_add r₁ r₂, htf, htg]
      exact ENNReal.div_le_div_right (ESeminormedAddMonoid.eNorm_add_le (f x) (g x)) _
    have hu₁_eq : (tf : ℝ≥0∞) / (r₁ : ℝ≥0∞) = (u₁ : ℝ≥0∞) := (ENNReal.coe_div hr₁.ne').symm
    have hu₂_eq : (tg : ℝ≥0∞) / (r₂ : ℝ≥0∞) = (u₂ : ℝ≥0∞) := (ENNReal.coe_div hr₂.ne').symm
    calc extendGenPhi φ x (‖(f + g) x‖ₑ / (r : ℝ≥0∞))
        ≤ extendGenPhi φ x ((θ₁ * u₁ + θ₂ * u₂ : ℝ≥0) : ℝ≥0∞) :=
          Monotone.extendGenPhi hxconv.1.isPhiPrefunction.monotone harg
      _ = φ x (θ₁ * u₁ + θ₂ * u₂) := extendGenPhi_coe φ x _
      _ ≤ (θ₁ : ℝ≥0∞) * φ x u₁ + (θ₂ : ℝ≥0∞) * φ x u₂ := hxconv.convex_le hθ
      _ = (θ₁ : ℝ≥0∞) * extendGenPhi φ x ((tf : ℝ≥0∞) / (r₁ : ℝ≥0∞)) +
            (θ₂ : ℝ≥0∞) * extendGenPhi φ x ((tg : ℝ≥0∞) / (r₂ : ℝ≥0∞)) := by
          rw [hu₁_eq, hu₂_eq, extendGenPhi_coe, extendGenPhi_coe]
  have hm₁ : AEMeasurable (fun x ↦ extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞))) ν :=
    hφ.1.isGenPhiPrefunction.aemeasurable_extendGenPhi (hf.div_const _)
  have hmod_r : musielakModular ν φ (fun x ↦ ‖(f + g) x‖ₑ / (r : ℝ≥0∞)) ≤ 1 := by
    calc musielakModular ν φ (fun x ↦ ‖(f + g) x‖ₑ / (r : ℝ≥0∞))
        ≤ ∫⁻ x, ((θ₁ : ℝ≥0∞) * extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            (θ₂ : ℝ≥0∞) * extendGenPhi φ x (‖g x‖ₑ / (r₂ : ℝ≥0∞))) ∂ν :=
          lintegral_mono_ae hae_conv
      _ = (θ₁ : ℝ≥0∞) * musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            (θ₂ : ℝ≥0∞) * musielakModular ν φ (fun x ↦ ‖g x‖ₑ / (r₂ : ℝ≥0∞)) := by
          rw [lintegral_add_left' (hm₁.const_mul _),
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          simp only [musielakModular_def, eNorm_eq_self]
      _ ≤ (θ₁ : ℝ≥0∞) * 1 + (θ₂ : ℝ≥0∞) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hmod₁ zero_le)
            (mul_le_mul_of_nonneg_left hmod₂ zero_le)
      _ = ((θ₁ + θ₂ : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.coe_add]
      _ = 1 := by rw [hθ, ENNReal.coe_one]
  exact (musielakNorm_le_coe_of_musielakModular_le hr hmod_r).trans_eq (ENNReal.coe_add r₁ r₂)

/-- Finite modular together with `ν`-almost-everywhere strong measurability yields
`MemMusielakOrlicz` under `(aInc)_1`. -/
theorem MemMusielakOrlicz.of_musielakModular_lt_top {α F : Type*} [MeasurableSpace α]
    [TopologicalSpace F] [ContinuousENorm F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {a : ℝ≥0}
    (hφ : IsGenPhiPrefunction ν φ) (hainc : HasAlmostIncQuotientOnWith ν 1 a φ)
    {f : α → F} (hfsm : AEStronglyMeasurable f ν) (hmod : musielakModular ν φ f < ∞) :
    MemMusielakOrlicz ν φ f := by
  have hle : musielakNorm ν φ f ≤ (a : ℝ≥0∞) * max 1 (musielakModular ν φ f) :=
    musielakNorm_le_mul_of_musielakModular_le hφ hainc hfsm.eNorm (le_max_left 1 _)
      (le_max_right 1 _)
  have hfin : (a : ℝ≥0∞) * max 1 (musielakModular ν φ f) < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (max_lt ENNReal.one_lt_top hmod)
  exact ⟨hfsm, hle.trans_lt hfin⟩

/-- The zero function belongs to `MemMusielakOrlicz ν φ` when `φ x 0 = 0` holds `ν`-almost
everywhere. -/
theorem MemMusielakOrlicz.zero {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F] (ν : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞)
    (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) :
    MemMusielakOrlicz ν φ (0 : α → F) := by
  refine ⟨aestronglyMeasurable_zero, ?_⟩
  rw [musielakNorm_zero' ν φ hφ0]
  exact ENNReal.zero_lt_top

/-- Closure of `MemMusielakOrlicz ν φ` under addition for generalized weak `Φ`-functions. -/
theorem MemMusielakOrlicz.add {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F] [ContinuousAdd F] {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenWeakPhiFunction ν φ) {f g : α → F}
    (hf : MemMusielakOrlicz ν φ f) (hg : MemMusielakOrlicz ν φ g) :
    MemMusielakOrlicz ν φ (f + g) := by
  obtain ⟨a, ha⟩ := hφ
  refine ⟨hf.1.add hg.1, ?_⟩
  have hadd := musielakNorm_add_le ha hf.aemeasurable_enorm hg.aemeasurable_enorm
  have hfin : 2 * (a : ℝ≥0∞) * (musielakNorm ν φ f + musielakNorm ν φ g) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top)
      (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)
  exact hadd.trans_lt hfin

/-- Closure of `MemMusielakOrlicz ν φ` under negation. -/
theorem MemMusielakOrlicz.neg {α F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F} (hf : MemMusielakOrlicz ν φ f) :
    MemMusielakOrlicz ν φ (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  rw [musielakNorm_congr_ae (f := -f) (g := f) (Eventually.of_forall fun _ ↦ by simp)]
  exact hf.2

/-- Closure of `MemMusielakOrlicz ν φ` under subtraction for generalized weak `Φ`-functions. -/
theorem MemMusielakOrlicz.sub {α F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenWeakPhiFunction ν φ) {f g : α → F}
    (hf : MemMusielakOrlicz ν φ f) (hg : MemMusielakOrlicz ν φ g) :
    MemMusielakOrlicz ν φ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hφ hg.neg

/-- Closure of `MemMusielakOrlicz ν φ` under scalar multiplication over a normed division ring
when `φ x 0 = 0` holds `ν`-almost everywhere. -/
theorem MemMusielakOrlicz.const_smul {α 𝕜 F : Type*} [MeasurableSpace α]
    [NormedDivisionRing 𝕜] [TopologicalSpace F] [ENorm F] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] [ContinuousConstSMul 𝕜 F] {ν : Measure α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ0 : ∀ᵐ x ∂ν, φ x 0 = 0) (c : 𝕜) {f : α → F}
    (hf : MemMusielakOrlicz ν φ f) :
    MemMusielakOrlicz ν φ (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  rw [musielakNorm_smul ν φ hφ0 c f]
  exact ENNReal.mul_lt_top eNorm_lt_top hf.2

end ModularToNormAndTriangle

section UnitBall

/-- **Open unit ball implication**: if `φ x` is `ν`-almost-everywhere monotone and
`musielakNorm ν φ f < 1`, then `musielakModular ν φ f ≤ 1`. -/
theorem musielakModular_le_one_of_musielakNorm_lt_one {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hmono : ∀ᵐ x ∂ν, Monotone (φ x)) (hn : musielakNorm ν φ f < 1) :
    musielakModular ν φ f ≤ 1 := by
  obtain ⟨r, hr_pos, hr_lt, hmod⟩ := musielakNorm_lt_iff.1 hn
  have hr_le : (r : ℝ≥0∞) ≤ 1 := hr_lt.le
  refine (musielakModular_mono_ae hmono ?_).trans hmod
  refine Eventually.of_forall fun x ↦ ?_
  simp only [eNorm_eq_self]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hr_pos.ne'))
    (Or.inl ENNReal.coe_ne_top)).2 (mul_le_of_le_one_right zero_le hr_le)

/-- **Closed unit ball implication**: if `musielakModular ν φ f ≤ 1`, then
`musielakNorm ν φ f ≤ 1`. -/
theorem musielakNorm_le_one_of_musielakModular_le_one {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hmod : musielakModular ν φ f ≤ 1) :
    musielakNorm ν φ f ≤ 1 := by
  have hmod1 : musielakModular ν φ (fun x ↦ ‖f x‖ₑ / ((1 : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
    simpa [musielakModular_def] using hmod
  simpa using musielakNorm_le_coe_of_musielakModular_le zero_lt_one hmod1

/-- **Unit ball property**: under `ν`-almost-everywhere monotonicity, left-continuity, and
composition measurability of `φ`, for any `f` with `ν`-almost-everywhere measurable `x ↦ ‖f x‖ₑ`,
`musielakNorm ν φ f ≤ 1` holds if and only if `musielakModular ν φ f ≤ 1`. -/
theorem musielakNorm_le_one_iff_musielakModular_le_one {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → F}
    (hmono : ∀ᵐ x ∂ν, Monotone (φ x))
    (hlc : ∀ᵐ x ∂ν, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t)
    (hmeas : ∀ g : α → ℝ≥0, AEMeasurable g ν → AEMeasurable (fun x ↦ φ x (g x)) ν)
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) :
    musielakNorm ν φ f ≤ 1 ↔ musielakModular ν φ f ≤ 1 := by
  refine ⟨fun hn ↦ ?_, musielakNorm_le_one_of_musielakModular_le_one⟩
  let r : ℕ → ℝ≥0 := fun k ↦ 1 + ((k + 1 : ℕ) : ℝ≥0)⁻¹
  have hr_gt1 : ∀ k : ℕ, 1 < r k := fun k ↦ lt_add_of_pos_right 1 (by positivity)
  have hr_anti : Antitone r := by
    intro i j hij
    dsimp [r]
    gcongr
  have hmod_k : ∀ k : ℕ, musielakModular ν φ (fun x ↦ ‖f x‖ₑ / (r k : ℝ≥0∞)) ≤ 1 := by
    intro k
    have hlt : musielakNorm ν φ f < (r k : ℝ≥0∞) :=
      hn.trans_lt (ENNReal.one_lt_coe_iff.2 (hr_gt1 k))
    exact (musielakModular_div_le_one_of_musielakNorm_lt hmono hlt).2
  let g : ℕ → α → ℝ≥0∞ := fun k x ↦ extendGenPhi φ x (‖f x‖ₑ / (r k : ℝ≥0∞))
  have hg_meas : ∀ k : ℕ, AEMeasurable (g k) ν := fun k ↦
    aemeasurable_extendGenPhi_of_comp hmeas (hf.div_const _)
  have hae_fin : ∀ᵐ x ∂ν, ‖f x‖ₑ < ∞ :=
    (ae_lt_top' (hg_meas 0) ((hmod_k 0).trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ enorm_lt_top_of_div_lt_top (zero_lt_one.trans (hr_gt1 0))
        (lt_top_of_extendPhi_lt_top hx)
  have hg_mono : ∀ᵐ x ∂ν, Monotone (fun k ↦ g k x) := by
    filter_upwards [hmono] with x hx i j hij
    exact Monotone.extendGenPhi hx (ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 (hr_anti hij)) _)
  have hg_tendsto : ∀ᵐ x ∂ν, Tendsto (fun k ↦ g k x) atTop (𝓝 (extendGenPhi φ x ‖f x‖ₑ)) := by
    filter_upwards [hlc, hae_fin] with x hxlc hfx
    lift ‖f x‖ₑ to ℝ≥0 using hfx.ne with t htf
    have hr_tendsto : Tendsto r atTop (𝓝 (1 : ℝ≥0)) := by
      have hinv : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ≥0))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [r] using tendsto_const_nhds.add hinv
    have hdiv_tendsto : Tendsto (fun k : ℕ ↦ t / r k) atTop (𝓝 t) := by
      convert Filter.Tendsto.div (tendsto_const_nhds (f := atTop) (x := t)) hr_tendsto
        one_ne_zero
      exact (div_one t).symm
    have hdiv_le : ∀ k : ℕ, t / r k ≤ t := fun k ↦
      div_le_self t.coe_nonneg (hr_gt1 k).le
    have hwithin : Tendsto (fun k : ℕ ↦ t / r k) atTop (𝓝[Iic t] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_tendsto
        (Eventually.of_forall hdiv_le)
    have hcomp := (hxlc t).tendsto.comp hwithin
    refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp [g, Function.comp_apply]
    rw [← htf, ← ENNReal.coe_div (zero_lt_one.trans (hr_gt1 k)).ne', extendPhi_coe]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_tendsto
  refine le_of_tendsto' hlim fun k ↦ ?_
  simpa [g, musielakModular_def] using hmod_k k

/-- **Unit ball property for generalized convex `Φ`-functions**: if `φ` is a generalized convex
`Φ`-function on `(α, ν)` and `x ↦ ‖f x‖ₑ` is `ν`-almost-everywhere measurable, then
`musielakNorm ν φ f ≤ 1` if and only if `musielakModular ν φ f ≤ 1`. -/
theorem IsGenConvexPhiFunction.musielakNorm_le_one_iff_musielakModular_le_one
    {α F : Type*} [MeasurableSpace α] [ENorm F]
    {ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenConvexPhiFunction ν φ)
    {f : α → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) :
    musielakNorm ν φ f ≤ 1 ↔ musielakModular ν φ f ≤ 1 :=
  PaperLib.MeasureTheory.musielakNorm_le_one_iff_musielakModular_le_one
    (hφ.1.isGenPhiPrefunction.1.mono fun _ hx ↦ hx.monotone)
    (hφ.ae_isConvexPhiFunction.mono fun _ hx ↦ hx.continuousWithinAt_Iic)
    hφ.1.isGenPhiPrefunction.2
    hf

end UnitBall

section Witnesses

/-- For `1 ≤ p`, the power profile `t ↦ (t : ℝ≥0∞) ^ p` is a convex `Φ`-function. -/
theorem isConvexPhiFunction_rpow {p : ℝ} (hp : 1 ≤ p) :
    IsConvexPhiFunction (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcont_nn : Continuous (fun t : ℝ≥0 ↦ t ^ p) := NNReal.continuous_rpow_const hp_pos.le
  have hcont : Continuous (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) := by
    have heq : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) = fun t : ℝ≥0 ↦ ((t ^ p : ℝ≥0) : ℝ≥0∞) := by
      ext t
      exact (ENNReal.coe_rpow_of_nonneg t hp_pos.le).symm
    rw [heq]
    exact ENNReal.continuous_coe.comp hcont_nn
  have hmono : Monotone (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) := fun _ _ hst ↦
    ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hst) hp_pos.le
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) ^ p = 0 := by simp [ENNReal.zero_rpow_of_pos hp_pos]
  have hlim0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hc := hcont.tendsto 0
    rw [h0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hlimTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) atTop (𝓝 ∞) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    filter_upwards [eventually_gt_atTop ((M + 1) ^ p⁻¹)] with t ht
    have hlt : ((M + 1 : ℝ≥0) : ℝ≥0∞) < (t : ℝ≥0∞) ^ p := by
      have hr : M + 1 < t ^ p := by
        calc M + 1 = ((M + 1) ^ p⁻¹) ^ p :=
              (NNReal.rpow_inv_rpow hp_pos.ne' (M + 1)).symm
          _ < t ^ p := NNReal.rpow_lt_rpow ht hp_pos
      rw [← ENNReal.coe_rpow_of_nonneg t hp_pos.le]
      exact ENNReal.coe_lt_coe.2 hr
    exact (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right M zero_lt_one)).trans hlt
  have hconv : ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) ^ p ≤
        (t₁ : ℝ≥0∞) * (a : ℝ≥0∞) ^ p + (t₂ : ℝ≥0∞) * (b : ℝ≥0∞) ^ p := by
    intro a b t₁ t₂ ht
    have hconv_real := (convexOn_rpow hp).2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
      t₁.coe_nonneg t₂.coe_nonneg (congrArg NNReal.toReal ht)
    simp only [smul_eq_mul] at hconv_real
    have hnn : (t₁ * a + t₂ * b) ^ p ≤ t₁ * a ^ p + t₂ * b ^ p := by
      exact_mod_cast hconv_real
    rw [← ENNReal.coe_rpow_of_nonneg _ hp_pos.le,
      ← ENNReal.coe_rpow_of_nonneg a hp_pos.le,
      ← ENNReal.coe_rpow_of_nonneg b hp_pos.le,
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.2 hnn
  have hinc : HasIncQuotient 1 (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) :=
    hasIncQuotient_one_of_convex_of_map_zero h0 hconv
  refine ⟨⟨1, ⟨hmono, h0, hlim0, hlimTop⟩, hinc.hasAlmostIncQuotientWith⟩, ?_, hconv⟩
  exact fun t ↦ (hcont.tendsto t).mono_left nhdsWithin_le_nhds

/-- For `1 ≤ p`, the spatially constant profile `x t ↦ (t : ℝ≥0∞) ^ p` is a generalized convex
`Φ`-function on `(α, ν)`. -/
theorem isGenConvexPhiFunction_rpow {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p : ℝ} (hp : 1 ≤ p) :
    IsGenConvexPhiFunction ν (fun _ (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p) :=
  (isConvexPhiFunction_rpow hp).isGenConvexPhiFunction ν

/-- For `0 < p`, the Musielak–Orlicz modular for `φ x t = (t : ℝ≥0∞) ^ p` equals
`∫⁻ x, ‖f x‖ₑ ^ p ∂ν`. -/
theorem musielakModular_rpow {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) {p : ℝ} (hp : 0 < p) (f : α → F) :
    musielakModular ν (fun _ (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p) f = ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  rw [musielakModular_def]
  refine lintegral_congr fun x ↦ ?_
  rcases eq_top_or_lt_top ‖f x‖ₑ with htop | hlt
  · simp [htop, hp]
  · lift ‖f x‖ₑ to ℝ≥0 using hlt.ne with t
    simp

/-- **Classical `L^p` recovery**: for `0 < p`, the Luxemburg gauge for `φ x t = (t : ℝ≥0∞) ^ p`
recovers `(∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p)` (and hence `eLpNorm' f p ν`). -/
theorem musielakNorm_rpow {α F : Type*} [MeasurableSpace α] [ENorm F]
    (ν : Measure α) {p : ℝ} (hp : 0 < p) (f : α → F) :
    musielakNorm ν (fun _ (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p) f =
      (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) := by
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ p ∂ν
  have h1p_pos : 0 < 1 / p := one_div_pos.2 hp
  have hmod_iff : ∀ r : ℝ≥0, 0 < r →
      (musielakModular ν (fun _ (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p) (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1 ↔
        I ^ (1 / p) ≤ (r : ℝ≥0∞)) := by
    intro r hr
    have hrp_ne0 : (r : ℝ≥0∞) ^ p ≠ 0 := by
      rw [← ENNReal.coe_rpow_of_nonneg r hp.le]
      exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos hr).ne'
    have hrp_top : (r : ℝ≥0∞) ^ p ≠ ∞ := by
      rw [← ENNReal.coe_rpow_of_nonneg r hp.le]
      exact ENNReal.coe_ne_top
    have hmod_eq :
        musielakModular ν (fun _ (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p) (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) =
          ((r : ℝ≥0∞) ^ p)⁻¹ * I := by
      rw [musielakModular_rpow ν hp]
      simp only [eNorm_eq_self]
      have hdiv_pow : ∀ x : α, (‖f x‖ₑ / (r : ℝ≥0∞)) ^ p = ((r : ℝ≥0∞) ^ p)⁻¹ * ‖f x‖ₑ ^ p := by
        intro x
        rw [ENNReal.div_rpow_of_nonneg _ _ hp.le, div_eq_mul_inv, mul_comm]
      simp_rw [hdiv_pow]
      exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hrp_ne0)
    rw [hmod_eq, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff hrp_ne0 hrp_top, one_mul]
    refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
    · calc I ^ (1 / p)
          ≤ ((r : ℝ≥0∞) ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hI h1p_pos.le
        _ = (r : ℝ≥0∞) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    · calc I
          = (I ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
        _ ≤ (r : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow hI hp.le
  rw [musielakNorm_def]
  have hset :
      {c : ℝ≥0∞ | ∃ r : ℝ≥0, 0 < r ∧ c = (r : ℝ≥0∞) ∧
        musielakModular ν (fun _ (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p)
          (fun x ↦ ‖f x‖ₑ / (r : ℝ≥0∞)) ≤ 1} =
      {c : ℝ≥0∞ | ∃ r : ℝ≥0, 0 < r ∧ c = (r : ℝ≥0∞) ∧ I ^ (1 / p) ≤ (r : ℝ≥0∞)} := by
    ext c
    simp only [mem_ofPred_eq]
    exact exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦ hmod_iff r hr
  rw [hset]
  rcases eq_top_or_lt_top (I ^ (1 / p)) with htop | hlt
  · rw [htop]
    have hemp :
        {c : ℝ≥0∞ | ∃ r : ℝ≥0, 0 < r ∧ c = (r : ℝ≥0∞) ∧ ∞ ≤ (r : ℝ≥0∞)} = ∅ := by
      ext c
      simp
    rw [hemp, sInf_empty]
  lift I ^ (1 / p) to ℝ≥0 using hlt.ne with q
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne q 0 with rfl | hq0
    · rw [ENNReal.coe_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      exact sInf_le ⟨ε, hε, rfl, zero_le⟩
    · exact sInf_le ⟨q, pos_iff_ne_zero.2 hq0, rfl, le_rfl⟩
  · rw [le_sInf_iff]
    rintro c ⟨r, _, rfl, hqr⟩
    exact hqr

/-- Right-continuous piecewise-linear profile `ψ(t) = t` on `[0, 1)` and `ψ(t) = 2 * t` on `[1, ∞)`
demonstrating sharpness of left-continuity in the closed unit ball equivalence. -/
@[expose] def rightContStepPhi (t : ℝ≥0) : ℝ≥0∞ :=
  if t < 1 then (t : ℝ≥0∞) else 2 * (t : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.MeasureTheory.rightContStepPhi`. -/
theorem rightContStepPhi_def (t : ℝ≥0) :
    rightContStepPhi t = if t < 1 then (t : ℝ≥0∞) else 2 * (t : ℝ≥0∞) := rfl

/-- Evaluation of `rightContStepPhi` for `t < 1`. -/
@[simp] theorem rightContStepPhi_of_lt_one {t : ℝ≥0} (ht : t < 1) :
    rightContStepPhi t = (t : ℝ≥0∞) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `rightContStepPhi` for `1 ≤ t`. -/
@[simp] theorem rightContStepPhi_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    rightContStepPhi t = 2 * (t : ℝ≥0∞) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht)

/-- `rightContStepPhi` vanishes at `0`. -/
@[grind =] theorem rightContStepPhi_zero : rightContStepPhi 0 = 0 := by simp

/-- `rightContStepPhi` is monotone on `ℝ≥0`. -/
theorem monotone_rightContStepPhi : Monotone rightContStepPhi := by
  intro s t hst
  by_cases hs : s < 1
  · by_cases ht : t < 1
    · simp [hs, ht, ENNReal.coe_le_coe.2 hst]
    · push Not at ht
      simp only [hs, ht, rightContStepPhi_of_lt_one, rightContStepPhi_of_one_le]
      calc (s : ℝ≥0∞)
          ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.2 hst
        _ = 1 * (t : ℝ≥0∞) := (one_mul _).symm
        _ ≤ 2 * (t : ℝ≥0∞) := mul_le_mul_of_nonneg_right one_le_two zero_le
  · push Not at hs
    have ht : 1 ≤ t := hs.trans hst
    simp only [hs, ht, rightContStepPhi_of_one_le]
    exact mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 hst) zero_le

/-- `rightContStepPhi` satisfies `(Inc)_1`. -/
theorem hasIncQuotient_one_rightContStepPhi : HasIncQuotient 1 rightContStepPhi := by
  intro s t hs hst
  have ht : 0 < t := hs.trans hst
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht.ne'
  simp only [ENNReal.rpow_one]
  by_cases hs1 : s < 1
  · rw [rightContStepPhi_of_lt_one hs1, ENNReal.div_self hs0 ENNReal.coe_ne_top]
    by_cases ht1 : t < 1
    · rw [rightContStepPhi_of_lt_one ht1, ENNReal.div_self ht0 ENNReal.coe_ne_top]
    · push Not at ht1
      rw [rightContStepPhi_of_one_le ht1, mul_div_assoc, ENNReal.div_self ht0 ENNReal.coe_ne_top,
        mul_one]
      exact one_le_two
  · push Not at hs1
    have ht1 : 1 ≤ t := hs1.trans hst.le
    rw [rightContStepPhi_of_one_le hs1, rightContStepPhi_of_one_le ht1,
      mul_div_assoc, mul_div_assoc, ENNReal.div_self hs0 ENNReal.coe_ne_top,
      ENNReal.div_self ht0 ENNReal.coe_ne_top]

/-- `rightContStepPhi` is a weak `Φ`-function with `(aInc)_1` constant `1`. -/
theorem isWeakPhiFunctionWith_rightContStepPhi : IsWeakPhiFunctionWith 1 rightContStepPhi := by
  refine ⟨⟨monotone_rightContStepPhi, rightContStepPhi_zero, ?_, ?_⟩,
    hasIncQuotient_one_rightContStepPhi.hasAlmostIncQuotientWith⟩
  · have hev : (fun t : ℝ≥0 ↦ rightContStepPhi t) =ᶠ[𝓝[>] 0] fun t : ℝ≥0 ↦ (t : ℝ≥0∞) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact rightContStepPhi_of_lt_one ht.2
    rw [tendsto_congr' hev]
    have hcont : Continuous (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) := ENNReal.continuous_coe
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    filter_upwards [eventually_gt_atTop (max 1 M)] with t ht
    have ht1 : 1 ≤ t := (le_max_left 1 M).trans ht.le
    have htM : (M : ℝ≥0∞) < (t : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.2 ((le_max_right 1 M).trans_lt ht)
    rw [rightContStepPhi_of_one_le ht1]
    calc (M : ℝ≥0∞)
        < (t : ℝ≥0∞) := htM
      _ = 1 * (t : ℝ≥0∞) := (one_mul _).symm
      _ ≤ 2 * (t : ℝ≥0∞) := mul_le_mul_of_nonneg_right one_le_two zero_le

/-- `rightContStepPhi` is a weak `Φ`-function (`∈ Φ_w`). -/
theorem isWeakPhiFunction_rightContStepPhi : IsWeakPhiFunction rightContStepPhi :=
  ⟨1, isWeakPhiFunctionWith_rightContStepPhi⟩

/-- `rightContStepPhi` fails left-continuity at `t = 1`. -/
theorem not_continuousWithinAt_Iic_rightContStepPhi :
    ¬ ContinuousWithinAt rightContStepPhi (Iic 1) 1 := by
  intro hcont
  let u : ℕ → ℝ≥0 := fun n ↦ 1 - ((n + 2 : ℕ) : ℝ≥0)⁻¹
  have hu_lt : ∀ n : ℕ, u n < 1 := fun n ↦
    tsub_lt_self zero_lt_one (inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos _)))
  have hu_tendsto : Tendsto u atTop (𝓝[Iic 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hu_lt n).le)
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ≥0))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa [u] using tendsto_const_nhds.sub hinv
  have hlim : Tendsto (fun n ↦ rightContStepPhi (u n)) atTop (𝓝 2) := by
    have hcomp := hcont.tendsto.comp hu_tendsto
    rwa [rightContStepPhi_of_one_le le_rfl, ENNReal.coe_one, mul_one] at hcomp
  have hle : (2 : ℝ≥0∞) ≤ 1 := by
    refine le_of_tendsto' hlim fun n ↦ ?_
    rw [rightContStepPhi_of_lt_one (hu_lt n)]
    exact ENNReal.coe_le_coe.2 (hu_lt n).le
  norm_num at hle

/-- On `([0, 1], volume)`, the constant function `1 : ℝ → ℝ` has modular `2 > 1` under
`rightContStepPhi`. -/
theorem musielakModular_rightContStepPhi_one_Icc :
    musielakModular (volume.restrict (Icc (0 : ℝ) 1)) (fun _ ↦ rightContStepPhi)
      (fun _ : ℝ ↦ (1 : ℝ)) = 2 := by
  rw [musielakModular_def]
  have hconst : ∀ x : ℝ, extendGenPhi (fun _ ↦ rightContStepPhi) x ‖(1 : ℝ)‖ₑ = 2 := by
    intro x
    have h1 : ‖(1 : ℝ)‖ₑ = ((1 : ℝ≥0) : ℝ≥0∞) := by simp
    rw [h1, extendGenPhi_coe, rightContStepPhi_of_one_le le_rfl, ENNReal.coe_one, mul_one]
  simp_rw [hconst]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- On `([0, 1], volume)`, the constant function `1 : ℝ → ℝ` has Luxemburg gauge `1` under
`rightContStepPhi` (despite having modular `2 > 1`). -/
theorem musielakNorm_rightContStepPhi_one_Icc :
    musielakNorm (volume.restrict (Icc (0 : ℝ) 1)) (fun _ ↦ rightContStepPhi)
      (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
  have hmod_eval : ∀ r : ℝ≥0, 0 < r →
      musielakModular (volume.restrict (Icc (0 : ℝ) 1)) (fun _ ↦ rightContStepPhi)
        (fun _ : ℝ ↦ ‖(1 : ℝ)‖ₑ / (r : ℝ≥0∞)) = rightContStepPhi r⁻¹ := by
    intro r hr
    rw [musielakModular_def]
    have hconst : ∀ x : ℝ,
        extendGenPhi (fun _ ↦ rightContStepPhi) x ‖‖(1 : ℝ)‖ₑ / (r : ℝ≥0∞)‖ₑ =
          rightContStepPhi r⁻¹ := by
      intro x
      simp only [eNorm_eq_self, eNorm_one, one_div, ← ENNReal.coe_inv hr.ne']
      rfl
    simp_rw [hconst]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hr_pos : 0 < 1 + ε := add_pos zero_lt_one hε
    have hrinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hε)
    have hmod_le :
        musielakModular (volume.restrict (Icc (0 : ℝ) 1)) (fun _ ↦ rightContStepPhi)
          (fun _ : ℝ ↦ ‖(1 : ℝ)‖ₑ / ((1 + ε : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
      rw [hmod_eval (1 + ε) hr_pos, rightContStepPhi_of_lt_one hrinv_lt]
      exact ENNReal.coe_le_coe.2 hrinv_lt.le
    exact (musielakNorm_le_coe_of_musielakModular_le hr_pos hmod_le).trans_eq
      (by simp [ENNReal.coe_add])
  · rw [musielakNorm_def, le_sInf_iff]
    rintro c ⟨r, hr, rfl, hmod⟩
    rw [hmod_eval r hr] at hmod
    by_contra hlt
    push Not at hlt
    have hr_le1 : r ≤ 1 := ENNReal.coe_le_coe.1 hlt.le
    have hrinv_ge1 : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.2 hr_le1
    rw [rightContStepPhi_of_one_le hrinv_ge1] at hmod
    have h2_le : (2 : ℝ≥0∞) ≤ 2 * (r⁻¹ : ℝ≥0) :=
      le_mul_of_one_le_right zero_le (ENNReal.one_le_coe_iff.2 hrinv_ge1)
    exact not_lt.2 (h2_le.trans hmod) (by norm_num)

end Witnesses

end PaperLib.MeasureTheory

