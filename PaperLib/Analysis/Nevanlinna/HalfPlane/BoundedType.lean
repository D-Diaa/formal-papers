module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedTypeIntegrability
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import PaperLib.Analysis.Nevanlinna.HalfPlane.CarlemanLogarithm
import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Projective Bounded Type, Half-Plane Conjecture, and Characteristic Bounds

This module extends `PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedTypeIntegrability` to
`OnePoint ℂ`-valued maps (`ValueDistribution.IsBoundedTypeOnOnePoint`), proves `PSL(2, ℂ)`
invariance on connected open domains, states Nevanlinna's half-plane bounded-type conjecture
(`ValueDistribution.NevanlinnaHalfPlaneBoundedTypeConjecture`) with its normalization to
`UpperHalfPlane.upperHalfPlaneSet`, and proves uniform upper bounds on `uhpCharacteristic f G r`
for `1 ≤ r` whenever `f` has bounded type on the open upper half-plane and is meromorphic near
`{z : ℂ | 0 ≤ z.im}`.

## Main declarations

* `ValueDistribution.IsBoundedTypeOnOnePoint`, `ValueDistribution.isBoundedTypeOnOnePoint_def`,
  `ValueDistribution.isBoundedTypeOnOnePoint_iff`,
  `ValueDistribution.isBoundedTypeOnOnePoint_infty`,
  `ValueDistribution.isBoundedTypeOnOnePoint_const`,
  `ValueDistribution.isBoundedTypeOnOnePoint_coe_iff`,
  `ValueDistribution.isBoundedTypeOnOnePoint_psl_smul_iff`.
* `ValueDistribution.NevanlinnaHalfPlaneBoundedTypeConjecture`,
  `ValueDistribution.nevanlinnaHalfPlaneBoundedTypeConjecture_def`,
  `ValueDistribution.nevanlinnaHalfPlaneBoundedTypeConjecture_iff_uhp`.
* `ValueDistribution.uhpCharacteristic_isBounded_of_isBoundedTypeOn`,
  `ValueDistribution.uhpCharacteristic_isBounded_of_isBoundedTypeOnOnePoint`.

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); A. A. Gol'dberg and I. V. Ostrovskii, *Value Distribution of Meromorphic
  Functions*, Chapter I, Section 5 (Property 4); A. Eremenko, A. Kulikov, M. Sodin, *When a
  meromorphic function that omits three values has a bounded type* (Question 2).
-/

public section

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open PaperLib.ValueDistribution
open scoped ComplexConjugate Interval Manifold MatrixGroups OnePoint

namespace ValueDistribution

/-! ### Section 1: Projective Bounded Type and `PSL(2, ℂ)` Invariance -/

section BoundedTypeOnOnePoint

/-- A map `F : ℂ → OnePoint ℂ` into the Riemann sphere has bounded type on `G ⊆ ℂ` if either
it equals `∞` identically on `G`, or it agrees codiscretely on `G` with `(F₁ / F₂ : OnePoint ℂ)`
for bounded holomorphic functions `F₁, F₂` on `G` with `F₂` not locally identically zero. -/
def IsBoundedTypeOnOnePoint (F : ℂ → OnePoint ℂ) (G : Set ℂ) : Prop :=
  (∀ z ∈ G, F z = ∞) ∨
    ∃ F₁ F₂ : ℂ → ℂ,
      DifferentiableOn ℂ F₁ G ∧ DifferentiableOn ℂ F₂ G ∧
      BddAbove ((fun z ↦ ‖F₁ z‖) '' G) ∧ BddAbove ((fun z ↦ ‖F₂ z‖) '' G) ∧
      (∀ z ∈ G, ∃ᶠ w in 𝓝[G] z, F₂ w ≠ 0) ∧
      F =ᶠ[codiscreteWithin G] fun z ↦ ((F₁ z / F₂ z : ℂ) : OnePoint ℂ)

/-- Definitional formula for `ValueDistribution.IsBoundedTypeOnOnePoint`. -/
theorem isBoundedTypeOnOnePoint_def (F : ℂ → OnePoint ℂ) (G : Set ℂ) :
    IsBoundedTypeOnOnePoint F G ↔
      (∀ z ∈ G, F z = ∞) ∨
        ∃ F₁ F₂ : ℂ → ℂ,
          DifferentiableOn ℂ F₁ G ∧ DifferentiableOn ℂ F₂ G ∧
          BddAbove ((fun z ↦ ‖F₁ z‖) '' G) ∧ BddAbove ((fun z ↦ ‖F₂ z‖) '' G) ∧
          (∀ z ∈ G, ∃ᶠ w in 𝓝[G] z, F₂ w ≠ 0) ∧
          F =ᶠ[codiscreteWithin G] fun z ↦ ((F₁ z / F₂ z : ℂ) : OnePoint ℂ) := Iff.rfl

/-- Simplifier characterization of `ValueDistribution.IsBoundedTypeOnOnePoint`. -/
@[simp]
theorem isBoundedTypeOnOnePoint_iff (F : ℂ → OnePoint ℂ) (G : Set ℂ) :
    IsBoundedTypeOnOnePoint F G ↔
      (∀ z ∈ G, F z = ∞) ∨
        ∃ F₁ F₂ : ℂ → ℂ,
          DifferentiableOn ℂ F₁ G ∧ DifferentiableOn ℂ F₂ G ∧
          BddAbove ((fun z ↦ ‖F₁ z‖) '' G) ∧ BddAbove ((fun z ↦ ‖F₂ z‖) '' G) ∧
          (∀ z ∈ G, ∃ᶠ w in 𝓝[G] z, F₂ w ≠ 0) ∧
          F =ᶠ[codiscreteWithin G] fun z ↦ ((F₁ z / F₂ z : ℂ) : OnePoint ℂ) := Iff.rfl

/-- The constant map `∞` has bounded type on every set `G ⊆ ℂ`. -/
theorem isBoundedTypeOnOnePoint_infty (G : Set ℂ) :
    IsBoundedTypeOnOnePoint (fun _ ↦ (∞ : OnePoint ℂ)) G := Or.inl fun _ _ ↦ rfl

/-- Every constant map into `OnePoint ℂ` has bounded type on any set `G ⊆ ℂ`. -/
theorem isBoundedTypeOnOnePoint_const (c : OnePoint ℂ) (G : Set ℂ) :
    IsBoundedTypeOnOnePoint (fun _ ↦ c) G := by
  induction c using OnePoint.rec with
  | infty => exact isBoundedTypeOnOnePoint_infty G
  | coe z =>
    obtain ⟨f₁, f₂, h₁, h₂, b₁, b₂, hfq, hcd⟩ :=
      (isBoundedTypeOn_def _ _).mp (isBoundedTypeOn_const z G)
    exact Or.inr ⟨f₁, f₂, h₁, h₂, b₁, b₂, hfq, hcd.mono fun _ hw ↦ congrArg _ hw⟩

/-- A `ℂ`-valued function viewed in `OnePoint ℂ` has bounded type on `G` if and only if it has
bounded type on `G` in `ℂ`. -/
theorem isBoundedTypeOnOnePoint_coe_iff {f : ℂ → ℂ} {G : Set ℂ} :
    IsBoundedTypeOnOnePoint (fun z ↦ (f z : OnePoint ℂ)) G ↔ IsBoundedTypeOn f G := by
  constructor
  · rintro (hinf | ⟨F₁, F₂, h₁, h₂, b₁, b₂, hfq, hcd⟩)
    · have hG : G = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ OnePoint.coe_ne_infty _ (hinf z hz)
      subst hG
      exact isBoundedTypeOn_of_differentiableOn_bddAbove differentiableOn_empty ⟨0, by simp⟩
    · exact (isBoundedTypeOn_def _ _).mpr
        ⟨F₁, F₂, h₁, h₂, b₁, b₂, hfq, hcd.mono fun _ hz ↦ OnePoint.coe_injective hz⟩
  · intro h
    obtain ⟨f₁, f₂, h₁, h₂, b₁, b₂, hfq, hcd⟩ := (isBoundedTypeOn_def _ _).mp h
    exact Or.inr ⟨f₁, f₂, h₁, h₂, b₁, b₂, hfq, hcd.mono fun _ hz ↦ congrArg _ hz⟩

private lemma bddAbove_linear_comb {F₁ F₂ : ℂ → ℂ} {G : Set ℂ} (a b : ℂ)
    (hb₁ : BddAbove ((fun z ↦ ‖F₁ z‖) '' G)) (hb₂ : BddAbove ((fun z ↦ ‖F₂ z‖) '' G)) :
    BddAbove ((fun z ↦ ‖a * F₁ z + b * F₂ z‖) '' G) := by
  obtain ⟨B₁, hB₁⟩ := bddAbove_def.mp hb₁; obtain ⟨B₂, hB₂⟩ := bddAbove_def.mp hb₂
  refine ⟨‖a‖ * B₁ + ‖b‖ * B₂, by rintro _ ⟨z, hz, rfl⟩; calc
    ‖a * F₁ z + b * F₂ z‖ ≤ ‖a‖ * ‖F₁ z‖ + ‖b‖ * ‖F₂ z‖ := by
        simpa [norm_mul] using norm_add_le (a * F₁ z) (b * F₂ z)
    _ ≤ ‖a‖ * B₁ + ‖b‖ * B₂ := by gcongr; exacts [hB₁ _ ⟨z, hz, rfl⟩, hB₂ _ ⟨z, hz, rfl⟩]⟩

open scoped ContDiff in
private lemma isBoundedTypeOnOnePoint_psl_smul {F : ℂ → OnePoint ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hGc : IsConnected G) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F G)
    (g : PSL(2, ℂ)) (hbt : IsBoundedTypeOnOnePoint F G) :
    IsBoundedTypeOnOnePoint (fun z ↦ g • F z) G := by
  classical
  induction g using QuotientGroup.induction_on with | H A =>
  simp_rw [OnePoint.pslMk_smul]
  let M : GL (Fin 2) ℂ := (A : GL (Fin 2) ℂ)
  rcases hbt with hinf | ⟨F₁, F₂, hF₁, hF₂, hb₁, hb₂, hfreq, hcod⟩
  · by_cases hc : M 1 0 = 0
    · exact Or.inl fun z hz ↦ by
        change M • F z = (∞ : OnePoint ℂ)
        rw [hinf z hz, OnePoint.smul_infty_eq_ite, ite_eq_left hc]
    · rcases isBoundedTypeOnOnePoint_const ((M 0 0 / M 1 0 : ℂ) : OnePoint ℂ) G with
        hc_inf | ⟨f₁, f₂, hf₁, hf₂, hb₁', hb₂', hfq, hcd⟩
      · exact Or.inl fun z hz ↦ by
          change M • F z = (∞ : OnePoint ℂ)
          rw [hinf z hz, OnePoint.smul_infty_eq_ite, ite_eq_right hc]; exact hc_inf z hz
      · refine Or.inr ⟨f₁, f₂, hf₁, hf₂, hb₁', hb₂', hfq, ?_⟩
        filter_upwards [self_mem_codiscreteWithin G, hcd] with z hz hce
        change M • F z = _; rw [hinf z hz, OnePoint.smul_infty_eq_ite, ite_eq_right hc, ← hce]
  · let H₁ : ℂ → ℂ := fun z ↦ M 0 0 * F₁ z + M 0 1 * F₂ z
    let H₂ : ℂ → ℂ := fun z ↦ M 1 0 * F₁ z + M 1 1 * F₂ z
    have hH₁ : DifferentiableOn ℂ H₁ G :=
      ((differentiableOn_const _).mul hF₁).add ((differentiableOn_const _).mul hF₂)
    have hH₂ : DifferentiableOn ℂ H₂ G :=
      ((differentiableOn_const _).mul hF₁).add ((differentiableOn_const _).mul hF₂)
    obtain ⟨z₀, hz₀⟩ := hGc.nonempty
    obtain ⟨w₀, hw₀_ne, hw₀G⟩ := ((hfreq z₀ hz₀).and_eventually self_mem_nhdsWithin).exists
    have hF₂_cod := (hF₂.analyticOnNhd hGo).preimage_zero_mem_codiscreteWithin hw₀_ne hw₀G hGc
    by_cases hH₂_zero : ∃ z₁ ∈ G, H₂ z₁ ≠ 0
    · obtain ⟨z₁, hz₁, hH₂₁⟩ := hH₂_zero
      have hH₂_an := hH₂.analyticOnNhd hGo
      refine Or.inr ⟨H₁, H₂, hH₁, hH₂, bddAbove_linear_comb _ _ hb₁ hb₂,
        bddAbove_linear_comb _ _ hb₁ hb₂, fun z hz ↦ ?_, ?_⟩
      · by_contra hnot; rw [Filter.not_frequently, hGo.nhdsWithin_eq hz] at hnot
        exact hH₂₁ (hH₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          hGc.isPreconnected hz (hnot.mono fun _ hw ↦ not_not.mp hw) hz₁)
      · filter_upwards [hcod, hF₂_cod,
          hH₂_an.preimage_zero_mem_codiscreteWithin hH₂₁ hz₁ hGc] with z hzF hzF₂ hzH₂
        have hzF₂' : F₂ z ≠ 0 := hzF₂; have hzH₂' : H₂ z ≠ 0 := hzH₂
        have hden : M 1 0 * (F₁ z / F₂ z) + M 1 1 ≠ 0 :=
          (show M 1 0 * (F₁ z / F₂ z) + M 1 1 = H₂ z / F₂ z by
            dsimp only [H₂]; field_simp [hzF₂']) ▸ div_ne_zero hzH₂' hzF₂'
        rw [hzF, OnePoint.smul_some_eq_ite, ite_eq_right hden]
        congr 1; dsimp only [M, H₁, H₂]; field_simp [hzF₂']
    · push Not at hH₂_zero
      have hPsi_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ M • F z) G := fun z hz ↦
        ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) M).mdifferentiable
          (by simp)).mdifferentiableAt.comp_mdifferentiableWithinAt z (hF z hz)
      refine Or.inl fun z hz ↦ ?_
      have hcont := ((hPsi_md z hz).mdifferentiableAt (hGo.mem_nhds hz)).continuousAt
      have hev_cod : (fun w ↦ M • F w) =ᶠ[codiscreteWithin G] fun _ ↦ (∞ : OnePoint ℂ) := by
        filter_upwards [self_mem_codiscreteWithin G, hcod, hF₂_cod] with w hwG hwF hwF₂
        have hwF₂' : F₂ w ≠ 0 := hwF₂
        have hden : M 1 0 * (F₁ w / F₂ w) + M 1 1 = 0 := by
          have h : M 1 0 * (F₁ w / F₂ w) + M 1 1 = H₂ w / F₂ w := by
            dsimp only [H₂]; field_simp [hwF₂']
          rw [h, hH₂_zero w hwG, zero_div]
        rw [hwF, OnePoint.smul_some_eq_ite, ite_eq_left hden]
      have hnhds_eq : 𝓝[G \ {z}] z = 𝓝[≠] z := by
        rw [Set.sdiff_eq, nhdsWithin_inter_of_mem
          (mem_nhdsWithin_of_mem_nhds (hGo.mem_nhds hz)), Set.compl_singleton_eq]
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hnhds_eq ▸ hev_cod.filter_mono
          (nhdsWithin_le_codiscreteWithin hz)).symm)

open scoped ContDiff in
/-- On a connected open domain `G`, `IsBoundedTypeOnOnePoint` is invariant under the Möbius
action of `PSL(2, ℂ)` on `OnePoint ℂ`. -/
theorem isBoundedTypeOnOnePoint_psl_smul_iff {F : ℂ → OnePoint ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hGc : IsConnected G) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F G)
    (g : PSL(2, ℂ)) :
    IsBoundedTypeOnOnePoint (fun z ↦ g • F z) G ↔ IsBoundedTypeOnOnePoint F G := by
  refine ⟨fun hg ↦ ?_, isBoundedTypeOnOnePoint_psl_smul hGo hGc hF g⟩
  have hFg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ g • F z) G := fun z hz ↦
    ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).mdifferentiable
      (by simp)).mdifferentiableAt.comp_mdifferentiableWithinAt z (hF z hz)
  simpa only [inv_smul_smul] using isBoundedTypeOnOnePoint_psl_smul hGo hGc hFg g⁻¹ hg

end BoundedTypeOnOnePoint

/-! ### Section 2: Nevanlinna's Half-Plane Bounded-Type Conjecture -/

section BoundedTypeConjecture

/-- **Nevanlinna's half-plane bounded-type conjecture (Nevanlinna 1925; Eremenko–Kulikov–Sodin
Question 2)**: every meromorphic map `F : ℂ → OnePoint ℂ` (holomorphic on all of `ℂ` into
`OnePoint ℂ`) omitting three distinct values on an open half-plane `{z : ℂ | 0 < (a * z + b).im}`
(`a ≠ 0`) has bounded type on that half-plane. -/
def NevanlinnaHalfPlaneBoundedTypeConjecture : Prop :=
  ∀ (F : ℂ → OnePoint ℂ) (a b : ℂ), a ≠ 0 →
    let H : Set ℂ := {z : ℂ | 0 < (a * z + b).im}
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F Set.univ →
    (∃ x y z : OnePoint ℂ, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      ∀ w ∈ H, F w ≠ x ∧ F w ≠ y ∧ F w ≠ z) →
    IsBoundedTypeOnOnePoint F H

/-- Definitional formula for `ValueDistribution.NevanlinnaHalfPlaneBoundedTypeConjecture`. -/
theorem nevanlinnaHalfPlaneBoundedTypeConjecture_def :
    NevanlinnaHalfPlaneBoundedTypeConjecture ↔
      ∀ (F : ℂ → OnePoint ℂ) (a b : ℂ), a ≠ 0 →
        let H : Set ℂ := {z : ℂ | 0 < (a * z + b).im}
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F Set.univ →
        (∃ x y z : OnePoint ℂ, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          ∀ w ∈ H, F w ≠ x ∧ F w ≠ y ∧ F w ≠ z) →
        IsBoundedTypeOnOnePoint F H := Iff.rfl

/-- By affine coordinate normalization `w ↦ a * w + b`, `NevanlinnaHalfPlaneBoundedTypeConjecture`
is equivalent to its specialization to `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem nevanlinnaHalfPlaneBoundedTypeConjecture_iff_uhp :
    NevanlinnaHalfPlaneBoundedTypeConjecture ↔
      ∀ F : ℂ → OnePoint ℂ,
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F Set.univ →
        (∃ x y z : OnePoint ℂ, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, F w ≠ x ∧ F w ≠ y ∧ F w ≠ z) →
        IsBoundedTypeOnOnePoint F UpperHalfPlane.upperHalfPlaneSet := by
  constructor
  · intro h F hF homit
    have hH : {z : ℂ | 0 < ((1 : ℂ) * z + 0).im} = UpperHalfPlane.upperHalfPlaneSet := by
      ext z; simp
    simpa [hH] using h F 1 0 one_ne_zero hF (by simpa [hH] using homit)
  · intro h F a b ha H hF ⟨x, y, z, hxy, hyz, hxz, homit⟩
    let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
    have he_symm : ∀ w : ℂ, e.symm w = a⁻¹ * (w - b) := fun w ↦ e.symm_apply_eq.mpr
      (by change w = a * (a⁻¹ * (w - b)) + b; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring)
    have he_img : e '' H = UpperHalfPlane.upperHalfPlaneSet := by
      ext w; simp only [Set.mem_image, H, Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, heu⟩ ↦ heu ▸ hu,
        fun hw ↦ ⟨e.symm w, by change 0 < (e (e.symm w)).im; rwa [e.apply_symm_apply],
          e.apply_symm_apply w⟩⟩
    let G : ℂ → OnePoint ℂ := fun w ↦ F (e.symm w)
    have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ e.symm w) := by
      have : (fun w ↦ e.symm w) = fun w ↦ a⁻¹ * (w - b) := funext he_symm
      rw [this]; exact ((differentiable_id.sub_const b).const_mul a⁻¹).mdifferentiable
    have hG_diff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G Set.univ := fun w _ ↦
      (hF _ (Set.mem_univ _)).comp w (hmd w).mdifferentiableWithinAt (Set.mapsTo_univ _ _)
    have hG_omit : ∃ x' y' z' : OnePoint ℂ, x' ≠ y' ∧ y' ≠ z' ∧ x' ≠ z' ∧
        ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, G w ≠ x' ∧ G w ≠ y' ∧ G w ≠ z' :=
      ⟨x, y, z, hxy, hyz, hxz, fun w hw ↦
        homit (e.symm w) <| by change 0 < (e (e.symm w)).im; rwa [e.apply_symm_apply]⟩
    rcases h G hG_diff hG_omit with hinf | ⟨G₁, G₂, hG₁, hG₂, hb₁, hb₂, hfreq, hcod⟩
    · exact Or.inl fun w hw ↦ by simpa [G] using hinf (e w) hw
    · have he_diff : DifferentiableOn ℂ (fun w : ℂ ↦ e w) H :=
        ((differentiable_id.const_mul a).add_const b).differentiableOn
      refine Or.inr ⟨fun w ↦ G₁ (e w), fun w ↦ G₂ (e w), hG₁.comp he_diff fun _ hw ↦ hw,
        hG₂.comp he_diff fun _ hw ↦ hw, hb₁.mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨e w, hw, rfl⟩),
        hb₂.mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨e w, hw, rfl⟩), fun w hw ↦ ?_, ?_⟩
      · have hHo : IsOpen H := isOpen_lt continuous_const
          (Complex.continuous_im.comp ((continuous_const.mul continuous_id).add continuous_const))
        have hw' : e w ∈ UpperHalfPlane.upperHalfPlaneSet := hw
        have hf_ev : ∃ᶠ u in 𝓝 (e w), G₂ u ≠ 0 := by
          have h' := hfreq (e w) hw'
          rwa [UpperHalfPlane.isOpen_upperHalfPlaneSet.nhdsWithin_eq hw'] at h'
        rw [← e.map_nhds_eq w, Filter.frequently_map] at hf_ev
        simpa [hHo.nhdsWithin_eq hw] using hf_ev
      · let T : Set ℂ := {u : ℂ | G u = ((G₁ u / G₂ u : ℂ) : OnePoint ℂ)}
        have hT : T ∈ codiscreteWithin UpperHalfPlane.upperHalfPlaneSet := hcod
        rw [← he_img] at hT
        have hpre : e ⁻¹' T ∈ codiscreteWithin H := by
          rwa [← e.isEmbedding.image_mem_codiscreteWithin, Set.image_preimage_eq T e.surjective]
        filter_upwards [hpre] with w hw; simpa [T, G] using hw

end BoundedTypeConjecture

/-! ### Section 3: Uniform Characteristic Bounds for Bounded-Type Functions -/

section CharacteristicBounds

private lemma uhpClosure_subset_cc {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    {z : ℂ | 0 ≤ z.im} ⊆ connectedComponentIn G Complex.I :=
  (convex_halfSpace_im_ge (r := (0 : ℝ))).isPreconnected.subset_connectedComponentIn (by simp) hG

private lemma analyticOrderNatAt_eq_zero_of_ne {h₂ : ℂ → ℂ}
    (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1))
    (hntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (ha0 : h₂ a ≠ 0) : analyticOrderNatAt h₂ a = 0 :=
  Nat.cast_eq_zero.mp <| by
    have hnt : analyticOrderAt h₂ a ≠ ⊤ := fun htop ↦
      hntop a ha (by rw [(hh₂ a ha).meromorphicOrderAt_eq, htop]; rfl)
    rw [Nat.cast_analyticOrderNatAt hnt, (hh₂ a ha).analyticOrderAt_eq_zero.mpr ha0]

private lemma posLog_quot_le {x y : ℂ} {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) :
    Real.posLog ‖x / y‖ ≤ Real.log M + Real.posLog ‖y‖⁻¹ := by
  rw [norm_div, div_eq_mul_inv]
  have h1 := Real.posLog_mul (x := ‖x‖) (y := ‖y‖⁻¹)
  have h2 : Real.posLog ‖x‖ ≤ Real.log M :=
    (Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _)) hx).trans_eq
      (Real.posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hM)]; exact hM))
  linarith

private lemma one_sub_norm_discCoordinate_sq (z₀ p : UpperHalfPlane) :
    1 - ‖UpperHalfPlane.discCoordinate z₀ p‖ ^ 2 =
      4 * (z₀ : ℂ).im * (p : ℂ).im / ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ ^ 2 := by
  have hden := norm_ne_zero_iff.mpr (UpperHalfPlane.coe_sub_conj_ne_zero z₀ p)
  rw [UpperHalfPlane.discCoordinate_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden)]
  congr 1; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring

private lemma im_div_max_sq_le_coeff_log (z₀ p : UpperHalfPlane) (hp : p ≠ z₀) :
    2 * (p : ℂ).im / (max 1 ‖(p : ℂ)‖) ^ 2 ≤
      ((1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im) *
        Real.log (1 / ‖UpperHalfPlane.discCoordinate z₀ p‖) := by
  let a := UpperHalfPlane.discCoordinate z₀ p
  have ha_pos := norm_pos_iff.mpr (by rwa [ne_eq, UpperHalfPlane.discCoordinate_eq_zero_iff])
  have ha_lt1 := UpperHalfPlane.norm_discCoordinate_lt_one z₀ p
  have h1_a2 : 1 - ‖a‖ ^ 2 ≤ 2 * Real.log (1 / ‖a‖) := by
    have hlog : 1 - ‖a‖ ≤ Real.log (1 / ‖a‖) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos ha_pos]
    have : 1 - ‖a‖ ^ 2 = (1 + ‖a‖) * (1 - ‖a‖) := by ring
    nlinarith [norm_nonneg a]
  have hden_le : ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ ≤ (1 + ‖(z₀ : ℂ)‖) * max 1 ‖(p : ℂ)‖ :=
    calc ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖
        ≤ ‖(p : ℂ)‖ + ‖(z₀ : ℂ)‖ := by
          simpa [Complex.norm_conj] using norm_sub_le (p : ℂ) (starRingEnd ℂ (z₀ : ℂ))
      _ ≤ max 1 ‖(p : ℂ)‖ + ‖(z₀ : ℂ)‖ * max 1 ‖(p : ℂ)‖ := by
          gcongr
          exacts [le_max_right _ _, le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)]
      _ = (1 + ‖(z₀ : ℂ)‖) * max 1 ‖(p : ℂ)‖ := by ring
  have hden_ne := norm_ne_zero_iff.mpr (UpperHalfPlane.coe_sub_conj_ne_zero z₀ p)
  have h4 : 4 * (z₀ : ℂ).im * (p : ℂ).im =
      (1 - ‖a‖ ^ 2) * ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ ^ 2 := by
    rw [one_sub_norm_discCoordinate_sq z₀ p]; field_simp [hden_ne]
  have hsq_den : ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ ^ 2 ≤
      (1 + ‖(z₀ : ℂ)‖) ^ 2 * (max 1 ‖(p : ℂ)‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hden_le 2
  have h4_le : 4 * (z₀ : ℂ).im * (p : ℂ).im ≤
      2 * Real.log (1 / ‖a‖) * ((1 + ‖(z₀ : ℂ)‖) ^ 2 * (max 1 ‖(p : ℂ)‖) ^ 2) :=
    h4 ▸ (mul_le_mul_of_nonneg_left hsq_den (by nlinarith [norm_nonneg a])).trans
      (mul_le_mul_of_nonneg_right h1_a2 (by positivity))
  have hz₀_pos : 0 < (z₀ : ℂ).im := z₀.im_pos
  have hmax_pos : 0 < max 1 ‖(p : ℂ)‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [div_le_iff₀ (sq_pos_of_pos hmax_pos)]
  calc 2 * (p : ℂ).im = (4 * (z₀ : ℂ).im * (p : ℂ).im) / (2 * (z₀ : ℂ).im) := by
        field_simp [hz₀_pos.ne']; ring
    _ ≤ (2 * Real.log (1 / ‖a‖) * ((1 + ‖(z₀ : ℂ)‖) ^ 2 * (max 1 ‖(p : ℂ)‖) ^ 2)) /
          (2 * (z₀ : ℂ).im) := div_le_div_of_nonneg_right h4_le (mul_pos two_pos hz₀_pos).le
    _ = ((1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im) * Real.log (1 / ‖a‖) * (max 1 ‖(p : ℂ)‖) ^ 2 := by
        ring

private lemma neg_log_norm_blaschkeFactor_le_neg_uhpConjLog (z₀ : UpperHalfPlane) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {a : ℂ} (ha : ‖a‖ < R) {p : UpperHalfPlane}
    (hw : ‖UpperHalfPlane.discCoordinate z₀ p‖ < R)
    (haw : UpperHalfPlane.discCoordinate z₀ p ≠ a) :
    -Real.log ‖blaschkeFactor R a (UpperHalfPlane.discCoordinate z₀ p)‖ ≤
      -uhpConjLog (uhpCayleyMap z₀ a) (p : ℂ) := by
  let w := UpperHalfPlane.discCoordinate z₀ p
  let qd := Complex.UnitDisc.mk a (ha.trans hR1)
  let q := (UpperHalfPlane.discCoordinateHomeomorph z₀).symm qd
  have hq_coe : (q : ℂ) = uhpCayleyMap z₀ a := by
    change ((UpperHalfPlane.discCoordinateHomeomorph z₀).symm qd : ℂ) = uhpCayleyMap z₀ a
    rw [UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z₀ qd, uhpCayleyMap_def]; rfl
  have ha_eq : a = UpperHalfPlane.discCoordinate z₀ q :=
    (UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z₀ qd).symm
  have hqp_ne : (p : ℂ) ≠ (q : ℂ) := fun heq ↦ haw <| by
    rw [ha_eq]; exact congrArg (UpperHalfPlane.discCoordinate z₀) (UpperHalfPlane.ext heq)
  have hden_bnd : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ≤ R * ‖1 - starRingEnd ℂ a * w‖ := by
    let u := starRingEnd ℂ a * w
    have hu_le : ‖u‖ ≤ R := by
      dsimp only [u]; rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg w]
    have hsq : ∀ v : ℂ, ‖v‖ ^ 2 = (v * starRingEnd ℂ v).re := fun v ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hu_sq : u * starRingEnd ℂ u = (‖u‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have hmul : ((R : ℂ) * (1 - u)) * starRingEnd ℂ ((R : ℂ) * (1 - u)) -
        ((R : ℂ) ^ 2 - u) * starRingEnd ℂ ((R : ℂ) ^ 2 - u) =
        (((1 - R ^ 2) * (R ^ 2 - ‖u‖ ^ 2) : ℝ) : ℂ) := by
      have hexp : ((R : ℂ) * (1 - u)) * starRingEnd ℂ ((R : ℂ) * (1 - u)) -
          ((R : ℂ) ^ 2 - u) * starRingEnd ℂ ((R : ℂ) ^ 2 - u) =
          ((R : ℂ) ^ 2 - 1) * (u * starRingEnd ℂ u) + (1 - (R : ℂ) ^ 2) * (R : ℂ) ^ 2 := by
        simp only [map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal]; ring
      rw [hexp, hu_sq]; push_cast; ring
    have hsq_L : R ^ 2 * ‖1 - u‖ ^ 2 =
        (((R : ℂ) * (1 - u)) * starRingEnd ℂ ((R : ℂ) * (1 - u))).re := by
      rw [← hsq ((R : ℂ) * (1 - u)), norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        mul_pow]
    have hid : R ^ 2 * ‖1 - u‖ ^ 2 - ‖(R : ℂ) ^ 2 - u‖ ^ 2 = (1 - R ^ 2) * (R ^ 2 - ‖u‖ ^ 2) := by
      rw [hsq_L, hsq ((R : ℂ) ^ 2 - u), ← Complex.sub_re, hmul, Complex.ofReal_re]
    have hprod_nn : 0 ≤ (1 - R ^ 2) * (R ^ 2 - ‖u‖ ^ 2) :=
      mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg u])
    exact le_of_sq_le_sq (by rw [mul_pow]; nlinarith) (mul_nonneg hR0.le (norm_nonneg _))
  have hpz₀ := UpperHalfPlane.coe_sub_conj_ne_zero z₀ p
  have hqz₀ := UpperHalfPlane.coe_sub_conj_ne_zero z₀ q
  have hqz₀' : starRingEnd ℂ (q : ℂ) - (z₀ : ℂ) ≠ 0 := by
    have hst : starRingEnd ℂ (q : ℂ) - (z₀ : ℂ) =
        starRingEnd ℂ ((q : ℂ) - starRingEnd ℂ (z₀ : ℂ)) := by simp [map_sub]
    rw [hst]; exact (map_ne_zero (starRingEnd ℂ)).mpr hqz₀
  have hz₀_diff : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := by
    simpa using UpperHalfPlane.coe_sub_conj_ne_zero z₀ z₀
  have hratio_id : (1 - starRingEnd ℂ a * w) / (w - a) =
      (((starRingEnd ℂ (q : ℂ) - (p : ℂ)) / ((p : ℂ) - (q : ℂ))) *
        (((q : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (starRingEnd ℂ (q : ℂ) - (z₀ : ℂ)))) := by
    have ha_def : a = ((q : ℂ) - (z₀ : ℂ)) / ((q : ℂ) - starRingEnd ℂ (z₀ : ℂ)) := by
      rw [ha_eq, UpperHalfPlane.discCoordinate_def]
    have hw_def := UpperHalfPlane.discCoordinate_def z₀ p
    have h1 : 1 - starRingEnd ℂ a * w =
        ((starRingEnd ℂ (q : ℂ) - (p : ℂ)) * ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ))) /
          ((starRingEnd ℂ (q : ℂ) - (z₀ : ℂ)) * ((p : ℂ) - starRingEnd ℂ (z₀ : ℂ))) := by
      dsimp only [w]; rw [ha_def, hw_def, map_div₀, map_sub, map_sub, Complex.conj_conj]
      field_simp [hpz₀, hqz₀']; ring
    have h2 : w - a = (((p : ℂ) - (q : ℂ)) * ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ))) /
          (((p : ℂ) - starRingEnd ℂ (z₀ : ℂ)) * ((q : ℂ) - starRingEnd ℂ (z₀ : ℂ))) := by
      dsimp only [w]; rw [ha_def, hw_def]; field_simp [hpz₀, hqz₀]; ring
    rw [h1, h2]; field_simp [hpz₀, hqz₀, hqz₀', sub_ne_zero.mpr hqp_ne, hz₀_diff]
  have hconj_norm : ‖(q : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ = ‖starRingEnd ℂ (q : ℂ) - (z₀ : ℂ)‖ := by
    rw [← Complex.norm_conj ((q : ℂ) - starRingEnd ℂ (z₀ : ℂ)), map_sub, Complex.conj_conj]
  have hnorm_eq : ‖(1 - starRingEnd ℂ a * w) / (w - a)‖ =
      ‖(p : ℂ) - starRingEnd ℂ (q : ℂ)‖ / ‖(p : ℂ) - (q : ℂ)‖ := by
    rw [hratio_id, norm_mul, norm_div, norm_div, hconj_norm,
      div_self (norm_ne_zero_iff.mpr hqz₀'), mul_one,
      norm_sub_rev (starRingEnd ℂ (q : ℂ)) (p : ℂ)]
  have hbf_pos := norm_pos_iff.mpr (blaschkeFactor_ne_zero hR0 ha hw.le haw)
  have hbf_inv : ‖blaschkeFactor R a w‖⁻¹ ≤
      ‖(p : ℂ) - starRingEnd ℂ (q : ℂ)‖ / ‖(p : ℂ) - (q : ℂ)‖ := by
    rw [blaschkeFactor_def, norm_div, inv_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR0.le, ← hnorm_eq, norm_div]
    exact (div_le_div_of_nonneg_right hden_bnd (mul_nonneg hR0.le (norm_nonneg _))).trans_eq
      (mul_div_mul_left _ _ hR0.ne')
  rw [← Real.log_inv, ← hq_coe, uhpConjLog_def, neg_sub, ← Real.log_div
    (norm_ne_zero_iff.mpr (by simpa using UpperHalfPlane.coe_sub_conj_ne_zero q p))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqp_ne))]
  exact Real.log_le_log (inv_pos.mpr hbf_pos) hbf_inv

private lemma uhpProximityReal_le_of_integrable {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (hint : Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpProximityReal f r ≤ (4 / Real.pi) * ∫ t : ℝ, Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)
  have hint_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    measurableEmbedding_neg |>.mpr hint
  have hint_rhs : Integrable (fun t : ℝ ↦ 2 * (g t + g (-t))) volume :=
    (hint.add hint_neg).const_mul 2
  have hmono : ∫ t in (1 : ℝ)..r,
      (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) ≤
      ∫ t in (1 : ℝ)..r, 2 * (g t + g (-t)) := by
    refine intervalIntegral.integral_mono_on hr (intervalIntegrable_uhpProximityReal hG hf hr)
      hint_rhs.intervalIntegrable fun t ht ↦ ?_
    have hker_le : 1 / t ^ 2 - 1 / r ^ 2 ≤ 2 / (1 + t ^ 2) := by
      have h1 : 1 / t ^ 2 - 1 / r ^ 2 ≤ 1 / t ^ 2 :=
        sub_le_self _ (div_nonneg zero_le_one (sq_nonneg r))
      have h2 : 1 / t ^ 2 ≤ 2 / (1 + t ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le ht.1)) (by positivity)]
        nlinarith [ht.1]
      linarith
    exact (mul_le_mul_of_nonneg_right hker_le (add_nonneg Real.posLog_nonneg
      Real.posLog_nonneg)).trans_eq (by dsimp only [g]; push_cast; rw [neg_sq]; ring)
  have hset : ∫ t in (1 : ℝ)..r, 2 * (g t + g (-t)) ≤ ∫ t : ℝ, 2 * (g t + g (-t)) := by
    rw [intervalIntegral.integral_of_le hr]
    exact MeasureTheory.setIntegral_le_integral hint_rhs (Eventually.of_forall fun t ↦ mul_nonneg
      (by norm_num) (add_nonneg (div_nonneg Real.posLog_nonneg (by positivity))
        (div_nonneg Real.posLog_nonneg (by positivity))))
  have hint_g : Integrable g volume := hint
  have hint_ng : Integrable (fun t ↦ g (-t)) volume := hint_neg
  have hneg_eq : ∫ t : ℝ, g (-t) = ∫ t : ℝ, g t := integral_neg_eq_self g volume
  have hrhs_eq : ∫ t : ℝ, 2 * (g t + g (-t)) = 4 * ∫ t : ℝ, g t := by
    rw [integral_const_mul, integral_add hint_g hint_ng, hneg_eq]; ring
  rw [uhpProximityReal_def]
  exact (mul_le_mul_of_nonneg_left (hmono.trans (hset.trans_eq hrhs_eq))
    (by positivity)).trans_eq (by ring)

private lemma uhpCounting_le_of_disc_setup {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (_hf : MeromorphicOn f G) (z₀ : UpperHalfPlane)
    {h₂ : ℂ → ℂ} {K₂ : ℝ} (hh₂_an : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1)) (hh₂_0 : h₂ 0 ≠ 0)
    (hh₂_ntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤)
    (hpole_le : ∀ p : UpperHalfPlane,
      uhpPoleMult (toMeromorphicNFOn f (connectedComponentIn G Complex.I))
        (connectedComponentIn G Complex.I) (p : ℂ) ≤
        analyticOrderNatAt h₂ (UpperHalfPlane.discCoordinate z₀ p))
    (hS_bound : ∀ S : Finset ℂ, (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 →
      (∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖)) ≤ K₂)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting (toMeromorphicNFOn f (connectedComponentIn G Complex.I))
      (connectedComponentIn G Complex.I) r ≤ ((1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im) * K₂ := by
  classical
  let G₀ := connectedComponentIn G Complex.I; let F := toMeromorphicNFOn f G₀
  have hG₀ := uhpClosure_subset_cc hG; have hF_nf := meromorphicNFOn_toMeromorphicNFOn f G₀
  rw [uhpCounting_eq_finsum F hG₀ hr]
  have hKr_comp : IsCompact (Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) :=
    (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hfin : {w : ℂ | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r ∧ 0 < uhpPoleMult F G₀ w}.Finite := by
    let K_r : Set ℂ := Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}
    have hF_mK : MeromorphicOn F K_r := hF_nf.meromorphicOn.mono_set fun _ hz ↦ hG₀ hz.2
    refine ((MeromorphicOn.divisor F K_r).finiteSupport hKr_comp).subset fun w hw ↦ ?_
    have hw_K : w ∈ K_r :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2.2.1, hw.1.le⟩
    rw [Function.mem_support, MeromorphicOn.divisor_apply hF_mK hw_K]
    have hpm := hw.2.2.2
    rw [uhpPoleMult_def, divisor_apply hF_nf.meromorphicOn (hG₀ hw.1.le)] at hpm
    dsimp only [F, G₀] at hpm; intro h0; dsimp only [F, G₀] at h0
    rw [h0] at hpm; exact absurd hpm (lt_irrefl 0)
  let W : Finset ℂ :=
    hfin.toFinset.filter (fun w ↦ 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r ∧ w ≠ (z₀ : ℂ))
  have hsupp : Function.support (fun w : ℂ ↦
      if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r
        then (uhpPoleMult F G₀ w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖)) else 0) ⊆ W := by
    intro w hw; rw [Function.mem_support] at hw
    split_ifs at hw with hc
    · refine Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hc.1, hc.2.1, hc.2.2.le,
        Nat.pos_of_ne_zero fun h0 ↦ hw (by simp [h0])⟩, hc.1, hc.2.1, hc.2.2, fun heq ↦ ?_⟩
      have hp0 := hpole_le z₀
      rw [UpperHalfPlane.discCoordinate_self,
        analyticOrderNatAt_eq_zero_of_ne hh₂_an hh₂_ntop (by simp) hh₂_0] at hp0
      exact hw (by dsimp only [F, G₀] at *; simp [heq, Nat.le_zero.mp hp0])
    · exact absurd rfl hw
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
  let discMap : ℂ → ℂ :=
    fun w ↦ if hw : 0 < w.im then UpperHalfPlane.discCoordinate z₀ ⟨w, hw⟩ else 0
  have hdisc_inj : Set.InjOn discMap (W : Set ℂ) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp hw₁).2.1; have h2 := (Finset.mem_filter.mp hw₂).2.1
    simp only [discMap, dite_true, h1, h2] at heq
    exact congrArg (fun p : UpperHalfPlane ↦ (p : ℂ))
      (UpperHalfPlane.discCoordinate_injective z₀ heq)
  let S : Finset ℂ := W.image discMap
  have hS_sub : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro a ha; obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    have hwim := (Finset.mem_filter.mp hwW).2.1
    simp only [discMap, dite_true, hwim, Metric.mem_ball, dist_zero_right]
    exact UpperHalfPlane.norm_discCoordinate_lt_one z₀ ⟨w, hwim⟩
  let C_coeff := (1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im
  have hC_coeff_nn : 0 ≤ C_coeff := div_nonneg (sq_nonneg _) z₀.im_pos.le
  calc ∑ w ∈ W, 2 * (if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r
          then (uhpPoleMult F G₀ w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖)) else 0)
      ≤ ∑ w ∈ W, C_coeff * ((analyticOrderNatAt h₂ (discMap w) : ℝ) *
          Real.log (1 / ‖discMap w‖)) := Finset.sum_le_sum fun w hwW ↦ by
        obtain ⟨_, hwim, hw1, hwr, hwz₀⟩ := Finset.mem_filter.mp hwW
        let p : UpperHalfPlane := ⟨w, hwim⟩
        have ha_eq : discMap w = UpperHalfPlane.discCoordinate z₀ p := by simp [discMap, hwim, p]
        have hp_ne : p ≠ z₀ := fun heq ↦ hwz₀ (congrArg (fun q : UpperHalfPlane ↦ (q : ℂ)) heq)
        have him_le : 2 * (w.im / ‖w‖ ^ 2) ≤ C_coeff * Real.log (1 / ‖discMap w‖) := by
          rw [← mul_div_assoc]
          simpa [C_coeff, ha_eq, max_eq_right hw1.le, p] using
            im_div_max_sq_le_coeff_log z₀ p hp_ne
        have hker_le : (1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖) ≤ w.im / ‖w‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right (sub_le_self _ (div_nonneg (zero_lt_one.trans hw1).le
            (sq_nonneg r))) (div_nonneg hwim.le (zero_lt_one.trans hw1).le)).trans_eq (by ring)
        have hpm_le : (uhpPoleMult F G₀ w : ℝ) ≤ (analyticOrderNatAt h₂ (discMap w) : ℝ) := by
          exact_mod_cast (by simpa [ha_eq] using hpole_le p)
        have ha_nz : discMap w ≠ 0 := by
          rw [ha_eq]; exact mt UpperHalfPlane.discCoordinate_eq_zero_iff.mp hp_ne
        have hlog_nn : 0 ≤ Real.log (1 / ‖discMap w‖) :=
          Real.log_nonneg ((one_le_div (norm_pos_iff.mpr ha_nz)).mpr
            (by rw [ha_eq]; exact (UpperHalfPlane.norm_discCoordinate_lt_one z₀ p).le))
        rw [ite_eq_left ⟨hwim, hw1, hwr⟩]
        calc 2 * ((uhpPoleMult F G₀ w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖)))
            ≤ (uhpPoleMult F G₀ w : ℝ) * (2 * (w.im / ‖w‖ ^ 2)) := by
              rw [show 2 * ((uhpPoleMult F G₀ w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖))) =
                (uhpPoleMult F G₀ w : ℝ) * (2 * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖))) by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hker_le (by norm_num))
                (Nat.cast_nonneg _)
          _ ≤ (uhpPoleMult F G₀ w : ℝ) * (C_coeff * Real.log (1 / ‖discMap w‖)) :=
              mul_le_mul_of_nonneg_left him_le (Nat.cast_nonneg _)
          _ ≤ C_coeff * ((analyticOrderNatAt h₂ (discMap w) : ℝ) *
                Real.log (1 / ‖discMap w‖)) :=
              (mul_le_mul_of_nonneg_right hpm_le
                (mul_nonneg hC_coeff_nn hlog_nn)).trans_eq (by ring)
    _ = C_coeff * ∑ w ∈ W, (analyticOrderNatAt h₂ (discMap w) : ℝ) *
          Real.log (1 / ‖discMap w‖) := (Finset.mul_sum _ _ _).symm
    _ = C_coeff * ∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖) := by
          rw [Finset.sum_image hdisc_inj]
    _ ≤ C_coeff * K₂ := mul_le_mul_of_nonneg_left (hS_bound S hS_sub) hC_coeff_nn

private lemma uhpPolarPt_im_pos {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < (uhpPolarPt r θ).im := by
  rw [uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private lemma injOn_uhpPolarPt {r : ℝ} (hr : 0 < r) :
    Set.InjOn (uhpPolarPt r) (Set.Ioo 0 Real.pi) := fun x hx y hy heq ↦
  Real.strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩
    (mul_left_cancel₀ hr.ne' <| by
      simpa [uhpPolarPt_def, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re heq)

private lemma intervalIntegrable_neg_uhpConjLog_mul_sin (q : ℂ) (r : ℝ) :
    IntervalIntegrable
      (fun θ ↦ -uhpConjLog q (uhpPolarPt r θ) * Real.sin θ) volume 0 Real.pi := by
  have hc1 : IntervalIntegrable (fun θ ↦ Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - q‖)
      volume 0 (2 * Real.pi) := by
    simpa [CircleIntegrable, circleMap, mul_comm] using
      circleIntegrable_log_norm_sub_const (a := q) (c := (0 : ℂ)) r
  have hc2 : IntervalIntegrable
      (fun θ ↦ Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ q‖)
      volume 0 (2 * Real.pi) := by
    simpa [CircleIntegrable, circleMap, mul_comm] using
      circleIntegrable_log_norm_sub_const (a := starRingEnd ℂ q) (c := (0 : ℂ)) r
  have hsub : Set.uIcc 0 Real.pi ⊆ Set.uIcc 0 (2 * Real.pi) := Set.uIcc_subset_uIcc_left (by
    rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  have heq : (fun θ : ℝ ↦ -uhpConjLog q (uhpPolarPt r θ)) = fun θ : ℝ ↦
      Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - starRingEnd ℂ q‖ -
        Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - q‖ := by
    ext θ; simp [uhpConjLog_def, uhpPolarPt_def]
  exact (heq ▸ ((hc2.mono_set hsub).sub (hc1.mono_set hsub))).mul_continuousOn
    Real.continuous_sin.continuousOn

private lemma uhpProximityArc_le_of_disc_setup {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (z₀ : UpperHalfPlane) {M₁ K₂ : ℝ} {h₁ h₂ : ℂ → ℂ}
    (hM₁ : 1 ≤ M₁) (hK₂_nn : 0 ≤ K₂)
    (hh₂_an : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1)) (hh₂_0 : h₂ 0 ≠ 0)
    (hh₂_ntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤)
    (hb₁ : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h₁ w‖ ≤ M₁)
    (hF_quot : ∀ w ∈ Metric.ball (0 : ℂ) 1, h₂ w ≠ 0 →
      toMeromorphicNFOn f (connectedComponentIn G Complex.I) (uhpCayleyMap z₀ w) = h₁ w / h₂ w)
    (hR_prop : ∀ {R : ℝ}, R ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        MeromorphicOn.divisor h₂ (Metric.closedBall 0 R) ζ = 0 ∧ h₂ ζ ≠ 0) →
      ∀ w ∈ Metric.ball (0 : ℂ) R, h₂ w ≠ 0 →
        Real.posLog ‖h₂ w‖⁻¹ ≤ (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ +
          ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
            (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖))
    (hS_bound : ∀ S : Finset ℂ, (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 →
      (∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖)) ≤ K₂)
    {r : ℝ} (hr2z : 2 * ‖(z₀ : ℂ)‖ + 2 ≤ r) (hr1 : 1 ≤ r) :
    uhpProximityArc (toMeromorphicNFOn f (connectedComponentIn G Complex.I)) r ≤
      (4 / Real.pi) * Real.log M₁ + 16 * K₂ / (z₀ : ℂ).im +
        ((1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im) * K₂ := by
  classical
  let G₀ := connectedComponentIn G Complex.I; let F := toMeromorphicNFOn f G₀
  have hG₀ := uhpClosure_subset_cc hG
  have hF_m := (meromorphicNFOn_toMeromorphicNFOn f G₀).meromorphicOn
  have hz₀_pos : 0 < (z₀ : ℂ).im := z₀.im_pos
  have hr_pos := zero_lt_one.trans_le hr1
  let C_coeff := (1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im
  have hC_coeff_nn : 0 ≤ C_coeff := div_nonneg (sq_nonneg _) hz₀_pos.le
  let C_arc := (4 / Real.pi) * Real.log M₁ + 16 * K₂ / (z₀ : ℂ).im + C_coeff * K₂
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_lt_pi2 : ∀ n : ℕ, δ n < Real.pi / 2 := fun n ↦ by
    have h12 : δ n ≤ 1 / 2 := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.two_le_pi]
  have hδ_sub_pi : ∀ n : ℕ, δ n ≤ Real.pi - δ n := fun n ↦ by linarith [hδ_lt_pi2 n]
  have h_trunc : ∀ n : ℕ, (2 / (Real.pi * r)) *
      ∫ θ in (δ n)..(Real.pi - δ n),
        Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ ≤ C_arc := fun n ↦ by
    let ε := (z₀ : ℂ).im * Real.sin (δ n) / r
    have hsin_δ_pos :=
      Real.sin_pos_of_pos_of_lt_pi (hδ_pos n) (by linarith [hδ_lt_pi2 n, Real.pi_pos])
    have hε_pos : 0 < ε := div_pos (mul_pos hz₀_pos hsin_δ_pos) hr_pos
    have hε_lt_half : ε < 1 / 2 := by
      have hnum : (z₀ : ℂ).im * Real.sin (δ n) ≤ (z₀ : ℂ).im :=
        mul_le_of_le_one_right hz₀_pos.le (Real.sin_le_one _)
      dsimp only [ε]; rw [div_lt_div_iff₀ hr_pos (by norm_num)]
      nlinarith [Complex.im_le_norm z₀]
    obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_Ioo_divisor_eq_zero_ball hh₂_an hh₂_ntop
      (r₁ := 1 - ε / 4) (r₂ := 1 - ε / 8) (by linarith) (by linarith)
    have hR01 : R ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hR_Ioo.1], by linarith [hR_Ioo.2]⟩
    have hR2_ge : 1 - ε / 2 ≤ R ^ 2 := by
      nlinarith [hR_Ioo.1, show (0 : ℝ) ≤ 1 - ε / 4 by linarith]
    have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hR01.2
    let D := MeromorphicOn.divisor h₂ (Metric.closedBall 0 R)
    let S_R : Finset ℂ := (D.finiteSupport (isCompact_closedBall 0 R)).toFinset.filter
      (· ∈ Metric.ball (0 : ℂ) R)
    have hSR_ball : ∀ a ∈ S_R, a ∈ Metric.ball (0 : ℂ) R := fun _ ha ↦ (Finset.mem_filter.mp ha).2
    have h_w_ball : ∀ θ ∈ Set.Icc (δ n) (Real.pi - δ n), ∃ h_im : 0 < (uhpPolarPt r θ).im,
        let w := UpperHalfPlane.discCoordinate z₀ ⟨uhpPolarPt r θ, h_im⟩
        R ^ 2 - ‖w‖ ^ 2 ≥ (z₀ : ℂ).im * Real.sin θ / (2 * r) ∧ ‖w‖ < R := fun θ hθ ↦ by
      have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨(hδ_pos n).trans_le hθ.1, hθ.2.trans_lt (by linarith [hδ_pos n])⟩
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ_oo.1 hθ_oo.2
      have him_pos := uhpPolarPt_im_pos hr_pos hθ_oo
      let p : UpperHalfPlane := ⟨uhpPolarPt r θ, him_pos⟩
      let w := UpperHalfPlane.discCoordinate z₀ p
      have hden_le : ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ ≤ 2 * r := calc
        ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖
            ≤ ‖(p : ℂ)‖ + ‖starRingEnd ℂ (z₀ : ℂ)‖ := norm_sub_le _ _
        _ = r + ‖(z₀ : ℂ)‖ := by rw [norm_uhpPolarPt hr_pos.le θ, Complex.norm_conj]
        _ ≤ 2 * r := by linarith [norm_nonneg (z₀ : ℂ)]
      have hden_pos := norm_pos_iff.mpr (UpperHalfPlane.coe_sub_conj_ne_zero z₀ p)
      have hp_im : (p : ℂ).im = r * Real.sin θ := by
        dsimp only [p]; rw [uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      have h1w2_ge : (z₀ : ℂ).im * Real.sin θ / r ≤ 1 - ‖w‖ ^ 2 := by
        rw [one_sub_norm_discCoordinate_sq z₀ p, hp_im]
        calc (z₀ : ℂ).im * Real.sin θ / r = 4 * (z₀ : ℂ).im * (r * Real.sin θ) / (2 * r) ^ 2 := by
              field_simp [hr_pos.ne']; ring
          _ ≤ 4 * (z₀ : ℂ).im * (r * Real.sin θ) / ‖(p : ℂ) - starRingEnd ℂ (z₀ : ℂ)‖ ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos)
                (pow_le_pow_left₀ (norm_nonneg _) hden_le 2)
      have hsin_ge : Real.sin (δ n) ≤ Real.sin θ := by
        have hmono := Real.strictMonoOn_sin.monotoneOn
        by_cases hpi2 : θ ≤ Real.pi / 2
        · exact hmono ⟨by linarith [Real.pi_pos, hδ_pos n], (hδ_lt_pi2 n).le⟩
            ⟨by linarith [Real.pi_pos, hθ_oo.1], hpi2⟩ hθ.1
        · rw [← Real.sin_pi_sub θ]
          exact hmono ⟨by linarith [Real.pi_pos, hδ_pos n], (hδ_lt_pi2 n).le⟩
            ⟨by linarith [Real.pi_pos, hθ_oo.2], by linarith⟩ (by linarith [hθ.2])
      have hge_eps : ε ≤ 1 - ‖w‖ ^ 2 := (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsin_ge hz₀_pos.le) hr_pos.le).trans h1w2_ge
      have hhalf : (z₀ : ℂ).im * Real.sin θ / (2 * r) =
          ((z₀ : ℂ).im * Real.sin θ / r) / 2 := by ring
      have hR2w2 : (z₀ : ℂ).im * Real.sin θ / (2 * r) ≤ R ^ 2 - ‖w‖ ^ 2 := by linarith
      exact ⟨him_pos, hR2w2, lt_of_pow_lt_pow_left₀ 2 hR01.1.le (by
        have hpos : 0 < (z₀ : ℂ).im * Real.sin θ / (2 * r) :=
          div_pos (mul_pos hz₀_pos hsin_pos) (mul_pos two_pos hr_pos)
        linarith)⟩
    let Q : Set ℂ := uhpCayleyMap z₀ '' (D.support ∩ Metric.ball (0 : ℂ) 1)
    let bad_arc : Set ℝ := Set.Ioo (0 : ℝ) Real.pi ∩ ((uhpPolarPt r) ⁻¹' Q)
    have hbad_count : bad_arc.Countable := Set.MapsTo.countable_of_injOn (f := uhpPolarPt r)
      (fun _ h ↦ h.2) ((injOn_uhpPolarPt hr_pos).mono Set.inter_subset_left)
      (((D.finiteSupport (isCompact_closedBall 0 R)).subset
        Set.inter_subset_left).countable.image _)
    have hm0 : (volume.restrict (Set.Ioc (δ n) (Real.pi - δ n))) bad_arc = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hbad_count.measure_zero _))
    have h_ae_ineq : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (δ n) (Real.pi - δ n))),
        Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ ≤
          (Real.log M₁ * Real.sin θ + 8 * r * K₂ / (z₀ : ℂ).im) +
          ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
            (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        measure_eq_zero_iff_ae_notMem.mp hm0] with θ hθ_ioc hθ_nbad
      have hθ_icc := Set.Ioc_subset_Icc_self hθ_ioc
      obtain ⟨him, hR2w2, hw_lt⟩ := h_w_ball θ hθ_icc
      let p : UpperHalfPlane := ⟨uhpPolarPt r θ, him⟩
      let w := UpperHalfPlane.discCoordinate z₀ p
      have hw_ballR : w ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hw_lt
      have hw_ball1 := hcb_sub (Metric.ball_subset_closedBall hw_ballR)
      have hw_nz : h₂ w ≠ 0 := fun h2z ↦ by
        have hord_ne : analyticOrderNatAt h₂ w ≠ 0 := fun hnat ↦
          ((hh₂_an w hw_ball1).analyticOrderAt_eq_zero).not.mpr (not_not.mpr h2z) <| by
            have hnt : analyticOrderAt h₂ w ≠ ⊤ := fun htop ↦
              hh₂_ntop w hw_ball1 (by rw [(hh₂_an w hw_ball1).meromorphicOrderAt_eq, htop]; rfl)
            rw [← Nat.cast_analyticOrderNatAt hnt, hnat, Nat.cast_zero]
        have hD_ne : w ∈ D.support := by
          rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt
            (hh₂_an.mono hcb_sub).meromorphicOn (hh₂_an w hw_ball1)
            (Metric.ball_subset_closedBall hw_ballR)]
          exact_mod_cast hord_ne
        exact hθ_nbad ⟨⟨(hδ_pos n).trans_le hθ_icc.1,
          hθ_icc.2.trans_lt (by linarith [hδ_pos n])⟩, w, ⟨hD_ne, hw_ball1⟩,
          uhpCayleyMap_discCoordinate z₀ p⟩
      have hF_eq : F (uhpPolarPt r θ) = h₁ w / h₂ w := by
        dsimp only [F, G₀]
        rw [show uhpPolarPt r θ = (p : ℂ) from rfl, ← uhpCayleyMap_discCoordinate z₀ p]
        exact hF_quot w hw_ball1 hw_nz
      have hpos_le : Real.posLog ‖F (uhpPolarPt r θ)‖ ≤ Real.log M₁ + Real.posLog ‖h₂ w‖⁻¹ :=
        hF_eq ▸ posLog_quot_le hM₁ (hb₁ w hw_ball1)
      have hsum_eq : (∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
            (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖)) =
          ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖) := by
        refine finsum_mem_eq_sum_of_subset _ (fun a ⟨ha_b, ha_s⟩ ↦ ?_) hSR_ball
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ha_b⟩)
        rw [Set.Finite.mem_toFinset, Function.mem_support,
          MeromorphicOn.divisor_eq_analyticOrderNatAt (hh₂_an.mono hcb_sub).meromorphicOn
            (hh₂_an a (hcb_sub (Metric.ball_subset_closedBall ha_b)))
            (Metric.ball_subset_closedBall ha_b)]
        exact_mod_cast (fun hz ↦ ha_s (by simp [hz]) : analyticOrderNatAt h₂ a ≠ 0)
      have hsum_le :
          ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖) ≤
            ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
              (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ)) :=
        Finset.sum_le_sum fun a haS ↦ by
          by_cases hord0 : analyticOrderNatAt h₂ a = 0
          · simp [hord0]
          · have ha_ball := hSR_ball a haS
            have haw : w ≠ a := fun heq ↦ hord0 <| by
              rw [← heq]; exact analyticOrderNatAt_eq_zero_of_ne hh₂_an hh₂_ntop hw_ball1 hw_nz
            exact mul_le_mul_of_nonneg_left (neg_log_norm_blaschkeFactor_le_neg_uhpConjLog z₀
              hR01.1 hR01.2 (mem_ball_zero_iff.mp ha_ball) hw_lt haw) (Nat.cast_nonneg _)
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi
        ((hδ_pos n).trans_le hθ_icc.1) (hθ_icc.2.trans_lt (by linarith [hδ_pos n]))
      have hpois_sin : (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ * Real.sin θ ≤ 8 * r * K₂ / (z₀ : ℂ).im := by
        calc (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ * Real.sin θ
            ≤ (4 / ((z₀ : ℂ).im * Real.sin θ / (2 * r))) * K₂ * Real.sin θ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (a := (4 : ℝ)) (by norm_num)
                  (div_pos (mul_pos hz₀_pos hsin_pos) (mul_pos two_pos hr_pos)) hR2w2)
                hK₂_nn) hsin_pos.le
          _ = 8 * r * K₂ / (z₀ : ℂ).im := by field_simp [hsin_pos.ne', hz₀_pos.ne']; ring
      calc Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ
          ≤ (Real.log M₁ + ((4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ + ∑ a ∈ S_R,
              (analyticOrderNatAt h₂ a : ℝ) * (-uhpConjLog (uhpCayleyMap z₀ a)
                (uhpPolarPt r θ)))) * Real.sin θ := mul_le_mul_of_nonneg_right
              (by linarith [hpos_le, hR_prop hR01 hR_sph w hw_ballR hw_nz, hsum_eq, hsum_le])
              hsin_pos.le
        _ = (Real.log M₁ * Real.sin θ + (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ * Real.sin θ) +
              ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
                (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) := by
            simp only [add_mul, Finset.sum_mul, mul_assoc, add_assoc]
        _ ≤ (Real.log M₁ * Real.sin θ + 8 * r * K₂ / (z₀ : ℂ).im) +
              ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
                (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) := by linarith
    have hsub_ucc : Set.uIcc (δ n) (Real.pi - δ n) ⊆ Set.uIcc 0 Real.pi := by
      rw [uIcc_of_le (hδ_sub_pi n), uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc (hδ_pos n).le (by linarith [hδ_pos n])
    have hLHS_int : IntervalIntegrable (fun θ ↦ Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ)
        volume (δ n) (Real.pi - δ n) := by
      simpa [uhpPolarPt_def] using
        (intervalIntegrable_uhpProximityArc hG₀ hF_m hr_pos.le).mono_set hsub_ucc
    have hconj_int_sub : ∀ a ∈ S_R, IntervalIntegrable (fun θ ↦ (analyticOrderNatAt h₂ a : ℝ) *
        (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ))
        volume (δ n) (Real.pi - δ n) := fun a _ ↦
      ((intervalIntegrable_neg_uhpConjLog_mul_sin (uhpCayleyMap z₀ a) r).const_mul _).mono_set
        hsub_ucc
    have hsum_int : IntervalIntegrable (fun θ ↦ ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
        (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ))
        volume (δ n) (Real.pi - δ n) := by
      rw [← Finset.sum_fn]; exact IntervalIntegrable.sum S_R hconj_int_sub
    have hRHS_int : IntervalIntegrable (fun θ ↦ (Real.log M₁ * Real.sin θ +
        8 * r * K₂ / (z₀ : ℂ).im) + ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
        (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ))
        volume (δ n) (Real.pi - δ n) :=
      ((Real.continuous_sin.continuousOn.const_mul (Real.log M₁)).intervalIntegrable.add
        intervalIntegrable_const).add hsum_int
    have hmono_int := MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ_sub_pi n)).mp hLHS_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ_sub_pi n)).mp hRHS_int) h_ae_ineq
    rw [← intervalIntegral.integral_of_le (hδ_sub_pi n),
      ← intervalIntegral.integral_of_le (hδ_sub_pi n)] at hmono_int
    have hsin_int_le :
        ∫ θ in (δ n)..(Real.pi - δ n), Real.log M₁ * Real.sin θ ≤ 2 * Real.log M₁ := by
      have h1 : ∫ θ in (δ n)..(Real.pi - δ n), Real.sin θ ≤
          ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
        rw [intervalIntegral.integral_of_le (hδ_sub_pi n),
          intervalIntegral.integral_of_le Real.pi_pos.le]
        exact MeasureTheory.setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            Real.pi_pos.le).mp Real.continuous_sin.continuousOn.intervalIntegrable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
              exact Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩)
          (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc (hδ_pos n).le
            (by linarith [hδ_pos n]) h)
      rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (h1.trans_eq (by rw [integral_sin]; norm_num))
        (Real.log_nonneg hM₁)).trans_eq (mul_comm _ _)
    have hc_int_le : ∫ θ in (δ n)..(Real.pi - δ n), (8 * r * K₂ / (z₀ : ℂ).im) ≤
        Real.pi * (8 * r * K₂ / (z₀ : ℂ).im) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hδ_pos n]) (by positivity)
    have hconj_arc_le : ∀ a ∈ S_R, ∫ θ in (δ n)..(Real.pi - δ n),
        (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) ≤
        (Real.pi * r / 2) * (-uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r) := fun a haS ↦ by
      let q : UpperHalfPlane := ⟨uhpCayleyMap z₀ a, uhpCayleyMap_mem_uhp
        (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp (hSR_ball a haS)).trans hR01.2))⟩
      have h_ae_nn : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 Real.pi)),
          0 ≤ -uhpConjLog (q : ℂ) (uhpPolarPt r θ) * Real.sin θ := by
        let pt_bad : Set ℝ := Set.Ioo (0 : ℝ) Real.pi ∩ ((uhpPolarPt r) ⁻¹' {(q : ℂ)})
        have hpt_count : pt_bad.Countable := Set.MapsTo.countable_of_injOn
          (f := uhpPolarPt r) (fun _ h ↦ h.2)
          ((injOn_uhpPolarPt hr_pos).mono Set.inter_subset_left) (Set.countable_singleton _)
        have hm0' : (volume.restrict (Set.Ioc 0 Real.pi)) pt_bad = 0 :=
          le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hpt_count.measure_zero _))
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          measure_eq_zero_iff_ae_notMem.mp hm0'] with θ hθ_ioc hθ_nb
        by_cases hpi : θ = Real.pi
        · subst hpi; simp
        · have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hθ_ioc.1, lt_of_le_of_ne hθ_ioc.2 hpi⟩
          have hz_im := uhpPolarPt_im_pos hr_pos hθ_oo
          have hq_im : 0 < (q : ℂ).im := q.im_pos
          have hsq_diff : ‖uhpPolarPt r θ - starRingEnd ℂ (q : ℂ)‖ ^ 2 -
              ‖uhpPolarPt r θ - (q : ℂ)‖ ^ 2 = 4 * (uhpPolarPt r θ).im * (q : ℂ).im := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
          have hnorm_le :
              ‖uhpPolarPt r θ - (q : ℂ)‖ ≤ ‖uhpPolarPt r θ - starRingEnd ℂ (q : ℂ)‖ := by
            have h4pos : 0 < 4 * (uhpPolarPt r θ).im * (q : ℂ).im := by positivity
            exact le_of_sq_le_sq (by linarith [hsq_diff, h4pos]) (norm_nonneg _)
          refine mul_nonneg ?_ (Real.sin_nonneg_of_mem_Icc ⟨hθ_oo.1.le, hθ_oo.2.le⟩)
          rw [uhpConjLog_def, neg_sub, sub_nonneg]
          exact Real.log_le_log
            (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hθ_nb ⟨hθ_oo, heq⟩)) hnorm_le
      have hsub_int : ∫ θ in (δ n)..(Real.pi - δ n),
            (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) ≤
          ∫ θ in (0 : ℝ)..Real.pi,
            (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) := by
        rw [intervalIntegral.integral_of_le (hδ_sub_pi n),
          intervalIntegral.integral_of_le Real.pi_pos.le]
        exact MeasureTheory.setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            Real.pi_pos.le).mp (intervalIntegrable_neg_uhpConjLog_mul_sin (uhpCayleyMap z₀ a) r))
          h_ae_nn (Eventually.of_forall fun _ h ↦
            Set.Ioc_subset_Ioc (hδ_pos n).le (by linarith [hδ_pos n]) h)
      refine hsub_int.trans_eq ?_; rw [uhpArcAvg_def]
      set J := ∫ θ in (0 : ℝ)..Real.pi,
        uhpConjLog (uhpCayleyMap z₀ a) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ
      have hneg_i : ∫ θ in (0 : ℝ)..Real.pi,
          (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) = -J := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [uhpPolarPt_def]; ring
      rw [hneg_i]; field_simp [Real.pi_pos.ne', hr_pos.ne']
    have hsum_arc_le : ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
        (-uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r) ≤ C_coeff * K₂ := by
      have hS_term : ∀ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
          (-uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r) ≤
          C_coeff * ((analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖)) := fun a haS ↦ by
        by_cases ha0 : a = 0
        · subst ha0; simp [analyticOrderNatAt_eq_zero_of_ne hh₂_an hh₂_ntop (by simp) hh₂_0]
        · let qd := Complex.UnitDisc.mk a ((mem_ball_zero_iff.mp (hSR_ball a haS)).trans hR01.2)
          let q := (UpperHalfPlane.discCoordinateHomeomorph z₀).symm qd
          have hq_coe : (q : ℂ) = uhpCayleyMap z₀ a := by
            change ((UpperHalfPlane.discCoordinateHomeomorph z₀).symm qd : ℂ) =
              uhpCayleyMap z₀ a
            rw [UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z₀ qd,
              uhpCayleyMap_def]; rfl
          have hq_ne0 : uhpCayleyMap z₀ a ≠ 0 := by
            rw [← hq_coe]; exact fun h0 ↦ q.im_pos.ne' (by simpa using congrArg Complex.im h0)
          have ha_eq : a = UpperHalfPlane.discCoordinate z₀ q :=
            (UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z₀ qd).symm
          have harc_val : -uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r ≤
              2 * (q : ℂ).im / (max 1 ‖(q : ℂ)‖) ^ 2 := by
            rw [uhpArcAvg_uhpConjLog hq_ne0 hr_pos, ← hq_coe]
            by_cases hrq : r ≤ ‖(q : ℂ)‖
            · rw [ite_eq_left hrq, max_eq_right (hr1.trans hrq)]; exact le_of_eq (by ring)
            · rw [ite_eq_right hrq,
                show -(-2 * (q : ℂ).im / r ^ 2) = 2 * (q : ℂ).im / r ^ 2 by ring]
              have hmax_pos : 0 < max 1 ‖(q : ℂ)‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
              exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) q.im_pos.le)
                (sq_pos_of_pos hmax_pos) (pow_le_pow_left₀ hmax_pos.le
                  (max_le hr1 (not_le.mp hrq).le) 2)
          have hqz : q ≠ z₀ := fun heq ↦
            ha0 (by rw [ha_eq, heq, UpperHalfPlane.discCoordinate_self])
          exact (mul_le_mul_of_nonneg_left
            (harc_val.trans (ha_eq ▸ im_div_max_sq_le_coeff_log z₀ q hqz))
            (Nat.cast_nonneg _)).trans_eq (by ring)
      calc ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
            (-uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r)
          ≤ ∑ a ∈ S_R, C_coeff * ((analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖)) :=
            Finset.sum_le_sum hS_term
        _ = C_coeff * ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_coeff * K₂ := mul_le_mul_of_nonneg_left
            (hS_bound S_R fun a ha ↦ hcb_sub (Metric.ball_subset_closedBall (hSR_ball a ha)))
            hC_coeff_nn
    have hrhs_split : ∫ θ in (δ n)..(Real.pi - δ n),
          ((Real.log M₁ * Real.sin θ + 8 * r * K₂ / (z₀ : ℂ).im) + ∑ a ∈ S_R,
            (analyticOrderNatAt h₂ a : ℝ) *
              (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ)) =
        (∫ θ in (δ n)..(Real.pi - δ n), Real.log M₁ * Real.sin θ) +
          (∫ θ in (δ n)..(Real.pi - δ n), (8 * r * K₂ / (z₀ : ℂ).im)) +
          ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) * ∫ θ in (δ n)..(Real.pi - δ n),
            (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) := by
      rw [intervalIntegral.integral_add ((Real.continuous_sin.continuousOn.const_mul
          (Real.log M₁)).intervalIntegrable.add intervalIntegrable_const) hsum_int,
        intervalIntegral.integral_add (Real.continuous_sin.continuousOn.const_mul
          (Real.log M₁)).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_finsetSum hconj_int_sub]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    have hsum_prod_le : ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) * ∫ θ in (δ n)..(Real.pi - δ n),
          (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ) ≤
        (Real.pi * r / 2) * (C_coeff * K₂) := by
      calc ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) * ∫ θ in (δ n)..(Real.pi - δ n),
              (-uhpConjLog (uhpCayleyMap z₀ a) (uhpPolarPt r θ) * Real.sin θ)
          ≤ ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
              ((Real.pi * r / 2) * (-uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r)) :=
            Finset.sum_le_sum fun a haS ↦ mul_le_mul_of_nonneg_left (hconj_arc_le a haS)
              (Nat.cast_nonneg _)
        _ = (Real.pi * r / 2) * ∑ a ∈ S_R, (analyticOrderNatAt h₂ a : ℝ) *
              (-uhpArcAvg (uhpConjLog (uhpCayleyMap z₀ a)) r) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (Real.pi * r / 2) * (C_coeff * K₂) :=
            mul_le_mul_of_nonneg_left hsum_arc_le (by positivity)
    have htot : ∫ θ in (δ n)..(Real.pi - δ n), Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ ≤
        2 * Real.log M₁ + Real.pi * (8 * r * K₂ / (z₀ : ℂ).im) +
          (Real.pi * r / 2) * (C_coeff * K₂) := by
      linarith [hmono_int, hrhs_split, hsin_int_le, hc_int_le, hsum_prod_le]
    calc (2 / (Real.pi * r)) *
          ∫ θ in (δ n)..(Real.pi - δ n), Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ
        ≤ (2 / (Real.pi * r)) * (2 * Real.log M₁ + Real.pi * (8 * r * K₂ / (z₀ : ℂ).im) +
            (Real.pi * r / 2) * (C_coeff * K₂)) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (4 / (Real.pi * r)) * Real.log M₁ + 16 * K₂ / (z₀ : ℂ).im + C_coeff * K₂ := by
          field_simp [Real.pi_pos.ne', hr_pos.ne']; ring
      _ ≤ C_arc := by
          have h1 : 4 / (Real.pi * r) ≤ 4 / Real.pi := div_le_div_of_nonneg_left
            (by norm_num) Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le hr1)
          linarith [mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hM₁)]
  let H : ℝ → ℝ := fun θ ↦ Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ
  have hH_int : IntegrableOn H (Set.Ioc 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      (by simpa [H, uhpPolarPt_def] using intervalIntegrable_uhpProximityArc hG₀ hF_m hr_pos.le)
  let H_seq : ℕ → ℝ → ℝ := fun n θ ↦ (Set.Icc (δ n) (Real.pi - δ n)).indicator H θ
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp [δ, Function.comp_def]; push_cast; ring
  have hH_lim : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 Real.pi)),
      Tendsto (fun n ↦ H_seq n θ) atTop (𝓝 (H θ)) := by
    have hm0' : (volume.restrict (Set.Ioc 0 Real.pi)) ({Real.pi} : Set ℝ) = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq
        ((Set.countable_singleton _).measure_zero _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      measure_eq_zero_iff_ae_notMem.mp hm0'] with θ hθ hne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ_tend.eventually_le_const hθ.1,
      hδ_tend.eventually_le_const (sub_pos.mpr (lt_of_le_of_ne hθ.2 hne))] with n h1 h2
    exact (Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1, by linarith⟩) H).symm
  have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence H
    (Eventually.of_forall fun n ↦ hH_int.aestronglyMeasurable.indicator measurableSet_Icc)
    (Eventually.of_forall fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hH_nn : 0 ≤ H θ :=
        mul_nonneg Real.posLog_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩)
      by_cases hmem : θ ∈ Set.Icc (δ n) (Real.pi - δ n)
      · rw [Set.indicator_of_mem hmem H, Real.norm_of_nonneg hH_nn]
      · rw [Set.indicator_of_notMem hmem H, norm_zero]; exact hH_nn)
    hH_int hH_lim
  have h_tend : Tendsto (fun n ↦ (2 / (Real.pi * r)) * ∫ θ in (δ n)..(Real.pi - δ n), H θ)
      atTop (𝓝 (uhpProximityArc F r)) := by
    rw [uhpProximityArc_def, intervalIntegral.integral_of_le Real.pi_pos.le]
    have hH_eq : (fun θ : ℝ ↦ Real.posLog ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
        Real.sin θ) = H := funext fun θ ↦ by simp [H, uhpPolarPt_def]
    rw [hH_eq]
    refine (ht.const_mul (2 / (Real.pi * r))).congr fun n ↦ ?_
    congr 1
    have hinter : Set.Ioc 0 Real.pi ∩ Set.Icc (δ n) (Real.pi - δ n) =
        Set.Icc (δ n) (Real.pi - δ n) :=
      Set.inter_eq_right.mpr fun θ hθ ↦ ⟨(hδ_pos n).trans_le hθ.1, by linarith [hδ_pos n, hθ.2]⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, hinter,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      intervalIntegral.integral_of_le (hδ_sub_pi n)]
  exact le_of_tendsto h_tend (Eventually.of_forall h_trunc)

/-- If `f` is meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and has bounded
type on the open upper half-plane, then `uhpCharacteristic f G r` is uniformly bounded above
for `1 ≤ r`. -/
theorem uhpCharacteristic_isBounded_of_isBoundedTypeOn
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G) (hbt : IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C := by
  let G₀ := connectedComponentIn G Complex.I
  have hG₀_open : IsOpen G₀ := hGo.connectedComponentIn
  have hG₀ := uhpClosure_subset_cc hG
  have hf₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  by_cases htop : ∃ w ∈ G₀, meromorphicOrderAt f w = ⊤
  · exact ⟨0, le_rfl, fun r hr ↦ by
      rw [uhpCharacteristic_eq_zero_of_meromorphicOrderAt_eq_top hGo hG hf htop hr]⟩
  · push Not at htop
    have hint_real := integrable_posLog_norm_div_one_add_sq_of_isBoundedTypeOn hGo hG hf hbt
    let C_real := (4 / Real.pi) * ∫ t : ℝ, Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)
    have hC_real_nn : 0 ≤ C_real := mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ div_nonneg Real.posLog_nonneg (by positivity))
    obtain ⟨z₀, M₁, M₂, h₁, h₂, hM₁, hM₂, _, hh₂_an, hb₁, hb₂, hh₂_0, hh₂_ntop, hF_quot,
      hpole_le⟩ := exists_bounded_disc_quotient_of_isBoundedTypeOn hG hf htop hbt
    obtain ⟨hK₂_nn, hR_prop, hS_bound⟩ :=
      jensen_unitBall_bounds hM₂ hh₂_an hb₂ hh₂_0 hh₂_ntop
    let K₂ := Real.log M₂ - Real.log ‖h₂ 0‖
    let C_count := ((1 + ‖(z₀ : ℂ)‖) ^ 2 / (z₀ : ℂ).im) * K₂
    have hC_count_nn : 0 ≤ C_count := mul_nonneg (div_nonneg (sq_nonneg _) z₀.im_pos.le) hK₂_nn
    let r₁ := max (2 * ‖(z₀ : ℂ)‖ + 2) 1
    obtain ⟨M_small, hM_small_nn, hM_small⟩ :=
      exists_bound_uhpProximityArc_on_Icc hG₀_open hG₀ hf₀ htop (le_max_right _ _)
    let C_arc := (4 / Real.pi) * Real.log M₁ + 16 * K₂ / (z₀ : ℂ).im + C_count
    refine ⟨C_real + max M_small C_arc + C_count,
      add_nonneg (add_nonneg hC_real_nn (le_max_of_le_left hM_small_nn)) hC_count_nn,
      fun r hr ↦ ?_⟩
    rw [← uhpCharacteristic_connectedComponentIn_I hG hf r,
      ← uhpCharacteristic_toMeromorphicNFOn hG₀_open hG₀ hf₀ (zero_le_one.trans hr),
      uhpCharacteristic_def, uhpProximityReal_toMeromorphicNFOn hG₀_open hG₀ hf₀ r]
    have h1 := uhpProximityReal_le_of_integrable hG hf hint_real hr
    have h2 : uhpProximityArc (toMeromorphicNFOn f G₀) r ≤ max M_small C_arc := by
      rcases le_or_gt r r₁ with hle | hgt
      · rw [uhpProximityArc_toMeromorphicNFOn hG₀_open hG₀ hf₀ (zero_le_one.trans hr)]
        exact (hM_small r ⟨hr, hle⟩).trans (le_max_left _ _)
      · exact (uhpProximityArc_le_of_disc_setup hG z₀ hM₁ hK₂_nn hh₂_an hh₂_0 hh₂_ntop hb₁
          hF_quot (fun hR hsph ↦ (hR_prop hR hsph).2.2) hS_bound ((le_max_left _ _).trans hgt.le)
          hr).trans (le_max_right _ _)
    have h3 := uhpCounting_le_of_disc_setup hG hf z₀ hh₂_an hh₂_0 hh₂_ntop hpole_le hS_bound hr
    linarith

/-- Same uniform bound on `uhpCharacteristic f G r` when `f` has bounded type on the open upper
half-plane viewed as a map into `OnePoint ℂ`. -/
theorem uhpCharacteristic_isBounded_of_isBoundedTypeOnOnePoint
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G)
    (hbt : IsBoundedTypeOnOnePoint (fun z ↦ (f z : OnePoint ℂ))
      UpperHalfPlane.upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C :=
  uhpCharacteristic_isBounded_of_isBoundedTypeOn hGo hG hf
    (isBoundedTypeOnOnePoint_coe_iff.mp hbt)

end CharacteristicBounds

end ValueDistribution
