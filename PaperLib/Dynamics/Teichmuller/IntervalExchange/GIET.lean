module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized and Affine Interval Exchange Transformations and Length Cocycle

Foundations (under standard Lean axioms) for generalized and affine interval exchange
transformations
(GIETs and AIETs)
on `[0, |u|)`: zoom renormalization, piecewise affine AIET maps, FTC average log-slopes, mean
nonlinearity, the GIET length cocycle matrix `A^n(f)` with its mean-value derivative formula, and
nontrivial `Fin 3` positive and negative witnesses.

## Main declarations

* `Dynamics.zoomOperator`, `Dynamics.zoomOperator_comp`, `Dynamics.bijOn_zoomOperator_Ico`,
  `Dynamics.hasDerivAt_zoomOperator`, `Dynamics.gietLogSlope`,
  `Dynamics.gietLogSlope_eq_log_integral_div`.
* `Dynamics.IsIntervalGIET`, `Dynamics.IsIntervalGIET.bijOn_ietInterval`,
  `Dynamics.IsIntervalGIET.zoomOperator_bijOn`, `Dynamics.aietMap`, `Dynamics.bijOn_aietMap`,
  `Dynamics.hasDerivAt_aietMap_Ioo`, `Dynamics.IsIntervalAIET`,
  `Dynamics.IsIntervalAIET.isIntervalGIET`, `Dynamics.gietMeanNonlinearity`,
  `Dynamics.gietMeanNonlinearity_eq_sum_integral`.
* `Dynamics.gietLengthCocycleMatrix`, `Dynamics.gietLengthCocycleMatrix_mulVec_length`,
  `Dynamics.gietLengthCocycleMatrix_eq_sum_deriv`.
* `Dynamics.exists_fin_three_giet_aiet_and_not`.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped Matrix

namespace Dynamics

section ZoomAndLogSlope

/-- Zoom renormalization operator rescaling `f : [a, b] → [c, d]` to `[0, 1] → [0, 1]`. -/
noncomputable def zoomOperator (a b c d : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (a + (b - a) * t) - c) / (d - c)

lemma zoomOperator_def (a b c d : ℝ) (f : ℝ → ℝ) :
    zoomOperator a b c d f = fun t ↦ (f (a + (b - a) * t) - c) / (d - c) := rfl

@[simp, grind =] lemma zoomOperator_apply (a b c d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    zoomOperator a b c d f t = (f (a + (b - a) * t) - c) / (d - c) := rfl

@[simp, grind =] lemma zoomOperator_zero_one (f : ℝ → ℝ) :
    zoomOperator 0 1 0 1 f = f := by ext t; simp

lemma zoomOperator_id {a b : ℝ} (hab : a ≠ b) : zoomOperator a b a b id = id := by
  ext t; simp [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.symm)]

lemma zoomOperator_recover {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) (f : ℝ → ℝ) (x : ℝ) :
    f x = c + (d - c) * zoomOperator a b c d f ((x - a) / (b - a)) := by
  simp only [zoomOperator_apply]
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hab.symm), add_sub_cancel,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hcd.symm), add_sub_cancel]

lemma zoomOperator_comp {a b c d e r : ℝ} (hcd : c ≠ d) (f g : ℝ → ℝ) :
    zoomOperator c d e r g ∘ zoomOperator a b c d f = zoomOperator a b e r (g ∘ f) := by
  ext t; simp only [comp_apply, zoomOperator_apply]
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hcd.symm), add_sub_cancel]

lemma zoomOperator_affine {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    zoomOperator a b c d (fun x ↦ c + ((d - c) / (b - a)) * (x - a)) = id := by
  ext t; simp only [zoomOperator_apply, id_eq, add_sub_cancel_left]
  rw [← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hcd.symm)]

/-- Rescaling a bijection `[a, b) → [c, d)` yields a bijection `[0, 1) → [0, 1)`. -/
theorem bijOn_zoomOperator_Ico {a b c d : ℝ} (hab : a < b) (hcd : c < d) {f : ℝ → ℝ}
    (hf : Set.BijOn f (Set.Ico a b) (Set.Ico c d)) :
    Set.BijOn (zoomOperator a b c d f) (Set.Ico 0 1) (Set.Ico 0 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hdc : 0 < d - c := sub_pos.mpr hcd
  have haff : ∀ {t : ℝ}, t ∈ Set.Ico 0 1 ↔ a + (b - a) * t ∈ Set.Ico a b := fun {t} ↦ by
    simp only [Set.mem_Ico]; exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hyc, hyd⟩ := hf.mapsTo (haff.mp ht)
    exact ⟨div_nonneg (sub_nonneg.mpr hyc) hdc.le, (div_lt_one hdc).mpr (by linarith)⟩
  · simp only [zoomOperator_apply] at heq; have h1 := congrArg (fun z ↦ c + (d - c) * z) heq
    simp only [mul_div_cancel₀ _ hdc.ne', add_sub_cancel] at h1
    exact mul_left_cancel₀ hba.ne' (add_left_cancel (hf.injOn (haff.mp ht₁) (haff.mp ht₂) h1))
  · have hy_lt : c + (d - c) * y < d := by have := mul_lt_mul_of_pos_left hy.2 hdc; linarith
    obtain ⟨x, hxab, hfx⟩ := hf.surjOn ⟨le_add_of_nonneg_right (mul_nonneg hdc.le hy.1), hy_lt⟩
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hxab.1) hba.le,
      (div_lt_one hba).mpr (sub_lt_sub_right hxab.2 a)⟩, ?_⟩
    rw [zoomOperator_apply, mul_div_cancel₀ _ hba.ne', add_sub_cancel, hfx,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hdc.ne']

/-- Derivative chain rule for `zoomOperator a b c d f`. -/
theorem hasDerivAt_zoomOperator {a b c d t f' : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f f' (a + (b - a) * t)) :
    HasDerivAt (zoomOperator a b c d f) (((b - a) / (d - c)) * f') t := by
  have hlin : HasDerivAt (fun u ↦ a + (b - a) * u) (b - a) t := by
    simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
  have hcomp := ((hf.comp t hlin).sub_const c).div_const (d - c)
  rwa [show f' * (b - a) / (d - c) = ((b - a) / (d - c)) * f' by ring] at hcomp

/-- Average log-slope `L_α(f) = log(w α / u α)` of a GIET or AIET on branch `α`. -/
noncomputable def gietLogSlope {𝒜 : Type*} (u w : 𝒜 → ℝ) (α : 𝒜) : ℝ := Real.log (w α / u α)

lemma gietLogSlope_def {𝒜 : Type*} (u w : 𝒜 → ℝ) (α : 𝒜) :
    gietLogSlope u w α = Real.log (w α / u α) := rfl

@[simp, grind =] lemma gietLogSlope_apply {𝒜 : Type*} (u w : 𝒜 → ℝ) (α : 𝒜) :
    gietLogSlope u w α = Real.log (w α / u α) := rfl

@[grind =] lemma gietLogSlope_self {𝒜 : Type*} {u : 𝒜 → ℝ} {α : 𝒜} (hu : u α ≠ 0) :
    gietLogSlope u u α = 0 := by simp [gietLogSlope_apply, hu]

/-- FTC average log-slope identity: `log ((1 / (b - a)) * ∫ s in a..b, f' s) = log(w α / u α)`. -/
theorem gietLogSlope_eq_log_integral_div {𝒜 : Type*} {u w : 𝒜 → ℝ} {α : 𝒜} {a b : ℝ}
    {f f' : ℝ → ℝ} (hab : a < b) (hlen_u : b - a = u α) (hlen_w : f b - f a = w α)
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    Real.log ((1 / (b - a)) * ∫ s in a..b, f' s) = gietLogSlope u w α := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hderiv hint,
    hlen_w, hlen_u, gietLogSlope_apply, one_div_mul_eq_div]

end ZoomAndLogSlope

section GIETAndAIET

variable {𝒜 : Type*} [Fintype 𝒜]

/-- A map `f : ℝ → ℝ` is a GIET over `(π, u, w)` if `u, w ∈ ℝ_{>0}^𝒜` have equal total length and
`f` maps each `I_α^t(π, u)` strictly monotonically and bijectively onto `I_α^b(π, w)`. -/
def IsIntervalGIET (π : PermPair 𝒜) (u w : 𝒜 → ℝ) (f : ℝ → ℝ) : Prop :=
  IsPosLengthVec u ∧ IsPosLengthVec w ∧ ietTotalLength u = ietTotalLength w ∧
    (∀ α : 𝒜, Set.BijOn f (ietTopSubinterval π u α) (ietBotSubinterval π w α)) ∧
    (∀ α : 𝒜, StrictMonoOn f (ietTopSubinterval π u α))

lemma isIntervalGIET_def (π : PermPair 𝒜) (u w : 𝒜 → ℝ) (f : ℝ → ℝ) :
    IsIntervalGIET π u w f = (IsPosLengthVec u ∧ IsPosLengthVec w ∧
      ietTotalLength u = ietTotalLength w ∧
      (∀ α : 𝒜, Set.BijOn f (ietTopSubinterval π u α) (ietBotSubinterval π w α)) ∧
      (∀ α : 𝒜, StrictMonoOn f (ietTopSubinterval π u α))) := rfl

@[grind =] lemma isIntervalGIET_iff {π : PermPair 𝒜} {u w : 𝒜 → ℝ} {f : ℝ → ℝ} :
    IsIntervalGIET π u w f ↔ IsPosLengthVec u ∧ IsPosLengthVec w ∧
      ietTotalLength u = ietTotalLength w ∧
      (∀ α : 𝒜, Set.BijOn f (ietTopSubinterval π u α) (ietBotSubinterval π w α)) ∧
      (∀ α : 𝒜, StrictMonoOn f (ietTopSubinterval π u α)) := Iff.rfl

/-- Every GIET maps `ietInterval u` bijectively onto `ietInterval w`. -/
theorem IsIntervalGIET.bijOn_ietInterval {π : PermPair 𝒜} {u w : 𝒜 → ℝ} {f : ℝ → ℝ}
    (hf : IsIntervalGIET π u w f) : Set.BijOn f (ietInterval u) (ietInterval w) := by
  obtain ⟨hu, hw, _, hbij, _⟩ := hf; have hdisj_b := pairwise_disjoint_ietBotSubinterval π hw.nonneg
  rw [← iUnion_ietTopSubinterval π hu.nonneg, ← iUnion_ietBotSubinterval π hw.nonneg]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases mem_iUnion.mp hx with ⟨α, hxα⟩; exact mem_iUnion.mpr ⟨α, (hbij α).mapsTo hxα⟩
  · rcases mem_iUnion.mp hx with ⟨α, hxα⟩; rcases mem_iUnion.mp hy with ⟨β, hyβ⟩
    obtain rfl : α = β := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_b hne) ((hbij α).mapsTo hxα) (hxy ▸ (hbij β).mapsTo hyβ)
    exact (hbij α).injOn hxα hyβ hxy
  · rcases mem_iUnion.mp hy with ⟨α, hyα⟩
    obtain ⟨x, hxα, rfl⟩ := (hbij α).surjOn hyα; exact ⟨x, mem_iUnion.mpr ⟨α, hxα⟩, rfl⟩

/-- On each branch `α`, the zoom-rescaled map of a GIET maps `[0, 1)` bijectively onto `[0, 1)`. -/
theorem IsIntervalGIET.zoomOperator_bijOn {π : PermPair 𝒜} {u w : 𝒜 → ℝ} {f : ℝ → ℝ}
    (hf : IsIntervalGIET π u w f) (α : 𝒜) :
    Set.BijOn (zoomOperator (ietTopLeft π u α) (ietTopRight π u α)
      (ietTopLeft π.swap w α) (ietTopRight π.swap w α) f) (Set.Ico 0 1) (Set.Ico 0 1) := by
  obtain ⟨hu, hw, _, hbij, _⟩ := hf; have hsub := hbij α
  rw [ietTopSubinterval_def, ← ietTopLeft_def, ← ietTopRight_def, ietBotSubinterval_def,
    ← PermPair.swap_top, ← ietTopLeft_def, ← ietTopRight_def] at hsub
  exact bijOn_zoomOperator_Ico (by rw [ietTopRight_eq_add]; linarith [hu α])
    (by rw [ietTopRight_eq_add]; linarith [hw α]) hsub

/-- Piecewise affine interval exchange map (AIET) sending `I_α^t(π, u)` affinely onto
`I_α^b(π, w)` with constant slope `w α / u α`. -/
noncomputable def aietMap (π : PermPair 𝒜) (u w : 𝒜 → ℝ) (x : ℝ) : ℝ :=
  let := Classical.propDecidable
  if h : ∃ α : 𝒜, x ∈ ietTopSubinterval π u α then
    ietTopLeft π.swap w h.choose + (w h.choose / u h.choose) * (x - ietTopLeft π u h.choose)
  else x

lemma aietMap_def (π : PermPair 𝒜) (u w : 𝒜 → ℝ) (x : ℝ) : aietMap π u w x =
    (let := Classical.propDecidable
     if h : ∃ α : 𝒜, x ∈ ietTopSubinterval π u α then
       ietTopLeft π.swap w h.choose + (w h.choose / u h.choose) * (x - ietTopLeft π u h.choose)
     else x) := rfl

/-- Evaluation of `aietMap π u w` on a top subinterval `I_α^t(π, u)`. -/
theorem aietMap_of_mem_ietTopSubinterval {π : PermPair 𝒜} {u : 𝒜 → ℝ}
    (hu : ∀ γ, 0 ≤ u γ) (w : 𝒜 → ℝ) {α : 𝒜} {x : ℝ} (hx : x ∈ ietTopSubinterval π u α) :
    aietMap π u w x = ietTopLeft π.swap w α + (w α / u α) * (x - ietTopLeft π u α) := by
  have hex : ∃ β : 𝒜, x ∈ ietTopSubinterval π u β := ⟨α, hx⟩
  have hch : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hu hne) hex.choose_spec hx
  rw [aietMap_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex), hch]

lemma aietMap_of_notMem_ietInterval {π : PermPair 𝒜} {u : 𝒜 → ℝ} (hu : ∀ γ, 0 ≤ u γ)
    (w : 𝒜 → ℝ) {x : ℝ} (hx : x ∉ ietInterval u) : aietMap π u w x = x := by
  have hnot : ¬ ∃ α, x ∈ ietTopSubinterval π u α :=
    fun ⟨α, hα⟩ ↦ hx (ietTopSubinterval_subset_ietInterval π hu α hα)
  rw [aietMap_def]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- When `u = w` and `u` is strictly positive, `aietMap π u u` equals `ietMap π u`. -/
theorem aietMap_eq_ietMap_of_eq (π : PermPair 𝒜) {u : 𝒜 → ℝ} (hu : IsPosLengthVec u) :
    aietMap π u u = ietMap π u := by
  ext x; by_cases hx : x ∈ ietInterval u
  · rw [← iUnion_ietTopSubinterval π hu.nonneg, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
    rw [aietMap_of_mem_ietTopSubinterval hu.nonneg u hxα,
      ietMap_of_mem_ietTopSubinterval hu.nonneg hxα, div_self (hu α).ne', one_mul,
      ietTranslationVec_apply]; ring
  · rw [aietMap_of_notMem_ietInterval hu.nonneg u hx, ietMap_of_notMem_ietInterval hu.nonneg hx]

lemma aietMap_mem_ietBotSubinterval {π : PermPair 𝒜} {u w : 𝒜 → ℝ} (hu : IsPosLengthVec u)
    (hw : IsPosLengthVec w) {α : 𝒜} {x : ℝ} (hx : x ∈ ietTopSubinterval π u α) :
    aietMap π u w x ∈ ietBotSubinterval π w α := by
  rw [aietMap_of_mem_ietTopSubinterval hu.nonneg w hx, ← ietTopSubinterval_swap,
    mem_ietTopSubinterval_iff, ietTopRight_eq_add]
  rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add] at hx
  have hpos : 0 < w α / u α := div_pos (hw α) (hu α)
  have hmul : (w α / u α) * (x - ietTopLeft π u α) < (w α / u α) * u α :=
    mul_lt_mul_of_pos_left (by linarith [hx.2]) hpos
  rw [div_mul_cancel₀ _ (hu α).ne'] at hmul
  exact ⟨le_add_of_nonneg_right (mul_nonneg hpos.le (sub_nonneg.mpr hx.1)), by linarith⟩

/-- `aietMap π.swap w u` is the left inverse of `aietMap π u w` when `u, w` are positive with
equal total length. -/
@[grind =] theorem aietMap_swap_aietMap (π : PermPair 𝒜) {u w : 𝒜 → ℝ}
    (hu : IsPosLengthVec u) (hw : IsPosLengthVec w) (htot : ietTotalLength u = ietTotalLength w)
    (x : ℝ) : aietMap π.swap w u (aietMap π u w x) = x := by
  by_cases hx : x ∈ ietInterval u
  · rw [← iUnion_ietTopSubinterval π hu.nonneg, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
    have hy := aietMap_mem_ietBotSubinterval hu hw hxα; rw [← ietTopSubinterval_swap] at hy
    rw [aietMap_of_mem_ietTopSubinterval hw.nonneg u hy,
      aietMap_of_mem_ietTopSubinterval hu.nonneg w hxα, PermPair.swap_swap, add_sub_cancel_left,
      ← mul_assoc, div_mul_div_cancel₀ (hw α).ne', div_self (hu α).ne', one_mul, add_sub_cancel]
  · have hxw : x ∉ ietInterval w := by rwa [ietInterval_def, ← htot, ← ietInterval_def]
    rw [aietMap_of_notMem_ietInterval hu.nonneg w hx, aietMap_of_notMem_ietInterval hw.nonneg u hxw]

/-- On each branch `α`, `aietMap π u w` maps `I_α^t(π, u)` bijectively onto `I_α^b(π, w)`. -/
theorem bijOn_aietMap_subinterval (π : PermPair 𝒜) {u w : 𝒜 → ℝ} (hu : IsPosLengthVec u)
    (hw : IsPosLengthVec w) (htot : ietTotalLength u = ietTotalLength w) (α : 𝒜) :
    Set.BijOn (aietMap π u w) (ietTopSubinterval π u α) (ietBotSubinterval π w α) := by
  refine ⟨fun _ hx ↦ aietMap_mem_ietBotSubinterval hu hw hx, fun x₁ _ x₂ _ heq ↦ ?_,
    fun y hy ↦ ⟨aietMap π.swap w u y, by
      simpa using aietMap_mem_ietBotSubinterval hw hu
        (by simpa using hy : y ∈ ietTopSubinterval π.swap w α),
      by simpa using aietMap_swap_aietMap π.swap hw hu htot.symm y⟩⟩
  simpa [aietMap_swap_aietMap π hu hw htot] using congrArg (aietMap π.swap w u) heq

/-- `aietMap π u w` maps `ietInterval u` bijectively onto `ietInterval w`. -/
theorem bijOn_aietMap (π : PermPair 𝒜) {u w : 𝒜 → ℝ} (hu : IsPosLengthVec u)
    (hw : IsPosLengthVec w) (htot : ietTotalLength u = ietTotalLength w) :
    Set.BijOn (aietMap π u w) (ietInterval u) (ietInterval w) := by
  refine ⟨fun x hx ↦ ?_, fun x₁ _ x₂ _ heq ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← iUnion_ietTopSubinterval π hu.nonneg, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
    exact ietBotSubinterval_subset_ietInterval π hw.nonneg α
      (aietMap_mem_ietBotSubinterval hu hw hxα)
  · simpa [aietMap_swap_aietMap π hu hw htot] using congrArg (aietMap π.swap w u) heq
  · have hmem : aietMap π.swap w u y ∈ ietInterval u := by
      rw [← iUnion_ietTopSubinterval π.swap hw.nonneg, mem_iUnion] at hy; rcases hy with ⟨α, hyα⟩
      exact ietBotSubinterval_subset_ietInterval π.swap hu.nonneg α
        (aietMap_mem_ietBotSubinterval hw hu hyα)
    exact ⟨aietMap π.swap w u y, hmem, by simpa using aietMap_swap_aietMap π.swap hw hu htot.symm y⟩

/-- In the open interior of `I_α^t(π, u)`, `aietMap π u w` has constant derivative `w α / u α`. -/
theorem hasDerivAt_aietMap_Ioo {π : PermPair 𝒜} {u : 𝒜 → ℝ} (hu : ∀ γ, 0 ≤ u γ) (w : 𝒜 → ℝ)
    {α : 𝒜} {x : ℝ} (hx : x ∈ Set.Ioo (ietTopLeft π u α) (ietTopRight π u α)) :
    HasDerivAt (aietMap π u w) (w α / u α) x := by
  have heq : ∀ᶠ y in nhds x, aietMap π u w y =
      ietTopLeft π.swap w α + (w α / u α) * (y - ietTopLeft π u α) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact aietMap_of_mem_ietTopSubinterval hu w ⟨hy.1.le, hy.2⟩
  have hlin : HasDerivAt
      (fun y ↦ ietTopLeft π.swap w α + (w α / u α) * (y - ietTopLeft π u α)) (w α / u α) x := by
    simpa using (((hasDerivAt_id x).sub_const (ietTopLeft π u α)).const_mul (w α / u α)).const_add
      (ietTopLeft π.swap w α)
  exact hlin.congr_of_eventuallyEq heq

lemma deriv_aietMap_Ioo {π : PermPair 𝒜} {u : 𝒜 → ℝ} (hu : ∀ γ, 0 ≤ u γ) (w : 𝒜 → ℝ)
    {α : 𝒜} {x : ℝ} (hx : x ∈ Set.Ioo (ietTopLeft π u α) (ietTopRight π u α)) :
    deriv (aietMap π u w) x = w α / u α := (hasDerivAt_aietMap_Ioo hu w hx).deriv

/-- On `I_α^t(π, u)`, `aietMap π u w` has constant within-derivative `w α / u α`. -/
theorem hasDerivWithinAt_aietMap {π : PermPair 𝒜} {u : 𝒜 → ℝ} (hu : ∀ γ, 0 ≤ u γ) (w : 𝒜 → ℝ)
    {α : 𝒜} {x : ℝ} (hx : x ∈ ietTopSubinterval π u α) :
    HasDerivWithinAt (aietMap π u w) (w α / u α) (ietTopSubinterval π u α) x := by
  have hlin : HasDerivWithinAt
      (fun y ↦ ietTopLeft π.swap w α + (w α / u α) * (y - ietTopLeft π u α))
      (w α / u α) (ietTopSubinterval π u α) x := by
    simpa using ((((hasDerivAt_id x).sub_const (ietTopLeft π u α)).const_mul (w α / u α)).const_add
      (ietTopLeft π.swap w α)).hasDerivWithinAt
  exact hlin.congr (fun _ hy ↦ aietMap_of_mem_ietTopSubinterval hu w hy)
    (aietMap_of_mem_ietTopSubinterval hu w hx)

lemma zoomOperator_aietMap_eqOn_Ico {π : PermPair 𝒜} {u w : 𝒜 → ℝ} (hu : IsPosLengthVec u)
    (hw : IsPosLengthVec w) (α : 𝒜) :
    Set.EqOn (zoomOperator (ietTopLeft π u α) (ietTopRight π u α)
      (ietTopLeft π.swap w α) (ietTopRight π.swap w α) (aietMap π u w)) id (Set.Ico 0 1) := by
  intro t ht
  have hx : ietTopLeft π u α + u α * t ∈ ietTopSubinterval π u α := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]
    have hmul : u α * t < u α * 1 := mul_lt_mul_of_pos_left ht.2 (hu α)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (hu α).le ht.1), by linarith⟩
  rw [zoomOperator_apply, ietTopRight_eq_add, add_sub_cancel_left,
    aietMap_of_mem_ietTopSubinterval hu.nonneg w hx, ietTopRight_eq_add, add_sub_cancel_left,
    add_sub_cancel_left, add_sub_cancel_left, ← mul_assoc, div_mul_cancel₀ _ (hu α).ne',
    mul_div_cancel_left₀ _ (hw α).ne', id_eq]

/-- Predicate asserting that `f : ℝ → ℝ` is an AIET over `(π, u, w)` on `ietInterval u`. -/
def IsIntervalAIET (π : PermPair 𝒜) (u w : 𝒜 → ℝ) (f : ℝ → ℝ) : Prop :=
  IsPosLengthVec u ∧ IsPosLengthVec w ∧ ietTotalLength u = ietTotalLength w ∧
    Set.EqOn f (aietMap π u w) (ietInterval u)

lemma isIntervalAIET_def (π : PermPair 𝒜) (u w : 𝒜 → ℝ) (f : ℝ → ℝ) :
    IsIntervalAIET π u w f = (IsPosLengthVec u ∧ IsPosLengthVec w ∧
      ietTotalLength u = ietTotalLength w ∧ Set.EqOn f (aietMap π u w) (ietInterval u)) := rfl

@[grind =] lemma isIntervalAIET_iff {π : PermPair 𝒜} {u w : 𝒜 → ℝ} {f : ℝ → ℝ} :
    IsIntervalAIET π u w f ↔ IsPosLengthVec u ∧ IsPosLengthVec w ∧
      ietTotalLength u = ietTotalLength w ∧ Set.EqOn f (aietMap π u w) (ietInterval u) := Iff.rfl

/-- The canonical map `aietMap π u w` satisfies `IsIntervalAIET π u w`. -/
theorem isIntervalAIET_aietMap {π : PermPair 𝒜} {u w : 𝒜 → ℝ} (hu : IsPosLengthVec u)
    (hw : IsPosLengthVec w) (htot : ietTotalLength u = ietTotalLength w) :
    IsIntervalAIET π u w (aietMap π u w) := ⟨hu, hw, htot, Set.eqOn_refl _ _⟩

/-- Every AIET is a GIET. -/
theorem IsIntervalAIET.isIntervalGIET {π : PermPair 𝒜} {u w : 𝒜 → ℝ} {f : ℝ → ℝ}
    (hf : IsIntervalAIET π u w f) : IsIntervalGIET π u w f := by
  obtain ⟨hu, hw, htot, heq⟩ := hf
  refine ⟨hu, hw, htot, fun α ↦ (bijOn_aietMap_subinterval π hu hw htot α).congr
    fun _ hx ↦ (heq (ietTopSubinterval_subset_ietInterval π hu.nonneg α hx)).symm,
    fun α x hx y hy hxy ↦ ?_⟩
  rw [heq (ietTopSubinterval_subset_ietInterval π hu.nonneg α hx),
    heq (ietTopSubinterval_subset_ietInterval π hu.nonneg α hy),
    aietMap_of_mem_ietTopSubinterval hu.nonneg w hx,
    aietMap_of_mem_ietTopSubinterval hu.nonneg w hy]
  have hpos : 0 < w α / u α := div_pos (hw α) (hu α); nlinarith

/-- Mean nonlinearity `𝒩(f) = ∑_α (logDR α - logDL α)` across the branch endpoints. -/
def gietMeanNonlinearity (logDL logDR : 𝒜 → ℝ) : ℝ := ∑ α : 𝒜, (logDR α - logDL α)

lemma gietMeanNonlinearity_def (logDL logDR : 𝒜 → ℝ) :
    gietMeanNonlinearity logDL logDR = ∑ α : 𝒜, (logDR α - logDL α) := rfl

@[simp, grind =] lemma gietMeanNonlinearity_apply (logDL logDR : 𝒜 → ℝ) :
    gietMeanNonlinearity logDL logDR = ∑ α : 𝒜, (logDR α - logDL α) := rfl

@[grind =] lemma gietMeanNonlinearity_self (ω : 𝒜 → ℝ) :
    gietMeanNonlinearity ω ω = 0 := by simp [gietMeanNonlinearity_apply]

/-- Integral representation of the mean nonlinearity `𝒩(f)` via FTC on each branch. -/
theorem gietMeanNonlinearity_eq_sum_integral {a b : 𝒜 → ℝ} {df dlogdf : 𝒜 → ℝ → ℝ}
    {logDL logDR : 𝒜 → ℝ} (hab : ∀ α, a α ≤ b α)
    (hcont : ∀ α, ContinuousOn (fun x ↦ Real.log (df α x)) (Set.Icc (a α) (b α)))
    (hderiv : ∀ α, ∀ x ∈ Set.Ioo (a α) (b α),
      HasDerivAt (fun t ↦ Real.log (df α t)) (dlogdf α x) x)
    (hint : ∀ α, IntervalIntegrable (dlogdf α) volume (a α) (b α))
    (hL : ∀ α, Real.log (df α (a α)) = logDL α) (hR : ∀ α, Real.log (df α (b α)) = logDR α) :
    ∑ α : 𝒜, ∫ x in a α..b α, dlogdf α x = gietMeanNonlinearity logDL logDR := by
  rw [gietMeanNonlinearity_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab α) (hcont α) (hderiv α) (hint α),
    hL α, hR α]

end GIETAndAIET

section GIETLengthCocycle

/-- GIET length cocycle matrix `A^n(f)_{α, β} = ∑_{m ∈ visits(α, β)} |f^m(I'_β)| / |I'_β|`. -/
noncomputable def gietLengthCocycleMatrix {𝒜 : Type*} (f : ℝ → ℝ) (I' : 𝒜 → Set ℝ)
    (visitTimes : 𝒜 → 𝒜 → Finset ℕ) : Matrix 𝒜 𝒜 ℝ :=
  Matrix.of fun α β ↦ ∑ m ∈ visitTimes α β, volume.real (f^[m] '' I' β) / volume.real (I' β)

lemma gietLengthCocycleMatrix_def {𝒜 : Type*} (f : ℝ → ℝ) (I' : 𝒜 → Set ℝ)
    (visitTimes : 𝒜 → 𝒜 → Finset ℕ) : gietLengthCocycleMatrix f I' visitTimes =
      Matrix.of fun α β ↦
        ∑ m ∈ visitTimes α β, volume.real (f^[m] '' I' β) / volume.real (I' β) := rfl

@[simp, grind =] lemma gietLengthCocycleMatrix_apply {𝒜 : Type*} (f : ℝ → ℝ) (I' : 𝒜 → Set ℝ)
    (visitTimes : 𝒜 → 𝒜 → Finset ℕ) (α β : 𝒜) :
    gietLengthCocycleMatrix f I' visitTimes α β =
      ∑ m ∈ visitTimes α β, volume.real (f^[m] '' I' β) / volume.real (I' β) := rfl

/-- Length relation `(|I_α|)_α = A^n(f) *ᵥ (|I'_β|)_β`. -/
theorem gietLengthCocycleMatrix_mulVec_length {𝒜 : Type*} [Fintype 𝒜] (f : ℝ → ℝ)
    (I I' : 𝒜 → Set ℝ) (visitTimes : 𝒜 → 𝒜 → Finset ℕ) (hI'_pos : ∀ β, 0 < volume.real (I' β))
    (hpart : ∀ α, (⋃ β : 𝒜, ⋃ m ∈ visitTimes α β, f^[m] '' I' β) = I α)
    (hdisj : ∀ α, Set.Pairwise (↑(Finset.univ.sigma fun β ↦ visitTimes α β) : Set (Σ _ : 𝒜, ℕ))
      (Disjoint on fun p ↦ f^[p.2] '' I' p.1))
    (hmeas : ∀ α β, ∀ m ∈ visitTimes α β, MeasurableSet (f^[m] '' I' β))
    (hfin : ∀ α β, ∀ m ∈ visitTimes α β, volume (f^[m] '' I' β) ≠ ⊤) :
    (gietLengthCocycleMatrix f I' visitTimes) *ᵥ (fun β ↦ volume.real (I' β)) =
      fun α ↦ volume.real (I α) := by
  ext α; simp only [Matrix.mulVec, dotProduct, gietLengthCocycleMatrix_apply, Finset.sum_mul]
  have hcancel : ∀ β, (∑ m ∈ visitTimes α β,
      volume.real (f^[m] '' I' β) / volume.real (I' β) * volume.real (I' β)) =
      ∑ m ∈ visitTimes α β, volume.real (f^[m] '' I' β) := fun β ↦
    Finset.sum_congr rfl fun m _ ↦ div_mul_cancel₀ _ (hI'_pos β).ne'
  have hunion : (⋃ p ∈ (Finset.univ.sigma fun β ↦ visitTimes α β), f^[p.2] '' I' p.1) = I α := by
    rw [← hpart α]; ext x; simp
  simp_rw [hcancel]; rw [Finset.sum_sigma', ← hunion, measureReal_biUnion_finset (hdisj α)
    (fun p hp ↦ hmeas α p.1 p.2 (Finset.mem_sigma.mp hp).2)
    (fun p hp ↦ hfin α p.1 p.2 (Finset.mem_sigma.mp hp).2)]

/-- Mean-value representation of `gietLengthCocycleMatrix`. -/
theorem gietLengthCocycleMatrix_eq_sum_deriv {𝒜 : Type*} (f : ℝ → ℝ) (a b : 𝒜 → ℝ)
    (visitTimes : 𝒜 → 𝒜 → Finset ℕ) (hab : ∀ β, a β < b β)
    (himg : ∀ α β, ∀ m ∈ visitTimes α β,
      f^[m] '' Set.Ico (a β) (b β) = Set.Ico (f^[m] (a β)) (f^[m] (b β)) ∧
        f^[m] (a β) ≤ f^[m] (b β))
    (hcont : ∀ α β, ∀ m ∈ visitTimes α β, ContinuousOn (f^[m]) (Set.Icc (a β) (b β)))
    (hdiff : ∀ α β, ∀ m ∈ visitTimes α β, DifferentiableOn ℝ (f^[m]) (Set.Ioo (a β) (b β))) :
    ∃ x : 𝒜 → 𝒜 → ℕ → ℝ,
      (∀ α β m, m ∈ visitTimes α β → x α β m ∈ Set.Ioo (a β) (b β)) ∧
      ∀ α β, gietLengthCocycleMatrix f (fun γ ↦ Set.Ico (a γ) (b γ)) visitTimes α β =
        ∑ m ∈ visitTimes α β, deriv (f^[m]) (x α β m) := by
  classical
  have hex : ∀ α β m, m ∈ visitTimes α β → ∃ x ∈ Set.Ioo (a β) (b β),
      volume.real (f^[m] '' Set.Ico (a β) (b β)) / volume.real (Set.Ico (a β) (b β)) =
        deriv (f^[m]) x := fun α β m hm ↦ by
    obtain ⟨h1, h2⟩ := himg α β m hm
    rw [h1, Real.volume_real_Ico, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h2),
      max_eq_left (sub_nonneg.mpr (hab β).le)]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f^[m]) (hab β) (hcont α β m hm)
      (hdiff α β m hm)
    exact ⟨c, hc, hslope.symm⟩
  refine ⟨fun α β m ↦ if h : m ∈ visitTimes α β then (hex α β m h).choose else a β,
    fun α β m hm ↦ by simp only [hm, ↓reduceDIte]; exact (hex α β m hm).choose_spec.1,
    fun α β ↦ ?_⟩
  rw [gietLengthCocycleMatrix_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [hm, ↓reduceDIte]; exact (hex α β m hm).choose_spec.2

end GIETLengthCocycle

section Witnesses

private def finThreeRevPerm : PermPair (Fin 3) where
  top := Equiv.refl (Fin 3)
  bot := Equiv.swap (0 : Fin 3) 2

private lemma isIrreducible_finThreeRevPerm : IsIrreduciblePermPair finThreeRevPerm := by
  rw [isIrreduciblePermPair_iff]; intro k hk1 hk3 heq
  have h0 := Set.ext_iff.mp heq 0
  rcases (by change k < 3 at hk3; omega : k = 1 ∨ k = 2) with rfl | rfl <;>
    exact absurd h0 (by decide)

/-- Nontrivial `Fin 3` positive and negative witnesses for `IsIntervalGIET` and `IsIntervalAIET`. -/
theorem exists_fin_three_giet_aiet_and_not :
    (∃ (π : PermPair (Fin 3)) (u w : Fin 3 → ℝ) (f : ℝ → ℝ),
      IsIrreduciblePermPair π ∧ u ≠ w ∧ IsIntervalAIET π u w f ∧ IsIntervalGIET π u w f) ∧
    (∃ (π : PermPair (Fin 3)) (u w : Fin 3 → ℝ) (f : ℝ → ℝ),
      ¬ IsIntervalGIET π u w f ∧ ¬ IsIntervalAIET π u w f) := by
  let u : Fin 3 → ℝ := ![1, 2, 3]; let w : Fin 3 → ℝ := ![2, 3, 1]
  have hu : IsPosLengthVec u := fun i ↦ by fin_cases i <;> simp [u]
  have hw : IsPosLengthVec w := fun i ↦ by fin_cases i <;> simp [w]
  have htot : ietTotalLength u = ietTotalLength w := by
    simp [ietTotalLength_apply, Fin.sum_univ_three, u, w]; norm_num
  have haiet := isIntervalAIET_aietMap (π := finThreeRevPerm) hu hw htot
  refine ⟨⟨finThreeRevPerm, u, w, aietMap finThreeRevPerm u w, isIrreducible_finThreeRevPerm,
    fun h ↦ by have := congrFun h 0; simp [u, w] at this, haiet, haiet.isIntervalGIET⟩,
    ⟨finThreeRevPerm, u, w, fun _ ↦ -1, ?_, ?_⟩⟩
  · intro hgiet
    have h0 := (hgiet.2.2.2.1 0).mapsTo (by
      rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]; exact ⟨le_rfl, by linarith [hu 0]⟩)
    have := ietBotSubinterval_subset_ietInterval finThreeRevPerm hw.nonneg 0 h0
    rw [mem_ietInterval_iff] at this; linarith [this.1]
  · intro haiet
    have h0 : (-1 : ℝ) = aietMap finThreeRevPerm u w 0 :=
      haiet.2.2.2 ⟨le_rfl, hu.ietTotalLength_pos⟩
    have hL : ietTopLeft finThreeRevPerm u 0 = 0 := by
      rw [ietTopLeft_def]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      exact absurd hβ (Fin.not_lt_zero _)
    have hmem : (0 : ℝ) ∈ ietTopSubinterval finThreeRevPerm u 0 := by
      rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add, hL]; exact ⟨le_rfl, by simpa using hu 0⟩
    rw [aietMap_of_mem_ietTopSubinterval hu.nonneg w hmem, hL] at h0
    have hnn := ietTopLeft_nonneg hw.nonneg (π := finThreeRevPerm.swap) 0; linarith

end Witnesses

end Dynamics
