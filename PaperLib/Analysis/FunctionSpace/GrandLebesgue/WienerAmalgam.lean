module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Continuous-Window Wiener Amalgam Spaces

This module develops continuous-window Wiener amalgam extended seminorms, membership predicates,
and Banach function spaces $W_Q(L^p, L^q)$ on additive groups and normed spaces, together with
compact-window independence, the diagonal Tonelli identification $W_Q(L^p, L^p) = L^p$, and local
and global exponent monotonicity embeddings.

## Main declarations

* `PaperLib.MeasureTheory.windowShift`: translated window `(· + x) '' Q`, with membership,
  compactness, measurability, right-translation measure invariance, and nonempty-interior transfer
  lemmas.
* `PaperLib.MeasureTheory.wienerControlFun`,
  `PaperLib.MeasureTheory.eWeightedWienerAmalgamNorm`,
  `PaperLib.MeasureTheory.eWienerAmalgamNorm`,
  `PaperLib.MeasureTheory.MemWeightedWienerAmalgam`,
  `PaperLib.MeasureTheory.MemWienerAmalgam`: local window `L^p` control function, two-measure and
  single-measure extended Wiener amalgam functionals, and membership predicates for extended-norm
  codomains `[TopologicalSpace F] [ENorm F]`.
* `PaperLib.MeasureTheory.measurable_wienerControlFun`,
  `PaperLib.MeasureTheory.eWeightedWienerAmalgamNorm_add_le`,
  `PaperLib.MeasureTheory.eWienerAmalgamNorm_eq_zero_iff`,
  `PaperLib.MeasureTheory.WienerAmalgamSpace`: Borel measurability of the control function,
  Minkowski subadditivity, definiteness, and the Banach space `WienerAmalgamSpace G μ Q p q` on
  `E →ₘ[μ] G`.
* `PaperLib.MeasureTheory.exists_finset_windowShift_cover`,
  `PaperLib.MeasureTheory.wienerControlFun_le_sum_of_windowShift_cover`,
  `PaperLib.MeasureTheory.eWienerAmalgamNorm_le_of_windowShift_cover`,
  `PaperLib.MeasureTheory.exists_eWienerAmalgamNorm_le_of_isCompact`,
  `PaperLib.MeasureTheory.memWienerAmalgam_iff_of_isCompact`,
  `PaperLib.MeasureTheory.eWienerAmalgamNorm_self_eq`,
  `PaperLib.MeasureTheory.memWienerAmalgam_self_iff_memLp`,
  `PaperLib.MeasureTheory.eWienerAmalgamNorm_le_of_le_local`,
  `PaperLib.MeasureTheory.exists_eWienerAmalgamNorm_le_of_le_global`: compact-window equivalence,
  diagonal `L^p` coincidence, and local and global exponent embeddings.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Applied and Numerical Harmonic Analysis,
  Birkhäuser, 2001, DOI `10.1007/978-1-4612-0003-1`.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* H. G. Feichtinger and F. Weisz, *Wiener amalgams and pointwise summability of Fourier transforms
  and Fourier series*, Math. Proc. Cambridge Philos. Soc. 140 (2006), no. 3, 509–536,
  DOI `10.1017/s0305004106009273`.
* E. Cordero and F. Nicola, *Metaplectic representation on Wiener amalgam spaces and applications
  to the Schrödinger equation*, J. Funct. Anal. 254 (2007), no. 2, 506–534,
  DOI `10.1016/j.jfa.2007.09.015`.
* H. G. Feichtinger, *Wiener Amalgams over Euclidean Spaces and Some of Their Applications*,
  Function Spaces, CRC Press, 2020, 123–138, DOI `10.1201/9781003066804-13`.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Window Translates, Control Functions, and Extended Amalgam Norms
(`subsec:gl-wiener-amalgam`, `def:gl-wiener-amalgam`) -/

section WindowShift

/-- Right-translated window `Q + x = (· + x) '' Q` centered at `x : E`. -/
@[expose]
def windowShift {E : Type*} [Add E] (Q : Set E) (x : E) : Set E := (· + x) '' Q

theorem windowShift_def {E : Type*} [Add E] (Q : Set E) (x : E) :
    windowShift Q x = (· + x) '' Q := rfl

@[simp, grind =]
theorem windowShift_empty {E : Type*} [Add E] (x : E) :
    windowShift (∅ : Set E) x = ∅ := image_empty _

theorem windowShift_mono {E : Type*} [Add E] {Q₁ Q₂ : Set E} (h : Q₁ ⊆ Q₂) (x : E) :
    windowShift Q₁ x ⊆ windowShift Q₂ x := image_mono h

@[simp]
theorem windowShift_nonempty {E : Type*} [Add E] {Q : Set E} (x : E) :
    (windowShift Q x).Nonempty ↔ Q.Nonempty := image_nonempty

@[simp, grind =]
theorem windowShift_zero {E : Type*} [AddZeroClass E] (Q : Set E) : windowShift Q 0 = Q := by
  simp [windowShift_def]

@[simp, grind =]
theorem mem_windowShift_iff {E : Type*} [AddGroup E] {Q : Set E} {x t : E} :
    t ∈ windowShift Q x ↔ t - x ∈ Q := by
  rw [windowShift_def, mem_image]
  exact ⟨fun ⟨q, hq, hqx⟩ ↦ by simpa [← hqx] using hq, fun h ↦ ⟨t - x, h, sub_add_cancel t x⟩⟩

theorem windowShift_eq_preimage_sub {E : Type*} [AddGroup E] (Q : Set E) (x : E) :
    windowShift Q x = (· - x) ⁻¹' Q := ext fun _ ↦ mem_windowShift_iff

/-- Right translation preserves compactness of a window `Q`. -/
theorem isCompact_windowShift {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {Q : Set E} (hQ : IsCompact Q) (x : E) : IsCompact (windowShift Q x) :=
  hQ.image (continuous_add_const x)

/-- Right translation preserves Borel measurability of a window `Q`. -/
theorem measurableSet_windowShift {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] [MeasurableSpace E] [BorelSpace E] {Q : Set E}
    (hQ : MeasurableSet Q) (x : E) : MeasurableSet (windowShift Q x) := by
  rw [windowShift_eq_preimage_sub]; exact (continuous_sub_right x).measurable hQ

/-- Right-invariant measures assign the same measure to `windowShift Q x` and `Q`. -/
@[simp, grind =]
theorem measure_windowShift {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddRightInvariant] (Q : Set E) (x : E) : μ (windowShift Q x) = μ Q := by
  have hpre : windowShift Q x = (fun t : E ↦ t + -x) ⁻¹' Q := by ext t; simp [sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right]

/-- The interior of `windowShift Q x` is `windowShift (interior Q) x`. -/
theorem interior_windowShift {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] (Q : Set E) (x : E) :
    interior (windowShift Q x) = windowShift (interior Q) x :=
  ((Homeomorph.addRight x).image_interior Q).symm

/-- Nonemptiness of the interior of `Q` transfers to every translated window `windowShift Q x`. -/
theorem nonempty_interior_windowShift {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] {Q : Set E} (hQ : (interior Q).Nonempty) (x : E) :
    (interior (windowShift Q x)).Nonempty := by rwa [interior_windowShift, windowShift_nonempty]

end WindowShift

section CoreDefinitions

variable {E F F' : Type*} [Add E] [MeasurableSpace E]
  [TopologicalSpace F] [ENorm F] [TopologicalSpace F'] [ENorm F']

/-- The *Wiener local control function* of `f : E → F` with respect to local measure `μ_loc`,
window `Q : Set E`, and local exponent `p : ℝ≥0∞`:
`x ↦ eLpNorm f p (μ_loc.restrict (windowShift Q x))`. -/
@[expose]
noncomputable def wienerControlFun (μ_loc : Measure E) (Q : Set E) (p : ℝ≥0∞) (f : E → F)
    (x : E) : ℝ≥0∞ := eLpNorm f p (μ_loc.restrict (windowShift Q x))

/-- The *two-measure extended Wiener amalgam functional* of `f : E → F` with local measure `μ_loc`,
global measure `μ_glob`, window `Q`, local exponent `p`, and global exponent `q`. -/
@[expose]
noncomputable def eWeightedWienerAmalgamNorm (μ_loc μ_glob : Measure E) (Q : Set E) (p q : ℝ≥0∞)
    (f : E → F) : ℝ≥0∞ := eLpNorm (wienerControlFun μ_loc Q p f) q μ_glob

/-- The *extended Wiener amalgam functional* of `f : E → F` with respect to `μ`, window `Q`, local
exponent `p`, and global exponent `q`. -/
@[expose]
noncomputable def eWienerAmalgamNorm (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  eWeightedWienerAmalgamNorm μ μ Q p q f

/-- Membership predicate for the two-measure Wiener amalgam class: `f` is `μ_loc`-almost everywhere
strongly measurable and `eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f < ⊤`. -/
@[expose]
def MemWeightedWienerAmalgam (μ_loc μ_glob : Measure E) (Q : Set E) (p q : ℝ≥0∞)
    (f : E → F) : Prop :=
  AEStronglyMeasurable f μ_loc ∧ eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f < ⊤

/-- Membership predicate for the Wiener amalgam class $W_Q(L^p, L^q)(E, \mu)$: `f` is `μ`-almost
everywhere strongly measurable and `eWienerAmalgamNorm μ Q p q f < ⊤`. -/
@[expose]
def MemWienerAmalgam (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) (f : E → F) : Prop :=
  AEStronglyMeasurable f μ ∧ eWienerAmalgamNorm μ Q p q f < ⊤

theorem wienerControlFun_def (μ_loc : Measure E) (Q : Set E) (p : ℝ≥0∞) (f : E → F) (x : E) :
    wienerControlFun μ_loc Q p f x = eLpNorm f p (μ_loc.restrict (windowShift Q x)) := rfl

@[simp, grind =]
theorem wienerControlFun_apply (μ_loc : Measure E) (Q : Set E) (p : ℝ≥0∞) (f : E → F) (x : E) :
    wienerControlFun μ_loc Q p f x = eLpNorm f p (μ_loc.restrict (windowShift Q x)) := rfl

theorem eWeightedWienerAmalgamNorm_def (μ_loc μ_glob : Measure E) (Q : Set E) (p q : ℝ≥0∞)
    (f : E → F) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f =
      eLpNorm (wienerControlFun μ_loc Q p f) q μ_glob := rfl

theorem eWienerAmalgamNorm_def (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) (f : E → F) :
    eWienerAmalgamNorm μ Q p q f = eWeightedWienerAmalgamNorm μ μ Q p q f := rfl

theorem eWienerAmalgamNorm_eq_eLpNorm (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) (f : E → F) :
    eWienerAmalgamNorm μ Q p q f = eLpNorm (wienerControlFun μ Q p f) q μ := rfl

@[simp, grind =]
theorem memWeightedWienerAmalgam_iff {μ_loc μ_glob : Measure E} {Q : Set E} {p q : ℝ≥0∞}
    {f : E → F} :
    MemWeightedWienerAmalgam μ_loc μ_glob Q p q f ↔
      AEStronglyMeasurable f μ_loc ∧ eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f < ⊤ := Iff.rfl

@[simp, grind =]
theorem memWienerAmalgam_iff {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞} {f : E → F} :
    MemWienerAmalgam μ Q p q f ↔
      AEStronglyMeasurable f μ ∧ eWienerAmalgamNorm μ Q p q f < ⊤ := Iff.rfl

/-- Extraction of `AEStronglyMeasurable` from `MemWienerAmalgam`. -/
theorem MemWienerAmalgam.aestronglyMeasurable {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞} {f : E → F}
    (hf : MemWienerAmalgam μ Q p q f) : AEStronglyMeasurable f μ := hf.1

/-- Extraction of norm finiteness from `MemWienerAmalgam`. -/
theorem MemWienerAmalgam.eWienerAmalgamNorm_lt_top {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞}
    {f : E → F} (hf : MemWienerAmalgam μ Q p q f) : eWienerAmalgamNorm μ Q p q f < ⊤ := hf.2

/-- Non-top form of `MemWienerAmalgam.eWienerAmalgamNorm_lt_top`. -/
theorem MemWienerAmalgam.eWienerAmalgamNorm_ne_top {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞}
    {f : E → F} (hf : MemWienerAmalgam μ Q p q f) : eWienerAmalgamNorm μ Q p q f ≠ ⊤ := hf.2.ne

/-- Indicator representation of `wienerControlFun` for a measurable shifted window and any
extended-seminormed additive monoid codomain (covering both `[NormedAddCommGroup G]` and `ℝ≥0∞`). -/
theorem wienerControlFun_eq_eLpNorm_indicator {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] {μ_loc : Measure E} {Q : Set E} {p : ℝ≥0∞} (g : E → G) {x : E}
    (hx : MeasurableSet (windowShift Q x)) :
    wienerControlFun μ_loc Q p g x = eLpNorm ((windowShift Q x).indicator g) p μ_loc :=
  (eLpNorm_indicator_eq_eLpNorm_restrict hx.nullMeasurableSet).symm

/-- `μ_loc`-almost everywhere congruence of `wienerControlFun`. -/
theorem wienerControlFun_congr_ae {μ_loc : Measure E} {Q : Set E} {p : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ_loc] f₂) : wienerControlFun μ_loc Q p f₁ = wienerControlFun μ_loc Q p f₂ :=
  funext fun _ ↦ eLpNorm_congr_ae (ae_restrict_of_ae h)

/-- `μ_loc`-almost everywhere congruence of `eWeightedWienerAmalgamNorm`. -/
theorem eWeightedWienerAmalgamNorm_congr_ae {μ_loc : Measure E} (μ_glob : Measure E) {Q : Set E}
    {p q : ℝ≥0∞} {f₁ f₂ : E → F} (h : f₁ =ᵐ[μ_loc] f₂) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f₁ =
      eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f₂ := by
  rw [eWeightedWienerAmalgamNorm_def, eWeightedWienerAmalgamNorm_def, wienerControlFun_congr_ae h]

/-- `μ`-almost everywhere congruence of `eWienerAmalgamNorm`. -/
theorem eWienerAmalgamNorm_congr_ae {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ] f₂) :
    eWienerAmalgamNorm μ Q p q f₁ = eWienerAmalgamNorm μ Q p q f₂ :=
  eWeightedWienerAmalgamNorm_congr_ae μ h

/-- `μ`-almost everywhere congruence of `MemWienerAmalgam`. -/
theorem memWienerAmalgam_congr_ae {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ] f₂) : MemWienerAmalgam μ Q p q f₁ ↔ MemWienerAmalgam μ Q p q f₂ :=
  ⟨fun hf ↦ ⟨hf.1.congr h, eWienerAmalgamNorm_congr_ae h ▸ hf.2⟩,
    fun hf ↦ ⟨hf.1.congr h.symm, eWienerAmalgamNorm_congr_ae h.symm ▸ hf.2⟩⟩

/-- Pointwise `μ_loc`-a.e. extended-norm monotonicity of `wienerControlFun`. -/
theorem wienerControlFun_mono_ae {μ_loc : Measure E} {Q : Set E} {p : ℝ≥0∞}
    {f : E → F} {g : E → F'} (hf : AEStronglyMeasurable f μ_loc)
    (h : ∀ᵐ y ∂μ_loc, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : E) :
    wienerControlFun μ_loc Q p f x ≤ wienerControlFun μ_loc Q p g x :=
  eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)

end CoreDefinitions

/-! ### 2. Measurability, Algebraic Properties, and the Banach Space $W_Q(L^p, L^q)$
(`def:gl-wiener-amalgam`) -/

section MeasurabilityAndAlgebra

section Measurability

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [ContinuousENorm F]

/-- For an `SFinite` local measure `μ_loc` and Borel-measurable window `Q`, the Wiener control
function `wienerControlFun μ_loc Q p f` of any `μ_loc`-a.e. strongly measurable map `f` is Borel
measurable across all exponents `p : ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_wienerControlFun {μ_loc : Measure E} [SFinite μ_loc] {Q : Set E}
    (hQ : MeasurableSet Q) (p : ℝ≥0∞) {f : E → F} (hf : AEStronglyMeasurable f μ_loc) :
    Measurable (wienerControlFun μ_loc Q p f) := by
  rw [wienerControlFun_congr_ae hf.ae_eq_mk]
  let g : E → F := hf.mk f
  have hg_enorm : Measurable fun t : E ↦ ‖g t‖ₑ := hf.stronglyMeasurable_mk.eNorm
  have hS : MeasurableSet {tx : E × E | tx.1 - tx.2 ∈ Q} := continuous_sub.measurable hQ
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [show wienerControlFun μ_loc Q 0 g = 0 from funext fun _ ↦
      eLpNorm_exponent_zero hf.stronglyMeasurable_mk.aestronglyMeasurable]
    exact measurable_const
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine measurable_of_Ioi fun c ↦ ?_
    let K : Set (E × E) := {tx : E × E | c < ‖g tx.1‖ₑ ∧ tx.1 - tx.2 ∈ Q}
    have hK : MeasurableSet K :=
      ((measurableSet_Ioi.preimage hg_enorm).preimage measurable_fst).inter hS
    have hΦ : Measurable fun x : E ↦ ∫⁻ t : E, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x) ∂μ_loc :=
      (measurable_const.indicator hK).lintegral_prod_left'
    have hset : wienerControlFun μ_loc Q ⊤ g ⁻¹' Ioi c =
        (fun x : E ↦ ∫⁻ t : E, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x) ∂μ_loc) ⁻¹' Ioi 0 := by
      ext x
      have hg_ae : AEStronglyMeasurable g (μ_loc.restrict (windowShift Q x)) :=
        hf.stronglyMeasurable_mk.aestronglyMeasurable
      rw [mem_preimage, mem_Ioi, wienerControlFun_apply, eLpNorm_exponent_top hg_ae,
        eLpNormEssSup_eq_essSup_eNorm, mem_preimage, mem_Ioi]
      have h_int : ∫⁻ t : E, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x) ∂μ_loc =
          (μ_loc.restrict (windowShift Q x)) {t : E | c < ‖g t‖ₑ} := by
        have hslice : (fun t : E ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x)) =
            ({t : E | c < ‖g t‖ₑ} ∩ windowShift Q x).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext t; by_cases ht : c < ‖g t‖ₑ ∧ t - x ∈ Q <;> simp [K, ht]
        have h_set_meas : MeasurableSet ({t : E | c < ‖g t‖ₑ} ∩ windowShift Q x) :=
          (measurableSet_Ioi.preimage hg_enorm).inter (measurableSet_windowShift hQ x)
        rw [hslice]
        change ∫⁻ t : E, ({t : E | c < ‖g t‖ₑ} ∩ windowShift Q x).indicator 1 t ∂μ_loc = _
        rw [lintegral_indicator_one h_set_meas]
        exact (Measure.restrict_apply' (measurableSet_windowShift hQ x)).symm
      rw [h_int, pos_iff_ne_zero]
      constructor
      · intro hlt hν0; exact not_le_of_gt hlt (by rw [essSup_eq_sInf]; exact sInf_le hν0)
      · intro hν_ne
        by_contra! hle
        exact hν_ne (measure_mono_null (fun t (ht : c < ‖g t‖ₑ) ↦ hle.trans_lt ht)
          (meas_essSup_lt (f := fun t ↦ ‖g t‖ₑ) (μ := μ_loc.restrict (windowShift Q x))))
    rw [hset]; exact measurableSet_Ioi.preimage hΦ
  · have h_ind : Measurable fun tx : E × E ↦
        {tx : E × E | tx.1 - tx.2 ∈ Q}.indicator (fun tx ↦ ‖g tx.1‖ₑ ^ p.toReal) tx :=
      ((hg_enorm.pow_const p.toReal).comp measurable_fst).indicator hS
    have h_eq : wienerControlFun μ_loc Q p g = fun x : E ↦
        (∫⁻ t : E, {tx : E × E | tx.1 - tx.2 ∈ Q}.indicator
          (fun tx ↦ ‖g tx.1‖ₑ ^ p.toReal) (t, x) ∂μ_loc) ^ (1 / p.toReal) := by
      ext x
      have hg_ae : AEStronglyMeasurable g (μ_loc.restrict (windowShift Q x)) :=
        hf.stronglyMeasurable_mk.aestronglyMeasurable
      rw [wienerControlFun_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg_ae,
        ← lintegral_indicator (measurableSet_windowShift hQ x)]
      congr 2; ext t; by_cases ht : t - x ∈ Q <;> simp [ht]
    rw [h_eq]; exact h_ind.lintegral_prod_left'.pow_const (1 / p.toReal)

end Measurability

section BasicNormProperties

variable {E : Type*} [Add E] [MeasurableSpace E]

section ESeminormedAddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]

@[simp, grind =]
theorem wienerControlFun_zero (μ_loc : Measure E) (Q : Set E) (p : ℝ≥0∞) :
    wienerControlFun μ_loc Q p (0 : E → G) = 0 := funext fun _ ↦ eLpNorm_zero

@[simp, grind =]
theorem eWeightedWienerAmalgamNorm_zero (μ_loc μ_glob : Measure E) (Q : Set E) (p q : ℝ≥0∞) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q (0 : E → G) = 0 := by
  simp [eWeightedWienerAmalgamNorm_def]

@[simp, grind =]
theorem eWienerAmalgamNorm_zero (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) :
    eWienerAmalgamNorm μ Q p q (0 : E → G) = 0 := by simp [eWienerAmalgamNorm_def]

/-- The zero function belongs to every Wiener amalgam class `MemWienerAmalgam μ Q p q`. -/
theorem memWienerAmalgam_zero (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) :
    MemWienerAmalgam μ Q p q (0 : E → G) := ⟨aestronglyMeasurable_zero, by simp⟩

end ESeminormedAddMonoid

section ContinuousENorm

variable {F : Type*} [TopologicalSpace F] [ContinuousENorm F]

theorem wienerControlFun_enorm {μ_loc : Measure E} (Q : Set E) (p : ℝ≥0∞) {f : E → F}
    (hf : AEStronglyMeasurable f μ_loc) :
    wienerControlFun μ_loc Q p (fun y ↦ ‖f y‖ₑ) = wienerControlFun μ_loc Q p f :=
  funext fun _ ↦ eLpNorm_eNorm f hf.restrict

theorem eWeightedWienerAmalgamNorm_enorm {μ_loc : Measure E} (μ_glob : Measure E) (Q : Set E)
    (p q : ℝ≥0∞) {f : E → F} (hf : AEStronglyMeasurable f μ_loc) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q (fun y ↦ ‖f y‖ₑ) =
      eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f := by
  rw [eWeightedWienerAmalgamNorm_def, wienerControlFun_enorm Q p hf,
    ← eWeightedWienerAmalgamNorm_def]

theorem eWienerAmalgamNorm_enorm {μ : Measure E} (Q : Set E) (p q : ℝ≥0∞) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eWienerAmalgamNorm μ Q p q (fun y ↦ ‖f y‖ₑ) = eWienerAmalgamNorm μ Q p q f :=
  eWeightedWienerAmalgamNorm_enorm μ Q p q hf

end ContinuousENorm

section NormedGroup

variable {G : Type*} [NormedAddCommGroup G]

@[simp, grind =]
theorem wienerControlFun_neg (μ_loc : Measure E) (Q : Set E) (p : ℝ≥0∞) (f : E → G) :
    wienerControlFun μ_loc Q p (-f) = wienerControlFun μ_loc Q p f :=
  funext fun _ ↦ eLpNorm_neg f p _

@[simp, grind =]
theorem eWeightedWienerAmalgamNorm_neg (μ_loc μ_glob : Measure E) (Q : Set E) (p q : ℝ≥0∞)
    (f : E → G) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q (-f) =
      eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f := by
  rw [eWeightedWienerAmalgamNorm_def, wienerControlFun_neg, ← eWeightedWienerAmalgamNorm_def]

@[simp, grind =]
theorem eWienerAmalgamNorm_neg (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) (f : E → G) :
    eWienerAmalgamNorm μ Q p q (-f) = eWienerAmalgamNorm μ Q p q f :=
  eWeightedWienerAmalgamNorm_neg μ μ Q p q f

/-- Negation preserves membership in `MemWienerAmalgam μ Q p q`. -/
@[grind =]
theorem memWienerAmalgam_neg_iff {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞} {f : E → G} :
    MemWienerAmalgam μ Q p q (-f) ↔ MemWienerAmalgam μ Q p q f :=
  ⟨fun hf ↦ ⟨neg_neg f ▸ hf.1.neg, eWienerAmalgamNorm_neg μ Q p q f ▸ hf.2⟩,
    fun hf ↦ ⟨hf.1.neg, (eWienerAmalgamNorm_neg μ Q p q f).symm ▸ hf.2⟩⟩

@[simp, grind =]
theorem wienerControlFun_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] (μ_loc : Measure E) (Q : Set E) (p : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    wienerControlFun μ_loc Q p (c • f) = fun x ↦ ‖c‖ₑ * wienerControlFun μ_loc Q p f x :=
  funext fun _ ↦ eLpNorm_const_smul c f p _

@[simp, grind =]
theorem eWeightedWienerAmalgamNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] (μ_loc μ_glob : Measure E) (Q : Set E) (p q : ℝ≥0∞) (c : 𝕜)
    (f : E → G) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q (c • f) =
      ‖c‖ₑ * eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f := by
  rw [eWeightedWienerAmalgamNorm_def, wienerControlFun_const_smul]
  have hsmul : (fun x : E ↦ ‖c‖ₑ * wienerControlFun μ_loc Q p f x) =
      ‖c‖₊ • wienerControlFun μ_loc Q p f := by ext x; rfl
  rw [hsmul, eLpNorm_const_smul_nnreal]; rfl

@[simp, grind =]
theorem eWienerAmalgamNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] (μ : Measure E) (Q : Set E) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eWienerAmalgamNorm μ Q p q (c • f) = ‖c‖ₑ * eWienerAmalgamNorm μ Q p q f :=
  eWeightedWienerAmalgamNorm_const_smul μ μ Q p q c f

/-- Scalar multiplication preserves `MemWienerAmalgam`. -/
theorem MemWienerAmalgam.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] {μ : Measure E} {Q : Set E} {p q : ℝ≥0∞} (c : 𝕜) {f : E → G}
    (hf : MemWienerAmalgam μ Q p q f) : MemWienerAmalgam μ Q p q (c • f) :=
  ⟨hf.1.const_smul c, by
    rw [eWienerAmalgamNorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

end NormedGroup

end BasicNormProperties

section MonotonicityTriangleAndDefiniteness

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Pointwise `μ_loc`-a.e. extended-norm monotonicity of `eWeightedWienerAmalgamNorm`. -/
theorem eWeightedWienerAmalgamNorm_mono_ae {F F' : Type*} [TopologicalSpace F] [ContinuousENorm F]
    [TopologicalSpace F'] [ENorm F'] {μ_loc : Measure E} [SFinite μ_loc] (μ_glob : Measure E)
    {Q : Set E} (hQ : MeasurableSet Q) {p q : ℝ≥0∞} {f : E → F} {g : E → F'}
    (hf : AEStronglyMeasurable f μ_loc) (h : ∀ᵐ y ∂μ_loc, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f ≤
      eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q g :=
  eLpNorm_mono_eNorm (measurable_wienerControlFun hQ p hf).aestronglyMeasurable
    fun x ↦ by simpa using wienerControlFun_mono_ae hf h x

/-- Pointwise `μ`-a.e. extended-norm monotonicity of `eWienerAmalgamNorm`. -/
theorem eWienerAmalgamNorm_mono_ae {F F' : Type*} [TopologicalSpace F] [ContinuousENorm F]
    [TopologicalSpace F'] [ENorm F'] {μ : Measure E} [SFinite μ] {Q : Set E} (hQ : MeasurableSet Q)
    {p q : ℝ≥0∞} {f : E → F} {g : E → F'} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eWienerAmalgamNorm μ Q p q f ≤ eWienerAmalgamNorm μ Q p q g :=
  eWeightedWienerAmalgamNorm_mono_ae μ hQ hf h

/-- Pointwise `μ`-a.e. domination preserves `MemWienerAmalgam`. -/
theorem MemWienerAmalgam.mono_ae {F F' : Type*} [TopologicalSpace F] [ContinuousENorm F]
    [TopologicalSpace F'] [ENorm F'] {μ : Measure E} [SFinite μ] {Q : Set E} (hQ : MeasurableSet Q)
    {p q : ℝ≥0∞} {f : E → F} {g : E → F'} (hg : MemWienerAmalgam μ Q p q g)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    MemWienerAmalgam μ Q p q f := ⟨hf, (eWienerAmalgamNorm_mono_ae hQ hf h).trans_lt hg.2⟩

/-- Minkowski triangle inequality for `eWeightedWienerAmalgamNorm` when `1 ≤ p` and `1 ≤ q`. -/
theorem eWeightedWienerAmalgamNorm_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    [ContinuousAdd G] {μ_loc : Measure E} [SFinite μ_loc] (μ_glob : Measure E) {Q : Set E}
    (hQ : MeasurableSet Q) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f g : E → G}
    (hf : AEStronglyMeasurable f μ_loc) (hg : AEStronglyMeasurable g μ_loc) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q (f + g) ≤
      eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q f +
        eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q g :=
  (eLpNorm_mono_eNorm (measurable_wienerControlFun hQ p (hf.add hg)).aestronglyMeasurable
    fun _ ↦ by simpa using eLpNorm_add_le hp).trans (eLpNorm_add_le hq)

/-- Minkowski triangle inequality for `eWienerAmalgamNorm` when `1 ≤ p` and `1 ≤ q`. -/
theorem eWienerAmalgamNorm_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    [ContinuousAdd G] {μ : Measure E} [SFinite μ] {Q : Set E} (hQ : MeasurableSet Q) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {f g : E → G} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eWienerAmalgamNorm μ Q p q (f + g) ≤
      eWienerAmalgamNorm μ Q p q f + eWienerAmalgamNorm μ Q p q g :=
  eWeightedWienerAmalgamNorm_add_le μ hQ hp hq hf hg

/-- Quasi-triangle finiteness bound for `eWeightedWienerAmalgamNorm` across all exponents
`p q : ℝ≥0∞`. -/
theorem eWeightedWienerAmalgamNorm_add_lt_top {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] [ContinuousAdd G] {μ_loc : Measure E} [SFinite μ_loc]
    (μ_glob : Measure E) {Q : Set E} (hQ : MeasurableSet Q) {p q : ℝ≥0∞} {f g : E → G}
    (hf : MemWeightedWienerAmalgam μ_loc μ_glob Q p q f)
    (hg : MemWeightedWienerAmalgam μ_loc μ_glob Q p q g) :
    eWeightedWienerAmalgamNorm μ_loc μ_glob Q p q (f + g) < ⊤ := by
  have h1 : MemLp (wienerControlFun μ_loc Q p f) q μ_glob := hf.2
  have h2 : MemLp (wienerControlFun μ_loc Q p g) q μ_glob := hg.2
  have hmul_lt : eLpNorm ((ENNReal.LpAddConst p).toNNReal •
      (wienerControlFun μ_loc Q p f + wienerControlFun μ_loc Q p g)) q μ_glob < ⊤ := by
    rw [eLpNorm_const_smul_nnreal]; exact ENNReal.mul_lt_top eNorm_lt_top (h1.add h2).eLpNorm_lt_top
  refine (eLpNorm_mono_eNorm (measurable_wienerControlFun hQ p (hf.1.add hg.1)).aestronglyMeasurable
    fun x ↦ ?_).trans_lt hmul_lt
  have hpt : wienerControlFun μ_loc Q p (f + g) x ≤
      ENNReal.LpAddConst p * (wienerControlFun μ_loc Q p f x + wienerControlFun μ_loc Q p g x) :=
    eLpNorm_add_le' (f := f) (g := g) (μ := μ_loc.restrict (windowShift Q x)) p
  have hsmul : ‖((ENNReal.LpAddConst p).toNNReal •
      (wienerControlFun μ_loc Q p f + wienerControlFun μ_loc Q p g)) x‖ₑ =
      ENNReal.LpAddConst p * (wienerControlFun μ_loc Q p f x + wienerControlFun μ_loc Q p g x) := by
    change ((ENNReal.LpAddConst p).toNNReal : ℝ≥0∞) *
      (wienerControlFun μ_loc Q p f x + wienerControlFun μ_loc Q p g x) = _
    rw [ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne]
  simpa only [eNorm_eq_self, hsmul] using hpt

/-- Addition preserves `MemWienerAmalgam` across all exponents `p q : ℝ≥0∞`. -/
theorem MemWienerAmalgam.add {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    [ContinuousAdd G] {μ : Measure E} [SFinite μ] {Q : Set E} (hQ : MeasurableSet Q) {p q : ℝ≥0∞}
    {f g : E → G} (hf : MemWienerAmalgam μ Q p q f) (hg : MemWienerAmalgam μ Q p q g) :
    MemWienerAmalgam μ Q p q (f + g) :=
  ⟨hf.1.add hg.1, eWeightedWienerAmalgamNorm_add_lt_top μ hQ hf hg⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ball_subset_windowShift_of_mem_ball {Q : Set E} {y₀ : E} {δ : ℝ}
    (hball : ball y₀ (2 * δ) ⊆ Q) (z : E) {x : E} (hx : x ∈ ball (z - y₀) δ) :
    ball z δ ⊆ windowShift Q x := fun t ht ↦ by
  rw [mem_windowShift_iff]; apply hball; rw [mem_ball, dist_eq_norm] at ht hx ⊢
  calc ‖t - x - y₀‖ = ‖(t - z) - (x - (z - y₀))‖ := by abel_nf
    _ ≤ ‖t - z‖ + ‖x - (z - y₀)‖ := norm_sub_le _ _
    _ < δ + δ := add_lt_add ht hx
    _ = 2 * δ := (two_mul δ).symm

omit [BorelSpace E] in
/-- **Definiteness of `eWienerAmalgamNorm`**: when `Q` has nonempty interior, `0 < p`, `0 < q`, and
`μ` is positive on nonempty open sets, `eWienerAmalgamNorm μ Q p q f = 0 ↔ f =ᵐ[μ] 0`. -/
theorem eWienerAmalgamNorm_eq_zero_iff {G : Type*} [TopologicalSpace G] [ENormedAddMonoid G]
    {μ : Measure E} [μ.IsOpenPosMeasure] {Q : Set E} (hQi : (interior Q).Nonempty) {p q : ℝ≥0∞}
    (hp : 0 < p) (hq : 0 < q) {f : E → G} :
    eWienerAmalgamNorm μ Q p q f = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [eWienerAmalgamNorm_congr_ae h0, eWienerAmalgamNorm_zero]⟩
  have hctrl : wienerControlFun μ Q p f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hq.ne').mp h0
  obtain ⟨y₀, hy₀⟩ := hQi
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hball : ball y₀ (2 * δ) ⊆ Q := by
    simpa [δ, mul_div_cancel₀ r (two_ne_zero' ℝ)] using hr_sub.trans interior_subset
  have hloc : ∀ z : E, f =ᵐ[μ.restrict (ball z δ)] 0 := fun z ↦ by
    have hex : ∃ x ∈ ball (z - y₀) δ, wienerControlFun μ Q p f x = 0 := by
      by_contra! hall
      exact (measure_ball_pos μ (z - y₀) hδ).ne'
        (measure_mono_null (fun x hx ↦ hall x hx) (ae_iff.mp hctrl))
    obtain ⟨x, hx, hx0⟩ := hex
    exact ae_mono (Measure.restrict_mono (ball_subset_windowShift_of_mem_ball hball z hx) le_rfl)
      ((eLpNorm_eq_zero_iff hp.ne').mp hx0)
  obtain ⟨s, hs_cnt, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : E ↦ ball z δ) (fun _ ↦ isOpen_ball)
  have h_univ : ⋃ z ∈ s, ball z δ = univ := by
    rw [hs_cov]; exact iUnion_eq_univ_iff.mpr fun z ↦ ⟨z, mem_ball_self hδ⟩
  rw [← Measure.restrict_univ (μ := μ), ← h_univ]
  exact (ae_restrict_biUnion_iff _ hs_cnt _).mpr fun z _ ↦ hloc z

omit [SecondCountableTopology E] in
/-- Right-translation equivariance of `wienerControlFun`: translating the input by `t ↦ f (t - y)`
shifts the control function by `x ↦ wienerControlFun μ Q p f (x - y)`. -/
theorem wienerControlFun_comp_sub_right {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {μ : Measure E} [μ.IsAddRightInvariant] (Q : Set E) (p : ℝ≥0∞) (f : E → F) (y x : E) :
    wienerControlFun μ Q p (fun t ↦ f (t - y)) x = wienerControlFun μ Q p f (x - y) := by
  have hmap : Measure.map (fun t : E ↦ t - y) (μ.restrict (windowShift Q x)) =
      μ.restrict (windowShift Q (x - y)) := by
    ext A hA
    rw [Measure.map_apply (measurable_sub_const' y) hA,
      Measure.restrict_apply ((measurable_sub_const' y) hA), Measure.restrict_apply hA]
    have hset : (fun t : E ↦ t - y) ⁻¹' A ∩ windowShift Q x =
        (fun t : E ↦ t + (-y)) ⁻¹' (A ∩ windowShift Q (x - y)) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_windowShift_iff, sub_eq_add_neg]
      have hsub : t + -y + -(x + -y) = t + -x := by abel
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hsub ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsub ▸ h2⟩⟩
    rw [hset, measure_preimage_add_right]
  have h_map_eLp := ((measurableEmbedding_subRight y).eLpNorm_map_measure (g := f) (p := p)
    (μ := μ.restrict (windowShift Q x))).symm
  rw [hmap] at h_map_eLp
  exact h_map_eLp

/-- Right-translation invariance of `eWienerAmalgamNorm`. -/
theorem eWienerAmalgamNorm_comp_sub_right {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant] {Q : Set E} (hQ : MeasurableSet Q)
    (p q : ℝ≥0∞) {f : E → F} (hf : AEStronglyMeasurable f μ) (y : E) :
    eWienerAmalgamNorm μ Q p q (fun t ↦ f (t - y)) = eWienerAmalgamNorm μ Q p q f := by
  rw [eWienerAmalgamNorm_eq_eLpNorm, eWienerAmalgamNorm_eq_eLpNorm,
    show wienerControlFun μ Q p (fun t ↦ f (t - y)) = fun x ↦ wienerControlFun μ Q p f (x - y) from
      funext fun x ↦ wienerControlFun_comp_sub_right Q p f y x]
  have hm : MeasurePreserving (· - y) μ μ :=
    ⟨(continuous_sub_right y).measurable, by
      simpa [sub_eq_add_neg] using map_add_right_eq_self μ (-y)⟩
  exact eLpNorm_comp_measurePreserving (measurable_wienerControlFun hQ p hf).aestronglyMeasurable hm

end MonotonicityTriangleAndDefiniteness

section BanachSpace

/-- If `Q` is compact in a T2 Borel space, `Fact (IsCompact Q)` supplies
`Fact (MeasurableSet Q)`. -/
theorem fact_measurableSet_of_isCompact {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {Q : Set E} [hQ : Fact (IsCompact Q)] :
    Fact (MeasurableSet Q) := ⟨hQ.out.isClosed.measurableSet⟩

/-- The *continuous-window Wiener amalgam space* $W_Q(L^p, L^q)(E, \mu; G)$, realized as the
additive subgroup of `μ`-a.e. equivalence classes `f : E →ₘ[μ] G` with finite extended Wiener
amalgam norm `eWienerAmalgamNorm μ Q p q f < ⊤`. -/
@[expose]
def WienerAmalgamSpace (G : Type*) [NormedAddCommGroup G]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [SFinite μ]
    (Q : Set E) [hQ : Fact (MeasurableSet Q)] (p q : ℝ≥0∞) :
    AddSubgroup (E →ₘ[μ] G) where
  carrier := {f | eWienerAmalgamNorm μ Q p q f < ⊤}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eWienerAmalgamNorm_congr_ae AEEqFun.coeFn_zero, eWienerAmalgamNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact eWeightedWienerAmalgamNorm_add_lt_top μ hQ.out ⟨f.aestronglyMeasurable, hf⟩
      ⟨g.aestronglyMeasurable, hg⟩
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_neg f),
      eWienerAmalgamNorm_neg]

namespace WienerAmalgamSpace

variable {G : Type*} [NormedAddCommGroup G]
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ]
  {Q : Set E} [hQ : Fact (MeasurableSet Q)] {p q : ℝ≥0∞}

/-- Coercion from `WienerAmalgamSpace G μ Q p q` to functions `E → G` via `AEEqFun`. -/
noncomputable instance instCoeFun : CoeFun (WienerAmalgamSpace G μ Q p q) (fun _ ↦ E → G) :=
  ⟨fun f ↦ ((f : E →ₘ[μ] G) : E → G)⟩

@[ext]
theorem ext {f g : WienerAmalgamSpace G μ Q p q} (h : (f : E → G) =ᵐ[μ] (g : E → G)) : f = g :=
  Subtype.ext (AEEqFun.ext h)

@[simp, grind =]
theorem mem_iff {f : E →ₘ[μ] G} :
    f ∈ WienerAmalgamSpace G μ Q p q ↔ eWienerAmalgamNorm μ Q p q f < ⊤ := Iff.rfl

/-- Constructor lifting `f : E → G` satisfying `MemWienerAmalgam μ Q p q f` into
`WienerAmalgamSpace G μ Q p q`. -/
@[expose]
noncomputable def ofMem (f : E → G) (hf : MemWienerAmalgam μ Q p q f) :
    WienerAmalgamSpace G μ Q p q :=
  ⟨AEEqFun.mk f hf.1, by simpa [eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_mk f hf.1)] using hf.2⟩

theorem coeFn_ofMem (f : E → G) (hf : MemWienerAmalgam μ Q p q f) : (ofMem f hf : E → G) =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f hf.1

theorem eWienerAmalgamNorm_ne_top (f : WienerAmalgamSpace G μ Q p q) :
    eWienerAmalgamNorm μ Q p q f ≠ ⊤ := f.2.ne

theorem aestronglyMeasurable (f : WienerAmalgamSpace G μ Q p q) :
    AEStronglyMeasurable (f : E → G) μ := f.1.aestronglyMeasurable

/-- Norm on `WienerAmalgamSpace G μ Q p q` given by `(eWienerAmalgamNorm μ Q p q f).toReal`. -/
noncomputable instance instNorm : Norm (WienerAmalgamSpace G μ Q p q) where
  norm f := (eWienerAmalgamNorm μ Q p q f).toReal

theorem norm_def (f : WienerAmalgamSpace G μ Q p q) :
    ‖f‖ = (eWienerAmalgamNorm μ Q p q f).toReal := rfl

@[simp, grind =]
theorem norm_ofMem (f : E → G) (hf : MemWienerAmalgam μ Q p q f) :
    ‖ofMem f hf‖ = (eWienerAmalgamNorm μ Q p q f).toReal := by
  rw [norm_def, eWienerAmalgamNorm_congr_ae (coeFn_ofMem f hf)]

@[simp, grind =]
theorem ofReal_norm (f : WienerAmalgamSpace G μ Q p q) :
    ENNReal.ofReal ‖f‖ = eWienerAmalgamNorm μ Q p q f :=
  ENNReal.ofReal_toReal (eWienerAmalgamNorm_ne_top f)

@[simp]
theorem norm_zero : ‖(0 : WienerAmalgamSpace G μ Q p q)‖ = 0 := by
  rw [norm_def, show ((0 : WienerAmalgamSpace G μ Q p q) : E → G) = ⇑(0 : E →ₘ[μ] G) from rfl,
    eWienerAmalgamNorm_congr_ae AEEqFun.coeFn_zero, eWienerAmalgamNorm_zero, ENNReal.toReal_zero]

@[simp]
theorem norm_neg (f : WienerAmalgamSpace G μ Q p q) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, show ((-f : WienerAmalgamSpace G μ Q p q) : E → G) = ⇑(-f.1) from rfl,
    eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_neg f.1), eWienerAmalgamNorm_neg]

/-- Seminormed additive commutative group structure on `WienerAmalgamSpace G μ Q p q` when
`1 ≤ p` and `1 ≤ q`. -/
noncomputable instance instSeminormedAddCommGroup [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    SeminormedAddCommGroup (WienerAmalgamSpace G μ Q p q) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := norm_zero
      neg' := norm_neg
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, ← ENNReal.toReal_add (eWienerAmalgamNorm_ne_top f)
          (eWienerAmalgamNorm_ne_top g)]
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨eWienerAmalgamNorm_ne_top f, eWienerAmalgamNorm_ne_top g⟩) ?_
        rw [show ((f + g : WienerAmalgamSpace G μ Q p q) : E → G) = ⇑(f.1 + g.1) from rfl]
        exact (eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_add f.1 g.1)).trans_le
          (eWeightedWienerAmalgamNorm_add_le μ hQ.out hp.out hq.out
            (aestronglyMeasurable f) (aestronglyMeasurable g)) }

theorem dist_eq_toReal [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f g : WienerAmalgamSpace G μ Q p q) :
    dist f g = (eWienerAmalgamNorm μ Q p q ((f : E → G) - (g : E → G))).toReal := by
  rw [dist_eq_norm, norm_def,
    show ((f - g : WienerAmalgamSpace G μ Q p q) : E → G) = ⇑(f.1 - g.1) from rfl,
    eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_sub f.1 g.1)]

@[simp]
theorem enorm_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : WienerAmalgamSpace G μ Q p q) :
    ‖f‖ₑ = eWienerAmalgamNorm μ Q p q f := by
  rw [eNorm_eq_nnNorm, ENNReal.coe_nnreal_eq]
  exact ofReal_norm f

/-- Norm definiteness on `WienerAmalgamSpace G μ Q p q` when `(interior Q).Nonempty` and `μ` is
positive on nonempty open sets. -/
theorem norm_eq_zero_iff [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] [μ.IsOpenPosMeasure]
    (hQi : (interior Q).Nonempty) {f : WienerAmalgamSpace G μ Q p q} : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left (eWienerAmalgamNorm_ne_top f),
    eWienerAmalgamNorm_eq_zero_iff hQi (zero_lt_one.trans_le hp.out)
      (zero_lt_one.trans_le hq.out)] at h0
  exact ext (h0.trans AEEqFun.coeFn_zero.symm)

/-- Normed additive commutative group structure on `WienerAmalgamSpace G μ Q p q` when `1 ≤ p`,
`1 ≤ q`, `(interior Q).Nonempty`, and `[μ.IsOpenPosMeasure]`. -/
noncomputable instance instNormedAddCommGroup [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hQi : Fact (interior Q).Nonempty] [μ.IsOpenPosMeasure] :
    NormedAddCommGroup (WienerAmalgamSpace G μ Q p q) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {f g} hdist ↦ by
      rw [dist_eq_norm] at hdist; exact sub_eq_zero.mp ((norm_eq_zero_iff hQi.out).mp hdist) }

section ModuleAndNormedSpace

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G]

/-- The `𝕜`-submodule of `E →ₘ[μ] G` underlying `WienerAmalgamSpace G μ Q p q`. -/
@[expose]
noncomputable def toSubmodule : Submodule 𝕜 (E →ₘ[μ] G) :=
  { WienerAmalgamSpace G μ Q p q with
    smul_mem' := fun c f hf ↦ by
      change eWienerAmalgamNorm μ Q p q ⇑(c • f) < ⊤
      rw [eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_smul c f), eWienerAmalgamNorm_const_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top hf }

/-- `𝕜`-module structure on `WienerAmalgamSpace G μ Q p q` (covering `ℝ`, `ℂ`, and any
`NormedField 𝕜`). -/
noncomputable instance instModule : Module 𝕜 (WienerAmalgamSpace G μ Q p q) :=
  (toSubmodule (𝕜 := 𝕜)).module

theorem coeFn_smul (c : 𝕜) (f : WienerAmalgamSpace G μ Q p q) :
    ((c • f : WienerAmalgamSpace G μ Q p q) : E → G) =ᵐ[μ] c • (f : E → G) :=
  AEEqFun.coeFn_smul c f.1

/-- `NormedSpace 𝕜` structure on `WienerAmalgamSpace G μ Q p q` (instantiating both
`NormedSpace ℝ` and `NormedSpace ℂ`). -/
noncomputable instance instNormedSpace [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    NormedSpace 𝕜 (WienerAmalgamSpace G μ Q p q) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, eWienerAmalgamNorm_congr_ae (coeFn_smul c f),
      eWienerAmalgamNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

end ModuleAndNormedSpace

omit [SecondCountableTopology E] [SFinite μ] [Fact (MeasurableSet Q)] in
private lemma setLIntegral_ball_le_mul_eWienerAmalgamNorm (hp : 1 ≤ p) (hq : 1 ≤ q)
    [μ.IsAddHaarMeasure] (hQc : IsCompact Q) {y₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ball y₀ (2 * δ) ⊆ Q) (z : E) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ h : E → G, AEStronglyMeasurable h μ →
      ∫⁻ t in ball z δ, ‖h t‖ₑ ∂μ ≤ K * eWienerAmalgamNorm μ Q p q h := by
  have hcz_pos : 0 < μ (ball (z - y₀) δ) := measure_ball_pos μ (z - y₀) hδ
  have hcz_sub : ball (z - y₀) δ ⊆ (fun w : E ↦ z - w) '' Q := fun x hx ↦
    ⟨z - x, hball (by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have h_eq : ‖z - x - y₀‖ = ‖x - (z - y₀)‖ := by
        rw [show z - x - y₀ = -(x - (z - y₀)) by abel]
        exact _root_.norm_neg (E := E) (x - (z - y₀))
      rw [h_eq]
      exact hx.trans (by linarith)), sub_sub_cancel z x⟩
  have hcz_top : μ (ball (z - y₀) δ) < ⊤ :=
    (measure_mono hcz_sub).trans_lt (hQc.image (continuous_const.sub continuous_id)).measure_lt_top
  obtain ⟨x₀, hx₀⟩ : (ball (z - y₀) δ).Nonempty := ⟨z - y₀, mem_ball_self hδ⟩
  have hbz_top : μ (ball z δ) < ⊤ :=
    (measure_mono (ball_subset_windowShift_of_mem_ball (E := E) hball z hx₀)).trans_lt
      (isCompact_windowShift hQc x₀).measure_lt_top
  let a : ℝ≥0∞ := μ (ball (z - y₀) δ) ^ (1 / q.toReal)
  have ha_pos : a ≠ 0 := (ENNReal.rpow_pos hcz_pos hcz_top.ne).ne'
  let b : ℝ≥0∞ := μ (ball z δ) ^ (1 - 1 / p.toReal)
  have hb_top : b ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hbz_top.ne
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (zero_lt_one.trans_le hp1).le)
  refine ⟨b * a⁻¹, ENNReal.mul_ne_top hb_top (ENNReal.inv_ne_top.mpr ha_pos), fun h hh ↦ ?_⟩
  let L : ℝ≥0∞ := eLpNorm h p (μ.restrict (ball z δ))
  have hL_le : L * a ≤ eWienerAmalgamNorm μ Q p q h := by
    have hν : μ.restrict (ball (z - y₀) δ) ≠ 0 := by simp [Measure.restrict_eq_zero, hcz_pos.ne']
    have hconst : eLpNorm (fun _ : E ↦ L) q (μ.restrict (ball (z - y₀) δ)) = L * a := by
      rw [eLpNorm_const L (zero_lt_one.trans_le hq).ne' hν,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]; rfl
    rw [← hconst]
    have hae : ∀ᵐ x ∂μ.restrict (ball (z - y₀) δ),
        ‖(fun _ : E ↦ L) x‖ₑ ≤ ‖wienerControlFun μ Q p h x‖ₑ :=
      (ae_restrict_iff' measurableSet_ball).mpr (.of_forall fun x hx ↦ by
        simpa using eLpNorm_mono_measure h
          (Measure.restrict_mono (ball_subset_windowShift_of_mem_ball hball z hx) le_rfl))
    exact (eLpNorm_mono_eNorm_ae aestronglyMeasurable_const hae).trans
      (eLpNorm_restrict_le (wienerControlFun μ Q p h) q μ (ball (z - y₀) δ))
  have hL_bound : L ≤ a⁻¹ * eWienerAmalgamNorm μ Q p q h := by
    rw [← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (Or.inl ha_pos)
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) hcz_top.ne))).mpr hL_le
  have h1_le_p : ∫⁻ t in ball z δ, ‖h t‖ₑ ∂μ ≤ b * L := by
    have h_comp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ.restrict (ball z δ)) hp hh.restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hh.restrict, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.toReal_one, div_one] at h_comp
    exact h_comp.trans (by rw [mul_comm])
  calc ∫⁻ t in ball z δ, ‖h t‖ₑ ∂μ
      ≤ b * L := h1_le_p
    _ ≤ b * (a⁻¹ * eWienerAmalgamNorm μ Q p q h) := mul_le_mul_right hL_bound b
    _ = b * a⁻¹ * eWienerAmalgamNorm μ Q p q h := (mul_assoc _ _ _).symm

/-- **Banach space completeness of $W_Q(L^p, L^q)$**: when `Q` is compact with nonempty interior,
`μ` is an additive Haar measure, `1 ≤ p`, `1 ≤ q`, and `G` is complete,
`WienerAmalgamSpace G μ Q p q` is a complete normed additive commutative group. -/
noncomputable instance instCompleteSpace [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    [hQc : Fact (IsCompact Q)] [hQi : Fact (interior Q).Nonempty] [μ.IsAddHaarMeasure]
    [CompleteSpace G] : CompleteSpace (WienerAmalgamSpace G μ Q p q) := by
  let B : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n ↦ pow_pos (by norm_num) n
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun f hf ↦ ?_
  have hf_cauchy : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eWienerAmalgamNorm μ Q p q ((f n : E → G) - (f m : E → G)) ≤ ENNReal.ofReal (B N) := by
    intro N n m hn hm
    have hne : eWienerAmalgamNorm μ Q p q ((f n : E → G) - (f m : E → G)) ≠ ⊤ := by
      change eWienerAmalgamNorm μ Q p q (⇑(f n).1 - ⇑(f m).1) ≠ ⊤
      rw [← eWienerAmalgamNorm_congr_ae (AEEqFun.coeFn_sub (f n).1 (f m).1)]
      exact eWienerAmalgamNorm_ne_top (f n - f m)
    have hdist : (eWienerAmalgamNorm μ Q p q ((f n : E → G) - (f m : E → G))).toReal < B N := by
      simpa [dist_eq_toReal] using hf N n m hn hm
    exact ((ENNReal.lt_ofReal_iff_toReal_lt hne).mpr hdist).le
  have hf_diff_ae : ∀ n : ℕ,
      AEStronglyMeasurable (fun t ↦ (f (n + 1) : E → G) t - (f n : E → G) t) μ :=
    fun n ↦ (aestronglyMeasurable (f (n + 1))).sub (aestronglyMeasurable (f n))
  have h_sum_B_ne_top : (∑' n : ℕ, ENNReal.ofReal (B n)) ≠ ⊤ := by
    rw [(ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hB_pos n).le) summable_geometric_two).symm]
    exact ENNReal.ofReal_ne_top
  obtain ⟨y₀, hy₀⟩ := hQi.out
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hball : ball y₀ (2 * δ) ⊆ Q := by
    simpa [δ, mul_div_cancel₀ r (two_ne_zero' ℝ)] using hr_sub.trans interior_subset
  have h_ae_conv : ∀ᵐ t ∂μ, ∃ l : G, Tendsto (fun n ↦ (f n : E → G) t) atTop (𝓝 l) := by
    obtain ⟨s, hs_cnt, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : E ↦ ball z δ) (fun _ ↦ isOpen_ball)
    have h_univ : ⋃ z ∈ s, ball z δ = univ := by
      rw [hs_cov]; exact iUnion_eq_univ_iff.mpr fun z ↦ ⟨z, mem_ball_self hδ⟩
    have h_ball_ae : ∀ z ∈ s, ∀ᵐ t ∂μ.restrict (ball z δ),
        ∃ l : G, Tendsto (fun n ↦ (f n : E → G) t) atTop (𝓝 l) := fun z _ ↦ by
      obtain ⟨K, hK_ne_top, hK_bound⟩ :=
        setLIntegral_ball_le_mul_eWienerAmalgamNorm (G := G) (μ := μ) hp.out hq.out
          hQc.out hδ hball z
      have h_tsum_ball :
          ∫⁻ t in ball z δ, ∑' n : ℕ, ‖(f (n + 1) : E → G) t - (f n : E → G) t‖ₑ ∂μ < ⊤ := by
        rw [lintegral_tsum (fun n ↦ (hf_diff_ae n).eNorm.restrict)]
        refine (tsum_le_tsum fun n ↦ (hK_bound _ (hf_diff_ae n)).trans
          (mul_le_mul_right (hf_cauchy n (n + 1) n (Nat.le_succ n) le_rfl) K)).trans_lt ?_
        rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top hK_ne_top.lt_top h_sum_B_ne_top.lt_top
      have h_ae_summable : ∀ᵐ t ∂μ.restrict (ball z δ),
          Summable fun n : ℕ ↦ (f (n + 1) : E → G) t - (f n : E → G) t :=
        (ae_lt_top' (AEMeasurable.tsum fun n ↦ (hf_diff_ae n).eNorm.restrict)
          h_tsum_ball.ne).mono fun t ht ↦ Summable.of_nnNorm <|
          ENNReal.tsum_coe_ne_top_iff_summable.mp ht.ne
      refine h_ae_summable.mono fun t ht ↦ ?_
      have h_sum_nat := ht.hasSum.tendsto_sum_nat
      rw [funext fun n ↦ Finset.sum_range_sub (fun m ↦ (f m : E → G) t) n] at h_sum_nat
      exact ⟨∑' i : ℕ, ((f (i + 1) : E → G) t - (f i : E → G) t) + (f 0 : E → G) t,
        by simpa using h_sum_nat.add_const ((f 0 : E → G) t)⟩
    have h_res_ae : ∀ᵐ t ∂μ.restrict (⋃ z ∈ s, ball z δ),
        ∃ l : G, Tendsto (fun n ↦ (f n : E → G) t) atTop (𝓝 l) :=
      (ae_restrict_biUnion_iff _ hs_cnt _).mpr h_ball_ae
    simpa [h_univ] using h_res_ae
  obtain ⟨f_lim, hf_lim_meas, hf_lim_tendsto⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae (fun n ↦ aestronglyMeasurable (f n)) h_ae_conv
  have h_norm_bound : ∀ N n : ℕ, N ≤ n →
      eWienerAmalgamNorm μ Q p q (fun t ↦ (f n : E → G) t - f_lim t) ≤ ENNReal.ofReal (B N) := by
    intro N n hn
    have h_ctrl_ae : ∀ᵐ x ∂μ, wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - f_lim t) x ≤
        atTop.liminf
          (fun m : ℕ ↦ wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x) :=
      .of_forall fun x ↦ Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun m ↦ ((aestronglyMeasurable (f n)).sub (aestronglyMeasurable (f m))).restrict)
        (fun t ↦ (f n : E → G) t - f_lim t)
        ((aestronglyMeasurable (f n)).sub hf_lim_meas.aestronglyMeasurable).restrict
        ((ae_restrict_of_ae hf_lim_tendsto).mono fun t ht ↦ by
          simpa [sub_eq_add_neg] using tendsto_const_nhds.add ht.neg)
    have h_step1 : eWienerAmalgamNorm μ Q p q (fun t ↦ (f n : E → G) t - f_lim t) ≤
        eLpNorm (fun x ↦ atTop.liminf
          (fun m : ℕ ↦ wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x))
          q μ :=
      eLpNorm_mono_eNorm_ae
        (measurable_wienerControlFun hQ.out p ((aestronglyMeasurable (f n)).sub
          hf_lim_meas.aestronglyMeasurable)).aestronglyMeasurable
        (h_ctrl_ae.mono fun x hx ↦ by simpa [eNorm_eq_self] using hx)
    have h_lim_ctrl : eLpNorm (fun x ↦ atTop.liminf
          (fun m : ℕ ↦ wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x))
          q μ ≤
        atTop.liminf (fun m : ℕ ↦
          eWienerAmalgamNorm μ Q p q (fun t ↦ (f n : E → G) t - (f m : E → G) t)) := by
      have h_meas_m : ∀ m : ℕ, Measurable
          (wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t)) := fun m ↦
        measurable_wienerControlFun hQ.out p
          ((aestronglyMeasurable (f n)).sub (aestronglyMeasurable (f m)))
      have h_lim_meas : AEStronglyMeasurable (fun x ↦ atTop.liminf
          (fun m : ℕ ↦ wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x)) μ :=
        (Measurable.liminf h_meas_m).aestronglyMeasurable
      rcases eq_or_ne q ⊤ with rfl | hq_top
      · have h_all : ∀ᵐ x ∂μ, ∀ m : ℕ,
            wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x ≤
              eWienerAmalgamNorm μ Q p ⊤ (fun t ↦ (f n : E → G) t - (f m : E → G) t) := by
          rw [ae_all_iff]; intro m
          simpa [eWienerAmalgamNorm_eq_eLpNorm,
            eLpNorm_exponent_top (h_meas_m m).aestronglyMeasurable,
            eLpNormEssSup_eq_essSup_eNorm] using ENNReal.ae_le_essSup (μ := μ)
              (fun x ↦ wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x)
        rw [eLpNorm_exponent_top h_lim_meas, eLpNormEssSup_eq_essSup_eNorm]
        exact essSup_le_of_ae_le _ (h_all.mono fun x hx ↦ by
          simpa using liminf_le_liminf (.of_forall hx) (by isBoundedDefault) (by isBoundedDefault))
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq.out).ne' hq_top
        have h_mono := ENNReal.strictMono_rpow_of_pos hq_pos
        have h_surj := (ENNReal.rpow_left_bijective hq_pos.ne').2
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq.out).ne' hq_top
          h_lim_meas, one_div, ← ENNReal.le_rpow_inv_iff (by positivity : 0 < q.toReal⁻¹), inv_inv]
        have h_rpow_liminf : ∫⁻ x, ‖atTop.liminf
              (fun m : ℕ ↦ wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x)‖ₑ ^
              q.toReal ∂μ =
            ∫⁻ x, atTop.liminf (fun m : ℕ ↦
              ‖wienerControlFun μ Q p (fun t ↦ (f n : E → G) t - (f m : E → G) t) x‖ₑ ^ q.toReal)
              ∂μ := lintegral_congr fun x ↦ by
          simp only [eNorm_eq_self]
          exact (h_mono.orderIsoOfSurjective _ h_surj).liminf_apply (by isBoundedDefault)
            (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)
        rw [h_rpow_liminf]
        refine (lintegral_liminf_le' fun m ↦
          ((h_meas_m m).eNorm.pow_const q.toReal).aemeasurable).trans_eq ?_
        have h_eq_m : ∀ m : ℕ, ∫⁻ x, ‖wienerControlFun μ Q p
              (fun t ↦ (f n : E → G) t - (f m : E → G) t) x‖ₑ ^ q.toReal ∂μ =
            (eWienerAmalgamNorm μ Q p q (fun t ↦ (f n : E → G) t - (f m : E → G) t)) ^ q.toReal :=
          fun m ↦ by
            rw [eWienerAmalgamNorm_eq_eLpNorm,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq.out).ne' hq_top
                (h_meas_m m).aestronglyMeasurable,
              ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        simp_rw [h_eq_m]
        exact ((h_mono.orderIsoOfSurjective _ h_surj).liminf_apply (by isBoundedDefault)
          (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)).symm
    exact (h_step1.trans h_lim_ctrl).trans (liminf_le_of_frequently_le'
      (frequently_atTop.mpr fun N₁ ↦
        ⟨max N N₁, le_max_right N N₁, hf_cauchy N n (max N N₁) hn (le_max_left N N₁)⟩))
  have hf_lim_mem : MemWienerAmalgam μ Q p q f_lim := by
    refine ⟨hf_lim_meas.aestronglyMeasurable, ?_⟩
    have h_eq : f_lim = (f 0 : E → G) + (-(fun t ↦ (f 0 : E → G) t - f_lim t)) := by ext t; simp
    have h_le : eWienerAmalgamNorm μ Q p q f_lim ≤
        eWienerAmalgamNorm μ Q p q (f 0 : E → G) +
          eWienerAmalgamNorm μ Q p q (fun t ↦ (f 0 : E → G) t - f_lim t) := by
      conv_lhs => rw [h_eq]
      refine (eWienerAmalgamNorm_add_le hQ.out hp.out hq.out (aestronglyMeasurable (f 0))
        ((aestronglyMeasurable (f 0)).sub hf_lim_meas.aestronglyMeasurable).neg).trans_eq ?_
      rw [eWienerAmalgamNorm_neg]; rfl
    exact h_le.trans_lt (ENNReal.add_lt_top.mpr ⟨(f 0).2,
      (h_norm_bound 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩)
  let F_lim : WienerAmalgamSpace G μ Q p q := ofMem f_lim hf_lim_mem
  refine ⟨F_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_toReal, eWienerAmalgamNorm_congr_ae
    (EventuallyEq.rfl.sub (coeFn_ofMem f_lim hf_lim_mem))]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_norm_bound N n hn)).trans_eq
    (ENNReal.toReal_ofReal (hB_pos N).le)).trans_lt hN

end WienerAmalgamSpace

end BanachSpace

end MeasurabilityAndAlgebra

/-! ### 3. Window Independence, $W_Q(L^p, L^p) = L^p$, and Exponent Embeddings
(`thm:gl-wiener-window`, `prop:gl-wiener-exponents`) -/

section WindowAndExponents

section WindowIndependence

variable {E : Type*} [NormedAddCommGroup E]

/-- **Finite compact-cover lemma**: if `Q₁` is compact and `Q₂` has nonempty interior, there exists
a nonempty `s : Finset E` such that `Q₁ ⊆ ⋃ z ∈ s, windowShift Q₂ z`. -/
theorem exists_finset_windowShift_cover {Q₁ Q₂ : Set E} (hQ₁ : IsCompact Q₁)
    (hQ₂ : (interior Q₂).Nonempty) :
    ∃ s : Finset E, s.Nonempty ∧ Q₁ ⊆ ⋃ z ∈ s, windowShift Q₂ z := by
  classical
  obtain ⟨s₀, hs₀⟩ := hQ₁.elim_finite_subcover (fun z : E ↦ interior (windowShift Q₂ z))
    (fun _ ↦ isOpen_interior) fun t _ ↦ by
      obtain ⟨q₀, hq₀⟩ := hQ₂
      refine mem_iUnion.mpr ⟨t - q₀, ?_⟩
      rw [interior_windowShift, mem_windowShift_iff]
      simpa using hq₀
  have hcov : Q₁ ⊆ ⋃ z ∈ s₀, windowShift Q₂ z := hs₀.trans (iUnion₂_mono fun _ _ ↦ interior_subset)
  rcases s₀.eq_empty_or_nonempty with rfl | hs₀_ne
  · exact ⟨{0}, Finset.singleton_nonempty 0, fun _ ht ↦
      False.elim (by simpa using hcov ht)⟩
  · exact ⟨s₀, hs₀_ne, hcov⟩

variable [MeasurableSpace E]

/-- Pointwise finite-cover control bound (`1 ≤ p`): if `Q₁ ⊆ ⋃ z ∈ s, windowShift Q₂ z`, then
`wienerControlFun μ_loc Q₁ p f x ≤ ∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z)`. -/
theorem wienerControlFun_le_sum_of_windowShift_cover {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] [PseudoMetrizableSpace F] {μ_loc : Measure E} {Q₁ Q₂ : Set E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {s : Finset E} (hcov : Q₁ ⊆ ⋃ z ∈ s, windowShift Q₂ z)
    (f : E → F) (x : E) :
    wienerControlFun μ_loc Q₁ p f x ≤ ∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z) := by
  have hcov_x : windowShift Q₁ x ⊆ ⋃ z ∈ s, windowShift Q₂ (x + z) := fun t ht ↦ by
    rw [mem_windowShift_iff] at ht
    obtain ⟨z, hzs, hz⟩ := mem_iUnion₂.mp (hcov ht)
    rw [mem_windowShift_iff] at hz
    refine mem_iUnion₂.mpr ⟨z, hzs, ?_⟩
    rw [mem_windowShift_iff]; convert hz using 1; abel
  rcases s.eq_empty_or_nonempty with rfl | _
  · simp [wienerControlFun_apply, subset_empty_iff.mp (by simpa using hcov_x)]
  by_cases hmeas : ∀ z ∈ s, AEStronglyMeasurable f (μ_loc.restrict (windowShift Q₂ (x + z)))
  · have hsub_u : windowShift Q₁ x ⊆ ⋃ z : s, windowShift Q₂ (x + z.1) := fun t ht ↦ by
      obtain ⟨z, hzs, htz⟩ := mem_iUnion₂.mp (hcov_x ht); exact mem_iUnion.mpr ⟨⟨z, hzs⟩, htz⟩
    have hf₁ : AEStronglyMeasurable f (μ_loc.restrict (windowShift Q₁ x)) :=
      (AEStronglyMeasurable.iUnion fun z : s ↦ hmeas z.1 z.2).mono_measure
        (Measure.restrict_mono hsub_u le_rfl)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · rw [wienerControlFun_apply, eLpNorm_exponent_top hf₁, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (ae_mono (Measure.restrict_mono hcov_x le_rfl) <|
        (ae_restrict_biUnion_finset_iff _ s _).mpr fun z hz ↦ ?_)
      refine (eNorm_ae_le_eLpNormEssSup f _).mono fun t ht ↦ ht.trans ?_
      rw [← eLpNorm_exponent_top (hmeas z hz)]
      exact Finset.single_le_sum (f := fun z ↦ wienerControlFun μ_loc Q₂ ⊤ f (x + z))
        (fun _ _ ↦ zero_le) hz
    · have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hp1 : 1 ≤ p.toReal := by
        rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top]
      have h_pow_le : ∀ z ∈ s, ∫⁻ t in windowShift Q₂ (x + z), ‖f t‖ₑ ^ p.toReal ∂μ_loc ≤
          wienerControlFun μ_loc Q₂ p f (x + z) ^ p.toReal := fun z hz ↦ by
        rw [wienerControlFun_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hmeas z hz),
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_real_pos.ne', ENNReal.rpow_one]
      have h1 : ∫⁻ t in windowShift Q₁ x, ‖f t‖ₑ ^ p.toReal ∂μ_loc ≤
          ∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z) ^ p.toReal := by
        calc ∫⁻ t in windowShift Q₁ x, ‖f t‖ₑ ^ p.toReal ∂μ_loc
            ≤ ∫⁻ t in ⋃ z : s, windowShift Q₂ (x + z.1), ‖f t‖ₑ ^ p.toReal ∂μ_loc :=
              lintegral_mono_set hsub_u
          _ ≤ ∑' z : s, ∫⁻ t in windowShift Q₂ (x + z.1), ‖f t‖ₑ ^ p.toReal ∂μ_loc :=
              lintegral_iUnion_le _ _
          _ = ∑ z ∈ s, ∫⁻ t in windowShift Q₂ (x + z), ‖f t‖ₑ ^ p.toReal ∂μ_loc :=
              s.tsum_subtype fun z ↦ ∫⁻ t in windowShift Q₂ (x + z), ‖f t‖ₑ ^ p.toReal ∂μ_loc
          _ ≤ ∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z) ^ p.toReal :=
              Finset.sum_le_sum h_pow_le
      have h_sum_rpow : ∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z) ^ p.toReal ≤
          (∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z)) ^ p.toReal := by
        have h_each : ∀ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z) ^ p.toReal ≤
            wienerControlFun μ_loc Q₂ p f (x + z) *
              (∑ w ∈ s, wienerControlFun μ_loc Q₂ p f (x + w)) ^ (p.toReal - 1) := fun z hz ↦ by
          have hzw := Finset.single_le_sum (fun _ _ ↦ zero_le) hz (f := fun w ↦
            wienerControlFun μ_loc Q₂ p f (x + w))
          calc wienerControlFun μ_loc Q₂ p f (x + z) ^ p.toReal
              = wienerControlFun μ_loc Q₂ p f (x + z) ^ (1 + (p.toReal - 1)) := by ring_nf
            _ = wienerControlFun μ_loc Q₂ p f (x + z) *
                  wienerControlFun μ_loc Q₂ p f (x + z) ^ (p.toReal - 1) := by
                rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp1),
                  ENNReal.rpow_one]
            _ ≤ wienerControlFun μ_loc Q₂ p f (x + z) *
                  (∑ w ∈ s, wienerControlFun μ_loc Q₂ p f (x + w)) ^ (p.toReal - 1) :=
                mul_le_mul_right (ENNReal.rpow_le_rpow hzw (sub_nonneg.mpr hp1)) _
        refine (Finset.sum_le_sum h_each).trans ?_
        rw [← Finset.sum_mul]
        have h_eq : (∑ w ∈ s, wienerControlFun μ_loc Q₂ p f (x + w)) *
              (∑ w ∈ s, wienerControlFun μ_loc Q₂ p f (x + w)) ^ (p.toReal - 1) =
            (∑ z ∈ s, wienerControlFun μ_loc Q₂ p f (x + z)) ^ p.toReal := by
          let S_val := ∑ w ∈ s, wienerControlFun μ_loc Q₂ p f (x + w)
          have h_eq' : S_val * S_val ^ (p.toReal - 1) = S_val ^ p.toReal := by
            calc S_val * S_val ^ (p.toReal - 1)
                = S_val ^ (1 : ℝ) * S_val ^ (p.toReal - 1) := by rw [ENNReal.rpow_one]
              _ = S_val ^ (1 + (p.toReal - 1)) :=
                  (ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp1)).symm
              _ = S_val ^ p.toReal := by ring_nf
          exact h_eq'
        exact h_eq.le
      rw [wienerControlFun_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf₁]
      refine (ENNReal.rpow_le_rpow (h1.trans h_sum_rpow) (by positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_real_pos.ne', ENNReal.rpow_one]
  · push Not at hmeas
    obtain ⟨z, hzs, hz_not⟩ := hmeas
    have h_top : wienerControlFun μ_loc Q₂ p f (x + z) = ⊤ :=
      eLpNorm_of_not_aestronglyMeasurable hz_not
    have h_le : ⊤ ≤ ∑ w ∈ s, wienerControlFun μ_loc Q₂ p f (x + w) :=
      h_top.symm.le.trans (Finset.single_le_sum (f := fun z ↦ wienerControlFun μ_loc Q₂ p f (x + z))
        (fun _ _ ↦ zero_le) hzs)
    rw [top_unique h_le]
    exact le_top

/-- Global finite-cover bound on `eWienerAmalgamNorm`: when `Q₁ ⊆ ⋃ z ∈ s, windowShift Q₂ z` with
`Q₁` and `Q₂` Borel measurable, `μ` an additive Haar measure, `1 ≤ p`, `1 ≤ q`, and
`AEStronglyMeasurable f μ`, we have
`eWienerAmalgamNorm μ Q₁ p q f ≤ s.card * eWienerAmalgamNorm μ Q₂ p q f`. -/
theorem eWienerAmalgamNorm_le_of_windowShift_cover [BorelSpace E] [SecondCountableTopology E]
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] [PseudoMetrizableSpace F] {μ : Measure E}
    [SFinite μ] [μ.IsAddHaarMeasure] {Q₁ Q₂ : Set E} (hQ₁ : MeasurableSet Q₁)
    (hQ₂ : MeasurableSet Q₂) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : Finset E}
    (hcov : Q₁ ⊆ ⋃ z ∈ s, windowShift Q₂ z) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eWienerAmalgamNorm μ Q₁ p q f ≤ (s.card : ℝ≥0∞) * eWienerAmalgamNorm μ Q₂ p q f := by
  have h_ctrl₁ : AEStronglyMeasurable (wienerControlFun μ Q₁ p f) μ :=
    (measurable_wienerControlFun hQ₁ p hf).aestronglyMeasurable
  have h_shift_norm : ∀ z : E,
      eLpNorm (fun x : E ↦ wienerControlFun μ Q₂ p f (x + z)) q μ =
        eWienerAmalgamNorm μ Q₂ p q f := fun z ↦
    eLpNorm_comp_measurePreserving (measurable_wienerControlFun hQ₂ p hf).aestronglyMeasurable
      ⟨(continuous_add_const z).measurable, map_add_right_eq_self μ z⟩
  calc eWienerAmalgamNorm μ Q₁ p q f
      ≤ eLpNorm (∑ z ∈ s, fun x : E ↦ wienerControlFun μ Q₂ p f (x + z)) q μ :=
        eLpNorm_mono_eNorm h_ctrl₁ fun x ↦ by
          simpa using wienerControlFun_le_sum_of_windowShift_cover hp hcov f x
    _ ≤ ∑ z ∈ s, eLpNorm (fun x : E ↦ wienerControlFun μ Q₂ p f (x + z)) q μ := eLpNorm_sum_le hq
    _ = ∑ _z ∈ s, eWienerAmalgamNorm μ Q₂ p q f := Finset.sum_congr rfl fun z _ ↦ h_shift_norm z
    _ = (s.card : ℝ≥0∞) * eWienerAmalgamNorm μ Q₂ p q f := by simp

/-- **Window comparison of `eWienerAmalgamNorm`** (`\label{thm:gl-wiener-window}`): for compact
`Q₁` and Borel measurable `Q₂` with nonempty interior (`1 ≤ p`, `1 ≤ q`), there exists `N > 0`
such that `eWienerAmalgamNorm μ Q₁ p q f ≤ N * eWienerAmalgamNorm μ Q₂ p q f` for every
`AEStronglyMeasurable f μ`. -/
theorem exists_eWienerAmalgamNorm_le_of_isCompact [BorelSpace E] [SecondCountableTopology E]
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] [PseudoMetrizableSpace F] {μ : Measure E}
    [SFinite μ] [μ.IsAddHaarMeasure] {Q₁ Q₂ : Set E} (hQ₁ : IsCompact Q₁)
    (hQ₂m : MeasurableSet Q₂) (hQ₂i : (interior Q₂).Nonempty) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    ∃ N : ℕ, 0 < N ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eWienerAmalgamNorm μ Q₁ p q f ≤ (N : ℝ≥0∞) * eWienerAmalgamNorm μ Q₂ p q f := by
  obtain ⟨s, hs_ne, hcov⟩ := exists_finset_windowShift_cover hQ₁ hQ₂i
  exact ⟨s.card, hs_ne.card_pos, fun f hf ↦
    eWienerAmalgamNorm_le_of_windowShift_cover hQ₁.isClosed.measurableSet hQ₂m hp hq hcov hf⟩

/-- **Window independence of `MemWienerAmalgam`** (`\label{thm:gl-wiener-window}`): any two
compact windows `Q₁` and `Q₂` with nonempty interior define the exact same space
`MemWienerAmalgam μ Q₁ p q f ↔ MemWienerAmalgam μ Q₂ p q f` for `1 ≤ p`, `1 ≤ q`. -/
theorem memWienerAmalgam_iff_of_isCompact [BorelSpace E] [SecondCountableTopology E]
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] [PseudoMetrizableSpace F] {μ : Measure E}
    [SFinite μ] [μ.IsAddHaarMeasure] {Q₁ Q₂ : Set E} (hQ₁c : IsCompact Q₁)
    (hQ₁i : (interior Q₁).Nonempty) (hQ₂c : IsCompact Q₂) (hQ₂i : (interior Q₂).Nonempty)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (f : E → F) :
    MemWienerAmalgam μ Q₁ p q f ↔ MemWienerAmalgam μ Q₂ p q f := by
  obtain ⟨N₁, _, hN₁⟩ := exists_eWienerAmalgamNorm_le_of_isCompact (F := F) (μ := μ)
    hQ₁c hQ₂c.isClosed.measurableSet hQ₂i hp hq
  obtain ⟨N₂, _, hN₂⟩ := exists_eWienerAmalgamNorm_le_of_isCompact (F := F) (μ := μ)
    hQ₂c hQ₁c.isClosed.measurableSet hQ₁i hp hq
  refine ⟨fun ⟨hf, hfin⟩ ↦ ⟨hf, (hN₂ f hf).trans_lt (ENNReal.mul_lt_top (by simp) hfin)⟩,
    fun ⟨hf, hfin⟩ ↦ ⟨hf, (hN₁ f hf).trans_lt (ENNReal.mul_lt_top (by simp) hfin)⟩⟩

end WindowIndependence

section DiagonalAndExponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Diagonal Tonelli identification $W_Q(L^p, L^p) = L^p$** (`\label{prop:gl-wiener-exponents}`):
for a Borel-measurable window `Q`, `0 < p`, `p ≠ ⊤`, an additive Haar measure `μ`, and any
`AEStronglyMeasurable f μ`,
`eWienerAmalgamNorm μ Q p p f = (μ Q) ^ (1 / p.toReal) * eLpNorm f p μ`. -/
theorem eWienerAmalgamNorm_self_eq {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Q : Set E} (hQ : MeasurableSet Q)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ⊤) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eWienerAmalgamNorm μ Q p p f = (μ Q) ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hp_ne0 : p ≠ 0 := hp0.ne'
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
  rw [eWienerAmalgamNorm_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  let g : E → F := hf.mk f
  have hg_ae : AEStronglyMeasurable g μ := hf.stronglyMeasurable_mk.aestronglyMeasurable
  have hg_enorm : Measurable fun t : E ↦ ‖g t‖ₑ := hf.stronglyMeasurable_mk.eNorm
  have hS : MeasurableSet {tx : E × E | tx.1 - tx.2 ∈ Q} := continuous_sub.measurable hQ
  have h_ctrl_meas := measurable_wienerControlFun hQ p hg_ae
  rw [eWienerAmalgamNorm_eq_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top h_ctrl_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hg_ae]
  have h_pow_ctrl : ∀ x : E, ‖wienerControlFun μ Q p g x‖ₑ ^ p.toReal =
      ∫⁻ t : E, {tx : E × E | tx.1 - tx.2 ∈ Q}.indicator
        (fun tx ↦ ‖g tx.1‖ₑ ^ p.toReal) (t, x) ∂μ := fun x ↦ by
    simp only [eNorm_eq_self, wienerControlFun_apply]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hg_ae.restrict,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_real_pos.ne', ENNReal.rpow_one,
      ← lintegral_indicator (measurableSet_windowShift hQ x)]
    congr 2; ext t; by_cases ht : t - x ∈ Q <;> simp [ht]
  have h_ind_meas : Measurable (Function.uncurry fun t x : E ↦
      {tx : E × E | tx.1 - tx.2 ∈ Q}.indicator (fun tx ↦ ‖g tx.1‖ₑ ^ p.toReal) (t, x)) :=
    ((hg_enorm.pow_const p.toReal).comp measurable_fst).indicator hS
  have h_tonelli : ∫⁻ x : E, ‖wienerControlFun μ Q p g x‖ₑ ^ p.toReal ∂μ =
      μ Q * ∫⁻ t : E, ‖g t‖ₑ ^ p.toReal ∂μ := by
    simp_rw [h_pow_ctrl]
    rw [← lintegral_lintegral_swap h_ind_meas.aemeasurable]
    have h_inner : ∀ t : E, ∫⁻ x : E,
        {tx : E × E | tx.1 - tx.2 ∈ Q}.indicator (fun tx ↦ ‖g tx.1‖ₑ ^ p.toReal) (t, x) ∂μ =
        μ Q * ‖g t‖ₑ ^ p.toReal := fun t ↦ by
      have hslice : (fun x : E ↦
          {tx : E × E | tx.1 - tx.2 ∈ Q}.indicator (fun tx ↦ ‖g tx.1‖ₑ ^ p.toReal) (t, x)) =
          ((fun x : E ↦ t - x) ⁻¹' Q).indicator (fun _ ↦ ‖g t‖ₑ ^ p.toReal) := by
        ext x; by_cases hx : t - x ∈ Q <;> simp [hx]
      have h_pre_mu : μ ((fun x : E ↦ t - x) ⁻¹' Q) = μ Q := by
        have h_inv_neg : (fun x : E ↦ t - x) ⁻¹' Q = (-·) ⁻¹' ((fun y : E ↦ y + t) ⁻¹' Q) := by
          ext x; simp [sub_eq_add_neg, add_comm]
        have h_neg : μ ((-· : E → E) ⁻¹' ((fun y : E ↦ y + t) ⁻¹' Q)) =
            μ ((fun y : E ↦ y + t) ⁻¹' Q) := by
          simpa using Measure.addHaar_preimage_smul μ (r := (-1 : ℝ)) (by norm_num)
            ((fun y : E ↦ y + t) ⁻¹' Q)
        rw [h_inv_neg, h_neg, measure_preimage_add_right]
      have h_pre_meas : MeasurableSet ((fun x : E ↦ t - x) ⁻¹' Q) :=
        (continuous_const.sub continuous_id).measurable hQ
      rw [hslice, lintegral_indicator h_pre_meas, setLIntegral_const, h_pre_mu, mul_comm]
    simp_rw [h_inner, lintegral_const_mul _ (hg_enorm.pow_const p.toReal)]
  rw [h_tonelli, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Diagonal membership equivalence $W_Q(L^p, L^p) = L^p$ (`\label{prop:gl-wiener-exponents}`):
for compact `Q` with nonempty interior, `0 < p < ⊤`, and an additive Haar measure `μ`,
`MemWienerAmalgam μ Q p p f ↔ MemLp f p μ`. -/
theorem memWienerAmalgam_self_iff_memLp {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Q : Set E} (hQc : IsCompact Q)
    (hQi : (interior Q).Nonempty) {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ⊤) (f : E → F) :
    MemWienerAmalgam μ Q p p f ↔ MemLp f p μ := by
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hc_pos : (μ Q) ^ (1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (Measure.measure_pos_of_nonempty_interior μ hQi) hQc.measure_lt_top.ne).ne'
  have hc_top : (μ Q) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hQc.measure_lt_top.ne
  refine ⟨fun ⟨hf, hlt⟩ ↦ ?_, fun hmem ↦ ⟨hmem.aestronglyMeasurable, ?_⟩⟩
  · rw [eWienerAmalgamNorm_self_eq hQc.isClosed.measurableSet hp0 hp_top hf] at hlt
    rw [MemLp]
    rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, h⟩ | h | h
    · exact h
    · exact absurd h hc_pos
    · rw [h]; exact ENNReal.zero_lt_top
  · rw [eWienerAmalgamNorm_self_eq hQc.isClosed.measurableSet hp0 hp_top hmem.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hc_top.lt_top hmem.eLpNorm_lt_top

/-- **Local exponent monotonicity** (`\label{prop:gl-wiener-exponents}`): if `0 < p₁ ≤ p₂`, `μ` is
an additive Haar measure, and `Q` is compact, then `eWienerAmalgamNorm μ Q p₁ q f` is bounded by
`(μ Q) ^ (1 / p₁.toReal - 1 / p₂.toReal) * eWienerAmalgamNorm μ Q p₂ q f`. -/
theorem eWienerAmalgamNorm_le_of_le_local {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Q : Set E} (hQc : IsCompact Q) {p₁ p₂ q : ℝ≥0∞}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eWienerAmalgamNorm μ Q p₁ q f ≤
      (μ Q) ^ (1 / p₁.toReal - 1 / p₂.toReal) * eWienerAmalgamNorm μ Q p₂ q f := by
  have hQ_meas : MeasurableSet Q := hQc.isClosed.measurableSet
  let c : ℝ≥0∞ := (μ Q) ^ (1 / p₁.toReal - 1 / p₂.toReal)
  have h_ctrl : ∀ x : E, wienerControlFun μ Q p₁ f x ≤ c * wienerControlFun μ Q p₂ f x := fun x ↦ by
    rw [wienerControlFun_apply, wienerControlFun_apply]
    have h_univ : (μ.restrict (windowShift Q x)) univ = μ Q := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_windowShift]
    calc eLpNorm f p₁ (μ.restrict (windowShift Q x))
        ≤ eLpNorm f p₂ (μ.restrict (windowShift Q x)) *
            ((μ.restrict (windowShift Q x)) univ) ^ (1 / p₁.toReal - 1 / p₂.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp₁₂ hp₁
      _ = c * eLpNorm f p₂ (μ.restrict (windowShift Q x)) := by rw [h_univ, mul_comm]
  calc eWienerAmalgamNorm μ Q p₁ q f
      ≤ eLpNorm (fun x : E ↦ c * wienerControlFun μ Q p₂ f x) q μ :=
        eLpNorm_mono_eNorm (measurable_wienerControlFun hQ_meas p₁ hf).aestronglyMeasurable
          fun x ↦ by simpa using h_ctrl x
    _ = c * eWienerAmalgamNorm μ Q p₂ q f :=
        eLpNorm_const_mul_ennreal (measurable_wienerControlFun hQ_meas p₂ hf).aestronglyMeasurable

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma windowShift_subset_closedBall_two_mul {R : ℝ} {Q : Set E}
    (hQR : Q ⊆ closedBall (0 : E) R) {x z : E} (hxz : ‖x - z‖ ≤ R) :
    windowShift Q x ⊆ windowShift (closedBall (0 : E) (2 * R)) z := fun t ht ↦ by
  rw [mem_windowShift_iff] at ht ⊢; rw [mem_closedBall, dist_zero_right]
  have htx : ‖t - x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hQR ht
  calc ‖t - z‖ = ‖(t - x) + (x - z)‖ := by abel_nf
    _ ≤ ‖t - x‖ + ‖x - z‖ := norm_add_le _ _
    _ ≤ R + R := add_le_add htx hxz
    _ = 2 * R := (two_mul R).symm

/-- **Global exponent monotonicity** (`\label{prop:gl-wiener-exponents}`): for `1 ≤ p`,
`1 ≤ q₁ ≤ q₂ ≤ ⊤`, `IsCompact Q`, and `(interior Q).Nonempty`, there exists `C > 0` such that
`eWienerAmalgamNorm μ Q p q₂ f ≤ ENNReal.ofReal C * eWienerAmalgamNorm μ Q p q₁ f` for every
`AEStronglyMeasurable f μ`. -/
theorem exists_eWienerAmalgamNorm_le_of_le_global {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] [PseudoMetrizableSpace F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : Set E} (hQc : IsCompact Q) (hQi : (interior Q).Nonempty) {p q₁ q₂ : ℝ≥0∞}
    (hp : 1 ≤ p) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eWienerAmalgamNorm μ Q p q₂ f ≤ ENNReal.ofReal C * eWienerAmalgamNorm μ Q p q₁ f := by
  obtain ⟨R₀, hQR₀⟩ := hQc.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hQR : Q ⊆ closedBall (0 : E) R :=
    hQR₀.trans (closedBall_subset_closedBall (le_max_right 1 R₀))
  let Qstar : Set E := closedBall (0 : E) (2 * R)
  obtain ⟨N₁, _, hN₁⟩ := exists_eWienerAmalgamNorm_le_of_isCompact (F := F) (μ := μ)
    (isCompact_closedBall (0 : E) (2 * R)) hQc.isClosed.measurableSet hQi hp hq₁
  let a : ℝ≥0∞ := (μ (closedBall (0 : E) R)) ^ (1 / q₁.toReal)
  have ha_pos : 0 < a := ENNReal.rpow_pos (measure_closedBall_pos μ (0 : E) hR_pos)
    measure_closedBall_lt_top.ne
  have ha_top : a < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  let C₀ : ℝ≥0∞ := (N₁ : ℝ≥0∞) * a⁻¹
  let C₁ : ℝ≥0∞ := max 1 C₀
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hC₁_top : C₁ < ⊤ := max_lt ENNReal.one_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top N₁).lt_top (ENNReal.inv_lt_top.mpr ha_pos))
  refine ⟨C₁.toReal, ENNReal.toReal_pos hC₁_pos.ne' hC₁_top.ne, fun f hf ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hC₁_top.ne]
  have h_meas_Q := measurable_wienerControlFun hQc.isClosed.measurableSet p hf
  have h_top_bound : eWienerAmalgamNorm μ Q p ⊤ f ≤ C₁ * eWienerAmalgamNorm μ Q p q₁ f := by
    have h_c₀ : eWienerAmalgamNorm μ Q p ⊤ f ≤ C₀ * eWienerAmalgamNorm μ Q p q₁ f := by
      rw [eWienerAmalgamNorm_eq_eLpNorm, eLpNorm_exponent_top h_meas_Q.aestronglyMeasurable,
        eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
      simp only [eNorm_eq_self]
      have h_const_le : wienerControlFun μ Q p f x * a ≤ eWienerAmalgamNorm μ Qstar p q₁ f := by
        have hν : μ.restrict (closedBall x R) ≠ 0 := by
          simp [Measure.restrict_eq_zero, (measure_closedBall_pos μ x hR_pos).ne']
        have h_cb_meas : μ (closedBall x R) = μ (closedBall (0 : E) R) := by
          have hpre : closedBall (0 : E) R = (x + ·) ⁻¹' closedBall x R := by simp
          rw [hpre, measure_preimage_add]
        have hconst :
            eLpNorm (fun _ : E ↦ wienerControlFun μ Q p f x) q₁ (μ.restrict (closedBall x R)) =
              wienerControlFun μ Q p f x * a := by
          rw [eLpNorm_const _ (zero_lt_one.trans_le hq₁).ne' hν,
            Measure.restrict_apply MeasurableSet.univ, univ_inter, h_cb_meas]; rfl
        rw [← hconst]
        have hae : ∀ᵐ z ∂μ.restrict (closedBall x R),
            ‖(fun _ : E ↦ wienerControlFun μ Q p f x) z‖ₑ ≤ ‖wienerControlFun μ Qstar p f z‖ₑ :=
          (ae_restrict_iff' measurableSet_closedBall).mpr (.of_forall fun z hz ↦ by
            simpa [eNorm_eq_self, wienerControlFun_apply] using eLpNorm_mono_measure f
              (Measure.restrict_mono (windowShift_subset_closedBall_two_mul hQR
                (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz)) le_rfl))
        exact (eLpNorm_mono_eNorm_ae aestronglyMeasurable_const hae).trans
          (eLpNorm_restrict_le (wienerControlFun μ Qstar p f) q₁ μ (closedBall x R))
      simpa [C₀, ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm] using
        (ENNReal.le_div_iff_mul_le (Or.inl ha_pos.ne') (Or.inl ha_top.ne)).mpr
          (h_const_le.trans (hN₁ f hf))
    exact h_c₀.trans (mul_le_mul_left (le_max_right 1 C₀) _)
  rcases eq_or_ne q₂ ⊤ with rfl | hq₂_top
  · exact h_top_bound
  · rcases eq_or_ne q₁ ⊤ with rfl | hq₁_top
    · exact absurd (top_unique hq₁₂) hq₂_top
    have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
    have hq₁_real_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_pos.ne' hq₁_top
    have hq₂_pos : 0 < q₂ := hq₁_pos.trans_le hq₁₂
    have hq₂_real_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_pos.ne' hq₂_top
    have hq₁₂_real : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂_top hq₁₂
    let M : ℝ≥0∞ := eWienerAmalgamNorm μ Q p ⊤ f
    have h_ae_le_M : ∀ᵐ x ∂μ, wienerControlFun μ Q p f x ≤ M := by
      simpa [M, eWienerAmalgamNorm_eq_eLpNorm,
        eLpNorm_exponent_top h_meas_Q.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] using
        ENNReal.ae_le_essSup (fun x ↦ wienerControlFun μ Q p f x)
    have h_lint_interp : ∫⁻ x : E, wienerControlFun μ Q p f x ^ q₂.toReal ∂μ ≤
        M ^ (q₂.toReal - q₁.toReal) * ∫⁻ x : E, wienerControlFun μ Q p f x ^ q₁.toReal ∂μ := by
      rw [← lintegral_const_mul _ (h_meas_Q.pow_const q₁.toReal)]
      refine lintegral_mono_ae (h_ae_le_M.mono fun x hx ↦ ?_)
      calc wienerControlFun μ Q p f x ^ q₂.toReal
          = wienerControlFun μ Q p f x ^ ((q₂.toReal - q₁.toReal) + q₁.toReal) := by ring_nf
        _ = wienerControlFun μ Q p f x ^ (q₂.toReal - q₁.toReal) *
              wienerControlFun μ Q p f x ^ q₁.toReal :=
            ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq₁₂_real) hq₁_real_pos.le
        _ ≤ M ^ (q₂.toReal - q₁.toReal) * wienerControlFun μ Q p f x ^ q₁.toReal :=
            mul_le_mul_left (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hq₁₂_real)) _
    have h_norm_interp : eWienerAmalgamNorm μ Q p q₂ f ≤
        M ^ (1 - q₁.toReal / q₂.toReal) *
          (eWienerAmalgamNorm μ Q p q₁ f) ^ (q₁.toReal / q₂.toReal) := by
      rw [eWienerAmalgamNorm_eq_eLpNorm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₂_pos.ne' hq₂_top h_meas_Q.aestronglyMeasurable]
      simp only [eNorm_eq_self]
      refine (ENNReal.rpow_le_rpow h_lint_interp (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
      have h_rhs1 : ∫⁻ x : E, wienerControlFun μ Q p f x ^ q₁.toReal ∂μ =
          (eWienerAmalgamNorm μ Q p q₁ f) ^ q₁.toReal := by
        rw [eWienerAmalgamNorm_eq_eLpNorm,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₁_pos.ne' hq₁_top h_meas_Q.aestronglyMeasurable]
        simp only [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hq₁_real_pos.ne',
          ENNReal.rpow_one]
      rw [show (q₂.toReal - q₁.toReal) * (1 / q₂.toReal) = 1 - q₁.toReal / q₂.toReal by
        field_simp [hq₂_real_pos.ne'], h_rhs1, ← ENNReal.rpow_mul]
      rw [show q₁.toReal * (1 / q₂.toReal) = q₁.toReal / q₂.toReal by ring]
    have h_sub_nonneg : 0 ≤ 1 - q₁.toReal / q₂.toReal :=
      sub_nonneg.mpr ((div_le_one hq₂_real_pos).mpr hq₁₂_real)
    have h_sub_le_one : 1 - q₁.toReal / q₂.toReal ≤ 1 := by
      have h_pos_div : 0 ≤ q₁.toReal / q₂.toReal := by positivity
      linarith
    calc eWienerAmalgamNorm μ Q p q₂ f
        ≤ M ^ (1 - q₁.toReal / q₂.toReal) *
            (eWienerAmalgamNorm μ Q p q₁ f) ^ (q₁.toReal / q₂.toReal) := h_norm_interp
      _ ≤ (C₁ * eWienerAmalgamNorm μ Q p q₁ f) ^ (1 - q₁.toReal / q₂.toReal) *
            (eWienerAmalgamNorm μ Q p q₁ f) ^ (q₁.toReal / q₂.toReal) := by
          gcongr
      _ = C₁ ^ (1 - q₁.toReal / q₂.toReal) *
            (eWienerAmalgamNorm μ Q p q₁ f ^ (1 - q₁.toReal / q₂.toReal) *
              eWienerAmalgamNorm μ Q p q₁ f ^ (q₁.toReal / q₂.toReal)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h_sub_nonneg, mul_assoc]
      _ = C₁ ^ (1 - q₁.toReal / q₂.toReal) * eWienerAmalgamNorm μ Q p q₁ f := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h_sub_nonneg (by positivity), sub_add_cancel,
            ENNReal.rpow_one]
      _ ≤ C₁ * eWienerAmalgamNorm μ Q p q₁ f :=
          mul_le_mul_left ((ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 C₀)
            h_sub_le_one).trans_eq (ENNReal.rpow_one C₁)) _

end DiagonalAndExponents

end WindowAndExponents

end PaperLib.MeasureTheory
