module

public import PaperLib.Analysis.TimeScales.Integral

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Guseinov Pushforward Representation and Subtype Delta Measure on Time Scales

Foundational measure-theoretic extension of `TimeScale.deltaMeasure` for bounded and general
time scales `𝕋 : TimeScale`:
1. **Bounded-interval jump operators & preimages**: carrier invariance `rho_mem_Icc`,
   `sigma_mem_Icc`, measurability `measurable_rho`, `measurable_sigma`, and exact preimage
   identities `inter_preimage_rho_Iic` and `inter_preimage_rho_Icc`.
2. **Exact singleton & interval delta-measures**: `deltaMeasure_singleton_eq`,
   `deltaMeasure_Icc_eq`, `deltaMeasure_Iic_eq_of_mem`, `deltaMeasure_compl_Icc_eq_zero`,
   `isFiniteMeasure_deltaMeasure_of_subset_Icc`, and `isProbabilityMeasure_deltaMeasure_unit`.
3. **Guseinov pushforward & integral alignment**: `map_rho_volume_restrict_Icc`,
   `volume_leftScatteredSet_eq_zero`, `integral_deltaMeasure_eq_integral_rho`, and
   `deltaIntegral_eq_integral_rho`.
4. **Subtype measure & scattered bijection**: `TimeScale.deltaSubMeasure`,
   `map_coe_deltaSubMeasure`, `isProbabilityMeasure_deltaSubMeasure`, `deltaSubMeasure_singleton`,
   `deltaSubMeasure_Ico_eq`, `integral_deltaSubMeasure`, `bijOn_rho_leftScatteredSet`, and
   `tsum_rightScatteredSet_eq_deltaMeasure`.
5. **Concrete witnesses**: verification on `[0, 1]` and the two-point scale `{0, 1}`.

## Main declarations

`TimeScale.rho_mem_Icc`, `TimeScale.sigma_mem_Icc`, `TimeScale.measurable_rho`,
`TimeScale.measurable_sigma`, `TimeScale.inter_preimage_rho_Iic`,
`TimeScale.inter_preimage_rho_Icc`, `TimeScale.deltaMeasure_singleton_eq`,
`TimeScale.deltaMeasure_Icc_eq`, `TimeScale.deltaMeasure_Iic_eq_of_mem`,
`TimeScale.deltaMeasure_compl_Icc_eq_zero`, `TimeScale.map_rho_volume_restrict_Icc`,
`TimeScale.rho_eq_self_of_not_isLeftScattered`, `TimeScale.volume_leftScatteredSet_eq_zero`,
`TimeScale.integral_deltaMeasure_eq_integral_rho`, `TimeScale.deltaIntegral_eq_integral_rho`,
`TimeScale.isProbabilityMeasure_deltaMeasure_unit`, `TimeScale.deltaSubMeasure`,
`TimeScale.map_coe_deltaSubMeasure`, `TimeScale.isProbabilityMeasure_deltaSubMeasure`,
`TimeScale.deltaSubMeasure_singleton`, `TimeScale.deltaSubMeasure_Ico_eq`,
`TimeScale.integral_deltaSubMeasure`, `TimeScale.bijOn_rho_leftScatteredSet`,
`TimeScale.tsum_rightScatteredSet_eq_deltaMeasure`, `TimeScale.deltaMeasure_eq_volume_restrict_Icc`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TimeScale

/-! ### 1. Bounded-Interval Jump Operators and Preimage Identities -/

section JumpPreimages

/-- If `a ∈ 𝕋`, `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, and `x ∈ Set.Icc a b`, then
`𝕋.rho x ∈ 𝕋.Icc a b`. -/
theorem rho_mem_Icc {𝕋 : TimeScale} {a b x : ℝ} (ha : a ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    𝕋.rho x ∈ 𝕋.Icc a b := by
  have hmem : 𝕋.rho x ∈ 𝕋 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact rho_mem ha
    · exact rho_mem_of_exists ⟨a, ha, hax⟩
  have hIcc := hsub hmem
  exact mem_Icc.mpr ⟨hIcc.1, hIcc.2, hmem⟩

/-- If `b ∈ 𝕋`, `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, and `x ∈ Set.Icc a b`, then
`𝕋.sigma x ∈ 𝕋.Icc a b`. -/
theorem sigma_mem_Icc {𝕋 : TimeScale} {a b x : ℝ} (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    𝕋.sigma x ∈ 𝕋.Icc a b := by
  have hmem : 𝕋.sigma x ∈ 𝕋 := by
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact sigma_mem hb
    · exact sigma_mem_of_exists ⟨b, hb, hxb⟩
  have hIcc := hsub hmem
  exact mem_Icc.mpr ⟨hIcc.1, hIcc.2, hmem⟩

/-- When `(𝕋 : Set ℝ) ⊆ Set.Icc a b` and `x ≤ a`, `𝕋.rho x = x`. -/
theorem rho_eq_self_of_subset_Icc {𝕋 : TimeScale} {a b x : ℝ}
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : x ≤ a) :
    𝕋.rho x = x :=
  rho_eq_self_of_forall_le fun _ hs ↦ hx.trans (hsub hs).1

/-- When `(𝕋 : Set ℝ) ⊆ Set.Icc a b` and `b ≤ x`, `𝕋.sigma x = x`. -/
theorem sigma_eq_self_of_subset_Icc {𝕋 : TimeScale} {a b x : ℝ}
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : b ≤ x) :
    𝕋.sigma x = x :=
  sigma_eq_self_of_forall_le fun _ hs ↦ (hsub hs).2.trans hx

/-- The backward jump operator `𝕋.rho : ℝ → ℝ` is Borel measurable. -/
theorem measurable_rho (𝕋 : TimeScale) : Measurable 𝕋.rho :=
  𝕋.rho_mono.measurable

/-- The forward jump operator `𝕋.sigma : ℝ → ℝ` is Borel measurable. -/
theorem measurable_sigma (𝕋 : TimeScale) : Measurable 𝕋.sigma :=
  𝕋.sigma_mono.measurable

/-- For every `t ∈ 𝕋`, `𝕋.rho (𝕋.sigma t) ≤ t`. -/
theorem rho_sigma_le {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.rho (𝕋.sigma t) ≤ t := by
  by_cases h : t < 𝕋.sigma t
  · exact (IsRightScattered.rho_sigma ⟨ht, h⟩).le
  · have hsig : 𝕋.sigma t = t := le_antisymm (not_lt.mp h) (𝕋.le_sigma t)
    rw [hsig]
    exact 𝕋.rho_le t

/-- For every `t ∈ 𝕋`, `t ≤ 𝕋.sigma (𝕋.rho t)`. -/
theorem le_sigma_rho {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) :
    t ≤ 𝕋.sigma (𝕋.rho t) := by
  by_cases h : 𝕋.rho t < t
  · exact (IsLeftScattered.sigma_rho ⟨ht, h⟩).symm.le
  · have hrho : 𝕋.rho t = t := le_antisymm (𝕋.rho_le t) (not_lt.mp h)
    rw [hrho]
    exact 𝕋.le_sigma t

/-- On a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b` with `b ∈ 𝕋`, the preimage of
`Set.Iic t` (`t ∈ 𝕋`) under `𝕋.rho` inside `Set.Icc a b` equals `Set.Icc a (𝕋.sigma t)`. -/
theorem inter_preimage_rho_Iic {𝕋 : TimeScale} {a b t : ℝ} (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ 𝕋) :
    Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic t = Set.Icc a (𝕋.sigma t) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Iic]
  refine ⟨fun ⟨⟨hax, hxb⟩, hrx⟩ ↦ ⟨hax, ?_⟩, fun ⟨hax, hxs⟩ ↦ ⟨⟨hax, ?_⟩, ?_⟩⟩
  · by_contra hgt
    push Not at hgt
    have htb : t < b := (𝕋.le_sigma t).trans_lt (hgt.trans_le hxb)
    by_cases hrs : t < 𝕋.sigma t
    · have hsig_mem : 𝕋.sigma t ∈ 𝕋 := sigma_mem ht
      exact not_lt_of_ge ((le_rho_of_mem_of_lt hsig_mem hgt).trans hrx) hrs
    · have hsig_eq : 𝕋.sigma t = t := le_antisymm (not_lt.mp hrs) (𝕋.le_sigma t)
      have hrd : 𝕋.IsRightDense t := ⟨ht, ⟨b, hb, htb⟩, hsig_eq⟩
      obtain ⟨s, hs, hts, hsx⟩ := (isRightDense_iff_forall_exists.mp hrd).2 (x - t)
        (sub_pos.mpr (hsig_eq ▸ hgt))
      have hsx' : s < x := by linarith
      exact not_lt_of_ge ((le_rho_of_mem_of_lt hs hsx').trans hrx) hts
  · exact hxs.trans (hsub (sigma_mem ht)).2
  · exact (𝕋.rho_mono hxs).trans (rho_sigma_le ht)

/-- On a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b` with `a, b ∈ 𝕋`, the preimage of
`𝕋.Icc a t` (`t ∈ 𝕋`) under `𝕋.rho` inside `Set.Icc a b` equals `Set.Icc a (𝕋.sigma t)`. -/
theorem inter_preimage_rho_Icc {𝕋 : TimeScale} {a b t : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ 𝕋) :
    Set.Icc a b ∩ 𝕋.rho ⁻¹' 𝕋.Icc a t = Set.Icc a (𝕋.sigma t) := by
  rw [← inter_preimage_rho_Iic hb hsub ht]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_Icc, Set.mem_Iic]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h.2.1⟩, fun ⟨hx, hrx⟩ ↦ ⟨hx, ?_⟩⟩
  have hrho := rho_mem_Icc ha hsub hx
  rw [mem_Icc] at hrho
  exact ⟨hrho.1, hrx, hrho.2.2⟩

/-- On any open forward jump gap `Set.Ioo t (𝕋.sigma t)` with `t ∈ 𝕋`, the backward jump
operator takes the constant value `t`. -/
theorem rho_eq_of_mem_Ioo_sigma {𝕋 : TimeScale} {t x : ℝ} (ht : t ∈ 𝕋)
    (hx : x ∈ Set.Ioo t (𝕋.sigma t)) :
    𝕋.rho x = t := by
  refine le_antisymm ?_ (le_rho_of_mem_of_lt ht hx.1)
  rw [rho_eq_sSup_of_exists ⟨t, ht, hx.1⟩]
  refine csSup_le ⟨t, ht, hx.1⟩ fun s hs ↦ ?_
  by_contra hts
  push Not at hts
  exact 𝕋.notMem_of_lt_lt_sigma hts (hs.2.trans hx.2) hs.1

end JumpPreimages

/-! ### 2. Exact Interval, Singleton, and Support Identities for `deltaMeasure` -/

section MeasureIdentities

/-- The complement `(𝕋 : Set ℝ)ᶜ` is null for `𝕋.deltaMeasure`. -/
theorem deltaMeasure_compl_carrier_eq_zero (𝕋 : TimeScale) :
    𝕋.deltaMeasure (𝕋 : Set ℝ)ᶜ = 0 := by
  rw [deltaMeasure_def, add_apply, Measure.restrict_apply 𝕋.measurableSet.compl,
    Set.compl_inter_self, measure_empty, zero_add, Measure.sum_apply_of_countable]
  have hzero : ∀ t : 𝕋.rightScatteredSet,
      (ENNReal.ofReal (𝕋.mu t.1) • Measure.dirac t.1) (𝕋 : Set ℝ)ᶜ = 0 := fun t ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ 𝕋.measurableSet.compl]
    have hnot : t.1 ∉ (𝕋 : Set ℝ)ᶜ := by simp [t.2.1]
    simp [hnot]
  simp [hzero]

/-- Intersecting any set `s : Set ℝ` with `(𝕋 : Set ℝ)` preserves its `𝕋.deltaMeasure`. -/
theorem deltaMeasure_inter_carrier (𝕋 : TimeScale) (s : Set ℝ) :
    𝕋.deltaMeasure (s ∩ 𝕋) = 𝕋.deltaMeasure s := by
  have hdiff : 𝕋.deltaMeasure (s \ (𝕋 : Set ℝ)) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (deltaMeasure_compl_carrier_eq_zero 𝕋)
  have hunion := measure_inter_add_sdiff s 𝕋.measurableSet (μ := 𝕋.deltaMeasure)
  rw [hdiff, add_zero] at hunion
  exact hunion

/-- When `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, `(Set.Icc a b)ᶜ` is `𝕋.deltaMeasure`-null. -/
theorem deltaMeasure_compl_Icc_eq_zero {𝕋 : TimeScale} {a b : ℝ}
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    𝕋.deltaMeasure (Set.Icc a b)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hsub) (deltaMeasure_compl_carrier_eq_zero 𝕋)

/-- For every `t ∈ 𝕋`, `𝕋.deltaMeasure {t} = ENNReal.ofReal (𝕋.mu t)`. -/
theorem deltaMeasure_singleton_eq {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.deltaMeasure {t} = ENNReal.ofReal (𝕋.mu t) := by
  classical
  rw [deltaMeasure_def, add_apply]
  have hvol : (volume.restrict (𝕋 : Set ℝ)) {t} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le
  rw [hvol, zero_add, Measure.sum_apply_of_countable]
  by_cases hrs : 𝕋.IsRightScattered t
  · let t0 : 𝕋.rightScatteredSet := ⟨t, hrs⟩
    rw [tsum_eq_single t0]
    · simp [t0]
    · intro s hs
      have hne : t ≠ s.1 := fun h ↦ hs (Subtype.ext h.symm)
      simp [hne]
  · have hsig : 𝕋.sigma t = t :=
      le_antisymm (not_lt.mp fun hlt ↦ hrs ⟨ht, hlt⟩) (𝕋.le_sigma t)
    have hmu : 𝕋.mu t = 0 := by rw [mu_def, hsig, sub_self]
    rw [hmu, ENNReal.ofReal_zero]
    have hzero : ∀ s : 𝕋.rightScatteredSet,
        (ENNReal.ofReal (𝕋.mu s.1) • Measure.dirac s.1) {t} = 0 := fun s ↦ by
      have hne : t ≠ s.1 := fun h ↦ hrs (h ▸ s.2)
      simp [hne]
    simp [hzero]

/-- For `s, t ∈ 𝕋` with `s ≤ t`, `𝕋.deltaMeasure (𝕋.Icc s t) = ENNReal.ofReal (𝕋.sigma t - s)`. -/
theorem deltaMeasure_Icc_eq {𝕋 : TimeScale} {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋)
    (hst : s ≤ t) :
    𝕋.deltaMeasure (𝕋.Icc s t) = ENNReal.ofReal (𝕋.sigma t - s) := by
  have hunion : 𝕋.Icc s t = 𝕋.Ico s t ∪ {t} := by
    ext x
    simp only [mem_Icc, mem_Ico, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsx, hxt, hxT⟩
      rcases eq_or_lt_of_le hxt with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hsx, hlt, hxT⟩
    · rintro (⟨hsx, hxt, hxT⟩ | rfl)
      · exact ⟨hsx, hxt.le, hxT⟩
      · exact ⟨hst, le_rfl, ht⟩
  have hdisj : Disjoint (𝕋.Ico s t) {t} :=
    Set.disjoint_singleton_right.mpr fun h ↦ (mem_Ico.mp h).2.1.ne rfl
  rw [hunion, measure_union hdisj (MeasurableSet.singleton t), deltaMeasure_Ico_eq hs ht,
    deltaMeasure_singleton_eq ht, ← ENNReal.ofReal_add (sub_nonneg.mpr hst) (𝕋.mu_nonneg t),
    mu_def]
  ring_nf

/-- When `a ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, for every `t ∈ 𝕋`,
`𝕋.deltaMeasure (Set.Iic t) = ENNReal.ofReal (𝕋.sigma t - a)`. -/
theorem deltaMeasure_Iic_eq_of_mem {𝕋 : TimeScale} {a b t : ℝ} (ha : a ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ 𝕋) :
    𝕋.deltaMeasure (Set.Iic t) = ENNReal.ofReal (𝕋.sigma t - a) := by
  have hinter : Set.Iic t ∩ (𝕋 : Set ℝ) = 𝕋.Icc a t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, mem_Icc]
    exact ⟨fun ⟨hxt, hxT⟩ ↦ ⟨(hsub hxT).1, hxt, hxT⟩, fun ⟨_, hxt, hxT⟩ ↦ ⟨hxt, hxT⟩⟩
  rw [← deltaMeasure_inter_carrier, hinter]
  exact deltaMeasure_Icc_eq ha ht (hsub ht).1

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`,
`𝕋.deltaMeasure Set.univ = ENNReal.ofReal (b - a)`. -/
theorem deltaMeasure_univ_eq_of_subset_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    𝕋.deltaMeasure Set.univ = ENNReal.ofReal (b - a) := by
  have huniv : Set.univ ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b := by
    ext x
    simp only [Set.univ_inter, SetLike.mem_coe, mem_Icc]
    exact ⟨fun hx ↦ ⟨(hsub hx).1, (hsub hx).2, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [← deltaMeasure_inter_carrier, huniv, deltaMeasure_Icc_eq ha hb (hsub ha).2,
    sigma_eq_self_of_subset_Icc hsub le_rfl]

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, `𝕋.deltaMeasure` is a finite measure. -/
theorem isFiniteMeasure_deltaMeasure_of_subset_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    IsFiniteMeasure 𝕋.deltaMeasure :=
  ⟨by rw [deltaMeasure_univ_eq_of_subset_Icc ha hb hsub]; exact ENNReal.ofReal_lt_top⟩

/-- When `0, 1 ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc 0 1`, `𝕋.deltaMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_deltaMeasure_unit {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (h1 : (1 : ℝ) ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc 0 1) :
    IsProbabilityMeasure 𝕋.deltaMeasure :=
  ⟨by rw [deltaMeasure_univ_eq_of_subset_Icc h0 h1 hsub]; norm_num⟩

end MeasureIdentities

/-! ### 3. Guseinov Pushforward Representation and Integral Alignment -/

section GuseinovPushforward

private lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Set.Icc a b) :=
  (isClosed_Ici.inter isClosed_Iic).measurableSet

/-- **Guseinov pushforward representation**: for a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b`
with `a, b ∈ 𝕋`, `𝕋.deltaMeasure` is the pushforward of Lebesgue measure restricted to
`Set.Icc a b` under the backward jump operator `𝕋.rho`. -/
theorem map_rho_volume_restrict_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    ((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho = 𝕋.deltaMeasure := by
  have hfin : IsFiniteMeasure (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    refine ⟨?_⟩
    rw [Measure.map_apply 𝕋.measurable_rho MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Iic _ _ fun r ↦ ?_
  rw [Measure.map_apply 𝕋.measurable_rho measurableSet_Iic,
    Measure.restrict_apply (𝕋.measurable_rho measurableSet_Iic), Set.inter_comm]
  rcases lt_or_ge r a with hlt_a | ha_le
  · have hL : Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic r = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx
      have hrho := (mem_Icc.mp (rho_mem_Icc ha hsub hx)).1
      exact hlt_a.trans_le hrho
    have hR : Set.Iic r ∩ (𝕋 : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hxr hxT
      exact not_le_of_gt hlt_a ((hsub hxT).1.trans hxr)
    rw [hL, measure_empty, ← deltaMeasure_inter_carrier, hR, measure_empty]
  · rcases le_or_gt b r with hb_le | hlt_b
    · have hL : Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic r = Set.Icc a b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Iic,
          and_iff_left_iff_imp]
        intro hx
        exact (𝕋.rho_le x).trans (hx.2.trans hb_le)
      have hR : Set.Iic r ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, mem_Icc]
        exact ⟨fun ⟨_, hxT⟩ ↦ ⟨(hsub hxT).1, (hsub hxT).2, hxT⟩,
          fun ⟨_, hxb, hxT⟩ ↦ ⟨hxb.trans hb_le, hxT⟩⟩
      rw [hL, Real.volume_Icc, ← deltaMeasure_inter_carrier, hR,
        deltaMeasure_Icc_eq ha hb (hsub ha).2, sigma_eq_self_of_subset_Icc hsub le_rfl]
    · let S : Set ℝ := (𝕋 : Set ℝ) ∩ Set.Iic r
      let t : ℝ := sSup S
      have hS_ne : S.Nonempty := ⟨a, ha, ha_le⟩
      have hS_bdd : BddAbove S := ⟨r, fun _ hs ↦ hs.2⟩
      have hS_closed : IsClosed S := 𝕋.isClosed.inter isClosed_Iic
      have htS : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have htT : t ∈ 𝕋 := htS.1
      have htr : t ≤ r := htS.2
      have hL : Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic r = Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
        refine ⟨fun ⟨hx, hrx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hrt⟩ ↦ ⟨hx, hrt.trans htr⟩⟩
        have hrhoT : 𝕋.rho x ∈ 𝕋 := (mem_Icc.mp (rho_mem_Icc ha hsub hx)).2.2
        exact le_csSup hS_bdd ⟨hrhoT, hrx⟩
      have hR : Set.Iic r ∩ (𝕋 : Set ℝ) = Set.Iic t ∩ (𝕋 : Set ℝ) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe]
        exact ⟨fun ⟨hxr, hxT⟩ ↦ ⟨le_csSup hS_bdd ⟨hxT, hxr⟩, hxT⟩,
          fun ⟨hxt, hxT⟩ ↦ ⟨hxt.trans htr, hxT⟩⟩
      rw [hL, inter_preimage_rho_Iic hb hsub htT, Real.volume_Icc, ← deltaMeasure_inter_carrier,
        hR, deltaMeasure_inter_carrier, deltaMeasure_Iic_eq_of_mem ha hsub htT]

/-- If `t ∈ 𝕋` is not left-scattered, then `𝕋.rho t = t`. -/
theorem rho_eq_self_of_not_isLeftScattered {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (hns : ¬ 𝕋.IsLeftScattered t) :
    𝕋.rho t = t :=
  le_antisymm (𝕋.rho_le t) (not_lt.mp fun hlt ↦ hns ⟨ht, hlt⟩)

/-- The set `𝕋.leftScatteredSet` has Lebesgue measure zero. -/
theorem volume_leftScatteredSet_eq_zero (𝕋 : TimeScale) :
    volume 𝕋.leftScatteredSet = 0 :=
  𝕋.countable_leftScatteredSet.measure_zero volume

/-- The set `𝕋.rightScatteredSet` has Lebesgue measure zero. -/
theorem volume_rightScatteredSet_eq_zero (𝕋 : TimeScale) :
    volume 𝕋.rightScatteredSet = 0 :=
  𝕋.countable_rightScatteredSet.measure_zero volume

/-- Lebesgue almost everywhere on `(𝕋 : Set ℝ)`, `𝕋.rho t = t`. -/
theorem ae_rho_eq_self_restrict_carrier (𝕋 : TimeScale) :
    ∀ᵐ t ∂(volume.restrict (𝕋 : Set ℝ)), 𝕋.rho t = t := by
  have hnull : (volume.restrict (𝕋 : Set ℝ)) 𝕋.leftScatteredSet = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (volume_leftScatteredSet_eq_zero 𝕋))
      zero_le
  have hae_not : ∀ᵐ t ∂(volume.restrict (𝕋 : Set ℝ)), t ∉ 𝕋.leftScatteredSet := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  have hae_mem : ∀ᵐ t ∂(volume.restrict (𝕋 : Set ℝ)), t ∈ 𝕋 :=
    ae_restrict_mem 𝕋.measurableSet
  filter_upwards [hae_mem, hae_not] with t ht hns
  exact rho_eq_self_of_not_isLeftScattered ht hns

/-- Lower Lebesgue integral representation for `𝕋.deltaMeasure` via `𝕋.rho` on `Set.Icc a b`. -/
theorem lintegral_deltaMeasure_eq_lintegral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f 𝕋.deltaMeasure) :
    ∫⁻ x, f x ∂𝕋.deltaMeasure = ∫⁻ x in Set.Icc a b, f (𝕋.rho x) := by
  have hf' : AEMeasurable f (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    rwa [map_rho_volume_restrict_Icc ha hb hsub]
  rw [← map_rho_volume_restrict_Icc ha hb hsub,
    lintegral_map' hf' 𝕋.measurable_rho.aemeasurable]

/-- Integrability with respect to `𝕋.deltaMeasure` corresponds to integrability of `f ∘ 𝕋.rho`
on `Set.Icc a b`. -/
theorem integrable_deltaMeasure_iff_integrableOn_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    Integrable f 𝕋.deltaMeasure ↔ IntegrableOn (f ∘ 𝕋.rho) (Set.Icc a b) := by
  have hf' : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    rwa [map_rho_volume_restrict_Icc ha hb hsub]
  rw [← map_rho_volume_restrict_Icc ha hb hsub]
  exact integrable_map_measure hf' 𝕋.measurable_rho.aemeasurable

/-- Bochner integral representation for `𝕋.deltaMeasure` via `𝕋.rho` on `Set.Icc a b`. -/
theorem integral_deltaMeasure_eq_integral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    ∫ x, f x ∂𝕋.deltaMeasure = ∫ x in Set.Icc a b, f (𝕋.rho x) := by
  have hf' : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    rwa [map_rho_volume_restrict_Icc ha hb hsub]
  rw [← map_rho_volume_restrict_Icc ha hb hsub,
    integral_map 𝕋.measurable_rho.aemeasurable hf']

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, restricting `𝕋.deltaMeasure` to
`𝕋.Ico a b` leaves `𝕋.deltaMeasure` unchanged. -/
theorem deltaMeasure_restrict_Ico_eq_self {𝕋 : TimeScale} {a b : ℝ} (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    𝕋.deltaMeasure.restrict (𝕋.Ico a b) = 𝕋.deltaMeasure := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have hsub_compl : (𝕋.Ico a b)ᶜ ∩ (𝕋 : Set ℝ) ⊆ {b} := by
    intro x ⟨hx_not, hxT⟩
    have hxIcc := hsub hxT
    rcases eq_or_lt_of_le hxIcc.2 with rfl | hxb
    · rfl
    · exact absurd (mem_Ico.mpr ⟨hxIcc.1, hxb, hxT⟩) hx_not
  have hb_null : 𝕋.deltaMeasure {b} = 0 := by
    rw [deltaMeasure_singleton_eq hb, mu_def, sigma_eq_self_of_subset_Icc hsub le_rfl,
      sub_self, ENNReal.ofReal_zero]
  rw [← deltaMeasure_inter_carrier]
  exact measure_mono_null hsub_compl hb_null

/-- On a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b` with `a, b ∈ 𝕋`, the $\Delta$-integral
equals the Lebesgue integral of `f ∘ 𝕋.rho` on `Set.Icc a b`. -/
theorem deltaIntegral_eq_integral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    𝕋.deltaIntegral a b f = ∫ x in Set.Icc a b, f (𝕋.rho x) := by
  rw [deltaIntegral_def, deltaMeasure_restrict_Ico_eq_self hb hsub,
    integral_deltaMeasure_eq_integral_rho ha hb hsub hf]

end GuseinovPushforward

/-! ### 4. Subtype Measure `deltaSubMeasure` and Scattered Bijection -/

section SubtypeAndScattered

/-- The Lebesgue $\Delta$-measure pulled back to the subtype `𝕋`. -/
@[expose] noncomputable def deltaSubMeasure (𝕋 : TimeScale) : Measure 𝕋 :=
  𝕋.deltaMeasure.comap Subtype.val

/-- Definitional expansion of `TimeScale.deltaSubMeasure`. -/
theorem deltaSubMeasure_def (𝕋 : TimeScale) :
    𝕋.deltaSubMeasure = 𝕋.deltaMeasure.comap Subtype.val := rfl

/-- Evaluation of `𝕋.deltaSubMeasure` on a measurable subset of `𝕋`. -/
theorem deltaSubMeasure_apply {𝕋 : TimeScale} {s : Set 𝕋} (hs : MeasurableSet s) :
    𝕋.deltaSubMeasure s = 𝕋.deltaMeasure (Subtype.val '' s) := by
  rw [deltaSubMeasure_def]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ (MeasurableEmbedding.subtype_coe 𝕋.measurableSet).measurableSet_image.mpr ht)
    𝕋.deltaMeasure hs

/-- Pushing forward `𝕋.deltaSubMeasure` along `Subtype.val` recovers `𝕋.deltaMeasure`. -/
theorem map_coe_deltaSubMeasure (𝕋 : TimeScale) :
    𝕋.deltaSubMeasure.map Subtype.val = 𝕋.deltaMeasure := by
  ext A hA
  have himg : Subtype.val '' (Subtype.val ⁻¹' A : Set 𝕋) = A ∩ (𝕋 : Set ℝ) := by
    ext x
    simp
  rw [Measure.map_apply measurable_subtype_coe hA,
    deltaSubMeasure_apply (hA.preimage measurable_subtype_coe), himg,
    deltaMeasure_inter_carrier]

/-- Singleton `𝕋.deltaSubMeasure` mass at `t : 𝕋` equals `ENNReal.ofReal (𝕋.mu t.1)`. -/
@[simp]
theorem deltaSubMeasure_singleton (𝕋 : TimeScale) (t : 𝕋) :
    𝕋.deltaSubMeasure {t} = ENNReal.ofReal (𝕋.mu t.1) := by
  rw [deltaSubMeasure_apply (MeasurableSet.singleton t), Set.image_singleton,
    deltaMeasure_singleton_eq t.2]

/-- On the subtype `𝕋`, `𝕋.deltaSubMeasure (Set.Ico s t) = ENNReal.ofReal (t.1 - s.1)`. -/
theorem deltaSubMeasure_Ico_eq (𝕋 : TimeScale) (s t : 𝕋) :
    𝕋.deltaSubMeasure (Set.Ico s t) = ENNReal.ofReal (t.1 - s.1) := by
  have hmeas : MeasurableSet (Set.Ico s t) := by
    have hpre : Set.Ico s t = Subtype.val ⁻¹' Set.Ico s.1 t.1 := by
      ext x; simp
    rw [hpre]
    exact (measurableSet_Ici.inter measurableSet_Iio).preimage measurable_subtype_coe
  have himg : Subtype.val '' Set.Ico s t = 𝕋.Ico s.1 t.1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ico, Subtype.exists, mem_Ico]
    constructor
    · rintro ⟨y, hyT, ⟨hsy, hyt⟩, rfl⟩
      exact ⟨hsy, hyt, hyT⟩
    · rintro ⟨hsx, hxt, hxT⟩
      exact ⟨x, hxT, ⟨hsx, hxt⟩, rfl⟩
  rw [deltaSubMeasure_apply hmeas, himg, deltaMeasure_Ico_eq s.2 t.2]

/-- On the subtype `𝕋`, for `s ≤ t`,
`𝕋.deltaSubMeasure (Set.Icc s t) = ENNReal.ofReal (𝕋.sigma t.1 - s.1)`. -/
theorem deltaSubMeasure_Icc_eq {𝕋 : TimeScale} {s t : 𝕋} (hst : s ≤ t) :
    𝕋.deltaSubMeasure (Set.Icc s t) = ENNReal.ofReal (𝕋.sigma t.1 - s.1) := by
  have hmeas : MeasurableSet (Set.Icc s t) := by
    have hpre : Set.Icc s t = Subtype.val ⁻¹' Set.Icc s.1 t.1 := by
      ext x; simp
    rw [hpre]
    exact (measurableSet_Icc_real s.1 t.1).preimage measurable_subtype_coe
  have himg : Subtype.val '' Set.Icc s t = 𝕋.Icc s.1 t.1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Subtype.exists, mem_Icc]
    constructor
    · rintro ⟨y, hyT, ⟨hsy, hyt⟩, rfl⟩
      exact ⟨hsy, hyt, hyT⟩
    · rintro ⟨hsx, hxt, hxT⟩
      exact ⟨x, hxT, ⟨hsx, hxt⟩, rfl⟩
  rw [deltaSubMeasure_apply hmeas, himg, deltaMeasure_Icc_eq s.2 t.2 hst]

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, `𝕋.deltaSubMeasure` is finite. -/
theorem isFiniteMeasure_deltaSubMeasure_of_subset_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    IsFiniteMeasure 𝕋.deltaSubMeasure := by
  refine ⟨?_⟩
  rw [deltaSubMeasure_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
  calc 𝕋.deltaMeasure {x | x ∈ 𝕋} ≤ 𝕋.deltaMeasure Set.univ := measure_mono (Set.subset_univ _)
    _ < ⊤ := by rw [deltaMeasure_univ_eq_of_subset_Icc ha hb hsub]; exact ENNReal.ofReal_lt_top

/-- When `0, 1 ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc 0 1`, `𝕋.deltaSubMeasure` is a probability
measure on `𝕋`. -/
theorem isProbabilityMeasure_deltaSubMeasure {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (h1 : (1 : ℝ) ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc 0 1) :
    IsProbabilityMeasure 𝕋.deltaSubMeasure := by
  refine ⟨?_⟩
  rw [deltaSubMeasure_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
  have heq : ({x | x ∈ 𝕋} : Set ℝ) = Set.univ ∩ (𝕋 : Set ℝ) := by
    ext x; simp
  rw [heq, deltaMeasure_inter_carrier, deltaMeasure_univ_eq_of_subset_Icc h0 h1 hsub]
  norm_num

/-- Lifting a function `f : ℝ → E` to `𝕋` preserves its integral between `𝕋.deltaSubMeasure`
and `𝕋.deltaMeasure`. -/
theorem integral_comp_deltaSubMeasure {𝕋 : TimeScale} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    ∫ t : 𝕋, f t.1 ∂𝕋.deltaSubMeasure = ∫ x, f x ∂𝕋.deltaMeasure := by
  have hf' : AEStronglyMeasurable f (𝕋.deltaSubMeasure.map Subtype.val) := by
    rwa [map_coe_deltaSubMeasure]
  rw [← map_coe_deltaSubMeasure, integral_map measurable_subtype_coe.aemeasurable hf']

/-- Lifting a function `f : ℝ → E` to `𝕋` relates its `𝕋.deltaSubMeasure`-integral to a
Lebesgue integral on `Set.Icc a b` via `𝕋.rho`. -/
theorem integral_comp_deltaSubMeasure_eq_integral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    ∫ t : 𝕋, f t.1 ∂𝕋.deltaSubMeasure = ∫ x in Set.Icc a b, f (𝕋.rho x) := by
  rw [integral_comp_deltaSubMeasure hf, integral_deltaMeasure_eq_integral_rho ha hb hsub hf]

/-- Expressing the `𝕋.deltaSubMeasure`-integral of `f : 𝕋 → E` as a Lebesgue integral over
`Set.Icc a b` via `𝕋.rho` and zero extension off `𝕋`. -/
theorem integral_deltaSubMeasure {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : 𝕋 → E} (hf : AEStronglyMeasurable f 𝕋.deltaSubMeasure) :
    ∫ t : 𝕋, f t ∂𝕋.deltaSubMeasure =
      ∫ x in Set.Icc a b, Function.extend Subtype.val f (fun _ ↦ 0) (𝕋.rho x) := by
  let g : ℝ → E := Function.extend Subtype.val f (fun _ ↦ 0)
  have hcomp : g ∘ Subtype.val = f :=
    funext fun t ↦ Subtype.val_injective.extend_apply f (fun _ ↦ 0) t
  have hEmb : MeasurableEmbedding (Subtype.val : 𝕋 → ℝ) :=
    ⟨Subtype.val_injective, measurable_subtype_coe, fun {s} hs ↦
      (MeasurableEmbedding.subtype_coe 𝕋.measurableSet).measurableSet_image.mpr hs⟩
  have hg_meas : AEStronglyMeasurable g 𝕋.deltaMeasure := by
    rw [← map_coe_deltaSubMeasure, hEmb.aestronglyMeasurable_map_iff, hcomp]
    exact hf
  have hleft : ∫ t : 𝕋, f t ∂𝕋.deltaSubMeasure = ∫ t : 𝕋, g t.1 ∂𝕋.deltaSubMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact (Subtype.val_injective.extend_apply f (fun _ ↦ 0) t).symm
  rw [hleft, integral_comp_deltaSubMeasure_eq_integral_rho ha hb hsub hg_meas]

/-- The backward jump operator `𝕋.rho` defines a bijection from `𝕋.leftScatteredSet` onto
`𝕋.rightScatteredSet`. -/
theorem bijOn_rho_leftScatteredSet (𝕋 : TimeScale) :
    Set.BijOn 𝕋.rho 𝕋.leftScatteredSet 𝕋.rightScatteredSet := by
  refine Set.InvOn.bijOn (f' := 𝕋.sigma) ⟨fun _ ht ↦ ht.sigma_rho, fun _ hs ↦ hs.rho_sigma⟩
    (fun _ ht ↦ ht.isRightScattered_rho) (fun _ hs ↦ hs.isLeftScattered_sigma)

/-- The forward jump operator `𝕋.sigma` defines a bijection from `𝕋.rightScatteredSet` onto
`𝕋.leftScatteredSet`. -/
theorem bijOn_sigma_rightScatteredSet (𝕋 : TimeScale) :
    Set.BijOn 𝕋.sigma 𝕋.rightScatteredSet 𝕋.leftScatteredSet := by
  refine Set.InvOn.bijOn (f' := 𝕋.rho) ⟨fun _ hs ↦ hs.rho_sigma, fun _ ht ↦ ht.sigma_rho⟩
    (fun _ hs ↦ hs.isLeftScattered_sigma) (fun _ ht ↦ ht.isRightScattered_rho)

/-- Restricting `𝕋.deltaMeasure` to `𝕋.rightScatteredSet` retains precisely the Dirac sum over
all right-scattered points. -/
theorem deltaMeasure_restrict_rightScatteredSet (𝕋 : TimeScale) :
    𝕋.deltaMeasure.restrict 𝕋.rightScatteredSet =
      Measure.sum (fun t : 𝕋.rightScatteredSet ↦
        ENNReal.ofReal (𝕋.mu t.1) • Measure.dirac t.1) := by
  rw [deltaMeasure_def, Measure.restrict_add]
  have hvol : (volume.restrict (𝕋 : Set ℝ)).restrict 𝕋.rightScatteredSet = 0 := by
    rw [Measure.restrict_eq_zero]
    exact le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq (volume_rightScatteredSet_eq_zero 𝕋))
      zero_le
  have hdir : ∀ t : 𝕋.rightScatteredSet,
      (Measure.dirac t.1).restrict 𝕋.rightScatteredSet = Measure.dirac t.1 := by
    intro t
    ext A hA
    rw [Measure.restrict_apply hA,
      Measure.dirac_apply' _ (hA.inter 𝕋.countable_rightScatteredSet.measurableSet),
      Measure.dirac_apply' _ hA]
    by_cases hA_mem : t.1 ∈ A <;> simp [Set.indicator, hA_mem, t.2]
  rw [hvol, zero_add, Measure.restrict_sum_of_countable]
  congr 1
  ext t
  rw [Measure.restrict_smul, hdir t]

/-- The lower Lebesgue integral of any `f : ℝ → ℝ≥0∞` over `𝕋.rightScatteredSet` with respect
to `𝕋.deltaMeasure` equals the countable sum over right-scattered points weighted by `𝕋.mu`. -/
theorem tsum_rightScatteredSet_eq_deltaMeasure (𝕋 : TimeScale) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in 𝕋.rightScatteredSet, f x ∂𝕋.deltaMeasure =
      ∑' t : 𝕋.rightScatteredSet, ENNReal.ofReal (𝕋.mu t.1) * f t.1 := by
  rw [deltaMeasure_restrict_rightScatteredSet, lintegral_sum_measure]
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Decomposition of the lower Lebesgue integral with respect to `𝕋.deltaMeasure` into the
Lebesgue integral over `(𝕋 : Set ℝ)` and the right-scattered point-mass sum. -/
theorem lintegral_deltaMeasure_eq_add_tsum (𝕋 : TimeScale) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂𝕋.deltaMeasure =
      (∫⁻ x in (𝕋 : Set ℝ), f x) +
        ∑' t : 𝕋.rightScatteredSet, ENNReal.ofReal (𝕋.mu t.1) * f t.1 := by
  rw [deltaMeasure_def, lintegral_add_measure, lintegral_sum_measure]
  congr 1
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Bochner integral over `𝕋.rightScatteredSet` with respect to `𝕋.deltaMeasure` expressed as a
countable sum over right-scattered points. -/
theorem integral_rightScatteredSet_eq_tsum (𝕋 : TimeScale) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : IntegrableOn f 𝕋.rightScatteredSet 𝕋.deltaMeasure) :
    ∫ x in 𝕋.rightScatteredSet, f x ∂𝕋.deltaMeasure =
      ∑' t : 𝕋.rightScatteredSet, 𝕋.mu t.1 • f t.1 := by
  have hf' : Integrable f (Measure.sum (fun t : 𝕋.rightScatteredSet ↦
      ENNReal.ofReal (𝕋.mu t.1) • Measure.dirac t.1)) := by
    rw [← deltaMeasure_restrict_rightScatteredSet]
    exact hf.integrable
  rw [deltaMeasure_restrict_rightScatteredSet, integral_sum_measure hf']
  refine tsum_congr fun t ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (𝕋.mu_nonneg t.1)]

end SubtypeAndScattered

/-! ### 5. Concrete Interval and Discrete Time-Scale Witnesses -/

section Witnesses

/-- Any time scale whose carrier is `Set.Icc a b` has `deltaMeasure` equal to Lebesgue measure
restricted to `Set.Icc a b`. -/
theorem deltaMeasure_eq_volume_restrict_Icc {𝕋 : TimeScale} {a b : ℝ}
    (h𝕋 : (𝕋 : Set ℝ) = Set.Icc a b) :
    𝕋.deltaMeasure = volume.restrict (Set.Icc a b) := by
  have hempty : IsEmpty 𝕋.rightScatteredSet := by
    refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩
    have htIcc : t ∈ Set.Icc a b := h𝕋 ▸ ht.1
    have hlt := ht.2
    rcases eq_or_lt_of_le htIcc.2 with rfl | htb
    · have hsig : 𝕋.sigma t = t :=
        sigma_eq_self_of_forall_le fun s hs ↦ (h𝕋 ▸ SetLike.mem_coe.mpr hs).2
      rw [hsig] at hlt
      exact lt_irrefl t hlt
    · have hsig_le : 𝕋.sigma t ≤ t := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let m : ℝ := min b (t + ε / 2)
        have hm_gt : t < m := lt_min htb (by linarith)
        have hm_mem : m ∈ 𝕋 := by
          rw [← SetLike.mem_coe, h𝕋]
          exact ⟨htIcc.1.trans hm_gt.le, min_le_left _ _⟩
        have h1 : 𝕋.sigma t ≤ m := sigma_le_of_mem_of_lt hm_mem hm_gt
        have h2 : m ≤ t + ε / 2 := min_le_right _ _
        linarith
      exact not_le_of_gt hlt hsig_le
  rw [deltaMeasure_def, h𝕋, Measure.sum_of_isEmpty, add_zero]

/-- On the unit interval time scale `[0, 1]`, `deltaMeasure` equals `volume.restrict (Set.Icc 0 1)`,
both `deltaMeasure` and `deltaSubMeasure` are probability measures, and pushing forward
`volume.restrict (Set.Icc 0 1)` by `rho` recovers `deltaMeasure`. -/
theorem unitInterval_deltaMeasure_witness :
    let U : TimeScale := ⟨Set.Icc 0 1, ⟨0, by norm_num⟩, isClosed_Ici.inter isClosed_Iic⟩
    U.deltaMeasure = volume.restrict (Set.Icc 0 1) ∧
      IsProbabilityMeasure U.deltaMeasure ∧
      IsProbabilityMeasure U.deltaSubMeasure ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map U.rho = U.deltaMeasure := by
  dsimp only
  let U : TimeScale := ⟨Set.Icc 0 1, ⟨0, by norm_num⟩, isClosed_Ici.inter isClosed_Iic⟩
  have hU : (U : Set ℝ) = Set.Icc 0 1 := rfl
  have h0 : (0 : ℝ) ∈ U := show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num
  have h1 : (1 : ℝ) ∈ U := show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num
  have hsub : (U : Set ℝ) ⊆ Set.Icc 0 1 := hU.subset
  exact ⟨deltaMeasure_eq_volume_restrict_Icc hU,
    isProbabilityMeasure_deltaMeasure_unit h0 h1 hsub,
    isProbabilityMeasure_deltaSubMeasure h0 h1 hsub,
    map_rho_volume_restrict_Icc h0 h1 hsub⟩

/-- On the two-point time scale `{0, 1}`, `deltaMeasure` equals the Dirac measure at `0`,
satisfying probability and pushforward normalization with mass `1` at `0` and `0` at `1`. -/
theorem twoPoint_deltaMeasure_witness :
    let D : TimeScale := ⟨({0, 1} : Set ℝ), ⟨0, by simp⟩,
      ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed⟩
    D.deltaMeasure = Measure.dirac 0 ∧
      IsProbabilityMeasure D.deltaMeasure ∧
      IsProbabilityMeasure D.deltaSubMeasure ∧
      D.deltaMeasure {0} = 1 ∧
      D.deltaMeasure {1} = 0 ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map D.rho = D.deltaMeasure := by
  dsimp only
  let D : TimeScale := ⟨({0, 1} : Set ℝ), ⟨0, by simp⟩,
    ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed⟩
  have h0 : (0 : ℝ) ∈ D := show (0 : ℝ) ∈ ({0, 1} : Set ℝ) by simp
  have h1 : (1 : ℝ) ∈ D := show (1 : ℝ) ∈ ({0, 1} : Set ℝ) by simp
  have hsub : (D : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro x hx
    rcases hx with rfl | rfl <;> norm_num
  have hsig0 : D.sigma 0 = 1 := by
    refine le_antisymm (sigma_le_of_mem_of_lt h1 zero_lt_one) ?_
    rw [sigma_eq_sInf_of_exists ⟨1, h1, zero_lt_one⟩]
    refine le_csInf ⟨1, h1, zero_lt_one⟩ ?_
    rintro x ⟨hx, hx0⟩
    rcases hx with rfl | rfl
    · exact absurd hx0 (lt_irrefl 0)
    · exact le_rfl
  have hsig1 : D.sigma 1 = 1 := sigma_eq_self_of_subset_Icc hsub le_rfl
  have hvolD : volume (D : Set ℝ) = 0 :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).countable.measure_zero volume
  have hD_dirac : D.deltaMeasure = Measure.dirac 0 := by
    rw [deltaMeasure_def, Measure.restrict_eq_zero.mpr hvolD, zero_add]
    have hrs0 : D.IsRightScattered 0 := ⟨h0, by rw [hsig0]; norm_num⟩
    have hrs_eq : ∀ t : D.rightScatteredSet, t = ⟨0, hrs0⟩ := fun t ↦ by
      rcases t.2.1 with ht0 | ht1
      · exact Subtype.ext ht0
      · have hlt := t.2.2
        rw [ht1, hsig1] at hlt
        exact absurd hlt (lt_irrefl 1)
    ext A hA
    rw [Measure.sum_apply_of_countable]
    rw [tsum_eq_single ⟨0, hrs0⟩ fun t ht ↦ absurd (hrs_eq t) ht]
    simp [mu_def, hsig0]
  refine ⟨hD_dirac,
    isProbabilityMeasure_deltaMeasure_unit h0 h1 hsub,
    isProbabilityMeasure_deltaSubMeasure h0 h1 hsub,
    ?_, ?_,
    map_rho_volume_restrict_Icc h0 h1 hsub⟩
  · rw [deltaMeasure_singleton_eq h0, mu_def, hsig0]; norm_num
  · rw [deltaMeasure_singleton_eq h1, mu_def, hsig1]; norm_num

end Witnesses

end TimeScale
