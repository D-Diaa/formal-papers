/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Data.Fin.Tuple.Sort
import PaperLib.MeasureTheory.Measure.AtomlessTransport

/-!
# Resonant Measure Spaces, Bennett–Sharpley Structure, and Concave Prefix Domination

A measure space `(α, μ)` is *resonant* (`MeasureTheory.IsResonant μ`) when every pair of measurable
functions `f, g : α → ℝ≥0∞` saturates the Hardy–Littlewood rearrangement upper bound over measurable
functions `g'` equimeasurable with `g`. This module establishes the Bennett–Sharpley structural
characterization of σ-finite resonant measure spaces (atomless or purely atomic with equal-mass
atoms), range prefix-integral suprema, and concave prefix domination against antitone profiles, all
proved unconditionally under standard Lean axioms.

## Main definitions

* `MeasureTheory.IsResonant`: typeclass asserting that a measure `μ` saturates the
  Hardy–Littlewood rearrangement inequality over equimeasurable rearrangements.

## Main results

* `MeasureTheory.isResonant_iff`,
  `MeasureTheory.IsResonant.lintegral_decreasingRearrangement_mul_eq_iSup_of_aemeasurable`:
  defining equivalence and extension of the Hardy–Littlewood variational identity to `μ`-almost
  everywhere measurable functions.
* `MeasureTheory.IsResonant.lintegral_decreasingRearrangement_Ioc_eq_iSup`: range prefix-integral
  supremum identity on resonant spaces.
* `MeasureTheory.isResonant_iff_isAtomless_or_isPurelyAtomic`, `MeasureTheory.instIsResonantZero`,
  `MeasureTheory.instIsResonantOfIsAtomless`,
  `MeasureTheory.IsResonant.of_isPurelyAtomic_equal_atoms`,
  `MeasureTheory.instIsResonantCount`, `MeasureTheory.IsResonant.smul`,
  `MeasureTheory.instIsResonantNNRealSMul`: Bennett–Sharpley dichotomy, canonical instances, and
  scalar permanence.
* `MeasureTheory.IsResonant.lintegral_decreasingRearrangement_Ioc_le_of_antitoneOn`: concave prefix
  domination against antitone profiles on `(0, ∞)`.
* `MeasureTheory.isResonant_volume_real`, `MeasureTheory.isResonant_count_fin_two`,
  `MeasureTheory.isResonant_count_nat`,
  `MeasureTheory.not_isResonant_dirac_add_volume_restrict_Icc`,
  `MeasureTheory.not_isResonant_dirac_zero_add_two_smul_dirac_one`: positive and negative
  sharpness witnesses.

## References

* C. Bennett and R. Sharpley, *Interpolation of Operators*, Pure and Applied Mathematics **129**,
  Academic Press, Boston, 1988, Chapter 2, §§2–3, doi:10.1016/s0079-8169(08)x6053-2.
* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

resonant measure space, decreasing rearrangement, Hardy–Littlewood inequality,
Bennett–Sharpley theorem, atomless measure, purely atomic measure
-/

public noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Defs

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` on `α` is **resonant** if for every pair of measurable nonnegative extended-real
functions `f, g : α → ℝ≥0∞`, `∫⁻ s in Ioi 0, f* s * g* s` equals the supremum of `∫⁻ x, f x * g' x
∂μ` over measurable functions `g'` equimeasurable with `g`. -/
class IsResonant (μ : Measure α) : Prop where
  /-- Every pair of measurable nonnegative extended-real functions saturates the Hardy–Littlewood
  rearrangement bound over equimeasurable rearrangements of the second factor. -/
  lintegral_decreasingRearrangement_mul_eq_iSup : ∀ ⦃f g : α → ℝ≥0∞⦄, Measurable f → Measurable g →
    ∫⁻ s in Set.Ioi (0 : ℝ), μ.decreasingRearrangement f s * μ.decreasingRearrangement g s =
      ⨆ (g' : α → ℝ≥0∞) (_ : Measurable g') (_ : Equimeasurable g' μ g μ),
        ∫⁻ x, f x * g' x ∂μ

/-- Defining characterization of `MeasureTheory.IsResonant`. -/
@[simp, grind =]
theorem isResonant_iff {μ : Measure α} :
    IsResonant μ ↔ ∀ ⦃f g : α → ℝ≥0∞⦄, Measurable f → Measurable g →
      ∫⁻ s in Set.Ioi (0 : ℝ), μ.decreasingRearrangement f s * μ.decreasingRearrangement g s =
        ⨆ (g' : α → ℝ≥0∞) (_ : Measurable g') (_ : Equimeasurable g' μ g μ),
          ∫⁻ x, f x * g' x ∂μ :=
  ⟨fun h ↦ h.lintegral_decreasingRearrangement_mul_eq_iSup, (⟨·⟩)⟩

private lemma isResonant_of_le {μ : Measure α}
    (hle : ∀ ⦃f g : α → ℝ≥0∞⦄, Measurable f → Measurable g →
      ∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement f s * μ.decreasingRearrangement g s ≤
        ⨆ (g' : α → ℝ≥0∞) (_ : Measurable g') (_ : Equimeasurable g' μ g μ),
          ∫⁻ x, f x * g' x ∂μ) :
    IsResonant μ :=
  ⟨fun _ _ hf hg ↦ le_antisymm (hle hf hg) <|
    iSup_le fun _ ↦ iSup_le fun hg' ↦ iSup_le fun heq ↦
      (lintegral_mul_le_lintegral_decreasingRearrangement_mul hf.aemeasurable
        hg'.aemeasurable).trans_eq (by rw [heq.decreasingRearrangement_eq])⟩

/-- On a resonant measure space, the Hardy–Littlewood variational identity extends to `μ`-almost
everywhere measurable functions `f, g : α → ℝ≥0∞`. -/
theorem IsResonant.lintegral_decreasingRearrangement_mul_eq_iSup_of_aemeasurable {μ : Measure α}
    [IsResonant μ] {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), μ.decreasingRearrangement f s * μ.decreasingRearrangement g s =
      ⨆ (g' : α → ℝ≥0∞) (_ : Measurable g') (_ : Equimeasurable g' μ g μ),
        ∫⁻ x, f x * g' x ∂μ := by
  rw [μ.decreasingRearrangement_congr_ae hf.ae_eq_mk,
    μ.decreasingRearrangement_congr_ae hg.ae_eq_mk,
    IsResonant.lintegral_decreasingRearrangement_mul_eq_iSup hf.measurable_mk hg.measurable_mk]
  refine iSup_congr fun g' ↦ iSup_congr fun _ ↦ ?_
  have heq_iff : Equimeasurable g' μ (hg.mk g) μ ↔ Equimeasurable g' μ g μ :=
    ⟨fun h ↦ h.congr_right_ae hg.ae_eq_mk.symm, fun h ↦ h.congr_right_ae hg.ae_eq_mk⟩
  rw [heq_iff, lintegral_congr_ae (hf.ae_eq_mk.symm.mono fun x hx ↦ congrArg (· * g' x) hx)]

/-- The zero measure on any measurable space is resonant. -/
instance instIsResonantZero : IsResonant (0 : Measure α) := by
  refine isResonant_of_le fun f _ _ _ ↦ ?_
  have hf0 : ∀ s > (0 : ℝ), (0 : Measure α).decreasingRearrangement f s = 0 := fun s _ ↦
    nonpos_iff_eq_zero.mp ((Measure.decreasingRearrangement_le_iff _).mpr (by simp))
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) (fun s hs ↦ by simp [hf0 s hs]),
    lintegral_zero]
  exact bot_le

private lemma decreasingRearrangement_smul_apply (μ : Measure α) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞) (f : α → ℝ≥0∞) (s : ℝ) :
    (c • μ).decreasingRearrangement f s = μ.decreasingRearrangement f (s / c.toReal) := by
  have ha_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  refine eq_of_forall_lt_iff fun r ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff,
    smul_apply, smul_eq_mul]
  have hs_eq : ENNReal.ofReal s = c * ENNReal.ofReal (s / c.toReal) := by
    conv_rhs => enter [1]; rw [← ENNReal.ofReal_toReal hctop]
    rw [← ENNReal.ofReal_mul ha_pos.le, mul_div_cancel₀ _ ha_pos.ne']
  rw [hs_eq, ENNReal.mul_lt_mul_iff_right hc0 hctop]

private lemma lintegral_Ioi_comp_div {F : ℝ → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi (0 : ℝ), F (s / a) = ENNReal.ofReal a * ∫⁻ u in Ioi (0 : ℝ), F u := by
  let φ : ℝ → ℝ := fun x ↦ a⁻¹ * x
  have hφ : Measurable φ := measurable_const_mul a⁻¹
  have hmap : (volume.restrict (Ioi (0 : ℝ))).map φ =
      ENNReal.ofReal a • volume.restrict (Ioi 0) :=
    Measure.ext fun E hE ↦ by
      rw [Measure.map_apply hφ hE, Measure.restrict_apply (hφ hE), smul_apply, smul_eq_mul,
        Measure.restrict_apply hE,
        show φ ⁻¹' E ∩ Ioi 0 = (a⁻¹ * ·) ⁻¹' (E ∩ Ioi (0 : ℝ)) from
          Set.ext fun s ↦ and_congr_right'
            ⟨fun hs ↦ mul_pos (inv_pos.mpr ha) hs,
              fun hs ↦ by simpa [ha.ne'] using mul_pos ha hs⟩,
        Real.volume_preimage_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha]
  rw [show (fun s : ℝ ↦ F (s / a)) = fun s ↦ F (φ s) by ext s; simp [φ, div_eq_inv_mul],
    ← lintegral_map hF hφ, hmap, lintegral_smul_measure, smul_eq_mul]

/-- Scaling a resonant measure by any positive finite constant `c ∈ (0, ∞)` preserves resonance. -/
theorem IsResonant.smul {μ : Measure α} [IsResonant μ] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞) : IsResonant (c • μ) := by
  refine ⟨fun f g hf hg ↦ ?_⟩
  rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun s ↦ μ.decreasingRearrangement f (s / c.toReal) *
        μ.decreasingRearrangement g (s / c.toReal))
      fun s _ ↦ by
        rw [decreasingRearrangement_smul_apply μ hc0 hctop f s,
          decreasingRearrangement_smul_apply μ hc0 hctop g s],
    lintegral_Ioi_comp_div
      (F := fun u ↦ μ.decreasingRearrangement f u * μ.decreasingRearrangement g u)
      ((μ.measurable_decreasingRearrangement f).mul (μ.measurable_decreasingRearrangement g))
      (ENNReal.toReal_pos hc0 hctop),
    ENNReal.ofReal_toReal hctop,
    IsResonant.lintegral_decreasingRearrangement_mul_eq_iSup hf hg, ENNReal.mul_iSup]
  refine iSup_congr fun g' ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  have heq_smul : Equimeasurable g' (c • μ) g (c • μ) ↔ Equimeasurable g' μ g μ := by
    simp only [equimeasurable_iff, smul_apply, smul_eq_mul]
    exact forall_congr' fun _ ↦
      ⟨fun h ↦ by simpa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop] using congrArg (c⁻¹ * ·) h,
        congrArg (c * ·)⟩
  rw [ENNReal.mul_iSup, heq_smul]
  refine iSup_congr fun _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- Scaling a resonant measure by any `c : ℝ≥0` preserves resonance. -/
instance instIsResonantNNRealSMul {μ : Measure α} [IsResonant μ] (c : ℝ≥0) :
    IsResonant (c • μ) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul]
    infer_instance
  · exact IsResonant.smul (c := (c : ℝ≥0∞)) (ENNReal.coe_ne_zero.mpr hc0) ENNReal.coe_ne_top

end Defs

section PrefixSupremum

variable {α : Type*} [MeasurableSpace α]

/-- **Bennett–Sharpley range prefix supremum.** On a resonant measure space `(α, μ)`, for every
`μ`-almost everywhere measurable `f : α → ℝ≥0∞` and every `t ≥ 0` in the range of `μ`, `∫⁻ s in
Set.Ioc 0 t, f* s` equals the supremum of `∫⁻ x in A, f x ∂μ` over measurable sets `A` of measure
`ENNReal.ofReal t`. -/
theorem IsResonant.lintegral_decreasingRearrangement_Ioc_eq_iSup {μ : Measure α} [IsResonant μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {t : ℝ} (ht : 0 ≤ t)
    (hB : ∃ B : Set α, MeasurableSet B ∧ μ B = ENNReal.ofReal t) :
    ∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s =
      ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Ioc_self, Measure.restrict_empty, lintegral_zero_measure, ENNReal.ofReal_zero]
    exact (nonpos_iff_eq_zero.mp (iSup_le fun A ↦ iSup_le fun _ ↦ iSup_le fun hA0 ↦ by
      rw [Measure.restrict_eq_zero.mpr hA0, lintegral_zero_measure])).symm
  -- Step 1: Test resonance against the indicator `g = 1_B` of a witness set `B` of measure `t`.
  obtain ⟨B, hBm, hBμ⟩ := hB
  let g : α → ℝ≥0∞ := B.indicator fun _ ↦ 1
  rw [← restrict_Ioo_eq_restrict_Ioc,
    ← inter_eq_left.mpr (Ioo_subset_Ioi_self : Ioo (0 : ℝ) t ⊆ Ioi 0),
    ← Measure.restrict_restrict measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo,
    setLIntegral_congr_fun measurableSet_Ioi
      (g := fun s ↦ μ.decreasingRearrangement f s * μ.decreasingRearrangement g s) fun s hs ↦ by
        simp only [g, μ.decreasingRearrangement_indicator B 1 s, hBμ]
        by_cases hst : s < t
        · simp [mem_Ioo.mpr ⟨hs, hst⟩, (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hst]
        · simp [show s ∉ Ioo 0 t from fun h ↦ hst h.2,
            not_lt.mpr (ENNReal.ofReal_le_ofReal (not_lt.mp hst))],
    IsResonant.lintegral_decreasingRearrangement_mul_eq_iSup_of_aemeasurable hf
      (measurable_const.indicator hBm).aemeasurable]
  have hint_ind : ∀ {E : Set α}, MeasurableSet E →
      ∫⁻ x, f x * E.indicator (fun _ ↦ 1) x ∂μ = ∫⁻ x in E, f x ∂μ := fun {E} hE ↦ by
    rw [← lintegral_indicator hE]
    exact lintegral_congr fun x ↦ by by_cases h : x ∈ E <;> simp [h]
  -- Step 2: Compare equimeasurable functions `g'` with indicators of sets of measure `t`.
  refine le_antisymm (iSup_le fun g' ↦ iSup_le fun hg' ↦ iSup_le fun heq ↦ ?_)
    (iSup_le fun A ↦ iSup_le fun hAm ↦ iSup_le fun hAμ ↦ ?_)
  · let A : Set α := {x | (2 : ℝ≥0∞)⁻¹ < g' x}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const hg'
    have hg_lt : ∀ {c : ℝ≥0∞}, c < 1 → {x | c < g x} = B := fun hc ↦ by
      ext x
      by_cases hx : x ∈ B <;> simp [g, hx, hc]
    have hAμ : μ A = ENNReal.ofReal t := by
      rw [heq.measure_setOf_lt_eq (2 : ℝ≥0∞)⁻¹, hg_lt (by norm_num), hBμ]
    have hN₁ : μ {x | 1 < g' x} = 0 := by
      rw [heq.measure_setOf_lt_eq 1, show {x | (1 : ℝ≥0∞) < g x} = ∅ by
        ext x; by_cases hx : x ∈ B <;> simp [g, hx], measure_empty]
    have hA_sub : A ⊆ {x | 0 < g' x} := fun _ (hx : (2 : ℝ≥0∞)⁻¹ < _) ↦
      (by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans hx
    have hN₂ : μ ({x | 0 < g' x} \ A) = 0 := by
      rw [measure_sdiff hA_sub hAm.nullMeasurableSet (hAμ ▸ ENNReal.ofReal_ne_top),
        heq.measure_setOf_lt_eq 0, hg_lt zero_lt_one, hBμ, hAμ, tsub_self]
    have hle_ae : g' ≤ᵐ[μ] A.indicator fun _ ↦ 1 := by
      filter_upwards [compl_mem_ae_iff.mpr hN₁, compl_mem_ae_iff.mpr hN₂] with x hx₁ hx₂
      simp only [mem_compl_iff, mem_ofPred_eq, Set.mem_sdiff] at hx₁ hx₂
      by_cases hxA : x ∈ A
      · simp [hxA, not_lt.mp hx₁]
      · simp [hxA, nonpos_iff_eq_zero.mp (not_lt.mp fun h0 ↦ hx₂ ⟨h0, hxA⟩)]
    exact ((lintegral_mono_ae (hle_ae.mono fun x hx ↦ mul_le_mul_right hx (f x))).trans_eq
      (hint_ind hAm)).trans (le_iSup₂_of_le A hAm (le_iSup_of_le hAμ le_rfl))
  · refine (hint_ind hAm).symm.trans_le (le_iSup₂_of_le (A.indicator fun _ ↦ 1)
      (measurable_const.indicator hAm) (le_iSup_of_le ?_ le_rfl))
    rw [equimeasurable_iff_decreasingRearrangement_eq]
    ext s
    simp only [μ.decreasingRearrangement_indicator, hAμ, hBμ]

private lemma isAtom_measure_lt_top {μ : Measure α} [SigmaFinite μ] {A : Set α}
    (hA : μ.IsAtom A) : μ A < ∞ := by
  rcases hA with ⟨hAm, hApos, hAsub⟩
  obtain ⟨E, hEm, hEA, hEpos, hEfin⟩ := Measure.exists_subset_measure_lt_top hAm hApos
  exact ((hAsub E hEA hEm).resolve_left hEpos.ne') ▸ hEfin

private lemma not_exists_measure_pos_lt_of_isAtom {μ : Measure α} [IsResonant μ] {A₁ B : Set α}
    (hA₁ : μ.IsAtom A₁) (hA₁_fin : μ A₁ < ∞) (hBm : MeasurableSet B)
    (hBpos : 0 < μ B) (hBlt : μ B < μ A₁) : False := by
  rcases hA₁ with ⟨hA₁m, _, hA₁sub⟩
  have hBfin : μ B < ∞ := hBlt.trans hA₁_fin
  let t : ℝ := (μ B).toReal
  have ht_pos : 0 < t := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hofReal_t : ENNReal.ofReal t = μ B := ENNReal.ofReal_toReal hBfin.ne
  let f : α → ℝ≥0∞ := A₁.indicator fun _ ↦ 1
  have heq := IsResonant.lintegral_decreasingRearrangement_Ioc_eq_iSup (f := f)
    (measurable_const.indicator hA₁m).aemeasurable ht_pos.le ⟨B, hBm, hofReal_t.symm⟩
  rw [← restrict_Ioo_eq_restrict_Ioc, setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 1)
      fun s hs ↦ by
        simp [f, μ.decreasingRearrangement_indicator A₁ 1 s,
          (((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hs.2).trans_eq hofReal_t).trans hBlt],
    setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul, hofReal_t] at heq
  refine hBpos.ne' (heq.trans (nonpos_iff_eq_zero.mp (iSup_le fun A ↦ iSup_le fun hAm ↦
    iSup_le fun hAμ ↦ ?_)))
  have hzero : μ (A ∩ A₁) = 0 :=
    (hA₁sub (A ∩ A₁) inter_subset_right (hAm.inter hA₁m)).resolve_right
      (((measure_mono inter_subset_left).trans_eq hAμ).trans_lt hBlt).ne
  simp only [f]
  rw [lintegral_indicator hA₁m, Measure.restrict_restrict hA₁m, inter_comm,
    setLIntegral_const, one_mul, hzero]

private lemma isAtomless_or_isPurelyAtomic_of_isResonant {μ : Measure α} [SigmaFinite μ]
    [IsResonant μ] :
    IsAtomless μ ∨
      (IsPurelyAtomic μ ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ A, μ.IsAtom A → μ A = c) := by
  by_cases hatomless : IsAtomless μ
  · exact Or.inl hatomless
  · right
    rw [isAtomless_iff_forall_not_isAtom] at hatomless
    push Not at hatomless
    obtain ⟨A₁, hA₁⟩ := hatomless
    have hA₁_pos : 0 < μ A₁ := hA₁.pos
    have hA₁_fin : μ A₁ < ∞ := isAtom_measure_lt_top hA₁
    have hna_zero : μ.atomlessPart = 0 := by
      by_contra hne
      let r : ℝ≥0∞ := min (μ.atomlessPart univ) (μ A₁ / 2)
      have hr_pos : 0 < r :=
        lt_min (Measure.measure_univ_pos.mpr hne) (ENNReal.div_pos hA₁_pos.ne' ENNReal.ofNat_ne_top)
      have hr_lt : r < μ A₁ :=
        (min_le_right _ _).trans_lt (ENNReal.half_lt_self hA₁_pos.ne' hA₁_fin.ne)
      obtain ⟨B₀, hB₀m, _, hB₀μ⟩ := IsAtomless.exists_subset_measure_eq (μ := μ.atomlessPart)
        MeasurableSet.univ (min_le_left _ _)
      have hBμ : μ (B₀ ∩ μ.purelyAtomicSupportᶜ) = r := by
        rw [← Measure.atomlessPart_apply hB₀m, hB₀μ]
      exact not_exists_measure_pos_lt_of_isAtom hA₁ hA₁_fin
        (hB₀m.inter (Measure.measurableSet_purelyAtomicSupport μ).compl)
        (hBμ ▸ hr_pos) (hBμ ▸ hr_lt)
    refine ⟨(show μ = μ.purelyAtomicPart by
      have h := μ.purelyAtomicPart_add_atomlessPart
      rw [hna_zero, add_zero] at h
      exact h.symm) ▸ inferInstance, μ A₁, hA₁_pos, hA₁_fin, fun A₂ hA₂ ↦ ?_⟩
    rcases lt_trichotomy (μ A₂) (μ A₁) with hlt | heq | hgt
    · exact (not_exists_measure_pos_lt_of_isAtom hA₁ hA₁_fin hA₂.measurableSet hA₂.pos hlt).elim
    · exact heq
    · exact (not_exists_measure_pos_lt_of_isAtom hA₂ (isAtom_measure_lt_top hA₂)
        hA₁.measurableSet hA₁_pos hgt).elim

end PrefixSupremum

section AtomlessResonant

variable {α : Type*} [MeasurableSpace α]

private def ennrealOrderFlip (y : ℝ≥0∞) : ℝ := ((y + 1)⁻¹).toReal

private def ennrealOrderFlipInv (z : ℝ) : ℝ≥0∞ := (ENNReal.ofReal z)⁻¹ - 1

private lemma ennrealOrderFlipInv_comp_self (y : ℝ≥0∞) :
    ennrealOrderFlipInv (ennrealOrderFlip y) = y := by
  simp only [ennrealOrderFlipInv, ennrealOrderFlip,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by simp : y + 1 ≠ 0)), inv_inv]
  exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top

private lemma decreasingRearrangement_volume_Ioo_ae_eq_of_antitoneOn {M : ℝ} {q : ℝ → ℝ≥0∞}
    (hq : AntitoneOn q (Ioo 0 M)) :
    (volume.restrict (Ioo 0 M)).decreasingRearrangement q =ᵐ[volume.restrict (Ioo 0 M)] q := by
  let volM := volume.restrict (Ioo 0 M)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hq.countable_not_continuousWithinAt.ae_notMem volume] with s hcs hs
  have hc : ContinuousAt q s := by_contra fun h ↦
    hcs ⟨hs, fun h' ↦ h (h'.continuousAt (Ioo_mem_nhds hs.1 hs.2))⟩
  refine le_antisymm ((Measure.decreasingRearrangement_le_iff volM).mpr ?_)
    (le_of_forall_lt fun c hcq ↦ ?_)
  · rw [Measure.restrict_apply' measurableSet_Ioo]
    exact (measure_mono (s := {y | q s < q y} ∩ Ioo 0 M) (t := Ioo 0 s) fun t ⟨hqt, htM⟩ ↦
      ⟨htM.1, lt_of_not_ge fun hst ↦ hqt.not_ge (hq hs htM hst)⟩).trans_eq
        (by rw [Real.volume_Ioo, sub_zero])
  · obtain ⟨s₁, ⟨hqs₁, hs₁M⟩, hss₁⟩ : ∃ s₁, (c < q s₁ ∧ s₁ ∈ Ioo 0 M) ∧ s < s₁ :=
      (((hc.eventually (eventually_gt_nhds hcq)).and (Ioo_mem_nhds hs.1 hs.2)).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] s)
    rw [Measure.lt_decreasingRearrangement_iff, Measure.restrict_apply' measurableSet_Ioo]
    exact ((ENNReal.ofReal_lt_ofReal_iff hs₁M.1).mpr hss₁).trans_le <|
      (by rw [Real.volume_Ioo, sub_zero] : ENNReal.ofReal s₁ = volume (Ioo 0 s₁)).trans_le <|
        measure_mono fun t ht ↦
          ⟨hqs₁.trans_le (hq ⟨ht.1, ht.2.trans hs₁M.2⟩ hs₁M ht.2.le), ht.1, ht.2.trans hs₁M.2⟩

private lemma equimeasurable_decreasingRearrangement_restrict_Ioo_of_le {μ : Measure α}
    (f : α → ℝ≥0∞) {M : ℝ} (hμ : μ univ ≤ ENNReal.ofReal M) :
    Equimeasurable (μ.decreasingRearrangement f) (volume.restrict (Ioo 0 M)) f μ := by
  rw [equimeasurable_iff]
  intro c
  have hm : MeasurableSet {s : ℝ | c < μ.decreasingRearrangement f s} :=
    measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement f)
  rw [← μ.volume_restrict_setOf_lt_decreasingRearrangement f c,
    Measure.restrict_apply hm, Measure.restrict_apply hm]
  congr 1
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨hc, hs0, _⟩ ↦ ⟨hc, hs0⟩, fun ⟨hc, hs0⟩ ↦
    ⟨hc, hs0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp
      (((μ.lt_decreasingRearrangement_iff).mp hc).trans_le
        ((measure_mono (subset_univ _)).trans hμ))⟩⟩

private lemma decreasingRearrangement_of_ge_measure_univ {μ : Measure α} (f : α → ℝ≥0∞) {s : ℝ}
    (hs : μ univ ≤ ENNReal.ofReal s) : μ.decreasingRearrangement f s = 0 :=
  nonpos_iff_eq_zero.mp
    ((μ.decreasingRearrangement_le_iff).mpr ((measure_mono (subset_univ _)).trans hs))

private lemma iSup_decreasingRearrangement_restrict_iUnion {β : Type*} [MeasurableSpace β]
    {μ : Measure β} {E : ℕ → Set β} (hEm : ∀ n, MeasurableSet (E n)) (hE_mono : Monotone E)
    (hE_union : (⋃ n, E n) = univ) (f : β → ℝ≥0∞) (s : ℝ) :
    (⨆ n, (μ.restrict (E n)).decreasingRearrangement f s) = μ.decreasingRearrangement f s := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [lt_iSup_iff, Measure.lt_decreasingRearrangement_iff]
  simp_rw [Measure.lt_decreasingRearrangement_iff]
  have hmono : Monotone (fun n ↦ {y | c < f y} ∩ E n) := fun _ _ h ↦
    inter_subset_inter_right _ (hE_mono h)
  rw [← lt_iSup_iff, iSup_congr fun n ↦ Measure.restrict_apply' (hEm n),
    tendsto_nhds_unique
      (tendsto_atTop_iSup (f := fun n ↦ μ ({y | c < f y} ∩ E n)) fun _ _ h ↦
        measure_mono (hmono h))
      (tendsto_measure_iUnion_atTop hmono),
    ← inter_iUnion, hE_union, inter_univ]

private lemma exists_measurePreserving_Ioo_ae_eq_decreasingRearrangement (ν : Measure α)
    [IsFiniteMeasure ν] [IsAtomless ν] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∃ σ : α → ℝ, MeasurePreserving σ ν (volume.restrict (Ioo 0 (ν univ).toReal)) ∧
      (fun x ↦ ν.decreasingRearrangement f (σ x)) =ᵐ[ν] f := by
  let M : ℝ := (ν univ).toReal
  rcases eq_or_ne ν 0 with rfl | hν_ne
  · exact ⟨fun _ ↦ 0, ⟨measurable_const, by simp⟩, ae_iff.mpr (by simp)⟩
  -- Step 1: Normalize `ν` to an atomless probability measure and apply quantile randomization.
  have hν0 : ν univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hν_ne
  have hνtop : ν univ ≠ ∞ := measure_ne_top ν univ
  have hM_pos : 0 < M := ENNReal.toReal_pos hν0 hνtop
  have hofReal_M : ENNReal.ofReal M = ν univ := ENNReal.ofReal_toReal hνtop
  let P : Measure α := (ν univ)⁻¹ • ν
  have : IsProbabilityMeasure P := ⟨by simp [P, smul_apply, ENNReal.inv_mul_cancel hν0 hνtop]⟩
  have : IsAtomless P := IsAtomless.smul (ENNReal.inv_ne_top.mpr hν0)
  let Z : α → ℝ := ennrealOrderFlip ∘ f
  have hZm : Measurable Z := (((measurable_id.add_const 1).inv).ennreal_toReal).comp hf
  obtain ⟨U, hUm, _, hUmap, hqU⟩ := IsAtomless.exists_uniform_quantile_ae_eq P hZm
  -- Step 2: Rescale `U` to `σ = M * U` preserving `ν` into `volume.restrict (Ioo 0 M)`.
  let σ : α → ℝ := fun x ↦ M * U x
  have hσm : Measurable σ := (measurable_const_mul M).comp hUm
  have hν_eq_smul : ν = ν univ • P := by simp [P, smul_smul, ENNReal.mul_inv_cancel hν0 hνtop]
  have hσ_mp : MeasurePreserving σ ν (volume.restrict (Ioo 0 M)) :=
    ⟨hσm, Measure.ext fun E hE ↦ by
      rw [Measure.map_apply hσm hE, hν_eq_smul, smul_apply, smul_eq_mul,
        show σ ⁻¹' E = U ⁻¹' ((M * ·) ⁻¹' E) from rfl,
        ← Measure.map_apply hUm (measurable_const_mul M hE), hUmap,
        Measure.restrict_apply (measurable_const_mul M hE), Measure.restrict_apply hE,
        show (M * ·) ⁻¹' E ∩ Ioo (0 : ℝ) 1 = (M * ·) ⁻¹' (E ∩ Ioo 0 M) from
          Set.ext fun u ↦ and_congr_right'
            ⟨fun ⟨hu0, hu1⟩ ↦
                ⟨mul_pos hM_pos hu0, by simpa using mul_lt_mul_of_pos_left hu1 hM_pos⟩,
              fun ⟨h0, h1⟩ ↦ ⟨pos_of_mul_pos_right h0 hM_pos.le,
                lt_of_mul_lt_mul_left (by simpa using h1) hM_pos.le⟩⟩,
        Real.volume_preimage_mul_left hM_pos.ne', abs_of_pos (inv_pos.mpr hM_pos),
        ENNReal.ofReal_inv_of_pos hM_pos, ← mul_assoc, hofReal_M, ENNReal.mul_inv_cancel hν0 hνtop,
        one_mul]⟩
  -- Step 3: Identify the antitone quantile profile `q` with `ν.decreasingRearrangement f` a.e.
  have hanti_inv : Antitone ennrealOrderFlipInv := fun _ _ h ↦
    tsub_le_tsub_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h)) 1
  let q : ℝ → ℝ≥0∞ := fun s ↦ ennrealOrderFlipInv ((P.map Z).quantile (s / M))
  have hq_anti : AntitoneOn q (Ioo 0 M) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    hanti_inv (Measure.monotoneOn_quantile (P.map Z)
      ⟨div_pos hs₁.1 hM_pos, (div_lt_one hM_pos).mpr hs₁.2⟩
      ⟨div_pos hs₂.1 hM_pos, (div_lt_one hM_pos).mpr hs₂.2⟩
      (div_le_div_of_nonneg_right h12 hM_pos.le))
  have hq_meas : Measurable q :=
    hanti_inv.measurable.comp
      ((Measure.measurable_quantile (P.map Z)).comp (measurable_id.div_const M))
  have hqσ_ae : (q ∘ σ) =ᵐ[ν] f := by
    change ∀ᵐ x ∂ν, q (σ x) = f x
    rw [hν_eq_smul, Measure.ae_ennreal_smul_measure_iff hν0]
    filter_upwards [hqU] with x hx
    dsimp only [Function.comp_apply, q, σ, Z] at hx ⊢
    rw [mul_div_cancel_left₀ (U x) hM_pos.ne', hx, ennrealOrderFlipInv_comp_self]
  let volM := volume.restrict (Ioo 0 M)
  have heq_f := equimeasurable_decreasingRearrangement_restrict_Ioo_of_le f hofReal_M.symm.le
  have h1 : ν.decreasingRearrangement f =ᵐ[volM]
      volM.decreasingRearrangement (ν.decreasingRearrangement f) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ (eq_of_forall_lt_iff fun c ↦ by
      rw [Measure.lt_decreasingRearrangement_iff, heq_f.measure_setOf_lt_eq c,
        ← Measure.lt_decreasingRearrangement_iff]).symm
  rw [← (((hσ_mp.equimeasurable_comp hq_meas.aemeasurable).congr_left_ae hqσ_ae).symm.trans
    heq_f.symm).decreasingRearrangement_eq] at h1
  exact ⟨σ, hσ_mp, (hσ_mp.quasiMeasurePreserving.ae_eq_comp (h1.trans
    (decreasingRearrangement_volume_Ioo_ae_eq_of_antitoneOn hq_anti))).trans hqσ_ae⟩

private lemma sum_volume_restrict_Ioo_eq {β : Type*} [MeasurableSpace β] {μ : Measure β}
    {C : ℕ → Set β} (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCu : (⋃ j, C j) = univ) (hCfin : ∀ j, μ (C j) < ∞) :
    Measure.sum (fun j ↦ volume.restrict (Ioo (∑ i ∈ Finset.range j, (μ (C i)).toReal)
        (∑ i ∈ Finset.range (j + 1), (μ (C i)).toReal))) =
      volume.restrict {s : ℝ | 0 < s ∧ ENNReal.ofReal s < μ univ} := by
  let S : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, (μ (C i)).toReal
  change Measure.sum (fun j ↦ volume.restrict (Ioo (S j) (S (j + 1)))) = _
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun j ↦ by
    dsimp only [S]
    rw [Finset.sum_range_succ]
    linarith [ENNReal.toReal_nonneg (a := μ (C j))]
  have hS_nonneg : ∀ j, 0 ≤ S j := fun j ↦ (by simp [S] : S 0 = 0) ▸ hS_mono j.zero_le
  have hofReal_S : ∀ j, ENNReal.ofReal (S j) = ∑ i ∈ Finset.range j, μ (C i) := fun j ↦ by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [show S (j + 1) = S j + (μ (C j)).toReal from Finset.sum_range_succ _ j,
        ENNReal.ofReal_add (hS_nonneg j) ENNReal.toReal_nonneg, ih,
        ENNReal.ofReal_toReal (hCfin j).ne, Finset.sum_range_succ]
  have htsum_C : (⨆ j, ENNReal.ofReal (S (j + 1))) = μ univ := by
    simp_rw [hofReal_S]
    rw [le_antisymm
      (iSup_le fun j ↦ le_iSup (fun k ↦ ∑ i ∈ Finset.range k, μ (C i)) (j + 1))
      (iSup_le fun j ↦ le_iSup_of_le j (Finset.sum_le_sum_of_subset (Finset.range_mono j.le_succ))),
      ← ENNReal.tsum_eq_iSup_nat, ← measure_iUnion hCd hCm, hCu]
  have hJd : Pairwise (Disjoint on fun j ↦ Ioo (S j) (S (j + 1))) :=
    Pairwise.of_lt fun i j hij ↦
      Set.disjoint_left.mpr fun s hsi hsj ↦ lt_irrefl s ((hsi.2.trans_le (hS_mono hij)).trans hsj.1)
  rw [← Measure.restrict_iUnion hJd (fun _ ↦ measurableSet_Ioo)]
  let U' : Set ℝ := ⋃ j, Ioc (S j) (S (j + 1))
  have hfin_union : ∀ n, (⋃ j ∈ Finset.range n, Ioc (S j) (S (j + 1))) = Ioc 0 (S n) := fun n ↦ by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ih,
        Ioc_union_Ioc_eq_Ioc (hS_nonneg n) (hS_mono n.le_succ)]
  have hU'_char : U' = {s : ℝ | 0 < s ∧ ∃ j, s ≤ S (j + 1)} := by
    have hU'_eq : U' = ⋃ n, Ioc 0 (S (n + 1)) :=
      Subset.antisymm
        (iUnion_subset fun j ↦ subset_iUnion_of_subset j (hfin_union (j + 1) ▸
          subset_biUnion_of_mem (u := fun k ↦ Ioc (S k) (S (k + 1)))
            (Finset.mem_range.mpr j.lt_succ_self)))
        (iUnion_subset fun n ↦ hfin_union (n + 1) ▸ iUnion₂_subset fun j _ ↦
          subset_iUnion (fun k ↦ Ioc (S k) (S (k + 1))) j)
    ext s
    simp only [hU'_eq, mem_iUnion, mem_Ioc, mem_ofPred_eq, exists_and_left]
  let Iμ : Set ℝ := {s : ℝ | 0 < s ∧ ENNReal.ofReal s < μ univ}
  have hIμ_sub_U' : Iμ ⊆ U' := fun s ⟨hs0, hslt⟩ ↦ by
    rw [hU'_char]
    rw [← htsum_C, lt_iSup_iff] at hslt
    obtain ⟨j, hj⟩ := hslt
    exact ⟨hs0, j, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp hj).le⟩
  refine Measure.restrict_congr_set ((EventuallyEqSet.countable_iUnion fun _ ↦ Ioo_ae_eq_Ioc).trans
    <| ae_eq_set.mpr ⟨measure_mono_null (t := {(μ univ).toReal}) (fun s ⟨hsU, hsI⟩ ↦ ?_)
      (measure_singleton _), by rw [Set.sdiff_eq_empty.mpr hIμ_sub_U', measure_empty]⟩)
  change s ∈ U' at hsU
  rw [hU'_char] at hsU
  simp only [mem_ofPred_eq, not_and, not_lt] at hsI
  obtain ⟨j, hj⟩ := hsU.2
  have hle : ENNReal.ofReal s ≤ μ univ :=
    (ENNReal.ofReal_le_ofReal hj).trans
      ((le_iSup (fun k ↦ ENNReal.ofReal (S (k + 1))) j).trans_eq htsum_C)
  rw [mem_singleton_iff, ← le_antisymm hle (hsI hsU.1), ENNReal.toReal_ofReal hsU.1.le]

private lemma atomless_exhaustion_step {μ : Measure α} [SigmaFinite μ] [IsAtomless μ]
    {f g : α → ℝ≥0∞} (hf : Measurable f) (N : ℕ) :
    ∫⁻ s in Ioi (0 : ℝ), (μ.restrict (spanningSets μ N)).decreasingRearrangement f s *
        μ.decreasingRearrangement g s ≤
      ⨆ (g' : α → ℝ≥0∞) (_ : Measurable g') (_ : Equimeasurable g' μ g μ),
        ∫⁻ x, f x * g' x ∂μ := by
  -- Step 1: Partition `α` into `C 0 = spanningSets μ N` and finite-measure tail cells `C (m + 1)`.
  let B : ℕ → Set α := fun j ↦ spanningSets μ (N + j)
  let C : ℕ → Set α := disjointed B
  have hCm : ∀ j, MeasurableSet (C j) :=
    MeasurableSet.disjointed fun j ↦ measurableSet_spanningSets μ (N + j)
  have hCd : Pairwise (Disjoint on C) := disjoint_disjointed B
  have hCu : (⋃ j, C j) = univ :=
    iUnion_disjointed.trans <| Subset.antisymm (subset_univ _) <|
      (iUnion_spanningSets μ).symm.trans_subset <|
        iUnion_subset fun k ↦
          subset_iUnion_of_subset k (monotone_spanningSets μ (Nat.le_add_left k N))
  have hCfin : ∀ j, μ (C j) < ∞ := fun j ↦
    (measure_mono (disjointed_subset B j)).trans_lt (measure_spanningSets_lt_top μ (N + j))
  let S : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, (μ (C i)).toReal
  -- Step 2: Build quantile transport `σ₀` on `C 0` and equal-mass transports `τ m` on tail cells.
  have : IsFiniteMeasure (μ.restrict (C 0)) := isFiniteMeasure_restrict.mpr (hCfin 0).ne
  have : IsAtomless (μ.restrict (C 0)) := IsAtomless.restrict (hCm 0)
  obtain ⟨σ₀, hσ₀_mp, hσ₀_ae⟩ :=
    exists_measurePreserving_Ioo_ae_eq_decreasingRearrangement (μ.restrict (C 0)) hf
  have hJ0 : Ioo (S 0) (S 1) = Ioo 0 ((μ.restrict (C 0)) univ).toReal := by simp [S]
  have hex_tail : ∀ m : ℕ, ∃ τ : α → ℝ, MeasurePreserving τ (μ.restrict (C (m + 1)))
      (volume.restrict (Ioo (S (m + 1)) (S (m + 2)))) := fun m ↦ by
    have : IsFiniteMeasure (μ.restrict (C (m + 1))) :=
      isFiniteMeasure_restrict.mpr (hCfin (m + 1)).ne
    have : IsAtomless (μ.restrict (C (m + 1))) := IsAtomless.restrict (hCm (m + 1))
    refine IsAtomless.exists_measurePreserving_of_measure_univ_eq _ _ ?_
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo,
      show S (m + 2) - S (m + 1) = (μ (C (m + 1))).toReal by simp [S, Finset.sum_range_succ],
      ENNReal.ofReal_toReal (hCfin (m + 1)).ne]
  choose τ hτ_mp using hex_tail
  let T : ℕ → α → ℝ | 0 => σ₀ | m + 1 => τ m
  have hT_mp : ∀ j, MeasurePreserving (T j) (μ.restrict (C j))
      (volume.restrict (Ioo (S j) (S (j + 1))))
    | 0 => hJ0 ▸ hσ₀_mp
    | m + 1 => hτ_mp m
  -- Step 3: Glue cellwise transports into `σ : α → ℝ` and pull back `g*` to `g' = g* ∘ σ`.
  have hcompat (i j : ℕ) (x : α) (hi : x ∈ C i) (hj : x ∈ C j) : T i x = T j x :=
    if hij : i = j then hij ▸ rfl else (Set.disjoint_left.mp (hCd hij) hi hj).elim
  let σ : α → ℝ := Set.liftCover C (fun j x ↦ T j x) hcompat hCu
  have hσm : Measurable σ :=
    measurable_liftCover C hCm _ (fun j ↦ (hT_mp j).measurable.comp measurable_subtype_coe)
      hcompat hCu
  have hσ_cell : ∀ j, MeasurePreserving σ (μ.restrict (C j))
      (volume.restrict (Ioo (S j) (S (j + 1)))) := fun j ↦
    (hT_mp j).congr hσm <| (ae_restrict_mem (hCm j)).mono fun x hx ↦
      (Set.liftCover_of_mem (S := C) (f := fun i y ↦ T i y) (hf := hcompat) (hS := hCu) hx).symm
  have hμ_map_σ : μ.map σ = volume.restrict {s : ℝ | 0 < s ∧ ENNReal.ofReal s < μ univ} := by
    conv_lhs =>
      rw [show μ = Measure.sum (fun j ↦ μ.restrict (C j)) by
        rw [← Measure.restrict_iUnion hCd hCm, hCu, Measure.restrict_univ],
        Measure.map_sum hσm.aemeasurable]
    exact (sum_volume_restrict_Ioo_eq hCm hCd hCu hCfin) ▸
      congrArg Measure.sum (funext fun j ↦ (hσ_cell j).map_eq)
  let g' : α → ℝ≥0∞ := μ.decreasingRearrangement g ∘ σ
  have hg'm : Measurable g' := (μ.measurable_decreasingRearrangement g).comp hσm
  have hg'_eq : Equimeasurable g' μ g μ := by
    rw [equimeasurable_iff]
    intro c
    have hm_lt : MeasurableSet {s : ℝ | c < μ.decreasingRearrangement g s} :=
      measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement g)
    rw [show {x : α | c < g' x} = σ ⁻¹' {s : ℝ | c < μ.decreasingRearrangement g s} from rfl,
      ← Measure.map_apply hσm hm_lt, hμ_map_σ, Measure.restrict_apply hm_lt,
      ← μ.volume_restrict_setOf_lt_decreasingRearrangement g c, Measure.restrict_apply hm_lt]
    congr 1
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
    exact ⟨fun ⟨hc, hs0, _⟩ ↦ ⟨hc, hs0⟩, fun ⟨hc, hs0⟩ ↦
      ⟨hc, hs0, ((μ.lt_decreasingRearrangement_iff).mp hc).trans_le (measure_mono (subset_univ _))⟩⟩
  -- Step 4: Match the rearrangement integral on `(0, μ(C 0))` with `∫⁻ x in C 0, f x * g' x ∂μ`.
  have hf_on_0 :=
    ((show σ =ᵐ[μ.restrict (C 0)] σ₀ from (ae_restrict_mem (hCm 0)).mono fun x hx ↦
      Set.liftCover_of_mem (S := C) (f := fun i y ↦ T i y) (hf := hcompat) (hS := hCu) (i := 0)
        hx).fun_comp ((μ.restrict (C 0)).decreasingRearrangement f)).trans hσ₀_ae
  rw [← (by simp [C, B] : C 0 = spanningSets μ N),
    ← Ioc_union_Ioi_eq_Ioi (ENNReal.toReal_nonneg : 0 ≤ ((μ.restrict (C 0)) univ).toReal),
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    show ∫⁻ s in Ioi (((μ.restrict (C 0)) univ).toReal),
        (μ.restrict (C 0)).decreasingRearrangement f s * μ.decreasingRearrangement g s = 0 by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun s hs ↦ ?_, lintegral_zero]
      simp [decreasingRearrangement_of_ge_measure_univ f
        ((ENNReal.ofReal_toReal (measure_ne_top (μ.restrict (C 0)) univ)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (mem_Ioi.mp hs).le))],
    add_zero, ← restrict_Ioo_eq_restrict_Ioc, ← hJ0]
  refine (?_ : _ ≤ ∫⁻ x, f x * g' x ∂μ).trans
    (le_iSup₂_of_le g' hg'm (le_iSup_of_le hg'_eq le_rfl))
  rw [← (hσ_cell 0).map_eq,
    lintegral_map
      (f := fun s ↦ (μ.restrict (C 0)).decreasingRearrangement f s * μ.decreasingRearrangement g s)
      (((μ.restrict (C 0)).measurable_decreasingRearrangement f).mul
        (μ.measurable_decreasingRearrangement g)) hσm]
  exact (lintegral_congr_ae (hf_on_0.mono fun x hx ↦ congrArg (· * g' x) hx)).trans_le
    (setLIntegral_le_lintegral (C 0) _)

/-- Every σ-finite atomless measure is resonant. -/
instance instIsResonantOfIsAtomless {μ : Measure α} [SigmaFinite μ] [IsAtomless μ] :
    IsResonant μ := by
  refine isResonant_of_le fun f g hf _ ↦ ?_
  let Fseq : ℕ → ℝ → ℝ≥0∞ := fun N s ↦
    (μ.restrict (spanningSets μ N)).decreasingRearrangement f s * μ.decreasingRearrangement g s
  have hF_mono : Monotone Fseq := fun N₁ N₂ h12 s ↦
    mul_le_mul_left (le_of_forall_lt fun c hc ↦ by
      rw [Measure.lt_decreasingRearrangement_iff] at hc ⊢
      exact hc.trans_le (Measure.restrict_mono (monotone_spanningSets μ h12) le_rfl _)) _
  rw [lintegral_congr fun s ↦ (by
        dsimp only [Fseq]
        rw [← ENNReal.iSup_mul, iSup_decreasingRearrangement_restrict_iUnion
          (measurableSet_spanningSets μ) (monotone_spanningSets μ) (iUnion_spanningSets μ) f s] :
        μ.decreasingRearrangement f s * μ.decreasingRearrangement g s = ⨆ N, Fseq N s),
    lintegral_iSup (f := Fseq)
      (fun N ↦ ((μ.restrict (spanningSets μ N)).measurable_decreasingRearrangement f).mul
        (μ.measurable_decreasingRearrangement g))
      hF_mono]
  exact iSup_le (atomless_exhaustion_step hf)

end AtomlessResonant

section PurelyAtomicResonant

variable {α : Type*} [MeasurableSpace α]

private lemma measurePreserving_count_equiv {β : Type*} [Countable β] (π : β ≃ β) :
    @MeasurePreserving β β ⊤ ⊤ π (@Measure.count β ⊤) (@Measure.count β ⊤) := by
  let _ : MeasurableSpace β := ⊤
  refine ⟨Measurable.of_discrete, Measure.ext fun E _ ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  simp only [Measure.count, Measure.sum_apply_of_countable]
  have hdir : ∀ i : β, Measure.dirac i (π ⁻¹' E) = Measure.dirac (π i) E := fun i ↦ by
    by_cases hi : π i ∈ E <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hi]
  simp_rw [hdir]
  exact π.tsum_eq fun j ↦ Measure.dirac j E

private lemma decreasingRearrangement_count_fin_sortDesc {N : ℕ} (a : Fin N → ℝ≥0∞) (k : Fin N) :
    (Measure.count : Measure (Fin N)).decreasingRearrangement a k = a (Tuple.sortDesc a k) := by
  let cnt : Measure (Fin N) := Measure.count
  let a₀ : Fin N → ℝ≥0∞ := a ∘ Tuple.sortDesc a
  have ha₀ : Antitone a₀ := Tuple.antitone_sortDesc a
  rw [((measurePreserving_count_equiv (Tuple.sortDesc a)).equimeasurable_comp
    Measurable.of_discrete.aemeasurable).symm.decreasingRearrangement_eq]
  refine le_antisymm ((cnt.decreasingRearrangement_le_iff).mpr ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rw [ENNReal.ofReal_natCast]
    exact (measure_mono (s := {j : Fin N | a₀ k < a₀ j}) (t := (Finset.Iio k : Set (Fin N)))
      fun j (hj : a₀ k < a₀ j) ↦ Finset.mem_coe.mpr (Finset.mem_Iio.mpr
        (lt_of_not_ge fun hkj ↦ hj.not_ge (ha₀ hkj)))).trans_eq
      (by rw [Measure.count_apply_finset, Fin.card_Iio])
  · rw [Measure.lt_decreasingRearrangement_iff, ENNReal.ofReal_natCast]
    exact ((by exact_mod_cast k.1.lt_succ_self : (k.1 : ℝ≥0∞) < (k.1 + 1 : ℕ)).trans_eq
      (by rw [Measure.count_apply_finset, Fin.card_Iic] :
        ((k.1 + 1 : ℕ) : ℝ≥0∞) = cnt (Finset.Iic k : Set (Fin N)))).trans_le
      (measure_mono fun j hj ↦ hc.trans_le (ha₀ (Finset.mem_Iic.mp (Finset.mem_coe.mp hj))))

private lemma decreasingRearrangement_count_eq_of_Ioo {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (a : ι → ℝ≥0∞) (k : ℕ) {u : ℝ} (hu : u ∈ Ioo (k : ℝ) (k + 1)) :
    (Measure.count : Measure ι).decreasingRearrangement a u =
      (Measure.count : Measure ι).decreasingRearrangement a k := by
  refine eq_of_forall_lt_iff fun r ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff,
    ENNReal.ofReal_natCast]
  refine ⟨fun h ↦ (by simpa using
      (ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg k).trans_lt hu.1)).mpr hu.1 :
        (k : ℝ≥0∞) < ENNReal.ofReal u).trans h, fun h ↦ ?_⟩
  rcases eq_or_ne ((Measure.count : Measure ι) {y | r < a y}) ∞ with htop | hfin
  · simp [htop, ENNReal.ofReal_lt_top]
  · have hfin_set : {y | r < a y}.Finite := by
      rwa [← Measure.count_apply_lt_top, lt_top_iff_ne_top]
    rw [Measure.count_apply_finite _ hfin_set] at h ⊢
    exact (by simpa [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < k + 1)).mpr hu.2 :
        ENNReal.ofReal u < (k + 1 : ℝ≥0∞)).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp h))

private lemma measure_purelyAtomicSupport_compl_eq_zero {μ : Measure α} [SigmaFinite μ]
    [IsPurelyAtomic μ] : μ μ.purelyAtomicSupportᶜ = 0 := by
  have hna : μ.atomlessPart = 0 :=
    (Measure.eq_purelyAtomicPart_and_atomlessPart (add_zero μ)).2.symm
  have h0 : μ.atomlessPart univ = 0 := by simp [hna]
  rwa [Measure.atomlessPart_apply MeasurableSet.univ, univ_inter] at h0

private lemma exists_seq_equal_atoms_of_isPurelyAtomic {μ : Measure α} [SigmaFinite μ]
    [IsPurelyAtomic μ] {c : ℝ≥0∞} (hatom : ∀ A, μ.IsAtom A → μ A = c) :
    ∃ A : ℕ → Set α, Pairwise (Disjoint on A) ∧
      (∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) = c)) ∧ μ (⋃ n, A n)ᶜ = 0 := by
  obtain ⟨A, hAd, hA_raw, hU_eq⟩ := Measure.exists_seq_atoms_purelyAtomicSupport μ
  exact ⟨A, hAd, fun n ↦ (hA_raw n).imp id fun ⟨ha, _⟩ ↦ ⟨ha, hatom (A n) ha⟩,
    hU_eq ▸ measure_purelyAtomicSupport_compl_eq_zero⟩

private lemma sum_restrict_atoms_eq {μ : Measure α} {A : ℕ → Set α}
    (hAd : Pairwise (Disjoint on A)) (hU_compl : μ (⋃ n, A n)ᶜ = 0) {c : ℝ≥0∞}
    (hA_spec : ∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) = c)) :
    μ = Measure.sum (fun i : {n : ℕ // μ.IsAtom (A n)} ↦ μ.restrict (A i.1)) := by
  let ι := {n : ℕ // μ.IsAtom (A n)}
  have hU_eq : (⋃ i : ι, A i.1) = ⋃ n, A n :=
    Subset.antisymm (iUnion_subset fun i ↦ subset_iUnion A i.1)
      (iUnion_subset fun n ↦
        (hA_spec n).elim (fun h0 ↦ by simp [h0]) fun ⟨ha, _⟩ ↦
          subset_iUnion (fun i : ι ↦ A i.1) ⟨n, ha⟩)
  exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (hU_eq ▸ hU_compl))).symm.trans
    (Measure.restrict_iUnion (fun i j hij ↦ hAd (Subtype.coe_ne_coe.mpr hij)) fun i ↦
      i.2.measurableSet)

private lemma equimeasurable_of_ae_const_on_atoms {μ : Measure α} {A : ℕ → Set α}
    (hAd : Pairwise (Disjoint on A)) (hU_compl : μ (⋃ n, A n)ᶜ = 0) {c : ℝ≥0∞}
    (hA_spec : ∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) = c)) {f : α → ℝ≥0∞} (hf : Measurable f)
    (a : {n : ℕ // μ.IsAtom (A n)} → ℝ≥0∞)
    (ha : ∀ i : {n : ℕ // μ.IsAtom (A n)}, f =ᵐ[μ.restrict (A i.1)] fun _ ↦ a i) :
    @Equimeasurable α {n : ℕ // μ.IsAtom (A n)} _ ⊤ f μ a
      (c • @Measure.count {n : ℕ // μ.IsAtom (A n)} ⊤) := by
  let ι := {n : ℕ // μ.IsAtom (A n)}
  let _ : MeasurableSpace ι := ⊤
  have _ : Countable ι := inferInstance
  rw [@equimeasurable_iff α ι _ ⊤]
  intro r
  conv_lhs => rw [sum_restrict_atoms_eq hAd hU_compl hA_spec]
  rw [Measure.sum_apply _ (measurableSet_lt measurable_const hf), smul_apply, smul_eq_mul]
  change (∑' i : ι, (μ.restrict (A i.1)) {x | r < f x}) = c * (@Measure.count ι ⊤) {y | r < a y}
  rw [Measure.count, Measure.sum_apply_of_countable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hmass : μ (A i.1) = c := ((hA_spec i.1).resolve_left fun h0 ↦ by
    have hp := i.2.pos
    simp [h0] at hp).2
  rw [Measure.dirac_apply' i MeasurableSet.of_discrete]
  by_cases hri : r < a i
  · rw [measure_congr (s := {x | r < f x}) (t := univ)
        ((ha i).mono fun x (hx : f x = a i) ↦ by simp [hx, hri])]
    simp [hri, hmass]
  · rw [measure_congr (s := {x | r < f x}) (t := ∅)
        ((ha i).mono fun x (hx : f x = a i) ↦ by simp [hx, hri])]
    simp [hri]

private lemma exists_ae_const_equimeasurable_atoms {μ : Measure α} {A : ℕ → Set α}
    (hAd : Pairwise (Disjoint on A)) (hU_compl : μ (⋃ n, A n)ᶜ = 0) {c : ℝ≥0∞} (hc_fin : c ≠ ∞)
    (hA_spec : ∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) = c)) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∃ a : {n : ℕ // μ.IsAtom (A n)} → ℝ≥0∞,
      (∀ i, f =ᵐ[μ.restrict (A i.1)] fun _ ↦ a i) ∧
      @Equimeasurable α {n : ℕ // μ.IsAtom (A n)} _ ⊤ f μ a
        (c • @Measure.count {n : ℕ // μ.IsAtom (A n)} ⊤) := by
  choose a ha using fun i : {n : ℕ // μ.IsAtom (A n)} ↦
    have hci : μ (A i.1) = c := ((hA_spec i.1).resolve_left fun h0 ↦ by
      have hp := i.2.pos
      simp [h0] at hp).2
    hf.aemeasurable.exists_ae_eq_const_restrict_of_atom (hci ▸ hc_fin) i.2
  exact ⟨a, ha, equimeasurable_of_ae_const_on_atoms hAd hU_compl hA_spec hf a ha⟩

private lemma isResonant_count_subtype (P : ℕ → Prop) :
    @IsResonant {n : ℕ // P n} ⊤ (@Measure.count {n : ℕ // P n} ⊤) := by
  classical
  let ι := {n : ℕ // P n}
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  refine isResonant_of_le fun a b _ _ ↦ ?_
  -- Step 1: Exhaust `ι` by finite initial segments `E N` and pass to the monotone supremum.
  let cnt : Measure ι := Measure.count
  let E : ℕ → Set ι := fun N ↦ Subtype.val ⁻¹' (Finset.range N : Set ℕ)
  have hE_fin : ∀ N, (E N).Finite := fun N ↦
    (Finset.finite_toSet _).preimage Subtype.val_injective.injOn
  have hE_mono : Monotone E := fun _ _ h ↦
    preimage_mono (Finset.coe_subset.mpr (Finset.range_mono h))
  have hE_union : (⋃ N, E N) = univ := eq_univ_of_forall fun i ↦
    mem_iUnion.mpr ⟨i.1 + 1, Finset.mem_coe.mpr (Finset.mem_range.mpr i.1.lt_succ_self)⟩
  let Fseq : ℕ → ℝ → ℝ≥0∞ := fun N s ↦
    (cnt.restrict (E N)).decreasingRearrangement a s *
      (cnt.restrict (E N)).decreasingRearrangement b s
  have hmono_r : ∀ (q : ι → ℝ≥0∞) (s : ℝ),
      Monotone (fun N ↦ (cnt.restrict (E N)).decreasingRearrangement q s) :=
    fun q s _ _ h12 ↦ le_of_forall_lt fun r hr ↦ by
      rw [Measure.lt_decreasingRearrangement_iff] at hr ⊢
      exact hr.trans_le (Measure.restrict_mono (hE_mono h12) le_rfl _)
  have hc : ∫⁻ s in Ioi (0 : ℝ), cnt.decreasingRearrangement a s * cnt.decreasingRearrangement b s =
      ∫⁻ s in Ioi (0 : ℝ), ⨆ N, Fseq N s := lintegral_congr fun s ↦ by
    rw [← iSup_decreasingRearrangement_restrict_iUnion (μ := cnt)
        (fun _ ↦ MeasurableSet.of_discrete) hE_mono hE_union a s,
      ← iSup_decreasingRearrangement_restrict_iUnion (μ := cnt)
        (fun _ ↦ MeasurableSet.of_discrete) hE_mono hE_union b s]
    refine le_antisymm ?_ (iSup_le fun N ↦ mul_le_mul'
      (le_iSup (fun M ↦ (cnt.restrict (E M)).decreasingRearrangement a s) N)
      (le_iSup (fun M ↦ (cnt.restrict (E M)).decreasingRearrangement b s) N))
    rw [ENNReal.iSup_mul]
    refine iSup_le fun N₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun N₂ ↦ le_iSup_of_le (max N₁ N₂)
      (mul_le_mul' (hmono_r a s (le_max_left _ _)) (hmono_r b s (le_max_right _ _)))
  rw [hc, lintegral_iSup (f := Fseq)
    (fun N ↦ ((cnt.restrict (E N)).measurable_decreasingRearrangement a).mul
      ((cnt.restrict (E N)).measurable_decreasingRearrangement b))
    (fun _ _ h12 s ↦ mul_le_mul' (hmono_r a s h12) (hmono_r b s h12))]
  refine iSup_le fun N ↦ ?_
  -- Step 2: Identify the restriction on `E N` with `Fin S.card` and build a sorting bijection.
  let S : Finset ι := (hE_fin N).toFinset
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let cntF : Measure (Fin S.card) := Measure.count
  have heq_fin : ∀ q : ι → ℝ≥0∞, Equimeasurable q (cnt.restrict (E N))
      (fun k : Fin S.card ↦ q (e k).1) cntF := fun q ↦ by
    rw [equimeasurable_iff]
    intro r
    rw [Measure.restrict_apply MeasurableSet.of_discrete,
      Measure.count_apply_finite _ ((hE_fin N).subset inter_subset_right),
      Measure.count_apply_finite _ (Set.toFinite _)]
    exact congrArg Nat.cast <| Finset.card_bij
      (fun x hx ↦ e.symm ⟨x, (hE_fin N).mem_toFinset.mpr ((Set.Finite.mem_toFinset _).mp hx).2⟩)
      (fun x hx ↦ by
        simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq] at hx ⊢
        simpa using hx.1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
      fun k hk ↦ by
        simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hk
        exact ⟨(e k).1, (Set.Finite.mem_toFinset _).mpr ⟨hk, (hE_fin N).mem_toFinset.mp (e k).2⟩,
          by simp⟩
  have hvol := sum_volume_restrict_Ioo_eq (μ := (Measure.count : Measure ℕ))
    (C := fun k : ℕ ↦ ({k} : Set ℕ)) (fun k ↦ measurableSet_singleton k)
    (fun i j hij ↦ disjoint_singleton.mpr hij) (by ext k; simp) (fun k ↦ by simp)
  simp only [(fun j : ℕ ↦ by simp : ∀ j : ℕ,
      (∑ i ∈ Finset.range j, ((Measure.count : Measure ℕ) {i}).toReal) = j),
    (by simp : (Measure.count : Measure ℕ) univ = ∞), ENNReal.ofReal_lt_top,
    and_true, Nat.cast_add, Nat.cast_one] at hvol
  let aF : Fin S.card → ℝ≥0∞ := fun k ↦ a (e k).1
  let bF : Fin S.card → ℝ≥0∞ := fun k ↦ b (e k).1
  let π₀ : ↥S ≃ ↥S := (e.symm.trans ((Tuple.sortDesc aF).symm.trans (Tuple.sortDesc bF))).trans e
  let π : ι ≃ ι :=
    ⟨fun x ↦ if hx : x ∈ S then (π₀ ⟨x, hx⟩).1 else x,
      fun x ↦ if hx : x ∈ S then (π₀.symm ⟨x, hx⟩).1 else x,
      fun x ↦ by by_cases hx : x ∈ S <;> simp [hx],
      fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]⟩
  let b' : ι → ℝ≥0∞ := b ∘ π
  have hb'_eq : Equimeasurable b' cnt b cnt :=
    (measurePreserving_count_equiv π).equimeasurable_comp Measurable.of_discrete.aemeasurable
  -- Step 3: Evaluate the finite rearrangement integral as `∑ x ∈ S, a x * b' x`.
  rw [show ∫⁻ s in Ioi (0 : ℝ), Fseq N s = ∑ x ∈ S, a x * b' x by
    simp_rw [show ∀ s, Fseq N s = cntF.decreasingRearrangement aF s *
        cntF.decreasingRearrangement bF s from fun s ↦ by
      dsimp only [Fseq, aF, bF]
      rw [(heq_fin a).decreasingRearrangement_eq, (heq_fin b).decreasingRearrangement_eq]]
    change ∫⁻ u in {s : ℝ | 0 < s}, _ = _
    rw [← hvol, lintegral_sum_measure]
    simp_rw [show ∀ m : ℕ, ∫⁻ u in Ioo (m : ℝ) (m + 1), cntF.decreasingRearrangement aF u *
        cntF.decreasingRearrangement bF u = cntF.decreasingRearrangement aF m *
          cntF.decreasingRearrangement bF m from fun m ↦ by
      rw [setLIntegral_congr_fun measurableSet_Ioo
          (g := fun _ ↦ cntF.decreasingRearrangement aF m * cntF.decreasingRearrangement bF m)
          fun u hu ↦ by
            rw [decreasingRearrangement_count_eq_of_Ioo aF m hu,
              decreasingRearrangement_count_eq_of_Ioo bF m hu],
        setLIntegral_const, Real.volume_Ioo,
        (by ring_nf; simp : ENNReal.ofReal ((m : ℝ) + 1 - m) = 1), mul_one]]
    rw [tsum_eq_sum (s := Finset.range S.card) fun m hm ↦ by
        have hge : cntF univ ≤ ENNReal.ofReal (m : ℝ) := by
          rw [ENNReal.ofReal_natCast, show cntF univ = S.card by
            have := Measure.count_apply_finset (Finset.univ : Finset (Fin S.card))
            simp [cntF]]
          exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hm)
        simp [decreasingRearrangement_of_ge_measure_univ aF hge],
      ← Fin.sum_univ_eq_sum_range,
      Finset.sum_congr rfl fun k _ ↦ by
        rw [decreasingRearrangement_count_fin_sortDesc aF k,
          decreasingRearrangement_count_fin_sortDesc bF k],
      ← Finset.sum_attach S, ← Finset.univ_eq_attach,
      ← Equiv.sum_comp ((Tuple.sortDesc aF).trans e) (fun x : ↥S ↦ a x.1 * b' x.1)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [aF, bF, b', π, π₀, (e _).2]]
  exact ((sum_le_tsum S).trans_eq (lintegral_count _).symm).trans
    (le_iSup₂_of_le b' Measurable.of_discrete (le_iSup_of_le hb'_eq le_rfl))

/-- **Bennett–Sharpley atomic sufficiency.** Every σ-finite purely atomic measure whose atoms all
have the same finite positive measure `c ∈ (0, ∞)` is resonant. -/
theorem IsResonant.of_isPurelyAtomic_equal_atoms {μ : Measure α} [SigmaFinite μ] [IsPurelyAtomic μ]
    {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ∞) (hatom : ∀ A, μ.IsAtom A → μ A = c) :
    IsResonant μ := by
  refine isResonant_of_le fun f g hf hg ↦ ?_
  obtain ⟨A, hAd, hA_spec, hU_compl⟩ := exists_seq_equal_atoms_of_isPurelyAtomic hatom
  let ι := {n : ℕ // μ.IsAtom (A n)}
  let _ : MeasurableSpace ι := ⊤
  have _ : IsResonant (Measure.count : Measure ι) := isResonant_count_subtype _
  let ν : Measure ι := c • (Measure.count : Measure ι)
  have _ : IsResonant ν := IsResonant.smul hc0.ne' hctop.ne
  obtain ⟨a, ha_ae, ha_eq⟩ := exists_ae_const_equimeasurable_atoms hAd hU_compl hctop.ne hA_spec hf
  obtain ⟨b, _, hb_eq⟩ := exists_ae_const_equimeasurable_atoms hAd hU_compl hctop.ne hA_spec hg
  rw [ha_eq.decreasingRearrangement_eq, hb_eq.decreasingRearrangement_eq,
    IsResonant.lintegral_decreasingRearrangement_mul_eq_iSup
      (Measurable.of_discrete : Measurable a) (Measurable.of_discrete : Measurable b)]
  refine iSup_le fun b' ↦ iSup_le fun _ ↦ iSup_le fun hb'_eq ↦ ?_
  have hAi_meas : ∀ i : ι, MeasurableSet (A i.1) := fun i ↦ i.2.measurableSet
  let g' : α → ℝ≥0∞ := fun x ↦ ∑' i : ι, (A i.1).indicator (fun _ ↦ b' i) x
  have hg'm : Measurable g' := Measurable.tsum fun i ↦ measurable_const.indicator (hAi_meas i)
  have hg'_on_atom : ∀ i : ι, ∀ x ∈ A i.1, g' x = b' i := fun i x hx ↦ by
    dsimp only [g']
    rw [tsum_eq_single i]
    · simp [hx]
    · exact fun j hji ↦ by simp [Set.disjoint_left.mp (hAd (Subtype.coe_ne_coe.mpr hji.symm)) hx]
  have hg'_eq_b' := equimeasurable_of_ae_const_on_atoms hAd hU_compl hA_spec hg'm b' fun i ↦
    (ae_restrict_mem (hAi_meas i)).mono fun x hx ↦ hg'_on_atom i x hx
  refine (?_ : ∫⁻ i, a i * b' i ∂ν = ∫⁻ x, f x * g' x ∂μ).trans_le
    (le_iSup₂_of_le g' hg'm (le_iSup_of_le ((hg'_eq_b'.trans hb'_eq).trans hb_eq.symm) le_rfl))
  conv_rhs => rw [sum_restrict_atoms_eq hAd hU_compl hA_spec]
  rw [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_count,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hae : (fun x ↦ f x * g' x) =ᵐ[μ.restrict (A i.1)] fun _ ↦ a i * b' i := by
    filter_upwards [ha_ae i, ae_restrict_mem (hAi_meas i)] with x (hfx : f x = a i) hx
    rw [hfx, hg'_on_atom i x hx]
  rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ,
    hatom (A i.1) i.2, mul_comm]

private lemma isAtom_singleton_of_pos {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure β} {x : β} (hpos : 0 < μ {x}) : μ.IsAtom {x} :=
  ⟨measurableSet_singleton x, hpos, fun B hBx _ ↦ by
    rcases subset_singleton_iff_eq.mp hBx with rfl | rfl <;> simp⟩

/-- Counting measure on any countable measurable space with measurable singletons is resonant. -/
instance instIsResonantCount [Countable α] [MeasurableSingletonClass α] :
    IsResonant (Measure.count : Measure α) := by
  have hne_of_pos : ∀ {A : Set α}, 0 < (Measure.count : Measure α) A → A.Nonempty := fun hpos ↦
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hpos.ne' (by rw [h0, measure_empty])
  have _ : IsPurelyAtomic (Measure.count : Measure α) := ⟨fun A _ hpos ↦ by
    obtain ⟨x, hx⟩ := hne_of_pos hpos
    exact ⟨{x}, singleton_subset_iff.mpr hx, isAtom_singleton_of_pos (by simp)⟩⟩
  exact IsResonant.of_isPurelyAtomic_equal_atoms (c := 1) zero_lt_one ENNReal.one_lt_top
    fun A hA ↦ by
      rcases hA with ⟨_, hpos, hsub⟩
      obtain ⟨x, hx⟩ := hne_of_pos hpos
      exact ((hsub {x} (singleton_subset_iff.mpr hx) (measurableSet_singleton x)).resolve_left
        (by simp)).symm.trans (Measure.count_singleton x)

/-- **Bennett–Sharpley structural characterization.** A σ-finite measure `μ` is resonant if and
only if either `μ` is atomless or `μ` is purely atomic and all `μ`-atoms share a single finite
positive mass. -/
theorem isResonant_iff_isAtomless_or_isPurelyAtomic {μ : Measure α} [SigmaFinite μ] :
    IsResonant μ ↔ IsAtomless μ ∨
      (IsPurelyAtomic μ ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ A, μ.IsAtom A → μ A = c) := by
  refine ⟨fun _ ↦ isAtomless_or_isPurelyAtomic_of_isResonant, ?_⟩
  rintro (hatomless | ⟨hpa, c, hc0, hctop, hatom⟩)
  · infer_instance
  · exact IsResonant.of_isPurelyAtomic_equal_atoms hc0 hctop hatom

end PurelyAtomicResonant

section ConcavePrefixDomination

variable {α : Type*} [MeasurableSpace α]

private lemma setLIntegral_Ioc_split {g : ℝ → ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ s in Ioc 0 b, g s = (∫⁻ s in Ioc 0 a, g s) + ∫⁻ s in Ioc a b, g s := by
  rw [← Ioc_union_Ioc_eq_Ioc ha hab,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

private lemma decreasingRearrangement_eq_on_atom_interval {μ : Measure α} {A : ℕ → Set α}
    (hAd : Pairwise (Disjoint on A)) (hU_compl : μ (⋃ n, A n)ᶜ = 0) {c : ℝ≥0∞}
    (hc0 : 0 < c) (hctop : c < ∞) (hA_spec : ∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) = c))
    {f : α → ℝ≥0∞} (hf : Measurable f) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo ((k : ℝ) * c.toReal) (((k + 1 : ℕ) : ℝ) * c.toReal)) :
    μ.decreasingRearrangement f s = μ.decreasingRearrangement f ((k : ℝ) * c.toReal) := by
  obtain ⟨a, _, ha_eq⟩ := exists_ae_const_equimeasurable_atoms hAd hU_compl hctop.ne hA_spec hf
  let _ : MeasurableSpace {n : ℕ // μ.IsAtom (A n)} := ⊤
  have hδ_pos : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hctop.ne
  rw [ha_eq.decreasingRearrangement_eq,
    decreasingRearrangement_smul_apply _ hc0.ne' hctop.ne a s,
    decreasingRearrangement_count_eq_of_Ioo a k
      ⟨(lt_div_iff₀ hδ_pos).mpr hs.1, (div_lt_iff₀ hδ_pos).mpr (by simpa using hs.2)⟩,
    decreasingRearrangement_smul_apply _ hc0.ne' hctop.ne a ((k : ℝ) * c.toReal),
    mul_div_cancel_right₀ (k : ℝ) hδ_pos.ne']

private lemma exists_finset_atoms_or_card_lt {μ : Measure α} {A : ℕ → Set α}
    (hAd : Pairwise (Disjoint on A)) (hU_compl : μ (⋃ n, A n)ᶜ = 0) {c : ℝ≥0∞}
    (hA_spec : ∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) = c)) (m : ℕ) :
    (∃ B : Set α, MeasurableSet B ∧ μ B = (m : ℝ≥0∞) * c) ∨
      ∃ K < m, μ univ = (K : ℝ≥0∞) * c := by
  classical
  let S : Set ℕ := {n | μ.IsAtom (A n)}
  have hAm : ∀ n ∈ S, MeasurableSet (A n) := fun _ hn ↦ hn.measurableSet
  have hAc : ∀ n ∈ S, μ (A n) = c := fun n hn ↦ ((hA_spec n).resolve_left fun h0 ↦ by
    have hp := hn.pos
    simp [h0] at hp).2
  have hmeas_G : ∀ G : Finset ℕ, (∀ n ∈ G, n ∈ S) →
      MeasurableSet (⋃ n ∈ G, A n) ∧ μ (⋃ n ∈ G, A n) = (G.card : ℝ≥0∞) * c := fun G hGS ↦
    ⟨Finset.measurableSet_biUnion G fun n hn ↦ hAm n (hGS n hn), by
      rw [measure_biUnion_finset (fun _ _ _ _ hij ↦ hAd hij) (fun n hn ↦ hAm n (hGS n hn)),
        Finset.sum_congr rfl (fun n hn ↦ hAc n (hGS n hn)), Finset.sum_const, nsmul_eq_mul]⟩
  by_cases hfin : S.Finite
  · let F := hfin.toFinset
    by_cases hcard : m ≤ F.card
    · obtain ⟨G, hGF, hGm⟩ := Finset.exists_subset_card_eq hcard
      obtain ⟨hmG, hμG⟩ := hmeas_G G fun n hn ↦ hfin.mem_toFinset.mp (hGF hn)
      exact Or.inl ⟨⋃ n ∈ G, A n, hmG, hGm ▸ hμG⟩
    · refine Or.inr ⟨F.card, not_le.mp hcard, ?_⟩
      have hU_F : (⋃ n ∈ F, A n) = ⋃ n, A n :=
        Subset.antisymm (iUnion₂_subset fun n _ ↦ subset_iUnion A n)
          (iUnion_subset fun n ↦
            (hA_spec n).elim (fun h0 ↦ by simp [h0]) fun ⟨ha, _⟩ ↦
              subset_biUnion_of_mem (hfin.mem_toFinset.mpr ha))
      have hcompl_F : μ (⋃ n ∈ F, A n)ᶜ = 0 := by rwa [hU_F]
      have hr := Measure.restrict_eq_self_of_ae_mem (s := ⋃ n ∈ F, A n) (mem_ae_iff.mpr hcompl_F)
      exact (by simpa [Measure.restrict_apply_univ] using (congrArg (· univ) hr).symm :
        μ univ = μ (⋃ n ∈ F, A n)).trans (hmeas_G F fun n hn ↦ hfin.mem_toFinset.mp hn).2
  · obtain ⟨G, hGS, hGm⟩ := (show S.Infinite from hfin).exists_subset_card_eq m
    obtain ⟨hmG, hμG⟩ := hmeas_G G hGS
    exact Or.inl ⟨⋃ n ∈ G, A n, hmG, hGm ▸ hμG⟩

private lemma concave_lintegral_Ioc_of_antitoneOn {h : ℝ → ℝ≥0∞} (hh : AntitoneOn h (Ioi 0))
    {a δ θ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ENNReal.ofReal (1 - θ) * (∫⁻ s in Ioc 0 a, h s) +
        ENNReal.ofReal θ * (∫⁻ s in Ioc 0 (a + δ), h s) ≤
      ∫⁻ s in Ioc 0 (a + θ * δ), h s := by
  let t := a + θ * δ
  let b := a + δ
  have hat : a < t := by dsimp [t]; nlinarith
  have htb : t < b := by dsimp [t, b]; nlinarith
  have ht_pos : 0 < t := ha.trans_lt hat
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsum_θ : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_add h1θ_pos.le hθ0.le, sub_add_cancel, ENNReal.ofReal_one]
  have hmid : ENNReal.ofReal θ * (∫⁻ s in Ioc t b, h s) ≤
      ENNReal.ofReal (1 - θ) * (∫⁻ s in Ioc a t, h s) := by
    calc ENNReal.ofReal θ * (∫⁻ s in Ioc t b, h s)
        ≤ ENNReal.ofReal θ * (ENNReal.ofReal ((1 - θ) * δ) * h t) :=
          mul_le_mul_right ((lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hh ht_pos (ht_pos.trans hs.1) hs.1.le)).trans_eq (by
              rw [setLIntegral_const, Real.volume_Ioc, mul_comm]; congr 2; dsimp [b, t]; ring)) _
      _ = ENNReal.ofReal (1 - θ) * (ENNReal.ofReal (θ * δ) * h t) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hθ0.le,
            ← ENNReal.ofReal_mul h1θ_pos.le]
          ring_nf
      _ ≤ ENNReal.ofReal (1 - θ) * (∫⁻ s in Ioc a t, h s) :=
          mul_le_mul_right ((show ENNReal.ofReal (θ * δ) * h t = ∫⁻ _ in Ioc a t, h t by
            rw [setLIntegral_const, Real.volume_Ioc, mul_comm]; congr 2; dsimp [t]; ring).trans_le
            (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
              hh (ha.trans_lt hs.1) ht_pos hs.2))) _
  refine (?_ : _ = (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) * (∫⁻ s in Ioc 0 a, h s) +
      (ENNReal.ofReal θ * (∫⁻ s in Ioc a t, h s) +
        ENNReal.ofReal θ * (∫⁻ s in Ioc t b, h s))).trans_le
    ((by rw [hsum_θ]; gcongr : _ ≤ 1 * (∫⁻ s in Ioc 0 a, h s) +
      (ENNReal.ofReal θ * (∫⁻ s in Ioc a t, h s) +
        ENNReal.ofReal (1 - θ) * (∫⁻ s in Ioc a t, h s))).trans_eq
      (by rw [one_mul, ← add_mul, add_comm (ENNReal.ofReal θ), hsum_θ, one_mul,
            ← setLIntegral_Ioc_split ha hat.le]))
  rw [setLIntegral_Ioc_split ht_pos.le htb.le, setLIntegral_Ioc_split ha hat.le]
  ring

/-- **Resonant concave prefix domination.** On a σ-finite resonant measure space `(α, μ)`, if `f :
α → ℝ≥0∞` is `μ`-almost everywhere measurable, `h : ℝ → ℝ≥0∞` is antitone on `(0, ∞)`, and `∫⁻ x in
A, f x ∂μ ≤ ∫⁻ s in Set.Ioc 0 (μ.real A), h s` holds for every finite-measure measurable set `A`,
then `∫⁻ s in Set.Ioc 0 t, f* s ≤ ∫⁻ s in Set.Ioc 0 t, h s` holds for every `t > 0`. -/
theorem IsResonant.lintegral_decreasingRearrangement_Ioc_le_of_antitoneOn {μ : Measure α}
    [SigmaFinite μ] [IsResonant μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {h : ℝ → ℝ≥0∞}
    (hh_anti : AntitoneOn h (Set.Ioi 0))
    (hdom : ∀ A : Set α, MeasurableSet A → μ A < ∞ →
      ∫⁻ x in A, f x ∂μ ≤ ∫⁻ s in Set.Ioc 0 (μ.real A), h s)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s ≤ ∫⁻ s in Set.Ioc 0 t, h s := by
  -- Step 1: Establish prefix domination at every finite-measure range value and above `μ univ`.
  have h_range : ∀ B : Set α, MeasurableSet B → μ B < ∞ →
      ∫⁻ s in Ioc 0 (μ.real B), μ.decreasingRearrangement f s ≤
        ∫⁻ s in Ioc 0 (μ.real B), h s := fun B hBm hBfin ↦ by
    have hofReal : ENNReal.ofReal (μ.real B) = μ B := ENNReal.ofReal_toReal hBfin.ne
    rw [IsResonant.lintegral_decreasingRearrangement_Ioc_eq_iSup hf measureReal_nonneg
      ⟨B, hBm, hofReal.symm⟩]
    refine iSup_le fun A ↦ iSup_le fun hAm ↦ iSup_le fun hAμ ↦ ?_
    exact (by rw [Measure.real, Measure.real, hAμ, hofReal] : μ.real A = μ.real B) ▸
      hdom A hAm ((hAμ.trans hofReal).trans_lt hBfin)
  have h_gt_univ : ∀ {u : ℝ}, μ univ < ∞ → μ.real univ ≤ u →
      ∫⁻ s in Ioc 0 u, μ.decreasingRearrangement f s ≤ ∫⁻ s in Ioc 0 u, h s :=
    fun {u} hufin hule ↦ by
      have htail : ∫⁻ s in Ioc (μ.real univ) u, μ.decreasingRearrangement f s = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) fun s hs ↦ ?_, lintegral_zero]
        exact decreasingRearrangement_of_ge_measure_univ f
          ((ENNReal.ofReal_toReal hufin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hs.1.le))
      rw [setLIntegral_Ioc_split measureReal_nonneg hule, htail, add_zero]
      exact (h_range univ MeasurableSet.univ hufin).trans
        (lintegral_mono_set (Ioc_subset_Ioc_right hule))
  -- Step 2: Split on the Bennett–Sharpley dichotomy.
  rcases isResonant_iff_isAtomless_or_isPurelyAtomic.mp ‹_› with
    hatomless | ⟨hpa, c, hc0, hctop, hatom⟩
  · rcases le_or_gt (ENNReal.ofReal t) (μ univ) with hle | hgt
    · obtain ⟨B, hBm, _, hBμ⟩ := IsAtomless.exists_subset_measure_eq MeasurableSet.univ hle
      exact (by simp [Measure.real, hBμ, ENNReal.toReal_ofReal ht.le] : μ.real B = t) ▸
        h_range B hBm (hBμ ▸ ENNReal.ofReal_lt_top)
    · have hufin : μ univ < ∞ := hgt.trans ENNReal.ofReal_lt_top
      exact h_gt_univ hufin
        (((ENNReal.ofReal_lt_ofReal_iff ht).mp ((ENNReal.ofReal_toReal hufin.ne).trans_lt hgt)).le)
  · -- Step 3: In the equal-mass purely atomic case, interpolate linearly between atom multiples.
    obtain ⟨A, hAd, hA_spec, hU_compl⟩ := exists_seq_equal_atoms_of_isPurelyAtomic hatom
    let δ : ℝ := c.toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hc0.ne' hctop.ne
    have h_mult : ∀ m : ℕ, ∫⁻ s in Ioc 0 ((m : ℝ) * δ), μ.decreasingRearrangement f s ≤
        ∫⁻ s in Ioc 0 ((m : ℝ) * δ), h s := fun m ↦ by
      rcases exists_finset_atoms_or_card_lt hAd hU_compl hA_spec m with
        ⟨B, hBm, hBμ⟩ | ⟨K, hKm, huniv⟩
      · exact (by simp [Measure.real, hBμ, δ] : μ.real B = (m : ℝ) * δ) ▸
          h_range B hBm (hBμ ▸ ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) hctop)
      · exact h_gt_univ (huniv ▸ ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) hctop)
          (by simp only [Measure.real, huniv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKm.le) hδ_pos.le)
    let k : ℕ := ⌊t / δ⌋₊
    let a : ℝ := (k : ℝ) * δ
    have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
    have hat_le : a ≤ t := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_pos ht hδ_pos).le)
    rcases eq_or_lt_of_le hat_le with heq_at | hat_lt
    · exact heq_at ▸ h_mult k
    · have htb_lt : t < a + δ := by
        have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (t / δ))
        dsimp [a]
        linarith
      have hdom₀ := h_mult k
      have hdom₁ : ∫⁻ s in Ioc 0 (a + δ), μ.decreasingRearrangement f s ≤
          ∫⁻ s in Ioc 0 (a + δ), h s := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul, a] using h_mult (k + 1)
      let θ : ℝ := (t - a) / δ
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hat_lt) hδ_pos
      have hθ1 : θ < 1 := (div_lt_one hδ_pos).mpr (by linarith)
      have ht_eq : t = a + θ * δ := by
        dsimp [θ]
        rw [div_mul_cancel₀ _ hδ_pos.ne']
        ring
      have hsum_θ : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
        rw [← ENNReal.ofReal_add (sub_pos.mpr hθ1).le hθ0.le, sub_add_cancel, ENNReal.ofReal_one]
      let f₀ := hf.mk f
      let vk := μ.decreasingRearrangement f₀ a
      have hconst_seg : ∀ {u : ℝ}, a ≤ u → u ≤ a + δ →
          ∫⁻ s in Ioc 0 u, μ.decreasingRearrangement f₀ s =
            (∫⁻ s in Ioc 0 a, μ.decreasingRearrangement f₀ s) + ENNReal.ofReal (u - a) * vk :=
        fun {u} hau hub ↦ by
          rw [setLIntegral_Ioc_split ha_nonneg hau]
          congr 1
          rw [← restrict_Ioo_eq_restrict_Ioc,
            setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ vk) fun s hs ↦
              decreasingRearrangement_eq_on_atom_interval hAd hU_compl hc0 hctop hA_spec
                hf.measurable_mk k ⟨hs.1, hs.2.trans_le
                  (by rw [Nat.cast_add, Nat.cast_one]; dsimp [a, δ] at hub; linarith)⟩,
            setLIntegral_const, Real.volume_Ioo, mul_comm]
      rw [μ.decreasingRearrangement_congr_ae hf.ae_eq_mk] at hdom₀ hdom₁ ⊢
      have heq_aff : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f₀ s =
          ENNReal.ofReal (1 - θ) * (∫⁻ s in Ioc 0 a, μ.decreasingRearrangement f₀ s) +
            ENNReal.ofReal θ * (∫⁻ s in Ioc 0 (a + δ), μ.decreasingRearrangement f₀ s) := by
        rw [hconst_seg hat_lt.le htb_lt.le, show t - a = θ * δ by linarith [ht_eq],
          hconst_seg (by linarith) le_rfl, add_sub_cancel_left, ENNReal.ofReal_mul hθ0.le,
          show (∫⁻ s in Ioc 0 a, μ.decreasingRearrangement f₀ s) +
              ENNReal.ofReal θ * ENNReal.ofReal δ * vk =
            (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) *
              (∫⁻ s in Ioc 0 a, μ.decreasingRearrangement f₀ s) +
              ENNReal.ofReal θ * (ENNReal.ofReal δ * vk) by
            rw [hsum_θ, one_mul, mul_assoc]]
        ring
      exact (heq_aff.trans_le (by gcongr)).trans
        (ht_eq ▸ concave_lintegral_Ioc_of_antitoneOn hh_anti ha_nonneg hδ_pos hθ0 hθ1)

end ConcavePrefixDomination

section Witnesses

/-- Lebesgue measure on `ℝ` is resonant. -/
theorem isResonant_volume_real : IsResonant (volume : Measure ℝ) := inferInstance

/-- Non-vacuity benchmark on `ℝ`: Lebesgue measure is a nonzero atomless resonant measure. -/
theorem exists_isResonant_and_isAtomless_and_ne_zero_real :
    ∃ μ : Measure ℝ, IsResonant μ ∧ IsAtomless μ ∧ μ ≠ 0 :=
  ⟨volume, inferInstance, inferInstance, Measure.measure_univ_ne_zero.mp (by simp)⟩

/-- Counting measure on the two-point space `Fin 2` is resonant. -/
theorem isResonant_count_fin_two : IsResonant (Measure.count : Measure (Fin 2)) := inferInstance

/-- Counting measure on `ℕ` is resonant. -/
theorem isResonant_count_nat : IsResonant (Measure.count : Measure ℕ) := inferInstance

/-- Non-atomless positive benchmark: counting measure on `ℕ` is resonant yet not atomless. -/
theorem exists_isResonant_and_not_isAtomless_nat :
    ∃ μ : Measure ℕ, IsResonant μ ∧ ¬ IsAtomless μ :=
  ⟨Measure.count, inferInstance, fun _ ↦ one_ne_zero <|
    (Measure.count_singleton 0).symm.trans <|
      IsAtomless.measure_singleton_eq_zero (measurableSet_singleton 0)⟩

/-- Mixed atomic–atomless negative benchmark: `δ_0 + Leb|_{[0, 1]}` on `ℝ` is not resonant. -/
theorem not_isResonant_dirac_add_volume_restrict_Icc :
    ¬ IsResonant (Measure.dirac (0 : ℝ) + volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := Measure.dirac (0 : ℝ) + volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : IsFiniteMeasure μ := inferInstance
  intro hres
  rcases (isResonant_iff_isAtomless_or_isPurelyAtomic (μ := μ)).mp hres with ha | ⟨hpa, _⟩
  · exact IsAtomless.not_isAtom (isAtom_singleton_of_pos (μ := μ) (x := 0) (by simp [μ]))
  · obtain ⟨B, hBIoo, hBatom⟩ := hpa.exists_isAtom_subset (A := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (by simp [μ, Measure.dirac_apply' _ measurableSet_Ioo,
            Measure.restrict_apply measurableSet_Ioo, Ioo_subset_Icc_self, Real.volume_Ioo])
    rcases hBatom with ⟨hBm, hBpos, hBsub⟩
    have hμ_sub : ∀ C, MeasurableSet C → C ⊆ Ioo (0 : ℝ) 1 → μ C = volume C :=
      fun C hCm hCI ↦ by
        simp [μ, Measure.dirac_apply' _ hCm, show (0 : ℝ) ∉ C from fun h0 ↦ (hCI h0).1.ne' rfl,
          Measure.restrict_apply hCm, inter_eq_left.mpr (hCI.trans Ioo_subset_Icc_self)]
    exact IsAtomless.not_isAtom ⟨hBm, (hμ_sub B hBm hBIoo) ▸ hBpos, fun C hCB hCm ↦ by
      simpa [hμ_sub C hCm (hCB.trans hBIoo), hμ_sub B hBm hBIoo] using hBsub C hCB hCm⟩

/-- There exists a finite Borel measure on `ℝ` that is not resonant. -/
theorem exists_finiteMeasure_not_isResonant_real :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ IsResonant μ := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact ⟨_, inferInstance, not_isResonant_dirac_add_volume_restrict_Icc⟩

/-- Purely atomic unequal-mass negative benchmark: `δ_0 + 2 δ_1` on `Fin 2` is not resonant. -/
theorem not_isResonant_dirac_zero_add_two_smul_dirac_one :
    ¬ IsResonant (Measure.dirac (0 : Fin 2) + (2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := by
  let μ : Measure (Fin 2) := Measure.dirac 0 + (2 : ℝ≥0∞) • Measure.dirac 1
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  intro hres
  have h0 : μ.IsAtom {0} := isAtom_singleton_of_pos (by simp [μ])
  have h1 : μ.IsAtom {1} := isAtom_singleton_of_pos (by simp [μ])
  rcases (isResonant_iff_isAtomless_or_isPurelyAtomic (μ := μ)).mp hres with _ | ⟨_, c, _, _, hc⟩
  · exact IsAtomless.not_isAtom h0
  · exact (by norm_num : (1 : ℝ≥0∞) ≠ 2)
      (by simpa [μ] using (hc {0} h0).trans (hc {1} h1).symm)

/-- Purely atomic sharpness witness on `Fin 2`: `δ_0 + 2 δ_1` is purely atomic yet not resonant. -/
theorem exists_isPurelyAtomic_and_not_isResonant_fin_two :
    ∃ μ : Measure (Fin 2), IsPurelyAtomic μ ∧ ¬ IsResonant μ := by
  let μ : Measure (Fin 2) := Measure.dirac 0 + (2 : ℝ≥0∞) • Measure.dirac 1
  refine ⟨μ, ⟨fun A _ hpos ↦ ?_⟩, not_isResonant_dirac_zero_add_two_smul_dirac_one⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr fun (h0 : A = ∅) ↦
    hpos.ne' (by rw [h0, measure_empty])
  exact ⟨{x}, singleton_subset_iff.mpr hx, isAtom_singleton_of_pos (by fin_cases x <;> simp [μ])⟩

end Witnesses

end MeasureTheory
