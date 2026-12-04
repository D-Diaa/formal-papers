/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Sobolev Reflection, Bi-Lipschitz Transport, and Epigraph Extension

This module develops the flat-model building blocks for the fractional Sobolev extension theorem
`W^{s,p}(Ω) → W^{s,p}(E)` (`1 ≤ p < ∞`, `0 < s < 1`) of Di Nezza--Palatucci--Valdinoci
(2012, §5):

1. **Radial and `L^p` energy helpers**: finiteness of the near-field and far-field radial Gagliardo
   kernels on finite-dimensional real inner product spaces and `L^p`-norm finiteness conversions.
2. **Half-space reflection (`FractionalSobolev.halfSpaceReflect`)**: even reflection across
   `{0} × E` extends any function on `normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)` to
   `WithLp 2 (ℝ × E)`, doubling the `L^p` energy and multiplying `gagliardoEnergy` by at most `4`.
3. **Bi-Lipschitz transport and Lipschitz epigraph extension (`FractionalSobolev.epigraphExtend`)**:
   measure-preserving bi-Lipschitz homeomorphisms transport `gagliardoEnergy` with explicit
   Lipschitz power control; composing with `TauCeti.graphFlattening` yields a linear extension
   operator from `normalEpigraph ⟨φ, hφ⟩` to `WithLp 2 (ℝ × E)` for any `K`-Lipschitz
   `φ : E → ℝ`.

## Main declarations

* `FractionalSobolev.setLIntegral_closedBall_enorm_rpow_lt_top`,
  `FractionalSobolev.setLIntegral_compl_closedBall_enorm_rpow_lt_top`,
  `FractionalSobolev.lintegral_enorm_rpow_ne_top_of_memLp`,
  `FractionalSobolev.memLp_of_lintegral_enorm_rpow_lt_top`
* `FractionalSobolev.halfSpaceReflect`, `FractionalSobolev.halfSpaceReflect_apply`,
  `FractionalSobolev.halfSpaceReflect_eqOn`, `FractionalSobolev.aemeasurable_halfSpaceReflect`,
  `FractionalSobolev.lintegral_enorm_halfSpaceReflect_rpow`,
  `FractionalSobolev.memLp_halfSpaceReflect`,
  `FractionalSobolev.gagliardoEnergy_halfSpaceReflect_le`,
  `FractionalSobolev.memWsp_halfSpaceReflect`
* `FractionalSobolev.lintegral_enorm_comp_measurePreserving`,
  `FractionalSobolev.gagliardoEnergy_comp_measurePreserving_le`,
  `FractionalSobolev.memWsp_comp_measurePreserving`
* `FractionalSobolev.epigraphExtend`, `FractionalSobolev.epigraphExtend_apply`,
  `FractionalSobolev.epigraphExtend_eqOn`,
  `FractionalSobolev.lintegral_enorm_epigraphExtend_rpow`,
  `FractionalSobolev.gagliardoEnergy_epigraphExtend_le`,
  `FractionalSobolev.memWsp_epigraphExtend`
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Radial Kernel and `L^p` Energy Helpers -/

section Helpers

/-- Finiteness of the near-field radial kernel `∫_{‖h‖ ≤ R} ‖h‖^{p - (dim E + p s)} dh`
for `0 < p`, `s < 1`, and `0 ≤ R`. -/
theorem setLIntegral_closedBall_enorm_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p s R : ℝ} (hp : 0 < p) (hs : s < 1) (hR : 0 ≤ R) :
    ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume < ⊤ := by
  have hexp : -(Module.finrank ℝ E : ℝ) < p - ((Module.finrank ℝ E : ℝ) + p * s) := by nlinarith
  have h0 := setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume) hexp hR 0
  have heq : ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume =
      ∫⁻ h in closedBall (0 : E) R,
        ‖(0 : E) - h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume :=
    lintegral_congr fun h ↦ by simp [zero_sub]
  rw [heq, h0]
  exact ENNReal.ofReal_lt_top

/-- Finiteness of the far-field radial kernel `∫_{‖h‖ > R} ‖h‖^{-(dim E + α)} dh`
for `[Nontrivial E]`, `0 < α`, and `0 < R`. -/
theorem setLIntegral_compl_closedBall_enorm_rpow_lt_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α)))
      (closedBall (0 : E) R)ᶜ (volume : Measure E) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hR).mpr (by linarith)
  have hlt : ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_congr_ae ?_).trans_lt hlt
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
  have hh0 : 0 < ‖h‖ := hR.trans (by simpa [mem_closedBall_zero_iff] using hh)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0]

/-- `MemLp f (ENNReal.ofReal p) μ` (`0 < p`) implies `∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ⊤`. -/
theorem lintegral_enorm_rpow_ne_top_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ p ∂μ ≠ ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hv := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hv
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hv
  exact lt_irrefl ⊤ hv

/-- Constructing `MemLp f (ENNReal.ofReal p) μ` (`0 < p`) from `AEStronglyMeasurable` and finite
`L^p` energy. -/
theorem memLp_of_lintegral_enorm_rpow_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hm : AEStronglyMeasurable f μ)
    (hlt : ∫⁻ x : α, ‖f x‖ₑ ^ p ∂μ < ⊤) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [MeasureTheory.memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le hlt.ne

private theorem volume_setOf_fst_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure (WithLp 2 (ℝ × E))) {x | x.fst = 0} = 0 := by
  let ν : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have hν : ν ≠ 0 := by
    intro h
    have h0 := congrArg WithLp.fst h
    simp [ν] at h0
  have hset : {x : WithLp 2 (ℝ × E) | x.fst = 0} = {y : WithLp 2 (ℝ × E) | ⟪y, ν⟫_ℝ = 0} := by
    ext x
    simp [ν, WithLp.prod_inner_apply]
  rw [hset]
  exact Measure.addHaar_setOf_inner_eq volume hν 0

end Helpers

/-! ### 2. Half-Space Reflection Extension -/

section HalfSpaceReflection

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Even reflection across `{0} × E`: extends `u : WithLp 2 (ℝ × E) → ℝ` from
`normalHalfSpace 0 = {x | 0 < x.fst}` to all of `WithLp 2 (ℝ × E)` as a linear map. -/
@[expose] def halfSpaceReflect : (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) where
  toFun u x := if 0 < x.fst then u x else u (normalReflection E 0 x)
  map_add' u v := by ext x; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c u := by ext x; simp only [Pi.smul_apply]; split_ifs <;> rfl

/-- Pointwise evaluation of `FractionalSobolev.halfSpaceReflect`. -/
@[simp]
theorem halfSpaceReflect_apply (u : WithLp 2 (ℝ × E) → ℝ) (x : WithLp 2 (ℝ × E)) :
    halfSpaceReflect u x = if 0 < x.fst then u x else u (normalReflection E 0 x) := rfl

/-- On the positive half-space `normalHalfSpace 0`, `halfSpaceReflect u` agrees pointwise with `u`.
-/
theorem halfSpaceReflect_eqOn (u : WithLp 2 (ℝ × E) → ℝ) :
    EqOn (halfSpaceReflect u) u (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  intro x hx
  have hx' : 0 < x.fst := (mem_normalHalfSpace 0 x).mp hx
  simp only [halfSpaceReflect_apply, hx', ↓reduceIte]

private theorem norm_sub_normalReflection_le {x y : WithLp 2 (ℝ × E)}
    (hx : 0 < x.fst) (hy : y.fst < 0) :
    ‖x - normalReflection E 0 y‖ ≤ ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, normalReflection_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, mul_zero, zero_sub, sub_neg_eq_add, Real.norm_eq_abs, sq_abs]
  nlinarith

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_negHalfSpace :
    MeasurableSet {x : WithLp 2 (ℝ × E) | x.fst < 0} :=
  (isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E).fst continuous_const).measurableSet

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem disjoint_normalHalfSpace_negHalfSpace :
    Disjoint (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
      {x : WithLp 2 (ℝ × E) | x.fst < 0} :=
  Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
    have h1' : 0 < x.fst := (mem_normalHalfSpace 0 x).mp h1
    have h2' : x.fst < 0 := h2
    linarith

private theorem volume_compl_halfSpaces_eq_zero :
    (volume : Measure (WithLp 2 (ℝ × E)))
      ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∪
        {x : WithLp 2 (ℝ × E) | x.fst < 0})ᶜ = 0 := by
  have hunion : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∪
      {x : WithLp 2 (ℝ × E) | x.fst < 0} = {x : WithLp 2 (ℝ × E) | x.fst = 0}ᶜ := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, mem_normalHalfSpace, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    change 0 < x.fst ∨ x.fst < 0 ↔ x.fst ≠ 0
    rw [ne_iff_lt_or_gt, or_comm]
  rw [hunion, compl_compl]
  exact volume_setOf_fst_eq_zero

private theorem measurePreserving_normalReflection_halfSpaces :
    MeasurePreserving (normalReflection E 0)
      (volume.restrict {x : WithLp 2 (ℝ × E) | x.fst < 0})
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  have hpre : (normalReflection E 0) ⁻¹'
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      {x : WithLp 2 (ℝ × E) | x.fst < 0} := by
    ext x; exact normalReflection_mem_normalHalfSpace_iff 0 x
  rw [← hpre]
  exact (measurePreserving_normalReflection 0).restrict_preimage_emb
    (normalReflection E 0).toHomeomorph.measurableEmbedding _

/-- On `normalHalfSpace 0`, even reflection preserves a.e. measurability. -/
theorem aemeasurable_halfSpaceReflect {u : WithLp 2 (ℝ × E) → ℝ}
    (hu : AEMeasurable u (volume.restrict (normalHalfSpace (E := E) 0 : Set _))) :
    AEMeasurable (halfSpaceReflect u) volume := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Hneg : Set (WithLp 2 (ℝ × E)) := {x : WithLp 2 (ℝ × E) | x.fst < 0}
  have h1 : AEMeasurable (H.indicator u) volume :=
    (aemeasurable_indicator_iff (normalHalfSpace (E := E) 0).isOpen.measurableSet).mpr hu
  have h2 : AEMeasurable (fun x ↦ H.indicator u (normalReflection E 0 x)) volume :=
    h1.comp_quasiMeasurePreserving (measurePreserving_normalReflection 0).quasiMeasurePreserving
  have hsum : AEMeasurable (fun x ↦ H.indicator u x +
      Hneg.indicator (fun z ↦ H.indicator u (normalReflection E 0 z)) x) volume :=
    h1.add ((aemeasurable_indicator_iff measurableSet_negHalfSpace).mpr h2.restrict)
  refine hsum.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_setOf_fst_eq_zero (E := E))]
    with x hx0
  change x.fst ≠ 0 at hx0
  rw [halfSpaceReflect_apply]
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hnotH : x ∉ H := fun hx ↦ not_lt.mpr hlt.le ((mem_normalHalfSpace 0 x).mp hx)
    have hmemHneg : x ∈ Hneg := hlt
    have hrefl : normalReflection E 0 x ∈ H :=
      (normalReflection_mem_normalHalfSpace_iff 0 x).mpr hlt
    simp only [not_lt.mpr hlt.le, ↓reduceIte]
    rw [indicator_of_notMem hnotH, indicator_of_mem hmemHneg, indicator_of_mem hrefl, zero_add]
  · have hmemH : x ∈ H := (mem_normalHalfSpace 0 x).mpr hgt
    have hnotHneg : x ∉ Hneg := not_lt.mpr hgt.le
    simp only [hgt, ↓reduceIte]
    rw [indicator_of_mem hmemH, indicator_of_notMem hnotHneg, add_zero]

/-- Even reflection doubles the `L^p` energy on `normalHalfSpace 0`. -/
theorem lintegral_enorm_halfSpaceReflect_rpow (p : ℝ) (u : WithLp 2 (ℝ × E) → ℝ) :
    ∫⁻ x : WithLp 2 (ℝ × E), ‖halfSpaceReflect u x‖ₑ ^ p ∂volume =
      2 * ∫⁻ x in (normalHalfSpace (E := E) 0 : Set _), ‖u x‖ₑ ^ p ∂volume := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Hneg : Set (WithLp 2 (ℝ × E)) := {x : WithLp 2 (ℝ × E) | x.fst < 0}
  have hH_m : MeasurableSet H := (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hHneg_m : MeasurableSet Hneg := measurableSet_negHalfSpace
  have hsplit := lintegral_add_compl (μ := (volume : Measure (WithLp 2 (ℝ × E))))
    (fun x ↦ ‖halfSpaceReflect u x‖ₑ ^ p) (hH_m.union hHneg_m)
  have hzero : ∫⁻ x in (H ∪ Hneg)ᶜ, ‖halfSpaceReflect u x‖ₑ ^ p ∂volume = 0 := by
    rw [setLIntegral_measure_zero _ _ volume_compl_halfSpaces_eq_zero]
  rw [hzero, add_zero, lintegral_union hHneg_m disjoint_normalHalfSpace_negHalfSpace] at hsplit
  have hpos : ∫⁻ x in H, ‖halfSpaceReflect u x‖ₑ ^ p ∂volume = ∫⁻ x in H, ‖u x‖ₑ ^ p ∂volume :=
    setLIntegral_congr_fun hH_m fun x hx ↦ by rw [halfSpaceReflect_eqOn u hx]
  have hneg : ∫⁻ x in Hneg, ‖halfSpaceReflect u x‖ₑ ^ p ∂volume =
      ∫⁻ x in H, ‖u x‖ₑ ^ p ∂volume := by
    have hleft : ∫⁻ x in Hneg, ‖halfSpaceReflect u x‖ₑ ^ p ∂volume =
        ∫⁻ x in Hneg, ‖u (normalReflection E 0 x)‖ₑ ^ p ∂volume :=
      setLIntegral_congr_fun hHneg_m fun x (hx : x.fst < 0) ↦ by
        simp [halfSpaceReflect_apply, not_lt.mpr hx.le]
    rw [hleft]
    exact (measurePreserving_normalReflection_halfSpaces (E := E)).lintegral_comp_emb
      (normalReflection E 0).toHomeomorph.measurableEmbedding (fun x ↦ ‖u x‖ₑ ^ p)
  rw [← hsplit, hpos, hneg, two_mul]

/-- Even reflection preserves `MemLp` from `normalHalfSpace 0` to `WithLp 2 (ℝ × E)`. -/
theorem memLp_halfSpaceReflect {p : ℝ} (hp : 0 < p) {u : WithLp 2 (ℝ × E) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (normalHalfSpace (E := E) 0 : Set _))) :
    MemLp (halfSpaceReflect u) (ENNReal.ofReal p) volume := by
  refine memLp_of_lintegral_enorm_rpow_lt_top hp
    (aemeasurable_halfSpaceReflect hu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  rw [lintegral_enorm_halfSpaceReflect_rpow]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (lintegral_enorm_rpow_ne_top_of_memLp hp hu).lt_top

private theorem halfSpaceReflect_congr_ae {u v : WithLp 2 (ℝ × E) → ℝ}
    (h : u =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set _)] v) :
    halfSpaceReflect u =ᵐ[volume] halfSpaceReflect v := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  have hH_m : MeasurableSet H := (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hind : H.indicator u =ᵐ[volume] H.indicator v :=
    (ae_eq_restrict_iff_indicator_ae_eq hH_m).mp h
  have href : (fun x ↦ H.indicator u (normalReflection E 0 x)) =ᵐ[volume]
      fun x ↦ H.indicator v (normalReflection E 0 x) :=
    (measurePreserving_normalReflection 0).quasiMeasurePreserving.ae_eq_comp hind
  filter_upwards [hind, href, measure_eq_zero_iff_ae_notMem.1 (volume_setOf_fst_eq_zero (E := E))]
    with x h1 h2 hx0
  change x.fst ≠ 0 at hx0
  rw [halfSpaceReflect_apply, halfSpaceReflect_apply]
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hr : normalReflection E 0 x ∈ H :=
      (normalReflection_mem_normalHalfSpace_iff 0 x).mpr hlt
    simp only [not_lt.mpr hlt.le, ↓reduceIte]
    simpa only [indicator_of_mem hr] using h2
  · have hm : x ∈ H := (mem_normalHalfSpace 0 x).mpr hgt
    simp only [hgt, ↓reduceIte]
    simpa only [indicator_of_mem hm] using h1

/-- **Half-space reflection Gagliardo energy bound**: for `0 ≤ (dim E + 1) + p * s` and
a.e. measurable `u` on `normalHalfSpace 0`,
`gagliardoEnergy p s univ (halfSpaceReflect u) ≤ 4 * gagliardoEnergy p s (normalHalfSpace 0) u`. -/
theorem gagliardoEnergy_halfSpaceReflect_le {p s : ℝ}
    (hexp : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)
    {u : WithLp 2 (ℝ × E) → ℝ}
    (hu : AEMeasurable u (volume.restrict (normalHalfSpace (E := E) 0 : Set _))) :
    gagliardoEnergy p s Set.univ (halfSpaceReflect u) ≤
      4 * gagliardoEnergy p s (normalHalfSpace (E := E) 0 : Set _) u := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Hneg : Set (WithLp 2 (ℝ × E)) := {x : WithLp 2 (ℝ × E) | x.fst < 0}
  have hH_m : MeasurableSet H := (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hHneg_m : MeasurableSet Hneg := measurableSet_negHalfSpace
  have hu_eq : u =ᵐ[volume.restrict H] hu.mk u := hu.ae_eq_mk
  have href_eq : halfSpaceReflect u =ᵐ[volume.restrict Set.univ]
      halfSpaceReflect (hu.mk u) := by
    rw [Measure.restrict_univ]; exact halfSpaceReflect_congr_ae hu_eq
  rw [gagliardoEnergy_congr_ae href_eq, gagliardoEnergy_congr_ae hu_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have h_refl_m : Measurable (halfSpaceReflect u') := by
    have hlt_m : MeasurableSet {x : WithLp 2 (ℝ × E) | 0 < x.fst} :=
      (isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E).fst).measurableSet
    exact Measurable.ite hlt_m hu'_m
      (hu'_m.comp (normalReflection E 0).continuous.measurable)
  let K : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) → ℝ≥0∞ := fun x y ↦
    ‖halfSpaceReflect u' x - halfSpaceReflect u' y‖ₑ ^ p /
      ‖x - y‖ₑ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)
  have hKm : Measurable (Function.uncurry K) :=
    ((((h_refl_m.comp measurable_fst).sub (h_refl_m.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hsplit_set : ∀ (g : WithLp 2 (ℝ × E) → ℝ≥0∞),
      ∫⁻ x, g x ∂volume = (∫⁻ x in H, g x ∂volume) + ∫⁻ x in Hneg, g x ∂volume := fun g ↦ by
    have hs := lintegral_add_compl (μ := (volume : Measure (WithLp 2 (ℝ × E)))) g
      (hH_m.union hHneg_m)
    rw [setLIntegral_measure_zero _ _ volume_compl_halfSpaces_eq_zero, add_zero,
      lintegral_union hHneg_m disjoint_normalHalfSpace_negHalfSpace] at hs
    exact hs.symm
  have hmp : MeasurePreserving (normalReflection E 0)
      (volume.restrict Hneg) (volume.restrict H) :=
    measurePreserving_normalReflection_halfSpaces
  have hemb := (normalReflection E 0).toHomeomorph.measurableEmbedding
  have hHH : (∫⁻ x in H, ∫⁻ y in H, K x y ∂volume ∂volume) = gagliardoEnergy p s H u' := by
    rw [gagliardoEnergy_def]
    refine setLIntegral_congr_fun hH_m fun x hx ↦ setLIntegral_congr_fun hH_m fun y hy ↦ ?_
    simp only [K, halfSpaceReflect_eqOn u' hx, halfSpaceReflect_eqOn u' hy]
  have hHN : (∫⁻ x in H, ∫⁻ y in Hneg, K x y ∂volume ∂volume) ≤ gagliardoEnergy p s H u' := by
    rw [gagliardoEnergy_def]
    refine setLIntegral_mono_ae' hH_m (.of_forall fun x hx ↦ ?_)
    have hx' : 0 < x.fst := (mem_normalHalfSpace 0 x).mp hx
    have hinner : ∫⁻ y in Hneg, K x y ∂volume ≤
        ∫⁻ y in Hneg,
          ‖u' x - u' (normalReflection E 0 y)‖ₑ ^ p /
            ‖x - normalReflection E 0 y‖ₑ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) ∂volume := by
      refine setLIntegral_mono_ae' hHneg_m (.of_forall fun y (hy : y.fst < 0) ↦ ?_)
      simp only [K, halfSpaceReflect_apply, hx', ↓reduceIte, not_lt.mpr hy.le]
      refine ENNReal.div_le_div_left (ENNReal.rpow_le_rpow ?_ hexp) _
      simpa only [← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (norm_sub_normalReflection_le hx' hy)
    exact hinner.trans_eq (hmp.lintegral_comp_emb hemb (fun y ↦
      ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)))
  have hNH : (∫⁻ x in Hneg, ∫⁻ y in H, K x y ∂volume ∂volume) ≤ gagliardoEnergy p s H u' := by
    rw [gagliardoEnergy_def]
    have hinner : ∫⁻ x in Hneg, ∫⁻ y in H, K x y ∂volume ∂volume ≤
        ∫⁻ x in Hneg, ∫⁻ y in H,
          ‖u' (normalReflection E 0 x) - u' y‖ₑ ^ p /
            ‖normalReflection E 0 x - y‖ₑ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) ∂volume ∂volume := by
      refine setLIntegral_mono_ae' hHneg_m (.of_forall fun x (hx : x.fst < 0) ↦
        setLIntegral_mono_ae' hH_m (.of_forall fun y hy ↦ ?_))
      have hy' : 0 < y.fst := (mem_normalHalfSpace 0 y).mp hy
      simp only [K, halfSpaceReflect_apply, not_lt.mpr hx.le, ↓reduceIte, hy']
      refine ENNReal.div_le_div_left (ENNReal.rpow_le_rpow ?_ hexp) _
      rw [eNorm_sub_rev (normalReflection E 0 x) y, eNorm_sub_rev x y]
      simpa only [← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (norm_sub_normalReflection_le hy' hx)
    exact hinner.trans_eq (hmp.lintegral_comp_emb hemb (fun x ↦
      ∫⁻ y in H, ‖u' x - u' y‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) ∂volume))
  have hNN : (∫⁻ x in Hneg, ∫⁻ y in Hneg, K x y ∂volume ∂volume) = gagliardoEnergy p s H u' := by
    have h1 : (∫⁻ x in Hneg, ∫⁻ y in Hneg, K x y ∂volume ∂volume) =
        ∫⁻ x in Hneg, ∫⁻ y in H,
          ‖u' (normalReflection E 0 x) - u' y‖ₑ ^ p /
            ‖normalReflection E 0 x - y‖ₑ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) ∂volume ∂volume := by
      refine setLIntegral_congr_fun hHneg_m fun x (hx : x.fst < 0) ↦ ?_
      have hcongr : ∫⁻ y in Hneg, K x y ∂volume =
          ∫⁻ y in Hneg,
            ‖u' (normalReflection E 0 x) - u' (normalReflection E 0 y)‖ₑ ^ p /
              ‖normalReflection E 0 x - normalReflection E 0 y‖ₑ ^
                ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) ∂volume := by
        refine setLIntegral_congr_fun hHneg_m fun y (hy : y.fst < 0) ↦ ?_
        simp only [K, halfSpaceReflect_apply, not_lt.mpr hx.le, not_lt.mpr hy.le, ↓reduceIte]
        congr 2
        simpa [eDist_eq_eNorm_sub] using ((normalReflection E 0).isometry.edist_eq x y).symm
      rw [hcongr]
      exact hmp.lintegral_comp_emb hemb (fun y ↦
        ‖u' (normalReflection E 0 x) - u' y‖ₑ ^ p /
          ‖normalReflection E 0 x - y‖ₑ ^
            ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s))
    rw [h1, gagliardoEnergy_def]
    exact hmp.lintegral_comp_emb hemb (fun x ↦
      ∫⁻ y in H, ‖u' x - u' y‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) ∂volume)
  have hm_H : Measurable fun x ↦ ∫⁻ y in H, K x y ∂volume :=
    hKm.lintegral_prod_right' (ν := volume.restrict H)
  have hsplit_inner : ∀ A : Set (WithLp 2 (ℝ × E)),
      (∫⁻ x in A, ∫⁻ y, K x y ∂volume ∂volume) =
        (∫⁻ x in A, ∫⁻ y in H, K x y ∂volume ∂volume) +
          ∫⁻ x in A, ∫⁻ y in Hneg, K x y ∂volume ∂volume := fun A ↦ by
    have hadd : (fun x ↦ ∫⁻ y, K x y ∂volume) =
        fun x ↦ (∫⁻ y in H, K x y ∂volume) + ∫⁻ y in Hneg, K x y ∂volume :=
      funext fun x ↦ hsplit_set (K x)
    rw [hadd, lintegral_add_left hm_H]
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  change ∫⁻ x, ∫⁻ y, K x y ∂volume ∂volume ≤ 4 * gagliardoEnergy p s H u'
  rw [hsplit_set (fun x ↦ ∫⁻ y, K x y ∂volume), hsplit_inner H, hsplit_inner Hneg]
  calc (∫⁻ x in H, ∫⁻ y in H, K x y ∂volume ∂volume) +
        (∫⁻ x in H, ∫⁻ y in Hneg, K x y ∂volume ∂volume) +
        ((∫⁻ x in Hneg, ∫⁻ y in H, K x y ∂volume ∂volume) +
          ∫⁻ x in Hneg, ∫⁻ y in Hneg, K x y ∂volume ∂volume)
      ≤ gagliardoEnergy p s H u' + gagliardoEnergy p s H u' +
          (gagliardoEnergy p s H u' + gagliardoEnergy p s H u') :=
        add_le_add (add_le_add hHH.le hHN) (add_le_add hNH hNN.le)
    _ = 4 * gagliardoEnergy p s H u' := by ring

/-- Half-space reflection maps `W^{s,p}(normalHalfSpace 0)` into `W^{s,p}(WithLp 2 (ℝ × E))`
for `0 < p` and `0 < s`. -/
theorem memWsp_halfSpaceReflect {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    {u : WithLp 2 (ℝ × E) → ℝ}
    (hu : MemWsp p s (normalHalfSpace (E := E) 0 : Set _) u) :
    MemWsp p s Set.univ (halfSpaceReflect u) := by
  refine (memWsp_iff ..).mpr
    ⟨by rw [Measure.restrict_univ]; exact memLp_halfSpaceReflect hp hu.memLp, ?_⟩
  have hexp : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s := by positivity
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_lt_top.ne hu.gagliardoEnergy_ne_top)
    (gagliardoEnergy_halfSpaceReflect_le hexp hu.memLp.aestronglyMeasurable.aemeasurable)

end HalfSpaceReflection

/-! ### 3. Bi-Lipschitz Measure-Preserving Transport and Epigraph Extension -/

section BiLipschitzAndEpigraph

section Transport

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- A measure-preserving homeomorphism preserves `L^p` energy under precomposition. -/
theorem lintegral_enorm_comp_measurePreserving {Φ : E₁ ≃ₜ E₂}
    (hmp : MeasurePreserving Φ volume volume) {S : Set E₁} (hS : MeasurableSet S)
    (p : ℝ) (u : E₁ → ℝ) :
    ∫⁻ y in Φ '' S, ‖u (Φ.symm y)‖ₑ ^ p ∂volume = ∫⁻ x in S, ‖u x‖ₑ ^ p ∂volume := by
  have hpre : Φ ⁻¹' (Φ '' S) = S := Φ.preimage_image S
  have hmpS : MeasurePreserving Φ (volume.restrict S) (volume.restrict (Φ '' S)) := by
    have h := hmp.restrict_preimage_emb Φ.toMeasurableEquiv.measurableEmbedding (Φ '' S)
    rwa [hpre] at h
  rw [← hmpS.lintegral_comp_emb Φ.toMeasurableEquiv.measurableEmbedding]
  exact setLIntegral_congr_fun hS fun x _ ↦ by simp

/-- **Bi-Lipschitz transport of `gagliardoEnergy`**: if `Φ : E₁ ≃ₜ E₂` preserves Lebesgue measure,
`Φ.symm` is `K₂`-Lipschitz, `dim E₁ = dim E₂`, `0 < p`, and `0 ≤ dim E₁ + p * s`, then
`gagliardoEnergy p s (Φ '' S) (u ∘ Φ.symm) ≤ K₂ ^ (dim E₁ + p * s) * gagliardoEnergy p s S u`. -/
theorem gagliardoEnergy_comp_measurePreserving_le {Φ : E₁ ≃ₜ E₂}
    (hmp : MeasurePreserving Φ volume volume) (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    {K₂ : ℝ≥0} (hlip : LipschitzWith K₂ Φ.symm) {p s : ℝ} (hp : 0 < p)
    (hexp : 0 ≤ (Module.finrank ℝ E₁ : ℝ) + p * s) {S : Set E₁} (hS : MeasurableSet S)
    (u : E₁ → ℝ) :
    gagliardoEnergy p s (Φ '' S) (u ∘ Φ.symm) ≤
      (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) * gagliardoEnergy p s S u := by
  have hpre : Φ ⁻¹' (Φ '' S) = S := Φ.preimage_image S
  have hmpS : MeasurePreserving Φ (volume.restrict S) (volume.restrict (Φ '' S)) := by
    have h := hmp.restrict_preimage_emb Φ.toMeasurableEquiv.measurableEmbedding (Φ '' S)
    rwa [hpre] at h
  have hemb := Φ.toMeasurableEquiv.measurableEmbedding
  have hKtop : (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp ENNReal.coe_ne_top
  rw [gagliardoEnergy_def, gagliardoEnergy_def, ← hdim, ← lintegral_const_mul' _ _ hKtop,
    ← hmpS.lintegral_comp_emb hemb]
  refine setLIntegral_mono_ae' hS (.of_forall fun x _ ↦ ?_)
  rw [← hmpS.lintegral_comp_emb hemb, ← lintegral_const_mul' _ _ hKtop]
  refine setLIntegral_mono_ae' hS (.of_forall fun y _ ↦ ?_)
  simp only [Function.comp_apply, Φ.symm_apply_apply]
  rcases eq_or_ne (Φ x) (Φ y) with hxy | hxy
  · have hxy' : x = y := Φ.injective hxy
    subst hxy'
    simp [ENNReal.zero_rpow_of_pos hp]
  · have hdist : ‖x - y‖ₑ ≤ K₂ * ‖Φ x - Φ y‖ₑ := by
      simpa [eDist_eq_eNorm_sub, Φ.symm_apply_apply] using hlip.edist_le_mul (Φ x) (Φ y)
    have hpow : ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≤
        (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
          ‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) :=
      (ENNReal.rpow_le_rpow hdist hexp).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hexp)
    have hdiv : (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ ≤
        (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
          (‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ := by
      have ha0 : ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≠ 0 := by
        rcases hexp.eq_or_lt with h0 | hpos
        · simp [h0]
        · exact (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr fun h ↦ hxy (by rw [h])))
            eNorm_lt_top.ne).ne'
      have ha_top : ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hexp eNorm_lt_top.ne
      have hb0 : ‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≠ 0 := by
        rcases hexp.eq_or_lt with h0 | hpos
        · simp [h0]
        · exact (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr hxy)) eNorm_lt_top.ne).ne'
      have hb_top : ‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hexp eNorm_lt_top.ne
      have hba : (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ *
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) ≤
          (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) := by
        calc (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ *
              ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s)
            ≤ (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ *
                ((K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
                  ‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s)) := by gcongr
          _ = (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) := by
              rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hb0 hb_top, mul_one]
      calc (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹
          = (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ *
              (‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
                (‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹) := by
            rw [ENNReal.mul_inv_cancel ha0 ha_top, mul_one]
        _ = (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ *
              ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
              (‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ := by ring
        _ ≤ (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
              (‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ := by gcongr
    calc ‖u x - u y‖ₑ ^ p / ‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s)
        = ‖u x - u y‖ₑ ^ p * (‖Φ x - Φ y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ ‖u x - u y‖ₑ ^ p *
            ((K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
              (‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s))⁻¹) := by gcongr
      _ = (K₂ : ℝ≥0∞) ^ ((Module.finrank ℝ E₁ : ℝ) + p * s) *
            (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E₁ : ℝ) + p * s)) := by
          rw [div_eq_mul_inv]; ring

/-- Measure-preserving bi-Lipschitz maps transport `MemWsp` from `S` to `Φ '' S`. -/
theorem memWsp_comp_measurePreserving {Φ : E₁ ≃ₜ E₂}
    (hmp : MeasurePreserving Φ volume volume) (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    {K₂ : ℝ≥0} (hlip : LipschitzWith K₂ Φ.symm) {p s : ℝ} (hp : 0 < p)
    (hexp : 0 ≤ (Module.finrank ℝ E₁ : ℝ) + p * s) {S : Set E₁} (hS : MeasurableSet S)
    {u : E₁ → ℝ} (hu : MemWsp p s S u) :
    MemWsp p s (Φ '' S) (u ∘ Φ.symm) := by
  have hpre : Φ.symm ⁻¹' S = Φ '' S := (Φ.image_eq_preimage_symm S).symm
  have hmp_symm : MeasurePreserving Φ.symm volume volume := hmp.symm Φ.toMeasurableEquiv
  have hmpS_symm : MeasurePreserving Φ.symm (volume.restrict (Φ '' S)) (volume.restrict S) := by
    have h := hmp_symm.restrict_preimage_emb Φ.symm.toMeasurableEquiv.measurableEmbedding S
    rwa [hpre] at h
  refine (memWsp_iff ..).mpr ⟨hu.memLp.comp_measurePreserving hmpS_symm, ?_⟩
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp ENNReal.coe_ne_top)
      hu.gagliardoEnergy_ne_top)
    (gagliardoEnergy_comp_measurePreserving_le hmp hdim hlip hp hexp hS u)

end Transport

section Epigraph

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear extension operator from the Lipschitz epigraph `normalEpigraph ⟨φ, hφ⟩` to all of
`WithLp 2 (ℝ × E)`, obtained by flattening `φ`, reflecting evenly across `{0} × E`, and
unflattening. -/
@[expose] def epigraphExtend (φ : E → ℝ) (hφ : Continuous φ) :
    (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) where
  toFun u x := halfSpaceReflect (fun z ↦ u ((graphFlattening φ hφ).symm z))
    (graphFlattening φ hφ x)
  map_add' u v := by
    ext x
    rw [show (fun z ↦ (u + v) ((graphFlattening φ hφ).symm z)) =
      (fun z ↦ u ((graphFlattening φ hφ).symm z)) +
        fun z ↦ v ((graphFlattening φ hφ).symm z) from rfl, map_add]
    rfl
  map_smul' c u := by
    ext x
    rw [show (fun z ↦ (c • u) ((graphFlattening φ hφ).symm z)) =
      c • fun z ↦ u ((graphFlattening φ hφ).symm z) from rfl, map_smul]
    rfl

/-- Pointwise evaluation of `TauCeti.epigraphExtend`. -/
@[simp]
theorem epigraphExtend_apply (φ : E → ℝ) (hφ : Continuous φ) (u : WithLp 2 (ℝ × E) → ℝ)
    (x : WithLp 2 (ℝ × E)) :
    epigraphExtend φ hφ u x =
      halfSpaceReflect (fun z ↦ u ((graphFlattening φ hφ).symm z)) (graphFlattening φ hφ x) := rfl

/-- On `normalEpigraph ⟨φ, hφ⟩`, `epigraphExtend φ hφ u` agrees pointwise with `u`. -/
theorem epigraphExtend_eqOn (φ : E → ℝ) (hφ : Continuous φ) (u : WithLp 2 (ℝ × E) → ℝ) :
    EqOn (epigraphExtend φ hφ u) u
      (normalEpigraph ⟨φ, hφ⟩ : Set (WithLp 2 (ℝ × E))) := by
  intro x hx
  have hmem : graphFlattening φ hφ x ∈
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    rw [coe_normalHalfSpace]
    change graphFlattening φ hφ x ∈ {z : WithLp 2 (ℝ × E) | 0 < z.fst}
    rw [← graphFlattening_image_lt φ hφ]
    exact ⟨x, (mem_normalEpigraph ⟨φ, hφ⟩ x).mp hx, rfl⟩
  rw [epigraphExtend_apply, halfSpaceReflect_eqOn _ hmem, Homeomorph.symm_apply_apply]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Epigraph extension doubles the `L^p` energy on `normalEpigraph ⟨φ, hφ⟩`. -/
theorem lintegral_enorm_epigraphExtend_rpow (φ : E → ℝ) (hφ : Continuous φ) (p : ℝ)
    (u : WithLp 2 (ℝ × E) → ℝ) :
    ∫⁻ x : WithLp 2 (ℝ × E), ‖epigraphExtend φ hφ u x‖ₑ ^ p ∂volume =
      2 * ∫⁻ x in (normalEpigraph ⟨φ, hφ⟩ : Set (WithLp 2 (ℝ × E))), ‖u x‖ₑ ^ p ∂volume := by
  let Φ := graphFlattening φ hφ
  have hmp : MeasurePreserving Φ volume volume := measurePreserving_graphFlattening φ hφ
  have him : Φ '' (normalEpigraph ⟨φ, hφ⟩ : Set _) =
      (normalHalfSpace (E := E) 0 : Set _) := by
    rw [coe_normalEpigraph, coe_normalHalfSpace]; exact graphFlattening_image_lt φ hφ
  calc ∫⁻ x, ‖epigraphExtend φ hφ u x‖ₑ ^ p ∂volume
      = ∫⁻ x, ‖halfSpaceReflect (fun w ↦ u (Φ.symm w)) (Φ x)‖ₑ ^ p ∂volume := rfl
    _ = ∫⁻ z, ‖halfSpaceReflect (fun w ↦ u (Φ.symm w)) z‖ₑ ^ p ∂volume :=
        hmp.lintegral_comp_emb Φ.toMeasurableEquiv.measurableEmbedding
          (fun z ↦ ‖halfSpaceReflect (fun w ↦ u (Φ.symm w)) z‖ₑ ^ p)
    _ = 2 * ∫⁻ z in (normalHalfSpace (E := E) 0 : Set _), ‖u (Φ.symm z)‖ₑ ^ p ∂volume :=
        lintegral_enorm_halfSpaceReflect_rpow p _
    _ = 2 * ∫⁻ x in (normalEpigraph ⟨φ, hφ⟩ : Set _), ‖u x‖ₑ ^ p ∂volume := by
        rw [← him, lintegral_enorm_comp_measurePreserving hmp
          (normalEpigraph ⟨φ, hφ⟩).isOpen.measurableSet]

/-- **Epigraph fractional Sobolev extension energy bound**: for a `K`-Lipschitz `φ : E → ℝ`,
`0 < p`, `0 ≤ dim (ℝ × E) + p * s`, and a.e. measurable `u` on `normalEpigraph ⟨φ, hφ⟩`,
`gagliardoEnergy p s univ (epigraphExtend φ hφ u) ≤
  4 * (1 + K) ^ (2 * (dim + p * s)) * gagliardoEnergy p s (normalEpigraph ⟨φ, hφ⟩) u`. -/
theorem gagliardoEnergy_epigraphExtend_le {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    {p s : ℝ} (hp : 0 < p)
    (hexp : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)
    {u : WithLp 2 (ℝ × E) → ℝ}
    (hu : AEMeasurable u (volume.restrict (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _))) :
    gagliardoEnergy p s Set.univ (epigraphExtend φ hφ.continuous u) ≤
      4 * ((1 + (K : ℝ≥0∞)) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)) ^ 2 *
        gagliardoEnergy p s (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) u := by
  let Φ := graphFlattening φ hφ.continuous
  have hmp : MeasurePreserving Φ volume volume :=
    measurePreserving_graphFlattening φ hφ.continuous
  have hmp_symm : MeasurePreserving Φ.symm volume volume :=
    measurePreserving_graphFlattening_symm φ hφ.continuous
  have him : Φ '' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) =
      (normalHalfSpace (E := E) 0 : Set _) := by
    rw [coe_normalEpigraph, coe_normalHalfSpace]; exact graphFlattening_image_lt φ hφ.continuous
  have hpre_H : Φ.symm ⁻¹' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) =
      (normalHalfSpace (E := E) 0 : Set _) := by
    rw [← him, Φ.image_eq_preimage_symm]
  have hmp_H : MeasurePreserving Φ.symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _))
      (volume.restrict (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _)) := by
    have h := hmp_symm.restrict_preimage_emb Φ.symm.toMeasurableEquiv.measurableEmbedding
      (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _)
    rwa [hpre_H] at h
  have hu_flat : AEMeasurable (fun z ↦ u (Φ.symm z))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) :=
    hu.comp_quasiMeasurePreserving hmp_H.quasiMeasurePreserving
  have h1 : gagliardoEnergy p s Set.univ (epigraphExtend φ hφ.continuous u) ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) *
        gagliardoEnergy p s Set.univ (halfSpaceReflect fun z ↦ u (Φ.symm z)) := by
    have h := gagliardoEnergy_comp_measurePreserving_le hmp_symm rfl
      (lipschitzWith_graphFlattening hφ) hp hexp MeasurableSet.univ
      (halfSpaceReflect fun z ↦ u (Φ.symm z))
    rw [Set.image_univ, Φ.symm.surjective.range_eq] at h
    exact h
  have h2 : gagliardoEnergy p s Set.univ (halfSpaceReflect fun z ↦ u (Φ.symm z)) ≤
      4 * gagliardoEnergy p s (normalHalfSpace (E := E) 0 : Set _) (fun z ↦ u (Φ.symm z)) :=
    gagliardoEnergy_halfSpaceReflect_le hexp hu_flat
  have h3 : gagliardoEnergy p s (normalHalfSpace (E := E) 0 : Set _) (fun z ↦ u (Φ.symm z)) ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) *
        gagliardoEnergy p s (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) u := by
    have h := gagliardoEnergy_comp_measurePreserving_le hmp rfl
      (lipschitzWith_graphFlattening_symm hφ) hp hexp
      (normalEpigraph ⟨φ, hφ.continuous⟩).isOpen.measurableSet u
    rwa [him] at h
  calc gagliardoEnergy p s Set.univ (epigraphExtend φ hφ.continuous u)
      ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) *
          (4 * (((1 + K : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) *
            gagliardoEnergy p s (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) u)) := by
        calc gagliardoEnergy p s Set.univ (epigraphExtend φ hφ.continuous u)
            ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) *
                gagliardoEnergy p s Set.univ (halfSpaceReflect fun z ↦ u (Φ.symm z)) := h1
          _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s) *
                (4 * gagliardoEnergy p s (normalHalfSpace (E := E) 0 : Set _)
                  (fun z ↦ u (Φ.symm z))) := by gcongr
          _ ≤ _ := by gcongr
    _ = 4 * ((1 + (K : ℝ≥0∞)) ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)) ^ 2 *
          gagliardoEnergy p s (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) u := by
        simp only [ENNReal.coe_add, ENNReal.coe_one]; ring

/-- Epigraph extension preserves `MemWsp p s` from `normalEpigraph ⟨φ, hφ⟩` to
`WithLp 2 (ℝ × E)`. -/
theorem memWsp_epigraphExtend {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {u : WithLp 2 (ℝ × E) → ℝ}
    (hu : MemWsp p s (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) u) :
    MemWsp p s Set.univ (epigraphExtend φ hφ.continuous u) := by
  let Φ := graphFlattening φ hφ.continuous
  have hmp : MeasurePreserving Φ volume volume := measurePreserving_graphFlattening φ hφ.continuous
  have hmp_symm : MeasurePreserving Φ.symm volume volume :=
    measurePreserving_graphFlattening_symm φ hφ.continuous
  have him : Φ '' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) =
      (normalHalfSpace (E := E) 0 : Set _) := by
    rw [coe_normalEpigraph, coe_normalHalfSpace]; exact graphFlattening_image_lt φ hφ.continuous
  have hpre_H : Φ.symm ⁻¹' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _) =
      (normalHalfSpace (E := E) 0 : Set _) := by
    rw [← him, Φ.image_eq_preimage_symm]
  have hmp_H : MeasurePreserving Φ.symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _))
      (volume.restrict (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _)) := by
    have h := hmp_symm.restrict_preimage_emb Φ.symm.toMeasurableEquiv.measurableEmbedding
      (normalEpigraph ⟨φ, hφ.continuous⟩ : Set _)
    rwa [hpre_H] at h
  have hu_H_aem : AEMeasurable (fun z ↦ u (Φ.symm z))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) :=
    hu.memLp.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      hmp_H.quasiMeasurePreserving
  have hu_refl_aem : AEMeasurable (epigraphExtend φ hφ.continuous u) volume :=
    (aemeasurable_halfSpaceReflect hu_H_aem).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hexp : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s := by positivity
  refine (memWsp_iff ..).mpr ⟨?_, ?_⟩
  · rw [Measure.restrict_univ]
    refine memLp_of_lintegral_enorm_rpow_lt_top hp hu_refl_aem.aestronglyMeasurable ?_
    rw [lintegral_enorm_epigraphExtend_rpow]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (lintegral_enorm_rpow_ne_top_of_memLp hp hu.memLp).lt_top
  · refine ne_top_of_le_ne_top ?_
      (gagliardoEnergy_epigraphExtend_le hφ hp hexp
        hu.memLp.aestronglyMeasurable.aemeasurable)
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_lt_top.ne ?_)
      hu.gagliardoEnergy_ne_top
    exact ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩))

end Epigraph

end BiLipschitzAndEpigraph

end FractionalSobolev
