/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak
public import PaperLib.MeasureTheory.Function.PseudoRearrangement
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.MeasureTheory.Measure.AtomlessTransport
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Ryff's Rearrangement Theorem, Lorentz–Shimogaki `L¹` Contraction, and Conjugate Tail Identities

This module develops three foundational pillars of one-dimensional rearrangement theory on general
measure spaces. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Ryff's measure-preserving rearrangement theorem on arbitrary finite atomless spaces**: on any
   finite atomless `(α, μ)` of positive mass (with no topological or standard Borel hypothesis on
   `α`), every `μ`-a.e. measurable nonnegative `f : α → ℝ` (and arbitrary `μ`-a.e. measurable
   `f : α → ℝ≥0∞`) factors `μ`-a.e. as `f* ∘ σ` along a Borel measurable map `σ : α → ℝ` valued in
   `(0, μ.real Set.univ)` pushing `μ` forward to Lebesgue measure on `[0, μ.real Set.univ]` (and
   `(0, μ.real Set.univ)`). `Measure.dirac (0 : ℝ)` witnesses sharpness of `IsAtomless`.
2. **Distribution and rearrangement integrability, conjugate tail identities, and cross-space
   Hardy–Littlewood–Pólya conjugate symmetry**: for `Integrable f μ` on an arbitrary `(α, μ)`,
   `μ {x | t < |f x|} < ∞` (`0 < t`), `distributionFun μ f` and `decreasingRearrangementReal μ f`
   are integrable on `(0, ∞)` with integral `∫ x, |f x| ∂μ`, and both exact conjugate tail
   identities hold at every `t > 0`, implying cross-space HLP conjugate symmetry with no continuity
   hypothesis on `f*` or `g*`.
3. **Lorentz–Shimogaki `L¹` rearrangement contraction**: decreasing rearrangement is `L¹`
   nonexpansive on arbitrary measure spaces both in `edist` (`ℝ≥0∞`) and in Bochner `L¹` (`ℝ`).

## Main results

* `MeasureTheory.IsAtomless.exists_measurePreserving_Ioo_decreasingRearrangementReal_ae_eq`,
  `MeasureTheory.IsAtomless.exists_measurePreserving_Icc_decreasingRearrangementReal_ae_eq`,
  `MeasureTheory.IsAtomless.exists_measurePreserving_decreasingRearrangementReal_ae_eq`,
  `MeasureTheory.IsAtomless.exists_measurePreserving_Icc_decreasingRearrangement_ae_eq`,
  `MeasureTheory.IsAtomless.exists_measurePreserving_decreasingRearrangement_ae_eq`,
  `MeasureTheory.not_exists_measurePreserving_dirac_Icc`: Ryff's measure-preserving factorization
  on arbitrary finite atomless measure spaces and Dirac point-mass sharpness.
* `PaperLib.MeasureTheory.lintegral_sub_decreasingRearrangement_le`,
  `MeasureTheory.lintegral_edist_decreasingRearrangement_le`,
  `MeasureTheory.integral_abs_sub_decreasingRearrangementReal_le`,
  `MeasureTheory.setIntegral_abs_sub_decreasingRearrangementReal_Ioc_le`,
  `MeasureTheory.intervalIntegral_abs_sub_decreasingRearrangementReal_le`: Lorentz–Shimogaki `L¹`
  rearrangement contraction in `ℝ≥0∞` (one-sided and `edist`) and Bochner `L¹`.
* `MeasureTheory.measure_setOf_lt_abs_lt_top`, `MeasureTheory.ofReal_distributionFun_eq`,
  `MeasureTheory.antitoneOn_distributionFun_Ioi`, `MeasureTheory.integral_Ioi_distributionFun`,
  `MeasureTheory.decreasingRearrangement_ofReal_abs_lt_top_of_integrable`,
  `MeasureTheory.ofReal_decreasingRearrangementReal_eq`,
  `MeasureTheory.antitoneOn_decreasingRearrangementReal_of_integrable`,
  `MeasureTheory.lt_decreasingRearrangementReal_iff_of_integrable`,
  `MeasureTheory.integrableOn_distributionFun_Ioi`,
  `MeasureTheory.integral_Ioi_distributionFun_of_nonneg`,
  `MeasureTheory.integrableOn_decreasingRearrangementReal_Ioi`,
  `MeasureTheory.integral_Ioi_decreasingRearrangementReal`,
  `MeasureTheory.integral_Ioi_decreasingRearrangementReal_of_nonneg`,
  `MeasureTheory.integral_Ioi_distributionFun_add_mul_eq`,
  `MeasureTheory.integral_Ioi_distributionFun_add_mul_eq_intervalIntegral`,
  `MeasureTheory.integral_Ioi_decreasingRearrangementReal_add_mul_eq`,
  `MeasureTheory.integral_Ioi_decreasingRearrangementReal_add_mul_eq_intervalIntegral`,
  `MeasureTheory.setIntegral_decreasingRearrangementReal_le_distributionFun_symm`,
  `PaperLib.MeasureTheory.setIntegral_decreasingRearrangementReal_le_distributionFun_iff`,
  `MeasureTheory.intervalIntegral_decreasingRearrangementReal_le_distributionFun_symm`,
  `PaperLib.MeasureTheory.intervalIntegral_decreasingRearrangementReal_le_distributionFun_iff`: `L¹`
  integrability, conjugate tail integration-by-parts identities, and cross-space HLP symmetry.

## References

* J. V. Ryff, *Measure preserving transformations and rearrangements*, J. Math. Anal. Appl. **31**
  (1970), 449–458, `doi:10.1016/0022-247x(70)90038-7`.
* G. G. Lorentz and T. Shimogaki, *Interpolation theorems for the pairs of spaces
  $(L^p, L^\infty)$ and $(L^1, L^q)$*, Trans. Amer. Math. Soc. **159** (1971), 207–221,
  `doi:10.1090/s0002-9947-1971-0380447-9`.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Pure and Applied Mathematics **129**,
  Academic Press, 1988, `doi:10.1016/s0079-8169(08)x6053-2`.
* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* A. Baernstein II, *Symmetrization in Analysis*, New Mathematical Monographs **36**, Cambridge
  University Press, 2019, `doi:10.1017/9781139020244`.

## Tags

Ryff rearrangement theorem, decreasing rearrangement, Lorentz–Shimogaki contraction,
distribution function, conjugate tail identity, Hardy–Littlewood–Pólya
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section LorentzShimogakiOneSided

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma volume_restrict_Ioi_sdiff_decreasingRearrangement_le
    (μ : Measure α) (F G : α → ℝ≥0∞) (t : ℝ) :
    (volume.restrict (Ioi (0 : ℝ)))
      ({s | ENNReal.ofReal t < μ.decreasingRearrangement F s} \
        {s | ENNReal.ofReal t < μ.decreasingRearrangement G s}) ≤
      μ ({x | ENNReal.ofReal t < F x} \ {x | ENNReal.ofReal t < G x}) := by
  set A := {x | ENNReal.ofReal t < F x}; set B := {x | ENNReal.ofReal t < G x}
  rcases le_or_gt (μ A) (μ B) with hle | hlt
  · have hsub : {s | ENNReal.ofReal t < μ.decreasingRearrangement F s} ⊆
        {s | ENNReal.ofReal t < μ.decreasingRearrangement G s} := fun s hs ↦
      μ.lt_decreasingRearrangement_iff.2 ((μ.lt_decreasingRearrangement_iff.1 hs).trans_le hle)
    rw [sdiff_eq_empty.2 hsub, measure_empty]; exact zero_le
  · have hsub : {s | ENNReal.ofReal t < μ.decreasingRearrangement G s} ⊆
        {s | ENNReal.ofReal t < μ.decreasingRearrangement F s} := fun s hs ↦
      μ.lt_decreasingRearrangement_iff.2 ((μ.lt_decreasingRearrangement_iff.1 hs).trans hlt)
    have hG_meas : MeasurableSet {s | ENNReal.ofReal t < μ.decreasingRearrangement G s} :=
      measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement G)
    have hG_ne : (volume.restrict (Ioi (0 : ℝ)))
        {s | ENNReal.ofReal t < μ.decreasingRearrangement G s} ≠ ∞ := by
      rw [μ.volume_restrict_setOf_lt_decreasingRearrangement]; exact (hlt.trans_le le_top).ne
    rw [measure_sdiff hsub hG_meas.nullMeasurableSet hG_ne,
      μ.volume_restrict_setOf_lt_decreasingRearrangement,
      μ.volume_restrict_setOf_lt_decreasingRearrangement]
    exact tsub_le_iff_right.2 ((measure_mono (by simp : A ⊆ (A \ B) ∪ B)).trans
      (measure_union_le _ _))

/-- **Lorentz–Shimogaki one-sided `L¹` rearrangement contraction (`ℝ≥0∞`-valued form)**: on an
arbitrary measure space `(α, μ)`, for any `μ`-a.e. measurable `f, g : α → ℝ≥0∞`,
`∫⁻ s in Set.Ioi 0, (f* s - g* s) ≤ ∫⁻ x, (f x - g x) ∂μ`. -/
theorem lintegral_sub_decreasingRearrangement_le {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), (μ.decreasingRearrangement f s - μ.decreasingRearrangement g s) ≤
      ∫⁻ x, (f x - g x) ∂μ := by
  set F := hf.mk f; set G := hg.mk g
  have hF : Measurable F := hf.measurable_mk; have hG : Measurable G := hg.measurable_mk
  have hsub_congr : ∫⁻ x, (f x - g x) ∂μ = ∫⁻ x, (F x - G x) ∂μ :=
    lintegral_congr_ae ((hf.ae_eq_mk.and hg.ae_eq_mk).mono fun _ ⟨hx, hy⟩ ↦ by
      dsimp only; rw [hx, hy])
  rw [μ.decreasingRearrangement_congr_ae hf.ae_eq_mk,
    μ.decreasingRearrangement_congr_ae hg.ae_eq_mk, hsub_congr]
  rcases eq_or_ne (∫⁻ x, (F x - G x) ∂μ) ∞ with htop | htop
  · rw [htop]; exact le_top
  · let d : α → ℝ≥0∞ := fun x ↦ F x - G x
    have hd_meas : Measurable d := hF.sub hG
    let S : Set α := {x | 0 < d x}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hd_meas
    have : SigmaFinite (μ.restrict S) :=
      TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top hd_meas.aemeasurable one_pos
        (by simpa [d] using htop)
    have hS_eq : ∫⁻ x, d x ∂(μ.restrict S) = ∫⁻ x, d x ∂μ := by
      rw [← lintegral_indicator hS_meas]; refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S
      · simp [hx]
      · have hd0 : d x = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx); simp [hx, hd0]
    rw [← hS_eq,
      TauCeti.lintegral_sub_eq_lintegral_measure_sdiff (volume.restrict (Ioi (0 : ℝ)))
        (μ.measurable_decreasingRearrangement F).aemeasurable
        (μ.measurable_decreasingRearrangement G).aemeasurable,
      TauCeti.lintegral_sub_eq_lintegral_measure_sdiff (μ.restrict S)
        hF.aemeasurable hG.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
    have hsub : ({x | ENNReal.ofReal t < F x} \ {x | ENNReal.ofReal t < G x}) ⊆ S := by
      intro x ⟨hx1, hx2⟩
      rw [mem_ofPred_eq] at hx1 hx2 ⊢
      exact tsub_pos_iff_lt.2 ((not_lt.1 hx2).trans_lt hx1)
    rw [Measure.restrict_apply ((measurableSet_lt measurable_const hF).diff
      (measurableSet_lt measurable_const hG)), inter_eq_left.2 hsub]
    exact volume_restrict_Ioi_sdiff_decreasingRearrangement_le μ F G t

end LorentzShimogakiOneSided

end PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Ryff's Rearrangement Theorem on Arbitrary Finite Atomless Spaces -/

section Ryff

private lemma ae_smul_measure_iff_of_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ 0) {p : α → Prop} : (∀ᵐ x ∂(c • μ), p x) ↔ ∀ᵐ x ∂μ, p x := by
  simp [ae_iff, hc]

private lemma neg_quantile_map_neg_ae_eq_decreasingRearrangementReal
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f₀ : α → ℝ} (hf₀ : Measurable f₀) (hnn : ∀ x, 0 ≤ f₀ x) :
    (fun u ↦ -(μ.map (fun x ↦ -f₀ x)).quantile u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      decreasingRearrangementReal μ f₀ := by
  let Z : α → ℝ := fun x ↦ -f₀ x; have hZm : Measurable Z := hf₀.neg
  let ν : Measure ℝ := μ.map Z
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr inferInstance
  have hcdf_neg : ∀ t : ℝ, cdf ν (-t) = μ.real {x | t ≤ f₀ x} := fun t ↦ by
    rw [cdf_eq_real, Measure.real, Measure.real, Measure.map_apply hZm measurableSet_Iic]
    congr 2; ext x; simp [Z]
  have hν_nonpos : ∀ᵐ z ∂ν, z ∈ Iic (0 : ℝ) :=
    (ae_map_iff hZm.aemeasurable measurableSet_Iic).2
      (Eventually.of_forall fun x ↦ neg_nonpos.2 (hnn x))
  have hle_left : ∀ u ∈ Ioo (0 : ℝ) 1,
      decreasingRearrangementReal μ f₀ u ≤ -ν.quantile u := fun u hu ↦ by
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hq0 : ν.quantile u ≤ 0 := ordConnected_Iic.quantile_mem hν_nonpos hu.1 hu.2; linarith
    · have hdist : u < μ.real {x | t < f₀ x} := by
        have h1 := (lt_decreasingRearrangementReal_iff μ hf₀.aemeasurable hu.1 ht0).1 ht
        rwa [distributionFun_def, show {x | t < |f₀ x|} = {x | t < f₀ x} from
          ext fun x ↦ by simp [abs_of_nonneg (hnn x)]] at h1
      have hsub_le : {x | t < f₀ x} ⊆ {x | t ≤ f₀ x} := fun _ (hx : t < _) ↦ hx.le
      linarith [(Measure.quantile_le_iff ν hu.1 hu.2).2
        (hcdf_neg t ▸ hdist.le.trans (measureReal_mono hsub_le))]
  have hle_right : ∀ {v u : ℝ}, 0 < v → v < u → u < 1 →
      -ν.quantile u ≤ decreasingRearrangementReal μ f₀ v := fun {v u} hv0 hvu hu1 ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    let t' : ℝ := (decreasingRearrangementReal μ f₀ v + t) / 2
    have ht'_pos : 0 ≤ t' := by
      dsimp only [t']; linarith [decreasingRearrangementReal_nonneg μ f₀ v]
    have ht'_gt : decreasingRearrangementReal μ f₀ v < t' := by dsimp only [t']; linarith
    have ht'_lt : t' < t := by dsimp only [t']; linarith
    have hdist_le : μ.real {x | t' < f₀ x} ≤ v := by
      have h1 := not_lt.1 ((lt_decreasingRearrangementReal_iff μ hf₀.aemeasurable hv0 ht'_pos).not.1
        ht'_gt.not_gt)
      rwa [distributionFun_def, show {x | t' < |f₀ x|} = {x | t' < f₀ x} from
        ext fun x ↦ by simp [abs_of_nonneg (hnn x)]] at h1
    have hsub_lt : {x | t ≤ f₀ x} ⊆ {x | t' < f₀ x} := fun _ (hx : t ≤ _) ↦ ht'_lt.trans_le hx
    linarith [(Measure.lt_quantile_iff ν (hv0.trans hvu) hu1).2
      (hcdf_neg t ▸ ((measureReal_mono hsub_lt).trans hdist_le).trans_lt hvu)]
  have hmono : MonotoneOn (fun s ↦ -decreasingRearrangementReal μ f₀ s) (Ioo 0 1) :=
    fun _ hs₁ _ hs₂ h12 ↦
      neg_le_neg (antitoneOn_decreasingRearrangementReal μ hf₀.aemeasurable hs₁.1 hs₂.1 h12)
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hmono.countable_not_continuousWithinAt.ae_notMem volume] with u hcont hu
  have hc_neg : ContinuousAt (fun s ↦ -decreasingRearrangementReal μ f₀ s) u := by
    by_contra hnc; exact hcont ⟨hu, fun h' ↦ hnc (h'.continuousAt (Ioo_mem_nhds hu.1 hu.2))⟩
  have hc : ContinuousAt (decreasingRearrangementReal μ f₀) u := by simpa using hc_neg.neg
  have hlim : Tendsto (decreasingRearrangementReal μ f₀) (𝓝[<] u)
      (𝓝 (decreasingRearrangementReal μ f₀ u)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) (hle_left u hu)
  filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv; exact hle_right hv.1 hv.2 hu.2

/-- **Ryff's rearrangement theorem on an atomless probability space** (`Ioo 0 1` target): for any
atomless probability measure `μ` on an arbitrary measurable space `α` and `μ`-a.e. measurable
nonnegative `f : α → ℝ`, there exists measurable `σ : α → ℝ` valued in `Set.Ioo 0 1` pushing `μ`
forward to `volume.restrict (Set.Ioo 0 1)` with `(decreasingRearrangementReal μ f ∘ σ) =ᵐ[μ] f`. -/
theorem IsAtomless.exists_measurePreserving_Ioo_decreasingRearrangementReal_ae_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [IsAtomless μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) (hnn : 0 ≤ᵐ[μ] f) :
    ∃ σ : α → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Set.Ioo (0 : ℝ) 1) ∧
      MeasurePreserving σ μ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (fun x ↦ decreasingRearrangementReal μ f (σ x)) =ᵐ[μ] f := by
  let f₀ : α → ℝ := fun x ↦ max 0 (hf.mk f x)
  have hf₀_meas : Measurable f₀ := measurable_const.max hf.measurable_mk
  have hf₀_ae : f₀ =ᵐ[μ] f := by
    filter_upwards [hf.ae_eq_mk, hnn] with x hmk hx0
    change 0 ≤ f x at hx0; dsimp only [f₀]; rw [← hmk, max_eq_right hx0]
  obtain ⟨σ, hσm, hσmem, hσmap, hq_ae⟩ :=
    IsAtomless.exists_uniform_quantile_ae_eq μ (Z := fun x ↦ -f₀ x) hf₀_meas.neg
  have hcomp_ae : (fun x ↦ -(μ.map (fun y ↦ -f₀ y)).quantile (σ x)) =ᵐ[μ]
      fun x ↦ decreasingRearrangementReal μ f₀ (σ x) := by
    have hmap_ae : ∀ᵐ u ∂(μ.map σ),
        -(μ.map (fun y ↦ -f₀ y)).quantile u = decreasingRearrangementReal μ f₀ u :=
      hσmap ▸ neg_quantile_map_neg_ae_eq_decreasingRearrangementReal μ hf₀_meas fun _ ↦
        le_max_left _ _
    exact (ae_map_iff hσm.aemeasurable (measurableSet_eq_fun (Measure.measurable_quantile _).neg
      (measurable_decreasingRearrangementReal μ f₀))).mp hmap_ae
  have hneg_ae : (fun x ↦ -(μ.map (fun y ↦ -f₀ y)).quantile (σ x)) =ᵐ[μ] f₀ :=
    hq_ae.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, neg_neg]
  refine ⟨σ, hσm, hσmem, ⟨hσm, hσmap⟩, ?_⟩
  rw [← decreasingRearrangementReal_congr_ae μ hf₀_ae]
  exact hcomp_ae.symm.trans (hneg_ae.trans hf₀_ae)

/-- **Ryff's rearrangement theorem on an atomless probability space** (`Icc 0 1` target): for any
atomless probability measure `μ` on an arbitrary measurable space `α` and `μ`-a.e. measurable
nonnegative `f : α → ℝ`, there exists measurable `σ : α → ℝ` valued in `Set.Ioo 0 1` pushing `μ`
forward to `volume.restrict (Set.Icc 0 1)` with `(decreasingRearrangementReal μ f ∘ σ) =ᵐ[μ] f`. -/
theorem IsAtomless.exists_measurePreserving_Icc_decreasingRearrangementReal_ae_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [IsAtomless μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) (hnn : 0 ≤ᵐ[μ] f) :
    ∃ σ : α → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Set.Ioo (0 : ℝ) 1) ∧
      MeasurePreserving σ μ (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (fun x ↦ decreasingRearrangementReal μ f (σ x)) =ᵐ[μ] f := by
  obtain ⟨σ, hσm, hσmem, hσmp, hσae⟩ :=
    IsAtomless.exists_measurePreserving_Ioo_decreasingRearrangementReal_ae_eq μ hf hnn
  exact ⟨σ, hσm, hσmem, ⟨hσm, by rw [← restrict_Ioo_eq_restrict_Icc]; exact hσmp.map_eq⟩, hσae⟩

private lemma decreasingRearrangement_inv_univ_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hpos : μ univ ≠ 0) (g : α → ℝ≥0∞) (u : ℝ) :
    ((μ univ)⁻¹ • μ).decreasingRearrangement g u =
      μ.decreasingRearrangement g (μ.real univ * u) := by
  have htop : μ univ ≠ ∞ := measure_ne_top μ univ
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff,
    smul_apply, smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
    ENNReal.ofReal_toReal htop]
  exact ⟨fun hlt ↦ by simpa [← mul_assoc, ENNReal.mul_inv_cancel hpos htop] using
      ENNReal.mul_lt_mul_right hpos htop hlt,
    fun hlt ↦ by simpa [← mul_assoc, ENNReal.inv_mul_cancel hpos htop] using
      ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 hpos) hlt⟩

private lemma volume_restrict_Ioo_Iic {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (volume.restrict (Ioo 0 c)) (Iic s) = ENNReal.ofReal (min c (max 0 s)) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [show Iic s ∩ Ioo 0 c = ∅ from eq_empty_of_forall_notMem
        fun _ ⟨(h1 : _ ≤ s), h2, _⟩ ↦ h2.not_ge (h1.trans hs0),
      measure_empty, max_eq_left hs0, min_eq_right hc.le, ENNReal.ofReal_zero]
  · rcases lt_or_ge s c with hsc | hcs
    · rw [show Iic s ∩ Ioo 0 c = Ioc 0 s from ext fun _ ↦
          ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hsc⟩⟩,
        Real.volume_Ioc, sub_zero, max_eq_right hs0.le, min_eq_right hsc.le]
    · rw [inter_eq_right.2 fun _ (hu : _ ∈ Ioo 0 c) ↦ hu.2.le.trans hcs,
        Real.volume_Ioo, sub_zero, max_eq_right hs0.le, min_eq_left hcs]

/-- **Ryff's rearrangement theorem on a positive finite atomless measure space**: for any finite
atomless `μ` on an arbitrary measurable space `α` with `μ Set.univ ≠ 0` and `μ`-a.e. measurable
nonnegative `f : α → ℝ`, there exists measurable `σ : α → ℝ` valued in
`Set.Ioo 0 (μ.real Set.univ)` pushing `μ` forward to `volume.restrict (Set.Icc 0 (μ.real Set.univ))`
such that `(fun x ↦ decreasingRearrangementReal μ f (σ x)) =ᵐ[μ] f`. -/
theorem IsAtomless.exists_measurePreserving_decreasingRearrangementReal_ae_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] [IsAtomless μ]
    (hpos : μ Set.univ ≠ 0) {f : α → ℝ} (hf : AEMeasurable f μ) (hnn : 0 ≤ᵐ[μ] f) :
    ∃ σ : α → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Set.Ioo 0 (μ.real Set.univ)) ∧
      MeasurePreserving σ μ (volume.restrict (Set.Icc 0 (μ.real Set.univ))) ∧
      (fun x ↦ decreasingRearrangementReal μ f (σ x)) =ᵐ[μ] f := by
  let M : ℝ := μ.real univ
  have htop : μ univ ≠ ∞ := measure_ne_top μ univ
  have hM_pos : 0 < M := ENNReal.toReal_pos hpos htop
  let P : Measure α := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_mul_cancel hpos htop]⟩
  have : IsAtomless P := IsAtomless.smul (ENNReal.inv_ne_top.mpr hpos)
  have hinv_ne0 : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr htop
  obtain ⟨U, hUm, hUmem, hUmp, hUae⟩ :=
    IsAtomless.exists_measurePreserving_Ioo_decreasingRearrangementReal_ae_eq P
      (hf.smul_measure _) ((ae_smul_measure_iff_of_ne_zero hinv_ne0).2 hnn)
  let σ : α → ℝ := fun x ↦ M * U x
  have hσm : Measurable σ := measurable_const.mul hUm
  have hσmem : ∀ x, σ x ∈ Ioo 0 M := fun x ↦
    ⟨mul_pos hM_pos (hUmem x).1, (mul_lt_mul_of_pos_left (hUmem x).2 hM_pos).trans_eq (mul_one M)⟩
  have hmap : μ.map σ = volume.restrict (Icc 0 M) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    have hpre : σ ⁻¹' Iic s = U ⁻¹' Iic (s / M) :=
      ext fun _ ↦ ⟨(le_div_iff₀' hM_pos).2, (le_div_iff₀' hM_pos).1⟩
    rw [Measure.map_apply hσm measurableSet_Iic,
      show μ (σ ⁻¹' Iic s) = ENNReal.ofReal M * P (U ⁻¹' Iic (s / M)) from by
        rw [hpre]; dsimp only [M, Measure.real]
        rw [ENNReal.ofReal_toReal htop]
        simp [P, ← mul_assoc, ENNReal.mul_inv_cancel hpos htop],
      ← Measure.map_apply hUm measurableSet_Iic, hUmp.map_eq,
      volume_restrict_Ioo_Iic zero_lt_one, volume_restrict_Ioo_Iic hM_pos,
      ← ENNReal.ofReal_mul hM_pos.le, mul_min_of_nonneg _ _ hM_pos.le, mul_one,
      mul_max_of_nonneg _ _ hM_pos.le, mul_zero, mul_div_cancel₀ _ hM_pos.ne']
  have hae : (fun x ↦ decreasingRearrangementReal μ f (σ x)) =ᵐ[μ] f := by
    refine (EventuallyEq.of_eq (funext fun x ↦ ?_)).trans
      ((ae_smul_measure_iff_of_ne_zero hinv_ne0).1 hUae)
    rw [decreasingRearrangementReal_def, decreasingRearrangementReal_def,
      decreasingRearrangement_inv_univ_smul μ hpos _ (U x)]
  exact ⟨σ, hσm, hσmem, ⟨hσm, hmap⟩, hae⟩

private noncomputable def ennrealCompress (y : ℝ≥0∞) : ℝ := 1 - ((1 : ℝ≥0∞) + y)⁻¹.toReal

private lemma ennrealCompress_nonneg (y : ℝ≥0∞) : 0 ≤ ennrealCompress y := by
  have htoReal : ((1 : ℝ≥0∞) + y)⁻¹.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (by simp : ((1 : ℝ≥0∞) + y)⁻¹ ≤ 1)
  dsimp only [ennrealCompress]; linarith

private lemma ennrealCompress_le_one (y : ℝ≥0∞) : ennrealCompress y ≤ 1 := by
  dsimp only [ennrealCompress]; linarith [ENNReal.toReal_nonneg (a := ((1 : ℝ≥0∞) + y)⁻¹)]

private lemma strictMono_ennrealCompress : StrictMono ennrealCompress := by
  intro y₁ y₂ hlt; dsimp only [ennrealCompress]
  have hne1 : ((1 : ℝ≥0∞) + y₁)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by simp)
  have hne2 : ((1 : ℝ≥0∞) + y₂)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by simp)
  rcases eq_or_ne y₂ ∞ with rfl | _
  · have hpos : 0 < ((1 : ℝ≥0∞) + y₁)⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hlt.ne_top⟩)
    have htpos : 0 < ((1 : ℝ≥0∞) + y₁)⁻¹.toReal := ENNReal.toReal_pos hpos.ne' hne1
    have htop2 : ((1 : ℝ≥0∞) + ∞)⁻¹.toReal = 0 := by simp
    linarith
  · have hinv_lt : ((1 : ℝ≥0∞) + y₂)⁻¹ < ((1 : ℝ≥0∞) + y₁)⁻¹ :=
      ENNReal.inv_lt_inv.2 ((ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).2 hlt)
    linarith [(ENNReal.toReal_lt_toReal hne2 hne1).2 hinv_lt]

private lemma measurable_ennrealCompress : Measurable ennrealCompress :=
  measurable_const.sub ((((continuous_const : Continuous fun _ : ℝ≥0∞ ↦ (1 : ℝ≥0∞)).add
    continuous_id).inv).measurable.ennreal_toReal)

private noncomputable def ennrealDecompress (t : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (1 - t))⁻¹ - 1

private lemma ennrealCompress_decompress {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ennrealCompress (ennrealDecompress t) = t := by
  have h1mt : 0 < 1 - t := sub_pos.2 ht1
  have hof_le1 : ENNReal.ofReal (1 - t) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1c : (1 : ℝ≥0∞) + ennrealDecompress t = (ENNReal.ofReal (1 - t))⁻¹ :=
    add_tsub_cancel_of_le (by simpa using ENNReal.inv_le_inv.2 hof_le1)
  rw [ennrealCompress, h1c, inv_inv, ENNReal.toReal_ofReal h1mt.le]; ring

private lemma decreasingRearrangementReal_ennrealCompress_comp
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞) (s : ℝ) :
    decreasingRearrangementReal μ (fun x ↦ ennrealCompress (f x)) s =
      ennrealCompress (μ.decreasingRearrangement f s) := by
  have hbdd : μ.decreasingRearrangement
      (fun x ↦ ENNReal.ofReal |ennrealCompress (f x)|) s ≤ 1 := by
    rw [Measure.decreasingRearrangement_le_iff]
    have hemp : {y | (1 : ℝ≥0∞) < ENNReal.ofReal |ennrealCompress (f y)|} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        rw [mem_ofPred_eq, abs_of_nonneg (ennrealCompress_nonneg _), ← ENNReal.ofReal_one] at hx
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 hx).not_ge
          (ennrealCompress_le_one _)
    rw [hemp, measure_empty]; exact zero_le
  have hne_top : μ.decreasingRearrangement
      (fun x ↦ ENNReal.ofReal |ennrealCompress (f x)|) s ≠ ∞ :=
    (hbdd.trans_lt ENNReal.one_lt_top).ne
  have hset_eq : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      {x | ENNReal.ofReal t < ENNReal.ofReal |ennrealCompress (f x)|} =
        {x | ennrealDecompress t < f x} := fun {t} ht0 ht1 ↦ by
    ext x; rw [mem_ofPred_eq, mem_ofPred_eq, abs_of_nonneg (ennrealCompress_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0]
    conv_lhs => rw [← ennrealCompress_decompress ht0 ht1]
    exact strictMono_ennrealCompress.lt_iff_lt
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_)
    (le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_)
  · rcases le_or_gt 1 t with ht1 | ht1
    · exact (ENNReal.toReal_mono ENNReal.one_ne_top hbdd).trans (by simpa using ht1)
    · have ht0 : 0 ≤ t := (ennrealCompress_nonneg _).trans ht.le
      have hc_ge : μ.decreasingRearrangement f s ≤ ennrealDecompress t :=
        strictMono_ennrealCompress.le_iff_le.1
          (ht.le.trans_eq (ennrealCompress_decompress ht0 ht1).symm)
      rw [decreasingRearrangementReal_def, ← ENNReal.ofReal_le_ofReal_iff ht0,
        ENNReal.ofReal_toReal hne_top, Measure.decreasingRearrangement_le_iff, hset_eq ht0 ht1]
      exact μ.decreasingRearrangement_le_iff.1 hc_ge
  · rcases le_or_gt 1 t with ht1 | ht1
    · exact (ennrealCompress_le_one _).trans ht1
    · have ht0 : 0 ≤ t := (decreasingRearrangementReal_nonneg _ _ _).trans ht.le
      have hle_ofReal : μ.decreasingRearrangement
          (fun x ↦ ENNReal.ofReal |ennrealCompress (f x)|) s ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal hne_top, ← decreasingRearrangementReal_def]
        exact ENNReal.ofReal_le_ofReal ht.le
      refine (strictMono_ennrealCompress.monotone
        (μ.decreasingRearrangement_le_iff.2 ?_)).trans_eq (ennrealCompress_decompress ht0 ht1)
      rw [← hset_eq ht0 ht1]; exact μ.decreasingRearrangement_le_iff.1 hle_ofReal

/-- **Ryff's rearrangement theorem for `ℝ≥0∞`-valued functions on a positive finite atomless
measure space**: for finite atomless `μ` with `μ Set.univ ≠ 0` and `μ`-a.e. measurable
`f : α → ℝ≥0∞`, there exists measurable `σ : α → ℝ` valued in `Set.Ioo 0 (μ.real Set.univ)` pushing
`μ` forward to `volume.restrict (Set.Icc 0 (μ.real Set.univ))` with `(f* ∘ σ) =ᵐ[μ] f`. -/
theorem IsAtomless.exists_measurePreserving_decreasingRearrangement_ae_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] [IsAtomless μ]
    (hpos : μ Set.univ ≠ 0) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∃ σ : α → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Set.Ioo 0 (μ.real Set.univ)) ∧
      MeasurePreserving σ μ (volume.restrict (Set.Icc 0 (μ.real Set.univ))) ∧
      (fun x ↦ μ.decreasingRearrangement f (σ x)) =ᵐ[μ] f := by
  obtain ⟨σ, hσm, hσmem, hσmp, hσae⟩ :=
    IsAtomless.exists_measurePreserving_decreasingRearrangementReal_ae_eq μ hpos
      (measurable_ennrealCompress.comp_aemeasurable hf)
      (Eventually.of_forall fun x ↦ ennrealCompress_nonneg (f x))
  refine ⟨σ, hσm, hσmem, hσmp, hσae.mono fun x hx ↦ strictMono_ennrealCompress.injective ?_⟩
  rwa [← decreasingRearrangementReal_ennrealCompress_comp μ f (σ x)]

/-- **Ryff's rearrangement theorem for `ℝ≥0∞`-valued functions on an atomless probability space**:
there exists measurable `σ : α → ℝ` valued in `Set.Ioo 0 1` pushing `μ` forward to
`volume.restrict (Set.Icc 0 1)` with `(fun x ↦ μ.decreasingRearrangement f (σ x)) =ᵐ[μ] f`. -/
theorem IsAtomless.exists_measurePreserving_Icc_decreasingRearrangement_ae_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [IsAtomless μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∃ σ : α → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Set.Ioo (0 : ℝ) 1) ∧
      MeasurePreserving σ μ (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (fun x ↦ μ.decreasingRearrangement f (σ x)) =ᵐ[μ] f := by
  have hpos : μ univ ≠ 0 := by simp
  simpa only [probReal_univ] using
    IsAtomless.exists_measurePreserving_decreasingRearrangement_ae_eq μ hpos hf

/-- **Sharpness of `IsAtomless` in Ryff's theorem**: `Measure.dirac (0 : ℝ)` is a probability
measure admitting no measure-preserving map into `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem not_exists_measurePreserving_dirac_Icc :
    ¬ ∃ σ : ℝ → ℝ,
      MeasurePreserving σ (Measure.dirac (0 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rintro ⟨σ, hσm, hσmap⟩; have hmass := congrArg (fun ν : Measure ℝ ↦ ν {σ 0}) hσmap
  rw [Measure.map_dirac' hσm, Measure.dirac_apply_of_mem (mem_singleton _)] at hmass
  have hzero : (volume.restrict (Icc (0 : ℝ) 1)) {σ 0} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _)) zero_le
  exact one_ne_zero (hmass.trans hzero)

end Ryff

/-! ### 2. Distribution & Rearrangement Integrability on Arbitrary Measure Spaces -/

section IntegrableCalculus

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma measurable_distributionFun_any (μ : Measure α) (f : α → ℝ) :
    Measurable (distributionFun μ f) := by
  have hm : Measurable fun t : ℝ ↦ μ {x | t < |f x|} :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx
  exact (funext fun t ↦ distributionFun_def μ f t) ▸ hm.ennreal_toReal

private lemma lintegral_ofReal_abs_lt_top {f : α → ℝ} (hf : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal |f x| ∂μ < ∞ := by
  have hfi : ∫⁻ x, ‖f x‖ₑ ∂μ < ∞ := hf.hasFiniteIntegral
  simpa only [← Real.eNorm_eq_ofReal_abs] using hfi

/-- **Markov finiteness of strict superlevel sets**: for `Integrable f μ` on an arbitrary `(α, μ)`
and `t > 0`, `{x | t < |f x|}` has finite measure. -/
theorem measure_setOf_lt_abs_lt_top {f : α → ℝ} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    μ {x | t < |f x|} < ∞ := by
  have hsub : {x | t < |f x|} ⊆ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx.le
  have hpos : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have hfi : ∫⁻ x, ‖f x‖ₑ ∂μ < ∞ := hf.hasFiniteIntegral
  exact (measure_mono hsub).trans_lt
    ((meas_ge_le_lintegral_div hf.aestronglyMeasurable.eNorm hpos ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.div_lt_top hfi.ne hpos))

/-- For `Integrable f μ` on `(α, μ)` and `t > 0`, `ENNReal.ofReal (distributionFun μ f t)` equals
`μ {x | t < |f x|}`. -/
theorem ofReal_distributionFun_eq {f : α → ℝ} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (distributionFun μ f t) = μ {x | t < |f x|} := by
  rw [distributionFun_def, Measure.real,
    ENNReal.ofReal_toReal (measure_setOf_lt_abs_lt_top hf ht).ne]

/-- On `(0, ∞)`, `distributionFun μ f` is antitone for any `Integrable f μ` on `(α, μ)`. -/
theorem antitoneOn_distributionFun_Ioi {f : α → ℝ} (hf : Integrable f μ) :
    AntitoneOn (distributionFun μ f) (Set.Ioi 0) := fun _ ht₁ _ _ hle ↦ by
  rw [distributionFun_def, distributionFun_def, Measure.real, Measure.real]
  exact ENNReal.toReal_mono (measure_setOf_lt_abs_lt_top hf ht₁).ne
    (measure_mono fun _ hx ↦ hle.trans_lt hx)

/-- For `Integrable f μ` on `(α, μ)` and `s > 0`, the extended decreasing rearrangement of
`x ↦ ENNReal.ofReal |f x|` at `s` is finite. -/
theorem decreasingRearrangement_ofReal_abs_lt_top_of_integrable {f : α → ℝ} (hf : Integrable f μ)
    {s : ℝ} (hs : 0 < s) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) s < ∞ := by
  let F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  have hprod : ENNReal.ofReal s * μ.decreasingRearrangement F s < ∞ := by
    calc ENNReal.ofReal s * μ.decreasingRearrangement F s
        = ∫⁻ _ in Ioc 0 s, μ.decreasingRearrangement F s := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ r in Ioc 0 s, μ.decreasingRearrangement F r :=
          setLIntegral_mono (μ.measurable_decreasingRearrangement F) fun _ hr ↦
            μ.antitone_decreasingRearrangement F hr.2
      _ ≤ ∫⁻ r in Ioi 0, μ.decreasingRearrangement F r := lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ x, F x ∂μ := μ.lintegral_decreasingRearrangement
          (ENNReal.measurable_ofReal.comp_aemeasurable hf.abs.aemeasurable)
      _ < ∞ := lintegral_ofReal_abs_lt_top hf
  rw [lt_top_iff_ne_top]; intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hs).ne'] at hprod
  exact lt_irrefl _ hprod

/-- For `Integrable f μ` on `(α, μ)` and `s > 0`,
`ENNReal.ofReal (decreasingRearrangementReal μ f s)` equals the extended rearrangement at `s`. -/
theorem ofReal_decreasingRearrangementReal_eq {f : α → ℝ} (hf : Integrable f μ) {s : ℝ}
    (hs : 0 < s) :
    ENNReal.ofReal (decreasingRearrangementReal μ f s) =
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) s := by
  rw [decreasingRearrangementReal_def,
    ENNReal.ofReal_toReal (decreasingRearrangement_ofReal_abs_lt_top_of_integrable hf hs).ne]

/-- On `(0, ∞)`, `decreasingRearrangementReal μ f` is antitone for any `Integrable f μ`. -/
theorem antitoneOn_decreasingRearrangementReal_of_integrable {f : α → ℝ} (hf : Integrable f μ) :
    AntitoneOn (decreasingRearrangementReal μ f) (Set.Ioi 0) := fun _ hs₁ _ _ hle ↦
  ENNReal.toReal_mono (decreasingRearrangement_ofReal_abs_lt_top_of_integrable hf hs₁).ne
    (μ.antitone_decreasingRearrangement _ hle)

/-- **Galois connection on `(0, ∞)`**: for `Integrable f μ` on `(α, μ)` and `s, t > 0`,
`t < decreasingRearrangementReal μ f s ↔ s < distributionFun μ f t`. -/
theorem lt_decreasingRearrangementReal_iff_of_integrable {f : α → ℝ} (hf : Integrable f μ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    t < decreasingRearrangementReal μ f s ↔ s < distributionFun μ f t := by
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le,
    ofReal_decreasingRearrangementReal_eq hf hs, Measure.lt_decreasingRearrangement_iff,
    show {x | ENNReal.ofReal t < ENNReal.ofReal |f x|} = {x | t < |f x|} from
      ext fun _ ↦ by simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le],
    ← ofReal_distributionFun_eq hf ht, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]

private lemma decreasingRearrangementReal_distributionFun_le_of_integrable
    {f : α → ℝ} (hf : Integrable f μ) {r : ℝ} (hr : 0 < r) :
    decreasingRearrangementReal μ f (distributionFun μ f r) ≤ r := by
  have hle : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) (distributionFun μ f r) ≤
      ENNReal.ofReal r := by
    rw [Measure.decreasingRearrangement_le_iff,
      show {x | ENNReal.ofReal r < ENNReal.ofReal |f x|} = {x | r < |f x|} from
        ext fun _ ↦ by simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le],
      ofReal_distributionFun_eq hf hr]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hr.le)

private lemma lintegral_ofReal_distributionFun_Ioi {f : α → ℝ} (hf : Integrable f μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (distributionFun μ f t) =
      ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
  rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun x ↦ abs_nonneg (f x))
    hf.abs.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ ofReal_distributionFun_eq hf ht

private lemma lintegral_ofReal_decreasingRearrangementReal_Ioi {f : α → ℝ} (hf : Integrable f μ) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (decreasingRearrangementReal μ f s) =
      ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
  have hFm : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.abs.aemeasurable
  rw [← μ.lintegral_decreasingRearrangement hFm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ hs ↦
    ofReal_decreasingRearrangementReal_eq hf hs

/-- For `Integrable f μ` on `(α, μ)`, `distributionFun μ f` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_distributionFun_Ioi {f : α → ℝ} (hf : Integrable f μ) :
    IntegrableOn (distributionFun μ f) (Set.Ioi 0) volume := by
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_distributionFun_any μ f).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ distributionFun_nonneg μ f t),
    lintegral_ofReal_distributionFun_Ioi hf]; exact (lintegral_ofReal_abs_lt_top hf).ne

/-- **Layer-cake identity for `distributionFun`**: for `Integrable f μ` on `(α, μ)`,
`∫ s in Set.Ioi 0, distributionFun μ f s = ∫ x, |f x| ∂μ`. -/
theorem integral_Ioi_distributionFun {f : α → ℝ} (hf : Integrable f μ) :
    ∫ s in Set.Ioi 0, distributionFun μ f s = ∫ x, |f x| ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (distributionFun_nonneg μ f))
      (measurable_distributionFun_any μ f).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ abs_nonneg (f x))
      hf.abs.aestronglyMeasurable, lintegral_ofReal_distributionFun_Ioi hf]

/-- For `0 ≤ᵐ[μ] f` and `Integrable f μ`,
`∫ s in Set.Ioi 0, distributionFun μ f s = ∫ x, f x ∂μ`. -/
theorem integral_Ioi_distributionFun_of_nonneg {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    ∫ s in Set.Ioi 0, distributionFun μ f s = ∫ x, f x ∂μ :=
  (integral_Ioi_distributionFun hf).trans (integral_congr_ae (hf0.mono fun _ ↦ abs_of_nonneg))

/-- For `Integrable f μ` on `(α, μ)`, `decreasingRearrangementReal μ f` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_decreasingRearrangementReal_Ioi {f : α → ℝ} (hf : Integrable f μ) :
    IntegrableOn (decreasingRearrangementReal μ f) (Set.Ioi 0) volume := by
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_decreasingRearrangementReal μ f).aestronglyMeasurable
    (Eventually.of_forall (decreasingRearrangementReal_nonneg μ f)),
    lintegral_ofReal_decreasingRearrangementReal_Ioi hf]; exact (lintegral_ofReal_abs_lt_top hf).ne

/-- **`L¹` norm preservation of `decreasingRearrangementReal`**: for `Integrable f μ` on `(α, μ)`,
`∫ s in Set.Ioi 0, decreasingRearrangementReal μ f s = ∫ x, |f x| ∂μ`. -/
theorem integral_Ioi_decreasingRearrangementReal {f : α → ℝ} (hf : Integrable f μ) :
    ∫ s in Set.Ioi 0, decreasingRearrangementReal μ f s = ∫ x, |f x| ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (decreasingRearrangementReal_nonneg μ f))
      (measurable_decreasingRearrangementReal μ f).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ abs_nonneg (f x))
      hf.abs.aestronglyMeasurable, lintegral_ofReal_decreasingRearrangementReal_Ioi hf]

/-- For `0 ≤ᵐ[μ] f` and `Integrable f μ`,
`∫ s in Set.Ioi 0, decreasingRearrangementReal μ f s = ∫ x, f x ∂μ`. -/
theorem integral_Ioi_decreasingRearrangementReal_of_nonneg {f : α → ℝ} (hf : Integrable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) : ∫ s in Set.Ioi 0, decreasingRearrangementReal μ f s = ∫ x, f x ∂μ :=
  (integral_Ioi_decreasingRearrangementReal hf).trans
    (integral_congr_ae (hf0.mono fun _ ↦ abs_of_nonneg))

end IntegrableCalculus

/-! ### 3. Lorentz–Shimogaki `L¹` Rearrangement Contraction -/

section LorentzShimogaki

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma ennreal_edist_eq_add_tsub (a b : ℝ≥0∞) : edist a b = (a - b) + (b - a) := by
  rw [ENNReal.edist_eq_max]
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, max_eq_right zero_le]
  · rw [tsub_eq_zero_of_le h, add_zero, max_eq_left zero_le]

/-- **Lorentz–Shimogaki `L¹` rearrangement contraction (`ℝ≥0∞`-valued form)**: on an arbitrary
measure space `(α, μ)`, for any `μ`-a.e. measurable `f, g : α → ℝ≥0∞`,
`∫⁻ s in Set.Ioi 0, edist (f* s) (g* s) ≤ ∫⁻ x, edist (f x) (g x) ∂μ`. -/
theorem lintegral_edist_decreasingRearrangement_le {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ s in Set.Ioi (0 : ℝ),
      edist (μ.decreasingRearrangement f s) (μ.decreasingRearrangement g s) ≤
      ∫⁻ x, edist (f x) (g x) ∂μ := by
  set F := hf.mk f; set G := hg.mk g
  have hF : Measurable F := hf.measurable_mk; have hG : Measurable G := hg.measurable_mk
  have hed_congr : ∫⁻ x, edist (f x) (g x) ∂μ = ∫⁻ x, edist (F x) (G x) ∂μ :=
    lintegral_congr_ae ((hf.ae_eq_mk.and hg.ae_eq_mk).mono fun _ ⟨hx, hy⟩ ↦ by
      dsimp only; rw [hx, hy])
  rw [μ.decreasingRearrangement_congr_ae hf.ae_eq_mk,
    μ.decreasingRearrangement_congr_ae hg.ae_eq_mk, hed_congr]
  simp_rw [ennreal_edist_eq_add_tsub]
  rw [lintegral_add_left (f := fun s ↦
      μ.decreasingRearrangement F s - μ.decreasingRearrangement G s)
    ((μ.measurable_decreasingRearrangement F).sub (μ.measurable_decreasingRearrangement G)),
    lintegral_add_left (f := fun x ↦ F x - G x) (hF.sub hG)]
  exact add_le_add
    (PaperLib.MeasureTheory.lintegral_sub_decreasingRearrangement_le
      hF.aemeasurable hG.aemeasurable)
    (PaperLib.MeasureTheory.lintegral_sub_decreasingRearrangement_le
      hG.aemeasurable hF.aemeasurable)

private lemma edist_ofReal_eq_ofReal_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [ENNReal.edist_eq_max]
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), max_eq_right zero_le,
      ← ENNReal.ofReal_sub b ha, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), max_eq_left zero_le,
      ← ENNReal.ofReal_sub a hb, abs_of_nonneg (sub_nonneg.2 h)]

/-- **Lorentz–Shimogaki `L¹` rearrangement contraction (real-valued Bochner form)**: for integrable
`u, v : α → ℝ` on `(α, μ)`, `∫ s in Set.Ioi 0, |u*(s) - v*(s)| ≤ ∫ x, |u x - v x| ∂μ`. -/
theorem integral_abs_sub_decreasingRearrangementReal_le {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    ∫ s in Set.Ioi (0 : ℝ),
      |decreasingRearrangementReal μ u s - decreasingRearrangementReal μ v s| ≤
      ∫ x, |u x - v x| ∂μ := by
  let f : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |u x|
  let g : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |v x|
  have hf : AEMeasurable f μ := ENNReal.measurable_ofReal.comp_aemeasurable hu.abs.aemeasurable
  have hg : AEMeasurable g μ := ENNReal.measurable_ofReal.comp_aemeasurable hv.abs.aemeasurable
  have hLHS : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal |decreasingRearrangementReal μ u s - decreasingRearrangementReal μ v s| =
      ∫⁻ s in Ioi (0 : ℝ), edist (μ.decreasingRearrangement f s) (μ.decreasingRearrangement g s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [← edist_ofReal_eq_ofReal_abs_sub (decreasingRearrangementReal_nonneg μ u s)
        (decreasingRearrangementReal_nonneg μ v s),
        ofReal_decreasingRearrangementReal_eq hu hs, ofReal_decreasingRearrangementReal_eq hv hs]
  have hRHS : ∫⁻ x, edist (f x) (g x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal |u x - v x| ∂μ :=
    lintegral_mono fun x ↦ by
      rw [edist_ofReal_eq_ofReal_abs_sub (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub (u x) (v x))
  have hint_diff : Integrable
      (fun s ↦ |decreasingRearrangementReal μ u s - decreasingRearrangementReal μ v s|)
      (volume.restrict (Ioi 0)) :=
    ((integrableOn_decreasingRearrangementReal_Ioi hu).sub
      (integrableOn_decreasingRearrangementReal_Ioi hv)).abs
  have hL :=
    ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hR : ENNReal.ofReal (∫ x, |u x - v x| ∂μ) = ∫⁻ x, ENNReal.ofReal |u x - v x| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hu.sub hv).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).1 ?_
  rw [hL, hR, hLHS]; exact (lintegral_edist_decreasingRearrangement_le hf hg).trans hRHS

/-- **Cumulative `(0, t]` prefix `L¹` rearrangement contraction**: for integrable `u, v : α → ℝ`
on `(α, μ)` and `t : ℝ`, `∫ s in Set.Ioc 0 t, |u*(s) - v*(s)| ≤ ∫ x, |u x - v x| ∂μ`. -/
theorem setIntegral_abs_sub_decreasingRearrangementReal_Ioc_le {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (t : ℝ) :
    ∫ s in Set.Ioc 0 t,
      |decreasingRearrangementReal μ u s - decreasingRearrangementReal μ v s| ≤
      ∫ x, |u x - v x| ∂μ :=
  (setIntegral_mono_set (((integrableOn_decreasingRearrangementReal_Ioi hu).sub
      (integrableOn_decreasingRearrangementReal_Ioi hv)).abs)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) Ioc_subset_Ioi_self.eventuallySubset).trans
    (integral_abs_sub_decreasingRearrangementReal_le hu hv)

/-- **Interval-integral `0..t` prefix `L¹` rearrangement contraction**: for integrable
`u, v : α → ℝ` on `(α, μ)` and `0 ≤ t`,
`∫ s in (0 : ℝ)..t, |u*(s) - v*(s)| ≤ ∫ x, |u x - v x| ∂μ`. -/
theorem intervalIntegral_abs_sub_decreasingRearrangementReal_le {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
      |decreasingRearrangementReal μ u s - decreasingRearrangementReal μ v s| ≤
      ∫ x, |u x - v x| ∂μ := by
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_abs_sub_decreasingRearrangementReal_Ioc_le hu hv t

end LorentzShimogaki

/-! ### 4. Conjugate Tail Integration-by-Parts Identities and Cross-Space HLP Symmetry -/

section TailIdentitiesAndHLP

private lemma galois_tail_add_mul_eq_setIntegral_Ioc {φ ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hφ_nn : ∀ u, 0 ≤ φ u) (hψ_nn : ∀ r, 0 ≤ ψ r) (hψ_anti : AntitoneOn ψ (Ioi 0))
    (hgal : ∀ {u r : ℝ}, 0 < u → 0 < r → (r < φ u ↔ u < ψ r))
    (hφ_int : IntegrableOn φ (Ioi 0) volume) (hψ_int : IntegrableOn ψ (Ioi 0) volume)
    {t : ℝ} (ht : 0 < t) :
    (∫ r in Ioi t, ψ r) + t * ψ t = ∫ u in Ioc 0 (ψ t), φ u := by
  set b := ψ t; have hb0 : 0 ≤ b := hψ_nn t
  have hpoint : ∀ u ∈ Ioo 0 b,
      ENNReal.ofReal (φ u) = ENNReal.ofReal t + (volume.restrict (Ioi t)) {r | u < ψ r} := by
    intro u ⟨hu0, hub⟩
    have hvol_φ : (volume.restrict (Ioi (0 : ℝ))) {r | u < ψ r} = ENNReal.ofReal (φ u) := by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hψ_meas),
        show {r | u < ψ r} ∩ Ioi 0 = Ioo 0 (φ u) from ext fun r ↦
          ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hgal hu0 h2).2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨(hgal hu0 h1).1 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero]
    have hhead : {r | u < ψ r} ∩ Ioc 0 t = Ioc 0 t :=
      inter_eq_right.2 fun r ⟨hr0, hrt⟩ ↦ hub.trans_le (hψ_anti hr0 ht hrt)
    rw [← hvol_φ, ← Ioc_union_Ioi_eq_Ioi ht.le, Measure.restrict_union
      (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, add_apply]
    congr 1
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hψ_meas), hhead,
      Real.volume_Ioc, sub_zero]
  have hLHS_enn : ∫⁻ u in Ioc 0 b, ENNReal.ofReal (φ u) =
      ENNReal.ofReal (t * b) + ∫⁻ r in Ioi t, ENNReal.ofReal (ψ r) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioo hpoint,
      lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul ht.le]; congr 1
    have hzero_above : ∫⁻ u in Ioi 0, (volume.restrict (Ioi t)) {r | u < ψ r} =
        ∫⁻ u in Ioo 0 b, (volume.restrict (Ioi t)) {r | u < ψ r} := by
      rw [(Ioc_union_Ioi_eq_Ioi hb0).symm, lintegral_union measurableSet_Ioi
        (Ioc_disjoint_Ioi le_rfl), ← setLIntegral_congr Ioo_ae_eq_Ioc]
      have hvanish : ∫⁻ u in Ioi b, (volume.restrict (Ioi t)) {r | u < ψ r} = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioi fun u (hub : b < u) ↦ ?_
        have hemp : {r | u < ψ r} ∩ Ioi t = ∅ := eq_empty_of_forall_notMem
          fun r ⟨(h1 : u < ψ r), (h2 : t < r)⟩ ↦
            h1.not_ge ((hψ_anti ht (ht.trans h2) h2.le).trans hub.le)
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hψ_meas), hemp, measure_empty]
        rfl
      rw [hvanish, add_zero]
    rw [← hzero_above, ← lintegral_eq_lintegral_meas_lt (volume.restrict (Ioi t))
      (Eventually.of_forall hψ_nn) hψ_meas.aemeasurable]
  have hEq_ofReal :
      ENNReal.ofReal ((∫ r in Ioi t, ψ r) + t * b) = ENNReal.ofReal (∫ u in Ioc 0 b, φ u) := by
    rw [ENNReal.ofReal_add (integral_nonneg hψ_nn) (mul_nonneg ht.le hb0),
      ofReal_integral_eq_lintegral_ofReal (hψ_int.mono_set (Ioi_subset_Ioi ht.le))
        (Eventually.of_forall hψ_nn),
      ofReal_integral_eq_lintegral_ofReal (hφ_int.mono_set Ioc_subset_Ioi_self)
        (Eventually.of_forall hφ_nn), hLHS_enn, add_comm]
  have h1_nn : 0 ≤ (∫ r in Ioi t, ψ r) + t * b :=
    add_nonneg (integral_nonneg hψ_nn) (mul_nonneg ht.le hb0)
  simpa only [ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal (integral_nonneg hφ_nn)] using
    congrArg ENNReal.toReal hEq_ofReal

section SingleSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **First conjugate tail integration-by-parts identity**: for `Integrable f μ` on `(α, μ)` and
`t > 0`, `(∫ s in Set.Ioi t, distributionFun μ f s) + t * distributionFun μ f t =
  ∫ s in Set.Ioc 0 (distributionFun μ f t), decreasingRearrangementReal μ f s`. -/
theorem integral_Ioi_distributionFun_add_mul_eq {f : α → ℝ} (hf : Integrable f μ) {t : ℝ}
    (ht : 0 < t) :
    (∫ s in Set.Ioi t, distributionFun μ f s) + t * distributionFun μ f t =
      ∫ s in Set.Ioc 0 (distributionFun μ f t), decreasingRearrangementReal μ f s :=
  galois_tail_add_mul_eq_setIntegral_Ioc (measurable_distributionFun_any μ f)
    (decreasingRearrangementReal_nonneg μ f) (distributionFun_nonneg μ f)
    (antitoneOn_distributionFun_Ioi hf)
    (fun hu hr ↦ lt_decreasingRearrangementReal_iff_of_integrable hf hu hr)
    (integrableOn_decreasingRearrangementReal_Ioi hf) (integrableOn_distributionFun_Ioi hf) ht

/-- Interval-integral (`0..(distributionFun μ f t)`) form of the first conjugate tail identity. -/
theorem integral_Ioi_distributionFun_add_mul_eq_intervalIntegral {f : α → ℝ} (hf : Integrable f μ)
    {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioi t, distributionFun μ f s) + t * distributionFun μ f t =
      ∫ s in (0 : ℝ)..(distributionFun μ f t), decreasingRearrangementReal μ f s := by
  rw [intervalIntegral.integral_of_le (distributionFun_nonneg μ f t),
    integral_Ioi_distributionFun_add_mul_eq hf ht]

/-- **Second conjugate tail integration-by-parts identity**: for `Integrable f μ` on `(α, μ)` and
`t > 0`, `(∫ s in Set.Ioi t, decreasingRearrangementReal μ f s) +
  t * decreasingRearrangementReal μ f t =
  ∫ s in Set.Ioc 0 (decreasingRearrangementReal μ f t), distributionFun μ f s`. -/
theorem integral_Ioi_decreasingRearrangementReal_add_mul_eq {f : α → ℝ} (hf : Integrable f μ)
    {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioi t, decreasingRearrangementReal μ f s) +
        t * decreasingRearrangementReal μ f t =
      ∫ s in Set.Ioc 0 (decreasingRearrangementReal μ f t), distributionFun μ f s :=
  galois_tail_add_mul_eq_setIntegral_Ioc (measurable_decreasingRearrangementReal μ f)
    (distributionFun_nonneg μ f) (decreasingRearrangementReal_nonneg μ f)
    (antitoneOn_decreasingRearrangementReal_of_integrable hf)
    (fun hu hr ↦ (lt_decreasingRearrangementReal_iff_of_integrable hf hr hu).symm)
    (integrableOn_distributionFun_Ioi hf) (integrableOn_decreasingRearrangementReal_Ioi hf) ht

/-- Interval-integral (`0..(decreasingRearrangementReal μ f t)`) form of the second conjugate tail
identity. -/
theorem integral_Ioi_decreasingRearrangementReal_add_mul_eq_intervalIntegral {f : α → ℝ}
    (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioi t, decreasingRearrangementReal μ f s) +
        t * decreasingRearrangementReal μ f t =
      ∫ s in (0 : ℝ)..(decreasingRearrangementReal μ f t), distributionFun μ f s := by
  rw [intervalIntegral.integral_of_le (decreasingRearrangementReal_nonneg μ f t),
    integral_Ioi_decreasingRearrangementReal_add_mul_eq hf ht]

end SingleSpace

section CrossSpaceHLP

private lemma setIntegral_const_Ioo_eq {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (∫ _ in Ioo a b, t) = t * (b - a) := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab), smul_eq_mul, mul_comm]

private lemma setIntegral_Ioc_add_Ioc {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0) volume) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in Ioc 0 a, h u) + (∫ u in Ioc a b, h u) = ∫ u in Ioc 0 b, h u := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hh.mono_set Ioc_subset_Ioi_self) (hh.mono_set fun _ hu ↦ ha.trans_lt hu.1),
    Ioc_union_Ioc_eq_Ioc ha hab]

private lemma setIntegral_Ioc_add_Ioi {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0) volume) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ u in Ioc 0 t, h u) + (∫ u in Ioi t, h u) = ∫ u in Ioi (0 : ℝ), h u := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hh.mono_set Ioc_subset_Ioi_self) (hh.mono_set (Ioi_subset_Ioi ht)), Ioc_union_Ioi_eq_Ioi ht]

private lemma setIntegral_decreasingRearrangementReal_Ioc_le_tail_distributionFun_add_mul
    {β : Type*} [MeasurableSpace β] {ν : Measure β} {g : β → ℝ} (hg : Integrable g ν)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ u in Ioc 0 r, decreasingRearrangementReal ν g u ≤
      (∫ s in Ioi t, distributionFun ν g s) + t * r := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_mul, add_zero, integral_Ioi_distributionFun hg,
      ← integral_Ioi_decreasingRearrangementReal hg]
    exact setIntegral_mono_set (integrableOn_decreasingRearrangementReal_Ioi hg)
      (Eventually.of_forall fun _ ↦ decreasingRearrangementReal_nonneg ν g _)
      Ioc_subset_Ioi_self.eventuallySubset
  · set b := distributionFun ν g t
    have hb0 : 0 ≤ b := distributionFun_nonneg ν g t
    have hid1 := integral_Ioi_distributionFun_add_mul_eq hg ht_pos
    have hg_int := integrableOn_decreasingRearrangementReal_Ioi hg
    rcases le_or_gt b r with hbr | hrb
    · have hsplit := setIntegral_Ioc_add_Ioc hg_int hb0 hbr
      have hrem : ∫ u in Ioc b r, decreasingRearrangementReal ν g u ≤ t * (r - b) := by
        rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_const_Ioo_eq hbr t]
        exact setIntegral_mono_on (hg_int.mono_set fun u hu ↦ hb0.trans_lt hu.1)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun u ⟨hub, _⟩ ↦
            not_lt.1 ((lt_decreasingRearrangementReal_iff_of_integrable hg
              (hb0.trans_lt hub) ht_pos).not.2 hub.not_gt)
      linarith
    · have hsplit := setIntegral_Ioc_add_Ioc hg_int hr.le hrb.le
      have hrem : t * (b - r) ≤ ∫ u in Ioc r b, decreasingRearrangementReal ν g u := by
        rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_const_Ioo_eq hrb.le t]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hg_int.mono_set fun u hu ↦ hr.trans hu.1) measurableSet_Ioo fun u ⟨hru, hub⟩ ↦
            ((lt_decreasingRearrangementReal_iff_of_integrable hg (hr.trans hru) ht_pos).2 hub).le
      linarith

private lemma tail_decreasingRearrangementReal_add_mul_le_setIntegral_distributionFun_Ioc
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ)
    {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioi (distributionFun μ f r), decreasingRearrangementReal μ f u) +
        distributionFun μ f r * r ≤ ∫ s in Ioc 0 r, distributionFun μ f s := by
  set t := distributionFun μ f r; have ht0 : 0 ≤ t := distributionFun_nonneg μ f r
  have hm_int := integrableOn_distributionFun_Ioi hf
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · rw [← ht_zero, zero_mul, add_zero, integral_Ioi_decreasingRearrangementReal hf,
      ← integral_Ioi_distributionFun hf, ← setIntegral_Ioc_add_Ioi hm_int hr.le]
    have hvanish : ∫ s in Ioi r, distributionFun μ f s = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun s ↦ distributionFun_nonneg μ f s)
        (hm_int.mono_set (Ioi_subset_Ioi hr.le))).2 <|
        (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : r < s) ↦
          le_antisymm ((antitoneOn_distributionFun_Ioi hf hr (hr.trans hs) hs.le).trans_eq
            ht_zero.symm) (distributionFun_nonneg μ f s)
    rw [hvanish, add_zero]
  · set c := decreasingRearrangementReal μ f t
    have hc0 : 0 ≤ c := decreasingRearrangementReal_nonneg μ f t
    have hcr : c ≤ r := decreasingRearrangementReal_distributionFun_le_of_integrable hf hr
    have hid2 := integral_Ioi_decreasingRearrangementReal_add_mul_eq hf ht_pos
    have hsplit := setIntegral_Ioc_add_Ioc hm_int hc0 hcr
    have hrem : t * (r - c) ≤ ∫ s in Ioc c r, distributionFun μ f s := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_const_Ioo_eq hcr t]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hm_int.mono_set fun s hs ↦ hc0.trans_lt hs.1) measurableSet_Ioo fun s ⟨hcs, hsr⟩ ↦
          antitoneOn_distributionFun_Ioi hf (hc0.trans_lt hcs) hr hsr.le
    linarith

/-- **Cross-space Hardy–Littlewood–Pólya conjugate symmetry** (`Set.Ioc` form): on arbitrary
measure spaces `(α, μ)` and `(β, ν)`, if `f : α → ℝ` (`Integrable f μ`, `0 ≤ᵐ[μ] f`) and `g : β → ℝ`
(`Integrable g ν`, `0 ≤ᵐ[ν] g`) satisfy `∫ x, f x ∂μ = ∫ y, g y ∂ν` and
`∫ s in Set.Ioc 0 t, decreasingRearrangementReal μ f s ≤ ∫ s in Set.Ioc 0 t, distributionFun ν g s`
for all `t > 0`, then `∫ s in Set.Ioc 0 r, decreasingRearrangementReal ν g s ≤
  ∫ s in Set.Ioc 0 r, distributionFun μ f s` for all `r > 0`. -/
theorem setIntegral_decreasingRearrangementReal_le_distributionFun_symm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : Integrable g ν) (hg0 : 0 ≤ᵐ[ν] g) (hmean : ∫ x, f x ∂μ = ∫ y, g y ∂ν)
    (hle : ∀ t > 0, ∫ s in Set.Ioc 0 t, decreasingRearrangementReal μ f s ≤
      ∫ s in Set.Ioc 0 t, distributionFun ν g s) {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioc 0 r, decreasingRearrangementReal ν g s ≤
      ∫ s in Set.Ioc 0 r, distributionFun μ f s := by
  set t := distributionFun μ f r; have ht0 : 0 ≤ t := distributionFun_nonneg μ f r
  have htot_eq : ∫ u in Ioi (0 : ℝ), decreasingRearrangementReal μ f u =
      ∫ s in Ioi (0 : ℝ), distributionFun ν g s := by
    rw [integral_Ioi_decreasingRearrangementReal_of_nonneg hf hf0, hmean,
      integral_Ioi_distributionFun_of_nonneg hg hg0]
  have hpre_le : ∫ u in Ioc 0 t, decreasingRearrangementReal μ f u ≤
      ∫ s in Ioc 0 t, distributionFun ν g s :=
    (eq_or_lt_of_le ht0).elim (fun h0 ↦ by simp [← h0]) (hle t)
  have hf_split := setIntegral_Ioc_add_Ioi (integrableOn_decreasingRearrangementReal_Ioi hf) ht0
  have hν_split := setIntegral_Ioc_add_Ioi (integrableOn_distributionFun_Ioi hg) ht0
  have h1 := setIntegral_decreasingRearrangementReal_Ioc_le_tail_distributionFun_add_mul hg hr ht0
  have h3 := tail_decreasingRearrangementReal_add_mul_le_setIntegral_distributionFun_Ioc hf hr
  linarith

/-- **Cross-space Hardy–Littlewood–Pólya conjugate symmetry** (`0..r` `intervalIntegral` form):
for integrable nonnegative `f` on `(α, μ)` and `g` on `(β, ν)` with `∫ x, f x ∂μ = ∫ y, g y ∂ν`, if
`∫ s in (0 : ℝ)..t, decreasingRearrangementReal μ f s ≤ ∫ s in (0 : ℝ)..t, distributionFun ν g s`
for all `t > 0`, then `∫ s in (0 : ℝ)..r, decreasingRearrangementReal ν g s ≤
  ∫ s in (0 : ℝ)..r, distributionFun μ f s` for all `r > 0`. -/
theorem intervalIntegral_decreasingRearrangementReal_le_distributionFun_symm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : Integrable g ν) (hg0 : 0 ≤ᵐ[ν] g) (hmean : ∫ x, f x ∂μ = ∫ y, g y ∂ν)
    (hle : ∀ t > 0, ∫ s in (0 : ℝ)..t, decreasingRearrangementReal μ f s ≤
      ∫ s in (0 : ℝ)..t, distributionFun ν g s) {r : ℝ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r, decreasingRearrangementReal ν g s ≤
      ∫ s in (0 : ℝ)..r, distributionFun μ f s := by
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
  refine setIntegral_decreasingRearrangementReal_le_distributionFun_symm hf hf0 hg hg0 hmean
    (fun t ht ↦ ?_) hr
  simpa only [intervalIntegral.integral_of_le ht.le] using hle t ht

end CrossSpaceHLP
end TailIdentitiesAndHLP
end MeasureTheory

namespace PaperLib.MeasureTheory

section CrossSpaceHLPIff

/-- **Cross-space Hardy–Littlewood–Pólya conjugate symmetry** (`Set.Ioc` equivalence form): on
arbitrary measure spaces `(α, μ)` and `(β, ν)`, for integrable a.e. nonnegative `f : α → ℝ` and
`g : β → ℝ` with `∫ x, f x ∂μ = ∫ y, g y ∂ν`, cumulative `f* ≤ ν_g` holds on all `(0, t]` (`t > 0`)
if and only if `g* ≤ μ_f` holds on all `(0, r]` (`r > 0`). -/
theorem setIntegral_decreasingRearrangementReal_le_distributionFun_iff
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : Integrable g ν) (hg0 : 0 ≤ᵐ[ν] g) (hmean : ∫ x, f x ∂μ = ∫ y, g y ∂ν) :
    (∀ t > 0, ∫ s in Set.Ioc 0 t, decreasingRearrangementReal μ f s ≤
        ∫ s in Set.Ioc 0 t, distributionFun ν g s) ↔
      (∀ r > 0, ∫ s in Set.Ioc 0 r, decreasingRearrangementReal ν g s ≤
        ∫ s in Set.Ioc 0 r, distributionFun μ f s) :=
  ⟨fun h _ hr ↦ setIntegral_decreasingRearrangementReal_le_distributionFun_symm
      hf hf0 hg hg0 hmean h hr,
    fun h _ ht ↦ setIntegral_decreasingRearrangementReal_le_distributionFun_symm
      hg hg0 hf hf0 hmean.symm h ht⟩

/-- **Cross-space Hardy–Littlewood–Pólya conjugate symmetry** (`0..t` `intervalIntegral`
equivalence form): for integrable a.e. nonnegative `f` on `(α, μ)` and `g` on `(β, ν)` with
`∫ x, f x ∂μ = ∫ y, g y ∂ν`, cumulative `f* ≤ ν_g` holds on `0..t` (`t > 0`) if and only if
`g* ≤ μ_f` holds on `0..r` (`r > 0`). -/
theorem intervalIntegral_decreasingRearrangementReal_le_distributionFun_iff
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : Integrable g ν) (hg0 : 0 ≤ᵐ[ν] g) (hmean : ∫ x, f x ∂μ = ∫ y, g y ∂ν) :
    (∀ t > 0, ∫ s in (0 : ℝ)..t, decreasingRearrangementReal μ f s ≤
        ∫ s in (0 : ℝ)..t, distributionFun ν g s) ↔
      (∀ r > 0, ∫ s in (0 : ℝ)..r, decreasingRearrangementReal ν g s ≤
        ∫ s in (0 : ℝ)..r, distributionFun μ f s) :=
  ⟨fun h _ hr ↦ intervalIntegral_decreasingRearrangementReal_le_distributionFun_symm
      hf hf0 hg hg0 hmean h hr,
    fun h _ ht ↦ intervalIntegral_decreasingRearrangementReal_le_distributionFun_symm
      hg hg0 hf hf0 hmean.symm h ht⟩

end CrossSpaceHLPIff

end PaperLib.MeasureTheory
end
