/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.AnnihilatorDual
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.FourierInversion
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.WeilL1

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# General Poisson Summation Formula on Locally Compact Abelian Groups

Let $G$ be a locally compact Hausdorff abelian topological group, $H \le G$ a closed subgroup,
$\mu_G$ a regular Haar measure on $G$, and $\mu_H$ a regular Haar measure on $H$. Let
$\mu_{G/H} = \mathrm{weilQuotientMeasure}\ hH\ \mu_G\ \mu_H$ be the unique regular Haar measure on
$G / H$ determined by Weil's quotient integral formula, let $\mu_{\widehat{G/H}}$ be its Plancherel
measure on $\widehat{G / H}$, and let $\mu_{H^\perp}$ be the unique regular Haar measure on the
dual annihilator $H^\perp \le \widehat{G}$ pushing forward to $\mu_{\widehat{G/H}}$ along the
canonical topological group isomorphism $H^\perp \simeqₜ* \widehat{G / H}$.

This module establishes:

1. Local and inner-regular pullback of `weilQuotientMeasure`-null sets to `G` without any
   $\sigma$-finiteness assumption.
2. Existence, uniqueness, Haar invariance, and regularity of the annihilator Plancherel measure
   `PontryaginDual.annihilatorPlancherelMeasure`.
3. Pullback identification of the Fourier transform of the orbit average $f^H$ on $G / H$ with
   $\widehat{f}|_{H^\perp} \in C(H^\perp)$ for every $f \in L^1(G, \mu_G)$.
4. The almost-everywhere Poisson Summation Formula on $G / H$ (unconditionally), locally on every
   compact subset of $G$ (unconditionally), and globally $\mu_G$-a.e. on $G$ (under either
   `[μG.InnerRegular]` or `[SigmaFinite μG]`).
5. The pointwise Poisson Summation Formula for all $x \in G$ when $f^H$ is continuous, together
   with the necessity of continuity of $f^H$ whenever $\widehat{f}|_{H^\perp} \in L^1(H^\perp)$
   and the formula holds everywhere.

## Main declarations

* `MeasureTheory.measure_inter_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero`,
  `MeasureTheory.measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero_of_innerRegular`:
  local (on every compact set) and inner-regular global pullback of quotient null sets to `G`
  without $\sigma$-finiteness.
* `MeasureTheory.Integrable.ae_integrable_mul_subtype_restrict_isCompact`,
  `MeasureTheory.Integrable.ae_integrable_mul_subtype_group_of_innerRegular`: local and
  inner-regular $\mu_G$-a.e. fiber integrability of $h \mapsto f(g h)$ for $f \in L^1(G, E)$.
* `PontryaginDual.quotientPlancherelMeasure`, `PontryaginDual.annihilatorPlancherelMeasure`,
  `PontryaginDual.annihilatorPlancherelMeasure_unique`,
  `PontryaginDual.existsUnique_annihilatorPlancherelMeasure`: the canonical Plancherel measure on
  $\widehat{G / H}$ and its pullback Haar measure on $H^\perp$.
* `PontryaginDual.l1FourierTransform_quotientIntegral_dualAnnihilatorEquiv`,
  `PontryaginDual.l1FourierTransform_quotientIntegral_apply`,
  `PontryaginDual.continuous_l1FourierTransform_restrict_dualAnnihilator`,
  `PontryaginDual.integrable_l1FourierTransform_quotientIntegral_iff`,
  `PontryaginDual.l1InverseFourierTransform_quotientIntegral_eq`: identification of
  $\widehat{f^H}$ with $\widehat{f}|_{H^\perp} \in C(H^\perp)$ and transfer of inverse Fourier
  transforms.
* `PontryaginDual.poissonSummation_ae_quotient`,
  `PontryaginDual.poissonSummation_ae_restrict_isCompact`,
  `PontryaginDual.poissonSummation_ae_of_innerRegular`,
  `PontryaginDual.poissonSummation_ae`, `PontryaginDual.poissonSummation_ae_mul`: almost-everywhere
  Poisson Summation Formula on $G / H$, locally on compact subsets of $G$, and globally on $G$.
* `PontryaginDual.poissonSummation_of_continuous_quotientIntegral`,
  `PontryaginDual.poissonSummation_of_continuous`,
  `PontryaginDual.poissonSummation_of_continuous_inv`,
  `PontryaginDual.poissonSummation_one_of_continuous`: pointwise Poisson Summation Formula when
  $f^H$ is continuous.
* `PontryaginDual.continuous_annihilatorFourierIntegral`,
  `PontryaginDual.continuous_of_forall_poissonSummation`,
  `PontryaginDual.forall_poissonSummation_iff_continuous`: continuity of the annihilator Fourier
  integral and equivalence between everywhere validity of the Poisson Summation Formula and
  continuity of $f^H$.

## Source correspondence

* Situation D.1.2.6 (`quotientPlancherelMeasure`, `annihilatorPlancherelMeasure`, uniqueness).
* Theorem D.1.2.7 (1)–(3) (Poisson Summation Formula on locally compact abelian groups).
* Remark D.1.2.8 (continuity of the right-hand side and necessity of continuity of $f^H$).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

@[expose] public section
noncomputable section

/-! ### Section 1: Local and Inner-Regular Pullback of Quotient Null Sets -/

namespace MeasureTheory

section LocalNullPullback

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- Without any $\sigma$-finiteness hypothesis on `G`, the intersection of any compact set `K ⊆ G`
with the preimage of a `weilQuotientMeasure`-null set `T ⊆ G ⧸ H` has `μG`-measure zero. -/
theorem measure_inter_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {K : Set G} (hK : IsCompact K) {T : Set (G ⧸ H)}
    (hT : weilQuotientMeasure hH μG μH T = 0) :
    μG (K ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' T) = 0 := by
  have : IsClosed (H : Set G) := hH
  let ν := weilQuotientMeasure hH μG μH
  have : ν.Regular := weilQuotientMeasure_regular hH μG μH
  obtain ⟨W, hW_open, hKW, _, hW_comp⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let L : Set G := closure W
  let S : Set H := ((↑) : H → G) ⁻¹' ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (L ×ˢ L))
  have hS_comp : IsCompact S :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hW_comp.prod hW_comp).image (continuous_fst.inv.mul continuous_snd))
  let C : ℝ≥0∞ := μH S
  have hC_ne_top : C ≠ ∞ := hS_comp.measure_lt_top.ne
  have hfiber_le (x : G ⧸ H) : μH {h : H | Quotient.out x * (h : G) ∈ W} ≤ C := by
    by_cases hne : ({h : H | Quotient.out x * (h : G) ∈ W}).Nonempty
    · obtain ⟨h₀, hh₀⟩ := hne
      have hsub : {h : H | Quotient.out x * (h : G) ∈ W} ⊆ (fun h : H ↦ h₀⁻¹ * h) ⁻¹' S := by
        intro h hh
        refine ⟨(Quotient.out x * (h₀ : G), Quotient.out x * (h : G)),
          ⟨subset_closure hh₀, subset_closure hh⟩, ?_⟩
        simp [mul_assoc]
      calc μH {h : H | Quotient.out x * (h : G) ∈ W}
          ≤ μH ((fun h : H ↦ h₀⁻¹ * h) ⁻¹' S) := measure_mono hsub
        _ = C := measure_preimage_mul μH h₀⁻¹ S
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  refine le_antisymm ?_ zero_le
  have hbound : ∀ n : ℕ,
      μG (K ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' T) ≤ C * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨U, hTU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_of_lt T ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ (by
      rw [hT]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    let V : Set G := W ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' U
    have hV_open : IsOpen V := hW_open.inter (hU_open.preimage QuotientGroup.continuous_mk)
    have hsub : K ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' T ⊆ V :=
      inter_subset_inter hKW (preimage_mono hTU)
    have hq_le (x : G ⧸ H) :
        quotientLIntegral μH (V.indicator 1) x ≤ U.indicator (fun _ ↦ C) x := by
      rw [quotientLIntegral_indicator_one μH hV_open.measurableSet x]
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        have hsubW : {h : H | Quotient.out x * (h : G) ∈ V} ⊆
            {h : H | Quotient.out x * (h : G) ∈ W} := fun _ hh ↦ hh.1
        exact (measure_mono hsubW).trans (hfiber_le x)
      · rw [Set.indicator_of_notMem hx]
        have hemp : {h : H | Quotient.out x * (h : G) ∈ V} = ∅ := by
          ext h
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hh
          apply hx
          have hmk : ((Quotient.out x * (h : G) : G) : G ⧸ H) = x := by
            rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
              (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
          simpa [V, hmk] using hh.2
        rw [hemp, measure_empty]
    calc μG (K ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' T)
        ≤ μG V := measure_mono hsub
      _ = ∫⁻ x : G ⧸ H, quotientLIntegral μH (V.indicator 1) x ∂ν :=
          (lintegral_quotientLIntegral_indicator_isOpen hH μG μH hV_open).symm
      _ ≤ ∫⁻ x : G ⧸ H, U.indicator (fun _ ↦ C) x ∂ν := lintegral_mono hq_le
      _ = C * ν U := by rw [lintegral_indicator_const hU_open.measurableSet]
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := mul_le_mul_right hU_lt.le C
  have htend : Tendsto (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (Or.inr hC_ne_top))
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

/-- Under `[μG.InnerRegular]`, the preimage in `G` of a `weilQuotientMeasure`-null set in `G ⧸ H`
is `μG`-null without assuming $\sigma$-finiteness. -/
theorem measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero_of_innerRegular
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μG.InnerRegular] [μH.IsHaarMeasure] [μH.Regular]
    {T : Set (G ⧸ H)} (hT : weilQuotientMeasure hH μG μH T = 0) :
    μG ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' T) = 0 := by
  let ν := weilQuotientMeasure hH μG μH
  let T' : Set (G ⧸ H) := toMeasurable ν T
  have hT'_meas : MeasurableSet T' := measurableSet_toMeasurable ν T
  have hT'_null : ν T' = 0 := by rw [measure_toMeasurable, hT]
  let A : Set G := (QuotientGroup.mk : G → G ⧸ H) ⁻¹' T'
  have hA_meas : MeasurableSet A := hT'_meas.preimage QuotientGroup.continuous_mk.measurable
  have hA_zero : μG A = 0 := by
    rw [hA_meas.measure_eq_iSup_isCompact]
    refine le_antisymm (iSup₂_le fun K hKA ↦ iSup_le fun hK ↦ ?_) zero_le
    rw [← Set.inter_eq_left.mpr hKA]
    exact (measure_inter_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero
      hH μG μH hK hT'_null).le
  exact measure_mono_null (Set.preimage_mono (subset_toMeasurable ν T)) hA_zero

/-- For any `f ∈ L¹(G, E)` and any compact set `K ⊆ G`, the fiber restriction `h ↦ f (g * h)` is
`μH`-integrable for `μG.restrict K`-almost every `g : G` (no $\sigma$-finiteness required). -/
theorem Integrable.ae_integrable_mul_subtype_restrict_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] {K : Set G} (hK : IsCompact K) :
    ∀ᵐ g ∂(μG.restrict K), Integrable (fun h : H ↦ f (g * (h : G))) μH := by
  let T : Set (G ⧸ H) := {x | ¬ Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH}
  have hT_null : weilQuotientMeasure hH μG μH T = 0 :=
    ae_iff.mp (hf.ae_integrable_mul_subtype hH μH)
  have hpre_null :=
    measure_inter_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero hH μG μH hK hT_null
  rw [ae_iff, Measure.restrict_apply' hK.isClosed.measurableSet, Set.inter_comm]
  refine measure_mono_null ?_ hpre_null
  intro g hg
  refine ⟨hg.1, ?_⟩
  change ¬ Integrable (fun h : H ↦ f (Quotient.out (g : G ⧸ H) * (h : G))) μH
  intro hint
  apply hg.2
  have hrel : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' (g : G ⧸ H)
  let h₀ : H := ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, hrel⟩
  have hmul : (fun h : H ↦ f (g * (h : G))) =
      fun h : H ↦ f (Quotient.out (g : G ⧸ H) * ((h₀ * h : H) : G)) := by
    ext h; simp [h₀, mul_assoc]
  rw [hmul]
  exact hint.comp_mul_left h₀

/-- Under `[μG.InnerRegular]`, for any `f ∈ L¹(G, E)`, the fiber restriction `h ↦ f (g * h)` is
`μH`-integrable for `μG`-almost every `g : G`. -/
theorem Integrable.ae_integrable_mul_subtype_group_of_innerRegular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μG : Measure G} {f : G → E}
    (hf : Integrable f μG) (hH : IsClosed (H : Set G)) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μG.InnerRegular] [μH.IsHaarMeasure] [μH.Regular] :
    ∀ᵐ g ∂μG, Integrable (fun h : H ↦ f (g * (h : G))) μH := by
  let T : Set (G ⧸ H) := {x | ¬ Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH}
  have hT_null : weilQuotientMeasure hH μG μH T = 0 :=
    ae_iff.mp (hf.ae_integrable_mul_subtype hH μH)
  have hpre_null :=
    measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero_of_innerRegular hH μG μH hT_null
  rw [ae_iff]
  refine measure_mono_null (fun g hg ↦ ?_) hpre_null
  change ¬ Integrable (fun h : H ↦ f (Quotient.out (g : G ⧸ H) * (h : G))) μH
  intro hint
  apply hg
  have hrel : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' (g : G ⧸ H)
  let h₀ : H := ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, hrel⟩
  have hmul : (fun h : H ↦ f (g * (h : G))) =
      fun h : H ↦ f (Quotient.out (g : G ⧸ H) * ((h₀ * h : H) : G)) := by
    ext h; simp [h₀, mul_assoc]
  rw [hmul]
  exact hint.comp_mul_left h₀

end LocalNullPullback

end MeasureTheory

/-! ### Section 2: Annihilator Plancherel Measure and Fourier Transform Pullback -/

namespace PontryaginDual

section AnnihilatorPlancherel

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
  [MeasurableSpace (PontryaginDual (G ⧸ H))] [BorelSpace (PontryaginDual (G ⧸ H))]

/-- The canonical Plancherel measure on `PontryaginDual (G ⧸ H)` dual to the Weil quotient Haar
measure `weilQuotientMeasure hH μG μH`. -/
def quotientPlancherelMeasure (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] : Measure (PontryaginDual (G ⧸ H)) :=
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
    weilQuotientMeasure_isHaarMeasure hH μG μH
  have : (weilQuotientMeasure hH μG μH).Regular :=
    weilQuotientMeasure_regular hH μG μH
  plancherelMeasure (weilQuotientMeasure hH μG μH)

/-- Definitional unfolding of `quotientPlancherelMeasure`. -/
theorem quotientPlancherelMeasure_def (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    have : IsClosed (H : Set G) := hH
    have : (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
      weilQuotientMeasure_isHaarMeasure hH μG μH
    have : (weilQuotientMeasure hH μG μH).Regular :=
      weilQuotientMeasure_regular hH μG μH
    quotientPlancherelMeasure hH μG μH = plancherelMeasure (weilQuotientMeasure hH μG μH) :=
  rfl

/-- `quotientPlancherelMeasure` is a regular Borel measure on `PontryaginDual (G ⧸ H)`. -/
instance quotientPlancherelMeasure_regular (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (quotientPlancherelMeasure hH μG μH).Regular := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
    weilQuotientMeasure_isHaarMeasure hH μG μH
  have : (weilQuotientMeasure hH μG μH).Regular :=
    weilQuotientMeasure_regular hH μG μH
  rw [quotientPlancherelMeasure_def]
  infer_instance

/-- `quotientPlancherelMeasure` is a Haar measure on `PontryaginDual (G ⧸ H)`. -/
instance quotientPlancherelMeasure_isHaarMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (quotientPlancherelMeasure hH μG μH).IsHaarMeasure := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
    weilQuotientMeasure_isHaarMeasure hH μG μH
  have : (weilQuotientMeasure hH μG μH).Regular :=
    weilQuotientMeasure_regular hH μG μH
  rw [quotientPlancherelMeasure_def]
  infer_instance

variable [MeasurableSpace (PontryaginDual G)]

/-- The canonical Haar measure on `dualAnnihilator H` obtained by pulling back the Plancherel
measure `quotientPlancherelMeasure hH μG μH` on `PontryaginDual (G ⧸ H)` along the canonical
topological group isomorphism `dualAnnihilatorEquivQuotientDual hH`. -/
def annihilatorPlancherelMeasure (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] : Measure (dualAnnihilator H) :=
  annihilatorMeasure hH (quotientPlancherelMeasure hH μG μH)

/-- Definitional unfolding of `annihilatorPlancherelMeasure`. -/
theorem annihilatorPlancherelMeasure_def (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    annihilatorPlancherelMeasure hH μG μH =
      annihilatorMeasure hH (quotientPlancherelMeasure hH μG μH) :=
  rfl

variable [BorelSpace (PontryaginDual G)]

/-- `annihilatorPlancherelMeasure` is a regular Borel measure on `dualAnnihilator H`. -/
instance annihilatorPlancherelMeasure_regular (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (annihilatorPlancherelMeasure hH μG μH).Regular := by
  rw [annihilatorPlancherelMeasure_def]
  infer_instance

/-- `annihilatorPlancherelMeasure` is a Haar measure on `dualAnnihilator H`. -/
instance annihilatorPlancherelMeasure_isHaarMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (annihilatorPlancherelMeasure hH μG μH).IsHaarMeasure := by
  rw [annihilatorPlancherelMeasure_def]
  infer_instance

/-- Pushing `annihilatorPlancherelMeasure hH μG μH` forward along
`dualAnnihilatorEquivQuotientDual hH` yields `quotientPlancherelMeasure hH μG μH`. -/
@[simp]
theorem map_dualAnnihilatorEquivQuotientDual_annihilatorPlancherelMeasure
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (annihilatorPlancherelMeasure hH μG μH).map (dualAnnihilatorEquivQuotientDual hH) =
      quotientPlancherelMeasure hH μG μH :=
  map_dualAnnihilatorEquivQuotientDual_annihilatorMeasure hH _

/-- Uniqueness of `annihilatorPlancherelMeasure`: any measure on `dualAnnihilator H` whose
pushforward along `dualAnnihilatorEquivQuotientDual hH` equals `quotientPlancherelMeasure hH μG μH`
must equal `annihilatorPlancherelMeasure hH μG μH`. -/
theorem annihilatorPlancherelMeasure_unique (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure]
    (μ : Measure (dualAnnihilator H))
    (hμ : μ.map (dualAnnihilatorEquivQuotientDual hH) = quotientPlancherelMeasure hH μG μH) :
    μ = annihilatorPlancherelMeasure hH μG μH :=
  annihilatorMeasure_unique hH (quotientPlancherelMeasure hH μG μH) μ hμ

/-- Existence and uniqueness of the regular Haar measure on `dualAnnihilator H` pulling back the
Plancherel measure on `PontryaginDual (G ⧸ H)`. -/
theorem existsUnique_annihilatorPlancherelMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    ∃! μ : Measure (dualAnnihilator H),
      μ.Regular ∧ μ.IsHaarMeasure ∧
        μ.map (dualAnnihilatorEquivQuotientDual hH) = quotientPlancherelMeasure hH μG μH :=
  ⟨annihilatorPlancherelMeasure hH μG μH,
    ⟨inferInstance, inferInstance,
      map_dualAnnihilatorEquivQuotientDual_annihilatorPlancherelMeasure hH μG μH⟩,
    fun μ ⟨_, _, hμ⟩ ↦ annihilatorPlancherelMeasure_unique hH μG μH μ hμ⟩

end AnnihilatorPlancherel

/-! ### Section 3: Fourier Transform of Orbit Averages and Poisson Summation -/

section PoissonSummation

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

/-- For `f ∈ L¹(G, μG)`, the restriction of `l1FourierTransform μG f` to `dualAnnihilator H` is
continuous. -/
theorem continuous_l1FourierTransform_restrict_dualAnnihilator
    (μG : Measure G) [μG.Regular] {f : G → ℂ} (hf : Integrable f μG) :
    Continuous (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1) :=
  (continuous_l1FourierTransform hf).comp continuous_subtype_val

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

omit [T2Space G] in
private lemma quotientIntegral_mk_eq_inv_integral
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]
    (f : G → ℂ) (x : G) :
    quotientIntegral μH f (x : G ⧸ H) = ∫ h : H, f ((h : G)⁻¹ * x) ∂μH := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  exact quotientIntegral_mk_inv μH f x

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- **Pullback of the Fourier transform of the orbit average** (Poisson Summation, Part 1):
for any `f ∈ L¹(G, μG)` and `χ ∈ H^⊥`, the Fourier transform of `quotientIntegral μH f` on `G ⧸ H`
evaluated at `dualAnnihilatorEquivQuotientDual hH χ` equals `l1FourierTransform μG f χ.1`. -/
theorem l1FourierTransform_quotientIntegral_dualAnnihilatorEquiv
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG) (χ : dualAnnihilator H) :
    l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f)
        (dualAnnihilatorEquivQuotientDual hH χ) =
      l1FourierTransform μG f χ.1 := by
  have hfχ : Integrable (fun g : G ↦ f g * star (χ.1 g : ℂ)) μG :=
    integrable_mul_star_char hf χ.1
  rw [l1FourierTransform_def, l1FourierTransform_def, ← hfχ.integral_quotientIntegral_eq hH μH]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [quotientIntegral_def, quotientIntegral_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  have hval : (dualAnnihilatorEquivQuotientDual hH χ x : Circle) =
      χ.1 (Quotient.out x * (h : G)) := by
    have hx : x = ((Quotient.out x : G) : G ⧸ H) := (QuotientGroup.out_eq' x).symm
    conv_lhs => rw [hx]
    rw [dualAnnihilatorEquivQuotientDual_apply_mk, _root_.map_mul,
      (mem_dualAnnihilator_iff.mp χ.2) (h : G) h.2, mul_one]
  rw [hval]

/-- Equivalent form of `l1FourierTransform_quotientIntegral_dualAnnihilatorEquiv` indexed by
characters `ψ : PontryaginDual (G ⧸ H)`. -/
theorem l1FourierTransform_quotientIntegral_apply
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG) (ψ : PontryaginDual (G ⧸ H)) :
    l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f) ψ =
      l1FourierTransform μG f (quotientDualEquivDualAnnihilator hH ψ).1 := by
  have h := l1FourierTransform_quotientIntegral_dualAnnihilatorEquiv hH μG μH hf
    (quotientDualEquivDualAnnihilator hH ψ)
  have hinv : dualAnnihilatorEquivQuotientDual hH (quotientDualEquivDualAnnihilator hH ψ) = ψ := by
    rw [← dualAnnihilatorEquivQuotientDual_symm]
    exact (dualAnnihilatorEquivQuotientDual hH).apply_symm_apply ψ
  rwa [hinv] at h

variable [MeasurableSpace (PontryaginDual (G ⧸ H))] [BorelSpace (PontryaginDual (G ⧸ H))]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- Integrability of the Fourier transform of `quotientIntegral μH f` with respect to
`quotientPlancherelMeasure hH μG μH` is equivalent to integrability of
`(l1FourierTransform μG f)|_{H^⊥}` with respect to `annihilatorPlancherelMeasure hH μG μH`. -/
theorem integrable_l1FourierTransform_quotientIntegral_iff
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG) :
    Integrable (l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f))
        (quotientPlancherelMeasure hH μG μH) ↔
      Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
        (annihilatorPlancherelMeasure hH μG μH) := by
  rw [annihilatorPlancherelMeasure_def, integrable_annihilatorMeasure_iff]
  have heq : (fun ψ : PontryaginDual (G ⧸ H) ↦
        l1FourierTransform μG f (quotientDualEquivDualAnnihilator hH ψ).1) =
      l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f) :=
    funext fun ψ ↦ (l1FourierTransform_quotientIntegral_apply hH μG μH hf ψ).symm
  rw [heq]

/-- Transfer of the inverse Fourier transform of `quotientIntegral μH f` on `G ⧸ H` to an integral
over `dualAnnihilator H` against `annihilatorPlancherelMeasure hH μG μH`. -/
theorem l1InverseFourierTransform_quotientIntegral_eq
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG) (q : G ⧸ H) :
    l1InverseFourierTransform (quotientPlancherelMeasure hH μG μH)
        (l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f)) q =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * ((dualAnnihilatorEquivQuotientDual hH χ) q : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH) := by
  rw [annihilatorPlancherelMeasure_def, integral_annihilatorMeasure, l1InverseFourierTransform_def]
  refine integral_congr_ae (.of_forall fun ψ ↦ ?_)
  dsimp only
  have hinv : dualAnnihilatorEquivQuotientDual hH (quotientDualEquivDualAnnihilator hH ψ) = ψ := by
    rw [← dualAnnihilatorEquivQuotientDual_symm]
    exact (dualAnnihilatorEquivQuotientDual hH).apply_symm_apply ψ
  rw [l1FourierTransform_quotientIntegral_apply hH μG μH hf ψ, hinv]

/-- Evaluation of `l1InverseFourierTransform_quotientIntegral_eq` at a coset `(x : G ⧸ H)`. -/
theorem l1InverseFourierTransform_quotientIntegral_mk
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG) (x : G) :
    l1InverseFourierTransform (quotientPlancherelMeasure hH μG μH)
        (l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f))
        (x : G ⧸ H) =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH) := by
  rw [l1InverseFourierTransform_quotientIntegral_eq hH μG μH hf (x : G ⧸ H)]
  exact integral_congr_ae (.of_forall fun χ ↦ by simp)

/-- **Almost-everywhere Poisson Summation Formula on `G ⧸ H`** (no $\sigma$-finiteness required):
if `f ∈ L¹(G, μG)` and `(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})`, then for
`weilQuotientMeasure`-almost every `q : G ⧸ H`, `quotientIntegral μH f q` equals the annihilator
Fourier integral over `dualAnnihilator H`. -/
theorem poissonSummation_ae_quotient
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH)) :
    ∀ᵐ q ∂(weilQuotientMeasure hH μG μH),
      quotientIntegral μH f q =
        ∫ χ : dualAnnihilator H,
          l1FourierTransform μG f χ.1 * ((dualAnnihilatorEquivQuotientDual hH χ) q : ℂ)
            ∂(annihilatorPlancherelMeasure hH μG μH) := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
    weilQuotientMeasure_isHaarMeasure hH μG μH
  have : (weilQuotientMeasure hH μG μH).Regular :=
    weilQuotientMeasure_regular hH μG μH
  have hq_int : Integrable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) :=
    hf.integrable_quotientIntegral hH μH
  have hq_hat : Integrable
      (l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f))
      (plancherelMeasure (weilQuotientMeasure hH μG μH)) :=
    (integrable_l1FourierTransform_quotientIntegral_iff hH μG μH hf).mpr hf_hat
  filter_upwards [ae_eq_l1InverseFourierTransform_l1FourierTransform
    (weilQuotientMeasure hH μG μH) hq_int hq_hat] with q hq
  exact hq.trans (l1InverseFourierTransform_quotientIntegral_eq hH μG μH hf q)

private lemma poissonSummation_ae_of_null_preimage
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    {ν : Measure G}
    (hnull : ∀ T : Set (G ⧸ H), weilQuotientMeasure hH μG μH T = 0 →
      ν ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' T) = 0) :
    ∀ᵐ x ∂ν,
      ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
        ∫ χ : dualAnnihilator H,
          l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
            ∂(annihilatorPlancherelMeasure hH μG μH) := by
  have hpre := hnull _ (ae_iff.mp (poissonSummation_ae_quotient hH μG μH hf hf_hat))
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hpre
  change quotientIntegral μH f (x : G ⧸ H) ≠ _
  simpa [quotientIntegral_mk_eq_inv_integral hH μH f x] using hx

/-- **Local almost-everywhere Poisson Summation Formula on `G`** (no $\sigma$-finiteness
required): for every compact set `K ⊆ G`, the Poisson Summation Formula holds for
`μG.restrict K`-almost every `x : G`. -/
theorem poissonSummation_ae_restrict_isCompact
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    {K : Set G} (hK : IsCompact K) :
    ∀ᵐ x ∂(μG.restrict K),
      ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
        ∫ χ : dualAnnihilator H,
          l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
            ∂(annihilatorPlancherelMeasure hH μG μH) :=
  poissonSummation_ae_of_null_preimage hH μG μH hf hf_hat fun T hT ↦ by
    rw [Measure.restrict_apply' hK.isClosed.measurableSet, Set.inter_comm]
    exact measure_inter_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero hH μG μH hK hT

/-- **Almost-everywhere Poisson Summation Formula on `G` under `[μG.InnerRegular]`**:
if `f ∈ L¹(G, μG)` and `(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})`, then
`∫ h : H, f ((h : G)⁻¹ * x) ∂μH = ∫ χ : dualAnnihilator H, f̂(χ) * χ(x) ∂μ_{H^⊥}` holds for
`μG`-almost every `x : G`. -/
theorem poissonSummation_ae_of_innerRegular
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μG.InnerRegular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH)) :
    ∀ᵐ x ∂μG,
      ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
        ∫ χ : dualAnnihilator H,
          l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
            ∂(annihilatorPlancherelMeasure hH μG μH) :=
  poissonSummation_ae_of_null_preimage hH μG μH hf hf_hat fun _ hT ↦
    measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero_of_innerRegular hH μG μH hT

/-- **Almost-everywhere Poisson Summation Formula on `G` under `[SigmaFinite μG]`**:
if `f ∈ L¹(G, μG)` and `(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})`, then
`∫ h : H, f ((h : G)⁻¹ * x) ∂μH = ∫ χ : dualAnnihilator H, f̂(χ) * χ(x) ∂μ_{H^⊥}` holds for
`μG`-almost every `x : G`. -/
theorem poissonSummation_ae
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH)) :
    ∀ᵐ x ∂μG,
      ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
        ∫ χ : dualAnnihilator H,
          l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
            ∂(annihilatorPlancherelMeasure hH μG μH) :=
  poissonSummation_ae_of_null_preimage hH μG μH hf hf_hat fun _ hT ↦
    measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero hH μG μH hT

/-- Equivalent form of `poissonSummation_ae` written with `f ((h : G) * x)` in place of
`f ((h : G)⁻¹ * x)`. -/
theorem poissonSummation_ae_mul
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH)) :
    ∀ᵐ x ∂μG,
      ∫ h : H, f ((h : G) * x) ∂μH =
        ∫ χ : dualAnnihilator H,
          l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
            ∂(annihilatorPlancherelMeasure hH μG μH) := by
  filter_upwards [poissonSummation_ae hH μG μH hf hf_hat] with x hx
  rw [← quotientIntegral_mk_comm μH f x, quotientIntegral_mk_eq_inv_integral hH μH f x]
  exact hx

/-- **Pointwise Poisson Summation Formula** (via continuity on `G ⧸ H`, no $\sigma$-finiteness
required): if `f ∈ L¹(G, μG)`, `(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})`, and
`quotientIntegral μH f` is continuous on `G ⧸ H`, then the Poisson Summation Formula holds for
every `x : G`. -/
theorem poissonSummation_of_continuous_quotientIntegral
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    (hcont : Continuous (quotientIntegral μH f)) (x : G) :
    ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH) := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
    weilQuotientMeasure_isHaarMeasure hH μG μH
  have : (weilQuotientMeasure hH μG μH).Regular :=
    weilQuotientMeasure_regular hH μG μH
  have hq_int : Integrable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) :=
    hf.integrable_quotientIntegral hH μH
  have hq_hat : Integrable
      (l1FourierTransform (weilQuotientMeasure hH μG μH) (quotientIntegral μH f))
      (plancherelMeasure (weilQuotientMeasure hH μG μH)) :=
    (integrable_l1FourierTransform_quotientIntegral_iff hH μG μH hf).mpr hf_hat
  rw [← quotientIntegral_mk_eq_inv_integral hH μH f x]
  exact (eq_l1InverseFourierTransform_l1FourierTransform_of_continuous
    (weilQuotientMeasure hH μG μH) hcont hq_int hq_hat (x : G ⧸ H)).trans
    (l1InverseFourierTransform_quotientIntegral_mk hH μG μH hf x)

/-- **Pointwise Poisson Summation Formula** (via continuity of `x ↦ ∫ h : H, f (h * x) ∂μH` on
`G`, no $\sigma$-finiteness required): if `f ∈ L¹(G, μG)`,
`(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})`, and `x ↦ ∫ h : H, f (h * x) ∂μH` is
continuous on `G`, then the Poisson Summation Formula holds for every `x : G`. -/
theorem poissonSummation_of_continuous
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    (hcont : Continuous (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH)) (x : G) :
    ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH) := by
  have hq_cont : Continuous (quotientIntegral μH f) := by
    rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
    have hcomp : quotientIntegral μH f ∘ (QuotientGroup.mk : G → G ⧸ H) =
        fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH :=
      funext fun g ↦ quotientIntegral_mk_comm μH f g
    rwa [hcomp]
  exact poissonSummation_of_continuous_quotientIntegral hH μG μH hf hf_hat hq_cont x

/-- Variant of `poissonSummation_of_continuous` assuming continuity of
`x ↦ ∫ h : H, f (h⁻¹ * x) ∂μH`. -/
theorem poissonSummation_of_continuous_inv
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    (hcont : Continuous (fun x : G ↦ ∫ h : H, f ((h : G)⁻¹ * x) ∂μH)) (x : G) :
    ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH) := by
  have hcont' : Continuous (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH) := by
    have heq : (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH) =
        fun x : G ↦ ∫ h : H, f ((h : G)⁻¹ * x) ∂μH :=
      funext fun g ↦ by
        rw [← quotientIntegral_mk_comm μH f g, quotientIntegral_mk_eq_inv_integral hH μH f g]
    rwa [heq]
  exact poissonSummation_of_continuous hH μG μH hf hf_hat hcont' x

/-- **Pointwise Poisson Summation Formula at the identity**: under the hypotheses of
`poissonSummation_of_continuous`,
`∫ h : H, f (h : G) ∂μH = ∫ χ : dualAnnihilator H, l1FourierTransform μG f χ.1 ∂μ_{H^⊥}`. -/
theorem poissonSummation_one_of_continuous
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    (hcont : Continuous (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH)) :
    ∫ h : H, f (h : G) ∂μH =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 ∂(annihilatorPlancherelMeasure hH μG μH) := by
  have h1 := poissonSummation_of_continuous hH μG μH hf hf_hat hcont 1
  rw [← quotientIntegral_mk_eq_inv_integral hH μH f 1, quotientIntegral_mk_comm μH f 1] at h1
  simpa using h1

/-- **Continuity of the annihilator Fourier integral**: for any `F ∈ L¹(H^⊥, μ_{H^⊥})`, the
function `x ↦ ∫ χ : dualAnnihilator H, F χ * (χ.1 x : ℂ) ∂μ_{H^⊥}` is continuous on `G`. -/
theorem continuous_annihilatorFourierIntegral
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure]
    {F : dualAnnihilator H → ℂ}
    (hF : Integrable F (annihilatorPlancherelMeasure hH μG μH)) :
    Continuous (fun x : G ↦
      ∫ χ : dualAnnihilator H, F χ * (χ.1 x : ℂ) ∂(annihilatorPlancherelMeasure hH μG μH)) := by
  have : IsClosed (H : Set G) := hH
  let F' : PontryaginDual (G ⧸ H) → ℂ := fun ψ ↦ F (quotientDualEquivDualAnnihilator hH ψ)
  have hF' : Integrable F' (quotientPlancherelMeasure hH μG μH) :=
    (integrable_annihilatorMeasure_iff hH (quotientPlancherelMeasure hH μG μH) F).mp hF
  have heq : (fun x : G ↦
      ∫ χ : dualAnnihilator H, F χ * (χ.1 x : ℂ) ∂(annihilatorPlancherelMeasure hH μG μH)) =
      l1InverseFourierTransform (quotientPlancherelMeasure hH μG μH) F' ∘
        (QuotientGroup.mk : G → G ⧸ H) := by
    ext x
    rw [Function.comp_apply, annihilatorPlancherelMeasure_def, integral_annihilatorMeasure,
      l1InverseFourierTransform_def]
    exact integral_congr_ae (.of_forall fun ψ ↦ by simp [F'])
  rw [heq]
  exact (continuous_l1InverseFourierTransform hF').comp QuotientGroup.continuous_mk

/-- **Necessity of continuity for everywhere Poisson summation**: if
`(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})` and the Poisson Summation Formula holds for
every `x : G`, then `x ↦ ∫ h : H, f (h * x) ∂μH` is necessarily continuous on `G`. -/
theorem continuous_of_forall_poissonSummation
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] [μH.Regular] {f : G → ℂ}
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH))
    (hpsf : ∀ x : G, ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH)) :
    Continuous (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH) := by
  have heq : (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH) =
      fun x : G ↦ ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH) :=
    funext fun x ↦ by
      rw [← quotientIntegral_mk_comm μH f x, quotientIntegral_mk_eq_inv_integral hH μH f x, hpsf x]
  rw [heq]
  exact continuous_annihilatorFourierIntegral hH μG μH hf_hat

/-- **Exact characterization of everywhere Poisson summation**: for `f ∈ L¹(G, μG)` with
`(l1FourierTransform μG f)|_{H^⊥} ∈ L¹(H^⊥, μ_{H^⊥})`, the Poisson Summation Formula holds for
every `x : G` if and only if `x ↦ ∫ h : H, f (h * x) ∂μH` is continuous on `G`. -/
theorem forall_poissonSummation_iff_continuous
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (fun χ : dualAnnihilator H ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure hH μG μH)) :
    (∀ x : G, ∫ h : H, f ((h : G)⁻¹ * x) ∂μH =
      ∫ χ : dualAnnihilator H,
        l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
          ∂(annihilatorPlancherelMeasure hH μG μH)) ↔
      Continuous (fun x : G ↦ ∫ h : H, f ((h : G) * x) ∂μH) :=
  ⟨continuous_of_forall_poissonSummation hH μG μH hf_hat,
    poissonSummation_of_continuous hH μG μH hf hf_hat⟩

end PoissonSummation

end PontryaginDual

end
