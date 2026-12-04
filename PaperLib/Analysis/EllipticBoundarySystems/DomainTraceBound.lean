/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.HalfSpaceTrace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

/-!
# Fractional $H^{1/2}(\partial\Omega)$ Trace Inequality on Bounded Lipschitz Domains

This file lifts the flat half-space fractional Slobodeckij trace inequality
(`TauCeti.PDE.gagliardoSeminorm_halfSpaceTrace_le`) to any bounded Lipschitz domain
`Ω ⊆ WithLp 2 (ℝ × E)` via a finite smooth partition of unity adapted to Lipschitz boundary charts.

## Main results

* `TauCeti.PDE.frontier_surfaceMeasure_lt_top`: the surface measure of `frontier Ω` is finite on
  any bounded Lipschitz domain.
* `TauCeti.PDE.exists_gagliardoSeminorm_frontierTrace_le`: there exists `C > 0` such that
  `[W1p.frontierTrace ... u]_{H^{1/2}(∂Ω)} ≤ C * ‖u‖_{W^{1,2}(Ω)}` for all `u ∈ W^{1,2}(Ω)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal

section DomainTraceBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized surface measure of the frontier of a bounded Lipschitz domain is finite. -/
theorem frontier_surfaceMeasure_lt_top
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))) < ⊤ := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨_, _, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose _ _ _ _ hs using hψ
  have hcov :
      frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
        ⋃ i : t, frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e i ⁻¹' normalCylinder (a i) (b i) := by
    intro x hxF
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hxF).2 (hψ₀Ω hxs)
    have h1 : ∑ i : t, ψ i x = 1 := by
      have htot := hsum x (frontier_subset_closure hxF)
      linarith
    have hex : ∃ i : t, ψ i x ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : t, ψ i x = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      linarith
    obtain ⟨i, hi⟩ := hex
    exact mem_iUnion.mpr ⟨i, hxF, hs i (subset_tsupport _ hi)⟩
  have hpatch_lt (i : t) :
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e i ⁻¹' normalCylinder (a i) (b i)) < ⊤ := by
    have hsub : normalGraphEmbedding (φ i) ⁻¹' normalCylinder (a i) (b i) ⊆
        ball (0 : E) (b i) := by
      intro y hy
      rw [mem_preimage, mem_normalCylinder, normalGraphEmbedding_snd] at hy
      exact mem_ball_zero_iff.mpr hy.2.2
    have hvol_lt :
        (volume : Measure E)
          (normalGraphEmbedding (φ i) ⁻¹' normalCylinder (a i) (b i)) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top
    refine lt_of_le_of_lt (hchart i).euclideanHausdorffMeasure_frontier_inter_le ?_
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hvol_lt
  refine lt_of_le_of_lt ((measure_mono hcov).trans (measure_iUnion_fintype_le _ _)) ?_
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ hpatch_lt i

/-- Positive separation distance between a compact subset `K` and the complement of an open
superset `U`, returning `1` in the vacuous cases where `K` or `Uᶜ` is empty. -/
theorem exists_pos_sep_of_isCompact_subset_isOpen {α : Type*} [PseudoMetricSpace α]
    {K U : Set α} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ Uᶜ, δ ≤ dist x y := by
  by_cases hKne : K.Nonempty
  · by_cases hUne : Uᶜ.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt Uᶜ).continuousOn
      have hx₀not : x₀ ∉ Uᶜ := fun h ↦ h (hKU hx₀K)
      have hδpos : 0 < infDist x₀ Uᶜ :=
        ((hU.isClosed_compl.notMem_iff_infDist_pos hUne).mp hx₀not)
      refine ⟨infDist x₀ Uᶜ, hδpos, fun x hx y hy ↦ ?_⟩
      exact (hx₀min hx).trans (infDist_le_dist_of_mem hy)
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      exact ⟨1, zero_lt_one, fun _ _ y hy ↦ (hUne ▸ hy).elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun x hx _ _ ↦ (hKne ▸ hx).elim⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The topological support of a function supported inside the preimage of a `normalCylinder`
under an affine isometry equivalence is compact. -/
theorem isCompact_tsupport_of_subset_preimage_normalCylinder
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {a b : ℝ} {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    IsCompact (tsupport ψ) := by
  have hcyl_bd : Bornology.IsBounded (normalCylinder (E := E) a b) := by
    have hsub : normalCylinder (E := E) a b ⊆ closedBall (0 : WithLp 2 (ℝ × E))
        (max a 0 + max b 0) := by
      intro z hz
      rw [mem_normalCylinder] at hz
      rw [mem_closedBall_zero_iff]
      have h1 : |z.fst| < a := abs_lt.mpr ⟨hz.1, hz.2.1⟩
      have h2 : ‖z.snd‖ < b := hz.2.2
      have hsq : ‖z‖ ^ 2 ≤ (max a 0 + max b 0) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
        have ha0 : |z.fst| ≤ max a 0 := h1.le.trans (le_max_left _ _)
        have hb0 : ‖z.snd‖ ≤ max b 0 := h2.le.trans (le_max_left _ _)
        nlinarith [abs_nonneg z.fst, norm_nonneg z.snd, le_max_right a 0, le_max_right b 0]
      exact le_of_sq_le_sq hsq (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact isBounded_closedBall.subset hsub
  have hU_eq : e ⁻¹' normalCylinder a b = e.symm '' normalCylinder a b := by
    ext x
    constructor
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ normalCylinder a b
      rwa [e.apply_symm_apply]
  have hU_bd : Bornology.IsBounded (e ⁻¹' normalCylinder a b) := by
    rw [hU_eq]
    exact e.symm.isometry.lipschitzWith.isBounded_image hcyl_bd
  exact isCompact_of_isClosed_isBounded (isClosed_tsupport ψ) (hU_bd.subset hs)

/-- Finite-sum bound for the $H^{1/2}$ Gagliardo seminorm in `L²(σ)`. -/
private theorem gagliardoSeminorm_half_finsetSum_le {α ι : Type*} [Fintype ι]
    [NormedAddCommGroup α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α]
    {σ : Measure α} (n : ℕ) (f : ι → Lp ℝ 2 σ)
    {B : ι → ℝ} (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i, gagliardoSeminorm n (1 / 2) 2 univ σ (f i) ≤ ENNReal.ofReal (B i)) :
    gagliardoSeminorm n (1 / 2) 2 univ σ ((∑ i : ι, f i : Lp ℝ 2 σ) : α → ℝ) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card ι) * ∑ i : ι, B i) := by
  let S : Lp ℝ 2 σ := ∑ i : ι, f i
  have hsum_nn : 0 ≤ ∑ i : ι, B i := Finset.sum_nonneg fun i _ ↦ hB_nn i
  rw [gagliardoSeminorm_half_le_ofReal_iff _ _ _ (mul_nonneg (Real.sqrt_nonneg _) hsum_nn)]
  have hae_sum : (S : α → ℝ) =ᵐ[σ] fun x ↦ ∑ i : ι, f i x := by
    filter_upwards [Lp.coeFn_finsetSum (μ := σ) Finset.univ f] with x hx
    rw [hx, Finset.sum_apply]
  have hae_prod :
      ∀ᵐ z ∂(σ.prod σ),
        ((S z.1 - S z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ≤
          (Fintype.card ι : ℝ) *
            ∑ i : ι, ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae hae_sum,
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae hae_sum]
      with z hz1 hz2
    rw [hz1, hz2, ← Finset.sum_sub_distrib, ← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ f i z.1 - f i z.2)
  have hmeas_i (i : ι) :
      AEMeasurable (fun z : α × α ↦ ENNReal.ofReal ((f i z.1 - f i z.2) ^ 2 /
        ‖z.1 - z.2‖ ^ (n + 1))) (σ.prod σ) := by
    have h1 : AEMeasurable (fun z : α × α ↦ f i z.1) (σ.prod σ) :=
      (Lp.aestronglyMeasurable (f i)).aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ))
    have h2 : AEMeasurable (fun z : α × α ↦ f i z.2) (σ.prod σ) :=
      (Lp.aestronglyMeasurable (f i)).aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ))
    have hd : Measurable (fun z : α × α ↦ ‖z.1 - z.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
    exact (((h1.sub h2).pow_const 2).div hd.aemeasurable).ennreal_ofReal
  have hle_sum :
      (∫⁻ z, ENNReal.ofReal ((S z.1 - S z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ)) ≤
        ENNReal.ofReal (Fintype.card ι : ℝ) *
          ∑ i : ι, ∫⁻ z, ENNReal.ofReal ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
            ∂(σ.prod σ) := by
    calc
      (∫⁻ z, ENNReal.ofReal ((S z.1 - S z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ))
          ≤ ∫⁻ z, ENNReal.ofReal ((Fintype.card ι : ℝ) *
              ∑ i : ι, ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))) ∂(σ.prod σ) :=
          lintegral_mono_ae (hae_prod.mono fun z hz ↦ ENNReal.ofReal_le_ofReal hz)
      _ = ∫⁻ z, ENNReal.ofReal (Fintype.card ι : ℝ) *
            ∑ i : ι, ENNReal.ofReal ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
              ∂(σ.prod σ) := by
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (by positivity)]
      _ = ENNReal.ofReal (Fintype.card ι : ℝ) *
            ∫⁻ z, ∑ i : ι, ENNReal.ofReal ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
              ∂(σ.prod σ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Fintype.card ι : ℝ) *
            ∑ i : ι, ∫⁻ z, ENNReal.ofReal ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
              ∂(σ.prod σ) := by
          rw [lintegral_finsetSum' Finset.univ fun i _ ↦ hmeas_i i]
  have hterm_le (i : ι) :
      (∫⁻ z, ENNReal.ofReal ((f i z.1 - f i z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ)) ≤
        ENNReal.ofReal (B i ^ 2) :=
    (gagliardoSeminorm_half_le_ofReal_iff n σ (f i) (hB_nn i)).mp (hB i)
  have hsq_le : ∑ i : ι, B i ^ 2 ≤ (∑ i : ι, B i) ^ 2 := by
    have h1 : ∀ i ∈ (Finset.univ : Finset ι), B i ^ 2 ≤ B i * ∑ j : ι, B j := fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hB_nn j) (Finset.mem_univ i)) (hB_nn i)
    calc
      ∑ i : ι, B i ^ 2 ≤ ∑ i : ι, B i * ∑ j : ι, B j := Finset.sum_le_sum h1
      _ = (∑ i : ι, B i) * ∑ j : ι, B j := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : ι, B i) ^ 2 := (sq _).symm
  calc
    (∫⁻ z, ENNReal.ofReal ((S z.1 - S z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ))
        ≤ ENNReal.ofReal (Fintype.card ι : ℝ) * ∑ i : ι, ENNReal.ofReal (B i ^ 2) := by
          refine hle_sum.trans ?_
          gcongr with i _
          exact hterm_le i
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * ∑ i : ι, B i ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((Real.sqrt (Fintype.card ι) * ∑ i : ι, B i) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)

/-- Pushforward product bound for a measurable kernel under a Lipschitz chart's tangential
projection. -/
private theorem lintegral_prod_comp_snd_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hP_fin : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b) < ⊤)
    {F : E × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F ((e z.1).snd, (e z.2).snd)
      ∂(((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)).prod
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)))) ≤
      (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E) ^ 2 *
        ∫⁻ w : E × E, F w ∂((volume : Measure E).prod volume) := by
  set P := frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  set ν := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict P
  set c : ℝ≥0∞ := ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E
  have _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hP_fin.ne
  have hm : Measurable (fun x : WithLp 2 (ℝ × E) ↦ (e x).snd) := e.measurable_snd_apply
  have hle : ν.map (fun x ↦ (e x).snd) ≤ c • (volume : Measure E) :=
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  have hprod_le :
      (ν.prod ν).map (Prod.map (fun x ↦ (e x).snd) (fun x ↦ (e x).snd)) ≤
        (c ^ 2) • ((volume : Measure E).prod volume) := by
    rw [← Measure.map_prod_map ν ν hm hm]
    calc
      (ν.map (fun x ↦ (e x).snd)).prod (ν.map (fun x ↦ (e x).snd))
          ≤ (c • (volume : Measure E)).prod (c • (volume : Measure E)) :=
            Measure.prod_mono hle hle
      _ = (c * c) • ((volume : Measure E).prod volume) := by
            rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      _ = (c ^ 2) • ((volume : Measure E).prod volume) := by rw [sq]
  calc
    (∫⁻ z, F ((e z.1).snd, (e z.2).snd) ∂(ν.prod ν))
        = ∫⁻ w, F w ∂((ν.prod ν).map (Prod.map (fun x ↦ (e x).snd) (fun x ↦ (e x).snd))) :=
          (lintegral_map hF (hm.prodMap hm)).symm
    _ ≤ ∫⁻ w, F w ∂((c ^ 2) • ((volume : Measure E).prod volume)) :=
          lintegral_mono' hprod_le le_rfl
    _ = c ^ 2 * ∫⁻ w, F w ∂((volume : Measure E).prod volume) := by
          rw [lintegral_smul_measure, smul_eq_mul]

/-- Abstract diagonal-patch bound on `P × P` for any `f ∈ L²(σ)` agreeing a.e. with
`P.indicator (t ∘ snd ∘ e)`. -/
private theorem lintegral_diag_of_ae_indicator_comp_snd_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {f : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))}
    {t : Lp ℝ 2 (volume : Measure E)}
    (hft : f =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b).indicator
        (fun x ↦ t (e x).snd))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (ht_bd : gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E) t ≤
      ENNReal.ofReal B) :
    (∫⁻ z in (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b) ×ˢ
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b),
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (finrank ℝ E + 1))
        ∂(((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))).prod
          ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))))) ≤
      ENNReal.ofReal (((((L + 1 : ℝ≥0) : ℝ) ^ finrank ℝ E) * B) ^ 2) := by
  let n := finrank ℝ E
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  let P : Set (WithLp 2 (ℝ × E)) :=
    frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  have hP_sub : P ⊆ frontier (Ω : Set (WithLp 2 (ℝ × E))) := inter_subset_left
  have hP_meas : MeasurableSet P :=
    measurableSet_frontier_inter_preimage_normalCylinder _ e a b
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.mpr (frontier_surfaceMeasure_lt_top hΩ hb).ne
  have hσP : σ.restrict P = (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict P := by
    rw [Measure.restrict_restrict hP_meas, inter_eq_self_of_subset_left hP_sub]
  have hP_fin : (μHE[n] : Measure (WithLp 2 (ℝ × E))) P < ⊤ :=
    lt_of_le_of_lt (measure_mono hP_sub) (frontier_surfaceMeasure_lt_top hΩ hb)
  let ν := (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict P
  have _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hP_fin.ne
  set t_fun : E → ℝ := (Lp.aestronglyMeasurable t).mk t
  have ht_meas : Measurable t_fun := (Lp.aestronglyMeasurable t).stronglyMeasurable_mk.measurable
  have ht_ae : (t : E → ℝ) =ᵐ[volume] t_fun := (Lp.aestronglyMeasurable t).ae_eq_mk
  have hqmp_snd : QuasiMeasurePreserving (fun x : WithLp 2 (ℝ × E) ↦ (e x).snd)
      ν (volume : Measure E) :=
    ⟨e.measurable_snd_apply.aemeasurable, Measure.absolutelyContinuous_of_le_smul
      h.map_snd_euclideanHausdorffMeasure_frontier_inter_le⟩
  have hF_eq_t : ∀ᵐ x ∂ν, f x = t_fun (e x).snd := by
    have hae1 : f =ᵐ[ν] P.indicator (fun x ↦ t (e x).snd) :=
      ae_restrict_of_ae_restrict_of_subset hP_sub hft
    filter_upwards [hae1, ae_restrict_mem hP_meas, hqmp_snd.ae ht_ae] with x hx1 hxP hx2
    rw [hx1, indicator_of_mem hxP, hx2]
  let K_t : E × E → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal ((t_fun w.1 - t_fun w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
  have hKt_meas : Measurable K_t := by
    have h1 : Measurable (fun w : E × E ↦ (t_fun w.1 - t_fun w.2) ^ 2) :=
      ((ht_meas.comp measurable_fst).sub (ht_meas.comp measurable_snd)).pow_const 2
    have h2 : Measurable (fun w : E × E ↦ ‖w.1 - w.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
    exact ENNReal.continuous_ofReal.measurable.comp (h1.div h2)
  have hpt_P :
      ∀ᵐ z ∂(ν.prod ν),
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ≤
          K_t ((e z.1).snd, (e z.2).snd) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hF_eq_t,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hF_eq_t]
      with z hz1 hz2
    dsimp only [K_t]
    rw [hz1, hz2]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases heq : (e z.1).snd = (e z.2).snd
    · simp [heq]
    · have hsnd_pos : 0 < ‖(e z.1).snd - (e z.2).snd‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hsnd_le : ‖(e z.1).snd - (e z.2).snd‖ ≤ ‖z.1 - z.2‖ := by
        have hsq : ‖(e z.1).snd - (e z.2).snd‖ ^ 2 ≤ ‖e z.1 - e z.2‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          have hsub : (e z.1 - e z.2).snd = (e z.1).snd - (e z.2).snd := rfl
          rw [hsub]
          linarith [sq_nonneg ‖(e z.1 - e z.2).fst‖]
        have hdist : ‖e z.1 - e z.2‖ = ‖z.1 - z.2‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, e.isometry.dist_eq]
        rw [hdist] at hsq
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hsnd_pos _)
        (pow_le_pow_left₀ hsnd_pos.le hsnd_le _)
  have hKt_eq :
      (∫⁻ w : E × E, K_t w ∂((volume : Measure E).prod volume)) =
        ∫⁻ w : E × E, ENNReal.ofReal ((t w.1 - t w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
          ∂((volume : Measure E).prod volume) := by
    refine lintegral_congr_ae ?_
    filter_upwards
      [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := volume)).ae ht_ae,
       (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := volume)).ae ht_ae]
      with w hw1 hw2
    dsimp only [K_t]
    rw [hw1, hw2]
  have hT_sq :
      (∫⁻ w : E × E, ENNReal.ofReal ((t w.1 - t w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
          ∂((volume : Measure E).prod volume)) ≤ ENNReal.ofReal (B ^ 2) :=
    (gagliardoSeminorm_half_le_ofReal_iff n (volume : Measure E) t hB_nn).mp ht_bd
  have hrest_eq : (σ.prod σ).restrict (P ×ˢ P) = ν.prod ν := by
    rw [← Measure.prod_restrict, hσP]
  change (∫⁻ z in P ×ˢ P,
      ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ)) ≤ _
  rw [hrest_eq]
  calc
    (∫⁻ z, ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(ν.prod ν))
        ≤ ∫⁻ z, K_t ((e z.1).snd, (e z.2).snd) ∂(ν.prod ν) := lintegral_mono_ae hpt_P
    _ ≤ (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n) ^ 2 *
          ∫⁻ w : E × E, K_t w ∂((volume : Measure E).prod volume) :=
          lintegral_prod_comp_snd_le h hP_fin hKt_meas
    _ ≤ (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n) ^ 2 * ENNReal.ofReal (B ^ 2) := by
          rw [hKt_eq]; exact mul_le_mul_right hT_sq _
    _ = ENNReal.ofReal (((((L + 1 : ℝ≥0) : ℝ) ^ n) * B) ^ 2) := by
          have hcoe : (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ n) ^ 2 =
              ENNReal.ofReal ((((L + 1 : ℝ≥0) : ℝ) ^ n) ^ 2) := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_coe_nnreal]
          rw [hcoe, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

/-- Fractional $H^{1/2}(E)$ seminorm bound for the local chart trace `W1p.lipschitzChartTrace`. -/
private theorem gagliardoSeminorm_lipschitzChartTrace_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {C_hs : ℝ} (hC_hs_pos : 0 < C_hs)
    (hC_hs : ∀ v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2,
      gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E)
        (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v) ≤ ENNReal.ofReal (C_hs * ‖v‖))
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2) :
    gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E)
      (W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM
        (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u) ≤
      ENNReal.ofReal (C_hs * (1 + (L : ℝ)) * (2 * M) * ‖u‖) := by
  let φc : C(E, ℝ) := ⟨φ, h.lipschitzWith.continuous⟩
  let w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φc) 2 :=
    W1p.lipschitzChartLocalizeL h ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u
  let v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2 :=
    W1p.normalEpigraphEquivL (φ := φc) h.lipschitzWith w
  have hTeq :
      W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM
        (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u =
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v :=
    (W1p.lipschitzChartTrace_apply ENNReal.ofNat_ne_top h hψ hM
      (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u).trans
    (W1p.normalEpigraphTrace_apply (φ := φc) ENNReal.ofNat_ne_top h.lipschitzWith w)
  rw [hTeq]
  refine (hC_hs v).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ‖v‖ ≤ (1 + (L : ℝ)) * ‖w‖ :=
    W1p.norm_normalEpigraphEquivL_le (φ := φc) h.lipschitzWith w
  have h2 : ‖w‖ ≤ 2 * M * ‖u‖ :=
    W1p.norm_lipschitzChartLocalizeL_le h hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u
  calc
    C_hs * ‖v‖ ≤ C_hs * ((1 + (L : ℝ)) * (2 * M * ‖u‖)) :=
      mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC_hs_pos.le
    _ = C_hs * (1 + (L : ℝ)) * (2 * M) * ‖u‖ := by ring

omit [BorelSpace E] in
/-- Cross-term bound on `K × Uᶜ` for an `L²(σ)` function vanishing a.e. outside `K`. -/
private theorem lintegral_cross_sep_le {σ : Measure (WithLp 2 (ℝ × E))} [IsFiniteMeasure σ]
    {K U : Set (WithLp 2 (ℝ × E))} (hK_meas : MeasurableSet K) (hU_meas : MeasurableSet U)
    (hKU : K ⊆ U) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_sep : ∀ x ∈ K, ∀ y ∈ Uᶜ, δ ≤ dist x y)
    (n : ℕ) (f : Lp ℝ 2 σ) (hsupp_ae : ∀ᵐ x ∂σ, x ∉ K → f x = 0) :
    (∫⁻ z in K ×ˢ Uᶜ,
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ)) ≤
      ENNReal.ofReal ((δ ^ (n + 1))⁻¹ * (σ univ).toReal * ‖f‖ ^ 2) := by
  have hσ_lt : σ univ < ⊤ := measure_lt_top σ univ
  have hKU_meas : MeasurableSet (K ×ˢ Uᶜ) := hK_meas.prod hU_meas.compl
  have hpt_KU :
      ∀ᵐ z ∂((σ.prod σ).restrict (K ×ˢ Uᶜ)),
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ≤
          ENNReal.ofReal ((δ ^ (n + 1))⁻¹) * ENNReal.ofReal (‖f z.1‖ ^ 2) := by
    have hae2 := ae_restrict_of_ae (s := K ×ˢ Uᶜ)
      ((Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae hsupp_ae)
    filter_upwards [ae_restrict_mem hKU_meas, hae2] with z ⟨hzK, hzU⟩ hz2_zero
    have hz2K : z.2 ∉ K := fun h2K ↦ hzU (hKU h2K)
    have hdist : δ ≤ ‖z.1 - z.2‖ := by
      simpa [dist_eq_norm] using hδ_sep z.1 hzK z.2 hzU
    rw [hz2_zero hz2K, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hδ_pos _) (pow_le_pow_left₀ hδ_pos.le hdist _)) (sq_nonneg _)
  have hmeas_g : AEMeasurable (fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦
      ENNReal.ofReal (‖f z.1‖ ^ 2)) (σ.prod σ) :=
    (((Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ))).norm.pow_const 2).ennreal_ofReal
  have hσ_mul : σ univ * ENNReal.ofReal (‖f‖ ^ 2) = ENNReal.ofReal ((σ univ).toReal * ‖f‖ ^ 2) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hσ_lt.ne]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  calc
    (∫⁻ z in K ×ˢ Uᶜ,
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ))
        ≤ ∫⁻ z in K ×ˢ Uᶜ, ENNReal.ofReal ((δ ^ (n + 1))⁻¹) *
            ENNReal.ofReal (‖f z.1‖ ^ 2) ∂(σ.prod σ) := lintegral_mono_ae hpt_KU
    _ ≤ ∫⁻ z, ENNReal.ofReal ((δ ^ (n + 1))⁻¹) *
            ENNReal.ofReal (‖f z.1‖ ^ 2) ∂(σ.prod σ) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal ((δ ^ (n + 1))⁻¹) *
          ∫⁻ z, ENNReal.ofReal (‖f z.1‖ ^ 2) ∂(σ.prod σ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((δ ^ (n + 1))⁻¹) * (σ univ * ENNReal.ofReal (‖f‖ ^ 2)) := by
          rw [lintegral_prod _ hmeas_g]
          simp only [lintegral_const]
          rw [lintegral_mul_const' _ _ hσ_lt.ne, ← ofReal_norm_sq_eq_lintegral, mul_comm (σ univ)]
    _ = ENNReal.ofReal ((δ ^ (n + 1))⁻¹ * (σ univ).toReal * ‖f‖ ^ 2) := by
          rw [hσ_mul, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

omit [BorelSpace E] in
/-- Symmetric cross-term bound on `Uᶜ × K` obtained from `lintegral_cross_sep_le` by swapping
coordinates. -/
private theorem lintegral_cross_sep_symm_le {σ : Measure (WithLp 2 (ℝ × E))} [IsFiniteMeasure σ]
    {K U : Set (WithLp 2 (ℝ × E))} (hK_meas : MeasurableSet K) (hU_meas : MeasurableSet U)
    (hKU : K ⊆ U) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_sep : ∀ x ∈ K, ∀ y ∈ Uᶜ, δ ≤ dist x y)
    (n : ℕ) (f : Lp ℝ 2 σ) (hsupp_ae : ∀ᵐ x ∂σ, x ∉ K → f x = 0) :
    (∫⁻ z in Uᶜ ×ˢ K,
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(σ.prod σ)) ≤
      ENNReal.ofReal ((δ ^ (n + 1))⁻¹ * (σ univ).toReal * ‖f‖ ^ 2) := by
  let G : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
  have h1 := (Measure.measurePreserving_swap (μ := σ) (ν := σ)).setLIntegral_comp_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding G (Uᶜ ×ˢ K)
  have hpre : Prod.swap ⁻¹' (Uᶜ ×ˢ K) = K ×ˢ Uᶜ := by ext ⟨x, y⟩; simp
  have hsym (z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E)) : G (Prod.swap z) = G z := by
    dsimp only [G, Prod.swap]
    have hsq : (f z.2 - f z.1) ^ 2 = (f z.1 - f z.2) ^ 2 := by ring
    rw [norm_sub_rev z.2 z.1, hsq]
  have hswap :
      (∫⁻ z in Uᶜ ×ˢ K, G z ∂(σ.prod σ)) = ∫⁻ z in K ×ˢ Uᶜ, G z ∂(σ.prod σ) := by
    rw [← h1, hpre]
    exact setLIntegral_congr_fun (hK_meas.prod hU_meas.compl) fun z _ ↦ hsym z
  rw [hswap]
  exact lintegral_cross_sep_le hK_meas hU_meas hKU hδ_pos hδ_sep n f hsupp_ae

/-- Per-chart $H^{1/2}(\partial\Omega)$ seminorm bound for `W1p.lipschitzChartFrontierTrace`. -/
private theorem gagliardoSeminorm_lipschitzChartFrontierTrace_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2,
      gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
        (W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM
          (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  let n := finrank ℝ E
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hσ_lt : σ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact frontier_surfaceMeasure_lt_top hΩ hb
  have _ : IsFiniteMeasure σ := ⟨hσ_lt⟩
  let U : Set (WithLp 2 (ℝ × E)) := e ⁻¹' normalCylinder a b
  let K : Set (WithLp 2 (ℝ × E)) := tsupport ψ
  let P : Set (WithLp 2 (ℝ × E)) := frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ U
  have hU_open : IsOpen U := (isOpen_normalCylinder a b).preimage e.continuous
  have hK_compact : IsCompact K := isCompact_tsupport_of_subset_preimage_normalCylinder hs
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := exists_pos_sep_of_isCompact_subset_isOpen hK_compact hU_open hs
  obtain ⟨C_hs, hC_hs_pos, hC_hs⟩ := gagliardoSeminorm_halfSpaceTrace_le (E := E)
  let F_loc : W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2 →L[ℝ] Lp ℝ 2 σ :=
    W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM
      (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs
  let A₁ : ℝ := (((L + 1 : ℝ≥0) : ℝ) ^ n * (C_hs * (1 + (L : ℝ)) * (2 * M))) ^ 2
  let B₂ : ℝ := (δ ^ (n + 1))⁻¹ * (σ univ).toReal
  let A₂ : ℝ := 2 * B₂ * ‖F_loc‖ ^ 2
  let C : ℝ := Real.sqrt (A₁ + A₂ + 1)
  have hA₁_nn : 0 ≤ A₁ := sq_nonneg _
  have hB₂_nn : 0 ≤ B₂ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith)
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  change gagliardoSeminorm n (1 / 2) 2 univ σ (F_loc u) ≤ ENNReal.ofReal (C * ‖u‖)
  rw [gagliardoSeminorm_half_le_ofReal_iff n σ (F_loc u) (mul_nonneg hC_pos.le (norm_nonneg u))]
  have hsupp_ae : ∀ᵐ x ∂σ, x ∉ K → F_loc u x = 0 := by
    have hcomp : F_loc u = W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb
        (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u) := by
      have heq := congrArg (fun op ↦ op u)
        (W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp (p := 2) ENNReal.ofNat_ne_top
          hΩ hb h hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs)
      rw [ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply] at heq
      exact heq
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 σ ↦ (f : _ → ℝ)) hcomp)
        |>.trans (W1p.frontierTrace_contDiffSMul_ae ENNReal.ofNat_ne_top hΩ hb hψ hM
          (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u)] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  let G : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((F_loc u z.1 - F_loc u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
  have hsplit_ae :
      ∀ᵐ z ∂(σ.prod σ),
        G z ≤ (P ×ˢ P).indicator G z + (K ×ˢ Uᶜ).indicator G z + (Uᶜ ×ˢ K).indicator G z := by
    have hfr : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) :=
      ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae hfr,
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae hfr,
      (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae hsupp_ae,
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae hsupp_ae]
      with z hz1F hz2F hz1K hz2K
    by_cases h1U : z.1 ∈ U
    · by_cases h2U : z.2 ∈ U
      · rw [indicator_of_mem (show z ∈ P ×ˢ P from ⟨⟨hz1F, h1U⟩, ⟨hz2F, h2U⟩⟩)]
        exact le_add_of_nonneg_right bot_le |>.trans (le_add_of_nonneg_right bot_le)
      · by_cases h1K : z.1 ∈ K
        · rw [indicator_of_mem (show z ∈ K ×ˢ Uᶜ from ⟨h1K, h2U⟩)]
          exact le_add_of_nonneg_left bot_le |>.trans (le_add_of_nonneg_right bot_le)
        · simp [G, hz1K h1K, hz2K (fun h2K ↦ h2U (hs h2K))]
    · by_cases h2K : z.2 ∈ K
      · rw [indicator_of_mem (show z ∈ Uᶜ ×ˢ K from ⟨h1U, h2K⟩)]
        exact le_add_of_nonneg_left bot_le
      · simp [G, hz1K (fun h1K ↦ h1U (hs h1K)), hz2K h2K]
  have hPP_meas : MeasurableSet (P ×ˢ P) :=
    (measurableSet_frontier_inter_preimage_normalCylinder _ e a b).prod
      (measurableSet_frontier_inter_preimage_normalCylinder _ e a b)
  have hKU_meas : MeasurableSet (K ×ˢ Uᶜ) :=
    (isClosed_tsupport ψ).measurableSet.prod hU_open.measurableSet.compl
  have hUK_meas : MeasurableSet (Uᶜ ×ˢ K) :=
    hU_open.measurableSet.compl.prod (isClosed_tsupport ψ).measurableSet
  have hTerm1 : ∫⁻ z in P ×ˢ P, G z ∂(σ.prod σ) ≤ ENNReal.ofReal (A₁ * ‖u‖ ^ 2) := by
    have hdiag := lintegral_diag_of_ae_indicator_comp_snd_le hΩ hb h
      (W1p.lipschitzChartFrontierTrace_ae_eq (p := 2) ENNReal.ofNat_ne_top h hψ hM
        (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs u)
      (by positivity)
      (gagliardoSeminorm_lipschitzChartTrace_le h hψ hM hψM hgM hs hC_hs_pos hC_hs u)
    refine hdiag.trans_eq ?_
    congr 1; dsimp only [A₁]; ring
  have hnorm_le : B₂ * ‖F_loc u‖ ^ 2 ≤ B₂ * ‖F_loc‖ ^ 2 * ‖u‖ ^ 2 := by
    have hnorm : ‖F_loc u‖ ^ 2 ≤ ‖F_loc‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (F_loc.le_opNorm u) 2
    calc
      B₂ * ‖F_loc u‖ ^ 2 ≤ B₂ * (‖F_loc‖ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm hB₂_nn
      _ = B₂ * ‖F_loc‖ ^ 2 * ‖u‖ ^ 2 := (mul_assoc _ _ _).symm
  have hTerm2 :
      ∫⁻ z in K ×ˢ Uᶜ, G z ∂(σ.prod σ) ≤
        ENNReal.ofReal (B₂ * ‖F_loc‖ ^ 2 * ‖u‖ ^ 2) :=
    (lintegral_cross_sep_le (isClosed_tsupport ψ).measurableSet hU_open.measurableSet
      hs hδ_pos hδ_sep n (F_loc u) hsupp_ae).trans (ENNReal.ofReal_le_ofReal hnorm_le)
  have hTerm3 :
      ∫⁻ z in Uᶜ ×ˢ K, G z ∂(σ.prod σ) ≤
        ENNReal.ofReal (B₂ * ‖F_loc‖ ^ 2 * ‖u‖ ^ 2) :=
    (lintegral_cross_sep_symm_le (isClosed_tsupport ψ).measurableSet hU_open.measurableSet
      hs hδ_pos hδ_sep n (F_loc u) hsupp_ae).trans (ENNReal.ofReal_le_ofReal hnorm_le)
  have hG_meas : AEMeasurable G (σ.prod σ) := by
    have h1 := (Lp.aestronglyMeasurable (F_loc u)).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ))
    have h2 := (Lp.aestronglyMeasurable (F_loc u)).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ))
    have hd : Measurable (fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ ‖z.1 - z.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
    exact (((h1.sub h2).pow_const 2).div hd.aemeasurable).ennreal_ofReal
  calc
    (∫⁻ z, G z ∂(σ.prod σ))
        ≤ ∫⁻ z, ((P ×ˢ P).indicator G z + (K ×ˢ Uᶜ).indicator G z +
            (Uᶜ ×ˢ K).indicator G z) ∂(σ.prod σ) := lintegral_mono_ae hsplit_ae
    _ = (∫⁻ z in P ×ˢ P, G z ∂(σ.prod σ)) + (∫⁻ z in K ×ˢ Uᶜ, G z ∂(σ.prod σ)) +
          (∫⁻ z in Uᶜ ×ˢ K, G z ∂(σ.prod σ)) := by
          rw [lintegral_add_right' _ (hG_meas.indicator hUK_meas),
            lintegral_add_right' _ (hG_meas.indicator hKU_meas),
            lintegral_indicator hPP_meas, lintegral_indicator hKU_meas,
            lintegral_indicator hUK_meas]
    _ ≤ ENNReal.ofReal (A₁ * ‖u‖ ^ 2) +
          ENNReal.ofReal (B₂ * ‖F_loc‖ ^ 2 * ‖u‖ ^ 2) +
          ENNReal.ofReal (B₂ * ‖F_loc‖ ^ 2 * ‖u‖ ^ 2) :=
          add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = ENNReal.ofReal ((A₁ + A₂) * ‖u‖ ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [A₂]; ring
    _ ≤ ENNReal.ofReal ((C * ‖u‖) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          nlinarith [sq_nonneg ‖u‖]

/-- **Boundedness of the $H^1(\Omega) \to H^{1/2}(\partial\Omega)$ fractional trace** on any
bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)`. -/
theorem exists_gagliardoSeminorm_frontierTrace_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2,
      gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
        (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb u) ≤ ENNReal.ofReal (C * ‖u‖) := by
  set n := finrank ℝ E
  set σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.mpr (frontier_surfaceMeasure_lt_top hΩ hb).ne
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨_, _, hψ₀Ω⟩, hψ_all, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_all
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i : t, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  have htr_eq :
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb =
        ∑ i : t, W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hchart i) (ψ i)
          (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) := by
    symm
    refine W1p.eq_frontierTrace ENNReal.ofNat_ne_top hΩ hb _ fun χ ↦ ?_
    exact W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hchart
      hψ hM (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF χ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)
  choose Ci hCi_pos hCi using fun i : t ↦
    gagliardoSeminorm_lipschitzChartFrontierTrace_le hΩ hb (hchart i) (hψ i) (hM i) (hψM i)
      (hgM i) (hs i)
  let C : ℝ := Real.sqrt (Fintype.card t) * (∑ i : t, Ci i) + 1
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ i : t, Ci i := Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le
    have h1 : 0 ≤ Real.sqrt (Fintype.card t) * ∑ i : t, Ci i :=
      mul_nonneg (Real.sqrt_nonneg _) hsum_nn
    linarith
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  rw [htr_eq, sum_apply]
  have hbd := gagliardoSeminorm_half_finsetSum_le (σ := σ) n
    (fun i : t ↦ W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hchart i) (ψ i)
      (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u)
    (B := fun i : t ↦ Ci i * ‖u‖)
    (fun i ↦ mul_nonneg (hCi_pos i).le (norm_nonneg u))
    (fun i ↦ hCi i u)
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg u)

end DomainTraceBound

end TauCeti.PDE
