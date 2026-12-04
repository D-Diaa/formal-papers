/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.Subsequence.FlowSweeping
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calderón Transference for Continuous-Time Flows

Weak-type transference principles from $(\mathbb{R}, \mathrm{volume})$ with upper Lebesgue density
to arbitrary jointly measurable measure-preserving $\mathbb{R}$-flows $(X, \mu, +ᵥ)$ with
`[SFinite μ]`, for both measurable sets and integrable observables via periodic repetition.

## Main declarations

- `PaperLib.Dynamics.calderon_transference_sets`: finite-horizon weak-type maximal inequality
  transference for measurable sets from $\mathbb{R}$ (with `upperLebesgueDensity`) to any jointly
  measurable measure-preserving $\mathbb{R}$-flow with `[SFinite μ]`.
- `PaperLib.Dynamics.calderon_transference_integrable`: weak-type $(1, 1)$ maximal inequality
  transference from locally integrable functions on $\mathbb{R}$ (with `upperLebesgueDensity` and
  `funUpperLebesgueDensity`) to integrable observables $f \in L^1(\mu)$ on any jointly measurable
  measure-preserving $\mathbb{R}$-flow with `[SFinite μ]`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.Dynamics

section CalderonTransference

private lemma vadd_measurePreserving {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [AddAction ℝ X] [MeasurableVAdd ℝ X] [VAddInvariantMeasure ℝ X μ] (t : ℝ) :
    MeasurePreserving (fun x : X ↦ t +ᵥ x) μ μ :=
  ⟨measurable_const_vadd t, Measure.ext fun A hA ↦ by
    rw [Measure.map_apply (measurable_const_vadd t) hA]
    exact VAddInvariantMeasure.measure_preimage_vadd t hA⟩

private noncomputable def periodicWrap (R M u : ℝ) : ℝ := u - M * ⌊(u + R) / M⌋

private lemma measurable_periodicWrap (R M : ℝ) : Measurable (periodicWrap R M) :=
  measurable_id.sub <| measurable_const.mul <|
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_id.add measurable_const).div_const M).floor

private lemma periodicWrap_eq_self {R M : ℝ} (hM : 0 < M) {u : ℝ} (hu : u ∈ Ico (-R) (-R + M)) :
    periodicWrap R M u = u := by
  have hfl : ⌊(u + R) / M⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (by linarith [hu.1]) hM.le, (div_lt_one hM).mpr (by linarith [hu.2])⟩
  simp [periodicWrap, hfl]

private lemma periodicWrap_add_int_mul (R : ℝ) {M : ℝ} (hM : 0 < M) (u : ℝ) (m : ℤ) :
    periodicWrap R M (u + (m : ℝ) * M) = periodicWrap R M u := by
  have hdiv : (u + (m : ℝ) * M + R) / M = (u + R) / M + (m : ℝ) := by field_simp [hM.ne']; ring
  dsimp only [periodicWrap]; rw [hdiv, Int.floor_add_intCast]; push_cast; ring

private lemma lintegral_Ico_periodic {φ : ℝ → ℝ≥0∞} {M : ℝ}
    (hper : ∀ u (m : ℤ), φ (u + (m : ℝ) * M) = φ u) (a : ℝ) (m : ℤ) :
    ∫⁻ t in Ico (a + (m : ℝ) * M) (a + ((m : ℝ) + 1) * M), φ t =
      ∫⁻ t in Ico a (a + M), φ t := by
  have himg : (fun t ↦ t + (m : ℝ) * M) ⁻¹' Ico (a + (m : ℝ) * M) (a + ((m : ℝ) + 1) * M) =
      Ico a (a + M) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hcomp :=
    (measurePreserving_add_right volume ((m : ℝ) * M)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight ((m : ℝ) * M)) φ
      (Ico (a + (m : ℝ) * M) (a + ((m : ℝ) + 1) * M))
  rw [himg] at hcomp
  exact hcomp.symm.trans (setLIntegral_congr_fun measurableSet_Ico fun t _ ↦ hper t m)

private lemma pairwiseDisjoint_Ico_shifts (a : ℝ) {M : ℝ} (hM : 0 < M) (k : ℕ) :
    (Finset.range k : Set ℕ).PairwiseDisjoint
      fun m ↦ Ico (a + (m : ℝ) * M) (a + ((m : ℝ) + 1) * M) := by
  intro m₁ _ m₂ _ hne; rw [Function.onFun, Set.disjoint_left]; rintro t h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [h1.2, h2.1, mul_le_mul_of_nonneg_right
      (show (m₁ : ℝ) + 1 ≤ m₂ by exact_mod_cast hlt) hM.le]
  · linarith [h2.2, h1.1, mul_le_mul_of_nonneg_right
      (show (m₂ : ℝ) + 1 ≤ m₁ by exact_mod_cast hlt) hM.le]

private lemma funUpperLebesgueDensity_le_of_periodic {φ : ℝ → ℝ≥0∞}
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hper : ∀ u (m : ℤ), φ (u + (m : ℝ) * M) = φ u) :
    funUpperLebesgueDensity φ ≤ (∫⁻ t in Ico (-R) (-R + M), φ t) / ENNReal.ofReal M := by
  have hbound : ∀ J : ℝ, 0 < J → (∫⁻ t in Icc 0 J, φ t) / ENNReal.ofReal J ≤
      ENNReal.ofReal (((⌊(J + R) / M⌋₊ : ℝ) + 1) / J) * ∫⁻ t in Ico (-R) (-R + M), φ t := by
    intro J hJ0; set k : ℕ := ⌊(J + R) / M⌋₊ + 1
    have hcov :
        Icc 0 J ⊆ ⋃ m ∈ Finset.range k, Ico (-R + (m : ℝ) * M) (-R + ((m : ℝ) + 1) * M) := by
      intro t ⟨ht0, htJ⟩; let m : ℕ := ⌊(t + R) / M⌋₊
      have hm_le : (m : ℝ) ≤ (t + R) / M := Nat.floor_le (div_nonneg (add_nonneg ht0 hR) hM.le)
      have hm_lt : (t + R) / M < (m : ℝ) + 1 := Nat.lt_floor_add_one ((t + R) / M)
      have hdiv_le : (t + R) / M ≤ (J + R) / M :=
        div_le_div_of_nonneg_right (add_le_add_left htJ R) hM.le
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)))
        ⟨by linarith [(le_div_iff₀ hM).mp hm_le], by linarith [(div_lt_iff₀ hM).mp hm_lt]⟩
    have hint_le : ∫⁻ t in Icc 0 J, φ t ≤ (k : ℝ≥0∞) * ∫⁻ t in Ico (-R) (-R + M), φ t := by
      refine (lintegral_mono_set hcov).trans ?_
      rw [lintegral_biUnion_finset (pairwiseDisjoint_Ico_shifts (-R) hM k)
          fun _ _ ↦ measurableSet_Ico,
        Finset.sum_congr rfl fun m _ ↦ by simpa using lintegral_Ico_periodic hper (-R) (m : ℤ),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk_eq : (k : ℝ≥0∞) = ENNReal.ofReal ((⌊(J + R) / M⌋₊ : ℝ) + 1) := by
      rw [← ENNReal.ofReal_natCast]; congr 1; simp [k]
    rw [ENNReal.ofReal_div_of_pos hJ0, div_eq_mul_inv, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hint_le bot_le).trans_eq (by rw [hk_eq]; ring)
  have htend_ratio : Tendsto (fun J : ℝ ↦ ENNReal.ofReal (((⌊(J + R) / M⌋₊ : ℝ) + 1) / J))
      atTop (nhds (ENNReal.ofReal (1 / M))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hlo : ∀ᶠ J : ℝ in atTop, 1 / M ≤ (((⌊(J + R) / M⌋₊ : ℝ) + 1) / J) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ0
      rw [div_le_div_iff₀ hM hJ0]
      linarith [(div_lt_iff₀ hM).mp (Nat.lt_floor_add_one ((J + R) / M))]
    have hhi : ∀ᶠ J : ℝ in atTop,
        (((⌊(J + R) / M⌋₊ : ℝ) + 1) / J) ≤ 1 / M + (R / M + 1) * J⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ0
      rw [div_le_iff₀ hJ0]
      have hcalc : (1 / M + (R / M + 1) * J⁻¹) * J = (J + R) / M + 1 := by
        field_simp [hM.ne', hJ0.ne']; ring
      linarith [Nat.floor_le (div_nonneg (add_nonneg hJ0.le hR) hM.le)]
    have hupper : Tendsto (fun J : ℝ ↦ 1 / M + (R / M + 1) * J⁻¹) atTop (nhds (1 / M)) := by
      simpa using (tendsto_const_nhds (x := 1 / M)).add
        ((tendsto_inv_atTop_zero.comp tendsto_id).const_mul (R / M + 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlo hhi
  have htend_rhs : Tendsto (fun J : ℝ ↦
      ENNReal.ofReal (((⌊(J + R) / M⌋₊ : ℝ) + 1) / J) * ∫⁻ t in Ico (-R) (-R + M), φ t)
      atTop (nhds ((∫⁻ t in Ico (-R) (-R + M), φ t) / ENNReal.ofReal M)) := by
    have hmpos : ENNReal.ofReal (1 / M) ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hM)).ne'
    have hlim := ENNReal.Tendsto.mul_const htend_ratio
      (b := ∫⁻ t in Ico (-R) (-R + M), φ t) (Or.inl hmpos)
    rwa [one_div, ENNReal.ofReal_inv_of_pos hM, mul_comm, ← div_eq_mul_inv] at hlim
  rw [funUpperLebesgueDensity_def]
  exact (limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono hbound)
    (by isBoundedDefault) (by isBoundedDefault)).trans_eq htend_rhs.limsup_eq

private lemma le_upperLebesgueDensity_of_periodic {G : Set ℝ} (hG : MeasurableSet G)
    {M : ℝ} (hM : 0 < M) (hper : ∀ u (m : ℤ), (u + (m : ℝ) * M ∈ G) ↔ u ∈ G) :
    volume (G ∩ Ico 0 M) / ENNReal.ofReal M ≤ upperLebesgueDensity G := by
  have hbound : ∀ J : ℝ, 0 < J → ENNReal.ofReal ((⌊J / M⌋₊ : ℝ) / J) * volume (G ∩ Ico 0 M) ≤
      volume (G ∩ Icc 0 J) / ENNReal.ofReal J := by
    intro J hJ; set k : ℕ := ⌊J / M⌋₊
    have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint
        fun m ↦ G ∩ Ico ((m : ℝ) * M) (((m : ℝ) + 1) * M) := by
      intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_Ico_shifts 0 hM k hm₁ hm₂ hne) (by simpa using h1) (by simpa using h2)
    have hsub : (⋃ m ∈ Finset.range k, G ∩ Ico ((m : ℝ) * M) (((m : ℝ) + 1) * M)) ⊆
        G ∩ Icc 0 J := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff,
        Set.mem_Ico] at hx
      rcases hx with ⟨m, hm, hxG, hlo, hhi⟩
      have h1 : ((m : ℝ) + 1) * M ≤ (k : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hM.le
      have h2 : (k : ℝ) * M ≤ J := (le_div_iff₀ hM).mp (Nat.floor_le (div_nonneg hJ.le hM.le))
      exact ⟨hxG, le_trans (mul_nonneg (Nat.cast_nonneg m) hM.le) hlo, hhi.le.trans (h1.trans h2)⟩
    have hsum_eq : ∑ m ∈ Finset.range k, volume (G ∩ Ico ((m : ℝ) * M) (((m : ℝ) + 1) * M)) =
        (k : ℝ≥0∞) * volume (G ∩ Ico 0 M) := by
      have hterm : ∀ m ∈ Finset.range k,
          volume (G ∩ Ico ((m : ℝ) * M) (((m : ℝ) + 1) * M)) = volume (G ∩ Ico 0 M) :=
        fun m _ ↦ by
          have hmp := measurePreserving_add_right volume ((m : ℝ) * M)
          have himg :
              (fun t ↦ t + (m : ℝ) * M) ⁻¹' (G ∩ Ico ((m : ℝ) * M) (((m : ℝ) + 1) * M)) =
              G ∩ Ico 0 M := by
            ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(hper t m).mp h1, by linarith, by linarith⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨(hper t m).mpr h1, by linarith, by linarith⟩⟩
          rw [← himg, hmp.measure_preimage ((hG.inter measurableSet_Ico).nullMeasurableSet)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmeas : (k : ℝ≥0∞) * volume (G ∩ Ico 0 M) ≤ volume (G ∩ Icc 0 J) := by
      rw [← hsum_eq, ← measure_biUnion_finset hdisj fun _ _ ↦ hG.inter measurableSet_Ico]
      exact measure_mono hsub
    rw [ENNReal.ofReal_div_of_pos hJ, ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv]
    exact (by ring : (k : ℝ≥0∞) * (ENNReal.ofReal J)⁻¹ * volume (G ∩ Ico 0 M) =
      (k : ℝ≥0∞) * volume (G ∩ Ico 0 M) * (ENNReal.ofReal J)⁻¹).trans_le
      (mul_le_mul_of_nonneg_right hmeas bot_le)
  have htend_ratio : Tendsto (fun J : ℝ ↦ ENNReal.ofReal ((⌊J / M⌋₊ : ℝ) / J))
      atTop (nhds (ENNReal.ofReal (1 / M))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hlo : ∀ᶠ J : ℝ in atTop, 1 / M - J⁻¹ ≤ (⌊J / M⌋₊ : ℝ) / J := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
      rw [le_div_iff₀ hJ]
      have : (1 / M - J⁻¹) * J = J / M - 1 := by field_simp [hM.ne', hJ.ne']
      linarith [Nat.sub_one_lt_floor (J / M)]
    have hhi : ∀ᶠ J : ℝ in atTop, (⌊J / M⌋₊ : ℝ) / J ≤ 1 / M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
      rw [div_le_div_iff₀ hJ hM]
      linarith [(le_div_iff₀ hM).mp (Nat.floor_le (div_nonneg hJ.le hM.le))]
    have hlow : Tendsto (fun J : ℝ ↦ 1 / M - J⁻¹) atTop (nhds (1 / M)) := by
      simpa using (tendsto_const_nhds (x := 1 / M)).sub (tendsto_inv_atTop_zero.comp tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hlo hhi
  have htend_lhs : Tendsto (fun J : ℝ ↦
      ENNReal.ofReal ((⌊J / M⌋₊ : ℝ) / J) * volume (G ∩ Ico 0 M))
      atTop (nhds (volume (G ∩ Ico 0 M) / ENNReal.ofReal M)) := by
    have hmpos : ENNReal.ofReal (1 / M) ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hM)).ne'
    have hlim := ENNReal.Tendsto.mul_const htend_ratio (b := volume (G ∩ Ico 0 M)) (Or.inl hmpos)
    rwa [one_div, ENNReal.ofReal_inv_of_pos hM, mul_comm, ← div_eq_mul_inv] at hlim
  rw [upperLebesgueDensity_def]
  exact htend_lhs.limsup_eq.symm.trans_le
    (limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono hbound)
      (by isBoundedDefault) (by isBoundedDefault))

private lemma upperLebesgueDensity_le_of_periodic {E : Set ℝ} (hE : MeasurableSet E)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hper : ∀ u (m : ℤ), (u + (m : ℝ) * M ∈ E) ↔ u ∈ E) :
    upperLebesgueDensity E ≤ volume (E ∩ Ico (-R) (-R + M)) / ENNReal.ofReal M := by
  rw [upperLebesgueDensity_eq_funUpperLebesgueDensity_indicator hE.nullMeasurableSet]
  have hper' : ∀ u (m : ℤ), E.indicator (1 : ℝ → ℝ≥0∞) (u + (m : ℝ) * M) =
      E.indicator 1 u := fun u m ↦ by by_cases hu : u ∈ E <;> simp [hu, hper u m]
  refine (funUpperLebesgueDensity_le_of_periodic hR hM hper').trans_eq ?_
  rw [lintegral_indicator_one₀ (hE.nullMeasurableSet.mono Measure.restrict_le_self),
    Measure.restrict_apply hE]

private lemma lintegral_set_vadd_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {S : Set ℝ} (hSm : MeasurableSet S) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ t in S, g (t +ᵥ x)) ∂μ = volume S * ∫⁻ x, g x ∂μ := by
  have hmeas_prod : Measurable (fun p : ℝ × X ↦ S.indicator 1 p.1 * g (p.1 +ᵥ p.2)) :=
    ((measurable_one.indicator hSm).comp measurable_fst).mul (hg.comp measurable_vadd)
  have hx_eq : ∀ x : X, (∫⁻ t in S, g (t +ᵥ x)) =
      ∫⁻ t, S.indicator 1 t * g (t +ᵥ x) ∂volume := fun x ↦ by
    rw [← lintegral_indicator hSm]; refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ S <;> simp [ht]
  simp_rw [hx_eq]
  rw [lintegral_lintegral_swap (f := fun x t ↦ S.indicator 1 t * g (t +ᵥ x))
    (hmeas_prod.comp measurable_swap).aemeasurable]
  have ht_eq : ∀ t : ℝ, ∫⁻ x, S.indicator 1 t * g (t +ᵥ x) ∂μ =
      S.indicator 1 t * ∫⁻ x, g x ∂μ := fun t ↦ by
    have hm : Measurable (fun x : X ↦ g (t +ᵥ x)) := hg.comp (measurable_const_vadd t)
    rw [lintegral_const_mul (S.indicator 1 t) hm]; congr 1
    exact (lintegral_map hg (measurable_const_vadd t)).symm.trans
      (by rw [(vadd_measurePreserving μ t).map_eq])
  simp_rw [ht_eq, lintegral_mul_const _ (measurable_one.indicator hSm),
    lintegral_indicator_one₀ hSm.nullMeasurableSet]

private lemma measurable_lintegral_vadd {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {A : Set ℝ} (hAm : MeasurableSet A) {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : X ↦ ∫⁻ t in A, g (t +ᵥ x)) := by
  have hc : (fun x : X ↦ ∫⁻ t in A, g (t +ᵥ x)) =
      fun x ↦ ∫⁻ t, A.indicator 1 t * g (t +ᵥ x) ∂volume := by
    ext x; rw [← lintegral_indicator hAm]; refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ A <;> simp [ht]
  rw [hc]
  exact (((measurable_one.indicator hAm).comp measurable_snd).mul
    (hg.comp (measurable_vadd.comp measurable_swap))).lintegral_prod_right

private lemma lintegral_indicator_vadd_eq_vol {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd ℝ X] {B : Set X} (hBm : MeasurableSet B) {S : Set ℝ} (x : X) :
    (∫⁻ t in S, B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) = volume (((fun t ↦ t +ᵥ x) ⁻¹' B) ∩ S) := by
  have hc : (fun t : ℝ ↦ B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) =
      ((fun t ↦ t +ᵥ x) ⁻¹' B).indicator 1 := by
    ext t; by_cases ht : t +ᵥ x ∈ B <;> simp [Set.indicator, ht]
  rw [hc, lintegral_indicator_one₀
    ((measurable_vadd_const x hBm).nullMeasurableSet.mono Measure.restrict_le_self),
    Measure.restrict_apply (measurable_vadd_const x hBm)]

private lemma periodic_superlevel_le {s : ℕ → ℝ} {P₀ P : ℕ} {θ M : ℝ} (hM : 0 < M)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ_per : ∀ t (m : ℤ), φ (t + (m : ℝ) * M) = φ t) :
    MeasurableSet {t : ℝ | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s φ N t} ∧
    volume ({t : ℝ | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s φ N t} ∩ Ico 0 M) /
      ENNReal.ofReal M ≤
      upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s φ N t} := by
  let G : Set ℝ := {t : ℝ | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s φ N t}
  have hGm : MeasurableSet G := by
    have : G = ⋃ N ∈ Finset.Icc P₀ P, (fun t ↦ flowSubseqAverage s φ N t) ⁻¹' Ici θ := by
      ext; simp [G]
    exact this ▸ MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc P₀ P)) fun N _ ↦
      measurableSet_Ici.preimage (measurable_flowSubseqAverage s hφm N)
  have hG_per : ∀ t (m : ℤ), (t + (m : ℝ) * M ∈ G) ↔ t ∈ G := fun t m ↦ by
    have havg : ∀ N, flowSubseqAverage s φ N (t + (m : ℝ) * M) = flowSubseqAverage s φ N t :=
      fun N ↦ by
        simp only [flowSubseqAverage_def, vadd_eq_add]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show s k + (t + (m : ℝ) * M) = (s k + t) + (m : ℝ) * M by ring, hφ_per (s k + t) m]
    simp [G, havg]
  exact ⟨hGm, le_upperLebesgueDensity_of_periodic hGm hM hG_per⟩

private lemma measure_le_of_mul_J_le {K R : ℝ} (hK : 0 ≤ K) {b e : ℝ≥0∞}
    (hJ_ineq : ∀ J₀ : ℝ, 0 < J₀ →
      ENNReal.ofReal J₀ * b ≤ ENNReal.ofReal K * ENNReal.ofReal (J₀ + 2 * R + 1) * e) :
    b ≤ ENNReal.ofReal K * e := by
  by_cases he_top : e = ∞
  · by_cases hK0 : K = 0
    · simp [show b = 0 by simpa [hK0] using hJ_ineq 1 one_pos]
    · rw [he_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hK (Ne.symm hK0))).ne']
      exact le_top
  · have hrat : Tendsto (fun J₀ : ℕ ↦ ENNReal.ofReal (((J₀ : ℝ) + 2 * R + 1) / (J₀ : ℝ)))
        atTop (nhds 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have heq : (fun J₀ : ℕ ↦ ((J₀ : ℝ) + 2 * R + 1) / (J₀ : ℝ)) =ᶠ[atTop]
          (fun J₀ : ℕ ↦ 1 + (2 * R + 1) * (J₀ : ℝ)⁻¹) := by
        filter_upwards [eventually_ge_atTop 1] with J₀ hJ₀
        have hJ : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hJ]; ring
      have hlim : Tendsto (fun J₀ : ℕ ↦ 1 + (2 * R + 1) * (J₀ : ℝ)⁻¹) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * R + 1))
      exact hlim.congr' heq.symm
    have htend : Tendsto (fun J₀ : ℕ ↦
        ENNReal.ofReal K * ENNReal.ofReal (((J₀ : ℝ) + 2 * R + 1) / (J₀ : ℝ)) * e)
        atTop (nhds (ENNReal.ofReal K * e)) := by
      have h1 := ENNReal.Tendsto.const_mul hrat (a := ENNReal.ofReal K) (Or.inl one_ne_zero)
      simpa only [mul_one] using ENNReal.Tendsto.mul_const h1 (b := e) (Or.inr he_top)
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with J₀ hJ₀
    have hJp : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
    have hJne0 : ENNReal.ofReal (J₀ : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hJp).ne'
    have hJtop : ENNReal.ofReal (J₀ : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
    have h2 : b ≤ (ENNReal.ofReal K * ENNReal.ofReal ((J₀ : ℝ) + 2 * R + 1) * e) /
        ENNReal.ofReal (J₀ : ℝ) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hJne0) (Or.inl hJtop)).mpr
        (by rw [mul_comm]; exact hJ_ineq (J₀ : ℝ) hJp)
    refine h2.trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos hJp, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- **Calderón transference for sets**: if a maximal inequality for flow
subsequence averages along `s : ℕ → ℝ` over horizons $N \in [P_0, P]$ holds on $\mathbb{R}$
with respect to upper Lebesgue density and constant $C \ge 0$, then the same maximal inequality
holds on every jointly measurable measure-preserving $\mathbb{R}$-flow $(X, \mu, +ᵥ)$ with
`[SFinite μ]`. -/
theorem calderon_transference_sets {s : ℕ → ℝ} {P₀ P : ℕ} {θ C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ E : Set ℝ, MeasurableSet E →
      upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc P₀ P,
        θ ≤ flowSubseqAverage s (E.indicator 1) N t} ≤
      ENNReal.ofReal C * upperLebesgueDensity E)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {E' : Set X} (hE' : MeasurableSet E') :
    μ {x : X | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s (E'.indicator 1) N x} ≤
      ENNReal.ofReal C * μ E' := by
  let B : Set X := {x : X | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s (E'.indicator 1) N x}
  have hBm : MeasurableSet B := by
    have : B = ⋃ N ∈ Finset.Icc P₀ P,
        (fun x ↦ flowSubseqAverage s (E'.indicator 1) N x) ⁻¹' Ici θ := by ext; simp [B]
    exact this ▸ MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc P₀ P)) fun N _ ↦
      measurableSet_Ici.preimage (measurable_flowSubseqAverage s (measurable_one.indicator hE') N)
  let R : ℝ := ∑ k ∈ Finset.range P, |s k|
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs_bd : ∀ k < P, |s k| ≤ R := fun k hk ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_range.mpr hk)
  refine measure_le_of_mul_J_le (R := R) hC fun J₀ hJ₀ ↦ ?_
  let M : ℝ := J₀ + 2 * R + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let A : Set ℝ := Ico (-R) (-R + M)
  have hAm : MeasurableSet A := measurableSet_Ico
  have hpointwise : ∀ x : X,
      (∫⁻ t in Icc 0 J₀, B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) ≤
      ENNReal.ofReal C * ∫⁻ t in A, E'.indicator (1 : X → ℝ≥0∞) (t +ᵥ x) := fun x ↦ by
    let E_x : Set ℝ := (fun t ↦ t +ᵥ x) ⁻¹' E'
    have hExm : MeasurableSet E_x := measurable_vadd_const x hE'
    let E_per : Set ℝ := (periodicWrap R M) ⁻¹' (E_x ∩ A)
    have hEperm : MeasurableSet E_per := (measurable_periodicWrap R M) (hExm.inter hAm)
    have hE_per_eq : ∀ t (m : ℤ), (t + (m : ℝ) * M ∈ E_per) ↔ t ∈ E_per := fun t m ↦ by
      simp [E_per, periodicWrap_add_int_mul R hM t m]
    have hE_per_A : E_per ∩ A = E_x ∩ A := by
      ext t; exact ⟨fun ⟨ht, htA⟩ ↦ by rwa [Set.mem_preimage, periodicWrap_eq_self hM htA] at ht,
        fun ⟨htE, htA⟩ ↦
          ⟨by rw [Set.mem_preimage, periodicWrap_eq_self hM htA]; exact ⟨htE, htA⟩, htA⟩⟩
    have hG := periodic_superlevel_le (s := s) (P₀ := P₀) (P := P) (θ := θ) hM
      (measurable_one.indicator hEperm) fun t m ↦ by
        by_cases ht : t ∈ E_per <;> simp [ht, hE_per_eq t m]
    have hG_sub : ((fun t ↦ t +ᵥ x) ⁻¹' B) ∩ Icc 0 J₀ ⊆
        {t : ℝ | ∃ N ∈ Finset.Icc P₀ P, θ ≤ flowSubseqAverage s (E_per.indicator 1) N t} ∩
          Ico 0 M := by
      rintro t ⟨⟨N, hN, hθ⟩, htI⟩
      refine ⟨⟨N, hN, hθ.trans_eq ?_⟩, htI.1, by dsimp [M]; linarith [htI.2]⟩
      rw [flowSubseqAverage_vadd]; simp only [flowSubseqAverage_def, vadd_eq_add]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsk_bd :=
        abs_le.mp (hs_bd k ((Finset.mem_range.mp hk).trans_le (Finset.mem_Icc.mp hN).2))
      have hskt_A : s k + t ∈ A := ⟨by linarith [htI.1], by dsimp [M]; linarith [htI.2]⟩
      have hmem_iff : s k + t ∈ E_per ↔ (s k + t) +ᵥ x ∈ E' := by
        simp [E_per, periodicWrap_eq_self hM hskt_A, E_x, hskt_A]
      by_cases h1 : s k + t ∈ E_per
      · simp [h1, hmem_iff.mp h1]
      · simp [h1, mt hmem_iff.mpr h1]
    have hdiv : volume (((fun t ↦ t +ᵥ x) ⁻¹' B) ∩ Icc 0 J₀) / ENNReal.ofReal M ≤
        ENNReal.ofReal C * volume (E_x ∩ A) / ENNReal.ofReal M := by
      refine ((ENNReal.div_le_div_right (measure_mono hG_sub) _).trans hG.2).trans
        ((hR E_per hEperm).trans ?_)
      exact (mul_le_mul_of_nonneg_left
        ((upperLebesgueDensity_le_of_periodic hEperm hR_nn hM hE_per_eq).trans_eq
          (by rw [hE_per_A])) bot_le).trans_eq (mul_div_assoc' _ _ _)
    have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    have hMt : ENNReal.ofReal M ≠ ∞ := ENNReal.ofReal_ne_top
    rw [lintegral_indicator_vadd_eq_vol hBm, lintegral_indicator_vadd_eq_vol hE']
    exact (ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hMt)).mp hdiv |>.trans_eq
      (ENNReal.div_mul_cancel hM0 hMt)
  have hLHS : ∫⁻ x, (∫⁻ t in Icc 0 J₀, B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) ∂μ =
      ENNReal.ofReal J₀ * μ B := by
    rw [lintegral_set_vadd_eq μ measurableSet_Icc (measurable_one.indicator hBm),
      Real.volume_Icc, sub_zero, lintegral_indicator_one₀ hBm.nullMeasurableSet]
  have hRHS : ∫⁻ x, ENNReal.ofReal C * (∫⁻ t in A, E'.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) ∂μ =
      ENNReal.ofReal C * ENNReal.ofReal M * μ E' := by
    rw [lintegral_const_mul _ (measurable_lintegral_vadd hAm (measurable_one.indicator hE')),
      lintegral_set_vadd_eq μ hAm (measurable_one.indicator hE'), Real.volume_Ico,
      add_sub_cancel_left, lintegral_indicator_one₀ hE'.nullMeasurableSet, mul_assoc]
  exact hLHS.symm.trans_le ((lintegral_mono hpointwise).trans_eq hRHS)

private lemma locallyIntegrable_periodicWrap_comp {g : ℝ → ℝ} (hg : Measurable g)
    {R M : ℝ} (hM : 0 < M) (hfin : ∫⁻ t in Ico (-R) (-R + M), ENNReal.ofReal |g t| < ∞) :
    LocallyIntegrable (fun u ↦ g (periodicWrap R M u)) volume := by
  let φ : ℝ → ℝ := fun u ↦ g (periodicWrap R M u)
  have hφm : Measurable φ := hg.comp (measurable_periodicWrap R M)
  refine locallyIntegrable_iff.mpr fun K hK ↦ ⟨hφm.aestronglyMeasurable, ?_⟩
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
  let B' : ℝ := max B 0
  have hK_sub : K ⊆ Icc (-B') B' := fun t ht ↦ by
    have ht' := hB ht; rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at ht'
    exact ⟨(neg_le_neg (le_max_left B 0)).trans ht'.1, ht'.2.trans (le_max_left B 0)⟩
  let m₀ : ℤ := ⌊(-B' + R) / M⌋
  let L : ℕ := ⌈(2 * B' + M) / M⌉₊
  have hcov : Icc (-B') B' ⊆ ⋃ n ∈ Finset.range (L + 1),
      Ico (-R + ((m₀ + n : ℤ) : ℝ) * M) (-R + (((m₀ + n : ℤ) : ℝ) + 1) * M) := by
    intro t ⟨ht1, ht2⟩; let z : ℤ := ⌊(t + R) / M⌋
    have hz_ge : m₀ ≤ z := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hM.le)
    let n : ℕ := (z - m₀).toNat
    have hzn : (m₀ + n : ℤ) = z := by omega
    have hn_le : n ≤ L := by
      have h1 : (z : ℝ) ≤ (t + R) / M := Int.floor_le _
      have h2 : (-B' + R) / M - 1 < (m₀ : ℝ) := Int.sub_one_lt_floor _
      have hzn' : (n : ℝ) = (z : ℝ) - (m₀ : ℝ) := by
        have : (z - m₀ : ℤ) = (n : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        exact_mod_cast this.symm
      have hd : (t + R) / M - ((-B' + R) / M - 1) ≤ (2 * B' + M) / M := by
        rw [show (t + R) / M - ((-B' + R) / M - 1) = (t + B' + M) / M by field_simp [hM.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) hM.le
      have hn_lt : (n : ℝ) < (L : ℝ) + 1 :=
        (by linarith : (n : ℝ) < (2 * B' + M) / M).trans_le
          ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hn_lt)
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le)) ?_; rw [hzn]
    exact ⟨by linarith [(le_div_iff₀ hM).mp (Int.floor_le ((t + R) / M))],
      by linarith [(div_lt_iff₀ hM).mp (Int.lt_floor_add_one ((t + R) / M))]⟩
  have hdisj : (Finset.range (L + 1) : Set ℕ).PairwiseDisjoint
      fun n ↦ Ico (-R + ((m₀ + n : ℤ) : ℝ) * M) (-R + (((m₀ + n : ℤ) : ℝ) + 1) * M) := by
    intro n₁ _ n₂ _ hne; rw [Function.onFun, Set.disjoint_left]; rintro t h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : ((m₀ + n₁ : ℤ) : ℝ) + 1 ≤ ((m₀ + n₂ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : m₀ + n₁ + 1 ≤ m₀ + n₂)
      linarith [h1.2, h2.1, mul_le_mul_of_nonneg_right hle hM.le]
    · have hle : ((m₀ + n₂ : ℤ) : ℝ) + 1 ≤ ((m₀ + n₁ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : m₀ + n₂ + 1 ≤ m₀ + n₁)
      linarith [h2.2, h1.1, mul_le_mul_of_nonneg_right hle hM.le]
  have hper : ∀ u (m : ℤ), ENNReal.ofReal |φ (u + (m : ℝ) * M)| = ENNReal.ofReal |φ u| :=
    fun u m ↦ by simp [φ, periodicWrap_add_int_mul R hM u m]
  rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_eq_ofReal_abs]
  refine (lintegral_mono_set (hK_sub.trans hcov)).trans_lt ?_
  rw [lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ico]
  have hterm : ∀ n ∈ Finset.range (L + 1),
      (∫⁻ t in Ico (-R + ((m₀ + n : ℤ) : ℝ) * M) (-R + (((m₀ + n : ℤ) : ℝ) + 1) * M),
        ENNReal.ofReal |φ t|) = ∫⁻ t in Ico (-R) (-R + M), ENNReal.ofReal |g t| := fun n _ ↦ by
    rw [lintegral_Ico_periodic hper (-R) (m₀ + n)]
    exact setLIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
      simp [φ, periodicWrap_eq_self hM ht]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) hfin

private lemma calderon_transference_integrable_horizon {s : ℕ → ℝ} {P : ℕ} {γ C : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (hR : ∀ φ : ℝ → ℝ, LocallyIntegrable φ volume →
      upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ ≤ flowSubseqAverage s φ N t} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ) *
        funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ t|))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    μ {x : X | ∃ N ∈ Finset.Icc 1 P, γ ≤ flowSubseqAverage s f N x} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ) * ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
  let f₀ : X → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.measurable_mk
  have hf_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_fin : ∫⁻ x, ENNReal.ofReal |f₀ x| ∂μ < ∞ := by
    have hfi := (hf.congr hf_ae).2
    rwa [hasFiniteIntegral_iff_eNorm, (by simp_rw [Real.eNorm_eq_ofReal_abs] :
      (∫⁻ x, ‖f₀ x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal |f₀ x| ∂μ)] at hfi
  have hB_ae : {x : X | ∃ N ∈ Finset.Icc 1 P, γ ≤ flowSubseqAverage s f N x} =ᵐ[μ]
      {x : X | ∃ N ∈ Finset.Icc 1 P, γ ≤ flowSubseqAverage s f₀ N x} := by
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, f (s k +ᵥ x) = f₀ (s k +ᵥ x) :=
      ae_all_iff.mpr fun k ↦
        (vadd_measurePreserving μ (s k)).quasiMeasurePreserving.ae_eq_comp hf_ae
    refine Eventually.set_eq (hall.mono fun x hx ↦ ?_)
    have heqN : ∀ N, flowSubseqAverage s f N x = flowSubseqAverage s f₀ N x := fun N ↦ by
      simp only [flowSubseqAverage_def]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ hx k
    simp [heqN]
  rw [measure_congr hB_ae,
    lintegral_congr_ae (hf_ae.mono fun _ hx ↦ congrArg (fun r ↦ ENNReal.ofReal |r|) hx)]
  let B : Set X := {x : X | ∃ N ∈ Finset.Icc 1 P, γ ≤ flowSubseqAverage s f₀ N x}
  have hBm : MeasurableSet B := by
    have : B = ⋃ N ∈ Finset.Icc 1 P,
        (fun x ↦ flowSubseqAverage s f₀ N x) ⁻¹' Ici γ := by ext; simp [B]
    exact this ▸ MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 P)) fun N _ ↦
      measurableSet_Ici.preimage (measurable_flowSubseqAverage s hf₀_meas N)
  let R : ℝ := ∑ k ∈ Finset.range P, |s k|
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs_bd : ∀ k < P, |s k| ≤ R := fun k hk ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_range.mpr hk)
  have hK_eq : ENNReal.ofReal (C / γ) = ENNReal.ofReal C / ENNReal.ofReal γ :=
    ENNReal.ofReal_div_of_pos hγ
  rw [← hK_eq]
  refine measure_le_of_mul_J_le (R := R) (div_nonneg hC hγ.le) fun J₀ hJ₀ ↦ ?_
  let M : ℝ := J₀ + 2 * R + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let A : Set ℝ := Ico (-R) (-R + M)
  have hAm : MeasurableSet A := measurableSet_Ico
  let g_norm : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |f₀ y|
  have hgn_meas : Measurable g_norm := (continuous_abs.measurable.comp hf₀_meas).ennreal_ofReal
  have hm_intA := measurable_lintegral_vadd hAm hgn_meas
  have hRHS_eq : ∫⁻ x, (∫⁻ t in A, g_norm (t +ᵥ x)) ∂μ =
      ENNReal.ofReal M * ∫⁻ x, g_norm x ∂μ := by
    rw [lintegral_set_vadd_eq μ hAm hgn_meas, Real.volume_Ico, add_sub_cancel_left]
  have hae_fin : ∀ᵐ x ∂μ, (∫⁻ t in A, g_norm (t +ᵥ x)) < ∞ :=
    ae_lt_top hm_intA (hRHS_eq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀_fin)).ne
  have hpointwise : ∀ᵐ x ∂μ,
      (∫⁻ t in Icc 0 J₀, B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) ≤
      ENNReal.ofReal (C / γ) * ∫⁻ t in A, g_norm (t +ᵥ x) := by
    filter_upwards [hae_fin] with x hx_fin
    let g_x : ℝ → ℝ := fun t ↦ f₀ (t +ᵥ x)
    have hgx_m : Measurable g_x := hf₀_meas.comp (measurable_vadd_const x)
    let φ : ℝ → ℝ := fun u ↦ g_x (periodicWrap R M u)
    have hφ_loc : LocallyIntegrable φ volume :=
      locallyIntegrable_periodicWrap_comp hgx_m hM hx_fin
    have hφ_per : ∀ t (m : ℤ), φ (t + (m : ℝ) * M) = φ t := fun t m ↦ by
      simp [φ, periodicWrap_add_int_mul R hM t m]
    have hG := periodic_superlevel_le (s := s) (P₀ := 1) (P := P) (θ := γ) hM
      (hgx_m.comp (measurable_periodicWrap R M)) hφ_per
    have hG_sub : ((fun t ↦ t +ᵥ x) ⁻¹' B) ∩ Icc 0 J₀ ⊆
        {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ ≤ flowSubseqAverage s φ N t} ∩ Ico 0 M := by
      rintro t ⟨⟨N, hN, hγ'⟩, htI⟩
      refine ⟨⟨N, hN, hγ'.trans_eq ?_⟩, htI.1, by dsimp [M]; linarith [htI.2]⟩
      rw [flowSubseqAverage_vadd]; simp only [flowSubseqAverage_def, vadd_eq_add]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsk_bd :=
        abs_le.mp (hs_bd k ((Finset.mem_range.mp hk).trans_le (Finset.mem_Icc.mp hN).2))
      have hskt_A : s k + t ∈ A := ⟨by linarith [htI.1], by dsimp [M]; linarith [htI.2]⟩
      simp [φ, periodicWrap_eq_self hM hskt_A, g_x]
    have h3 : funUpperLebesgueDensity (fun u ↦ ENNReal.ofReal |φ u|) ≤
        (∫⁻ t in A, g_norm (t +ᵥ x)) / ENNReal.ofReal M := by
      refine (funUpperLebesgueDensity_le_of_periodic hR_nn hM
        (fun u m ↦ by simp [hφ_per u m])).trans_eq ?_
      congr 1; exact setLIntegral_congr_fun hAm fun t ht ↦ by
        simp [φ, periodicWrap_eq_self hM ht, g_x, g_norm]
    have hdiv : volume (((fun t ↦ t +ᵥ x) ⁻¹' B) ∩ Icc 0 J₀) / ENNReal.ofReal M ≤
        ENNReal.ofReal (C / γ) * (∫⁻ t in A, g_norm (t +ᵥ x)) / ENNReal.ofReal M := by
      refine ((ENNReal.div_le_div_right (measure_mono hG_sub) _).trans hG.2).trans ?_
      rw [hK_eq]
      exact (hR φ hφ_loc).trans
        ((mul_le_mul_of_nonneg_left h3 bot_le).trans_eq (mul_div_assoc' _ _ _))
    have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    have hMt : ENNReal.ofReal M ≠ ∞ := ENNReal.ofReal_ne_top
    rw [lintegral_indicator_vadd_eq_vol hBm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hMt)).mp hdiv |>.trans_eq
      (ENNReal.div_mul_cancel hM0 hMt)
  have hLHS : ∫⁻ x, (∫⁻ t in Icc 0 J₀, B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) ∂μ =
      ENNReal.ofReal J₀ * μ B := by
    rw [lintegral_set_vadd_eq μ measurableSet_Icc (measurable_one.indicator hBm),
      Real.volume_Icc, sub_zero, lintegral_indicator_one₀ hBm.nullMeasurableSet]
  calc ENNReal.ofReal J₀ * μ B
      = ∫⁻ x, (∫⁻ t in Icc 0 J₀, B.indicator (1 : X → ℝ≥0∞) (t +ᵥ x)) ∂μ := hLHS.symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (C / γ) * (∫⁻ t in A, g_norm (t +ᵥ x)) ∂μ :=
        lintegral_mono_ae hpointwise
    _ = ENNReal.ofReal (C / γ) * ENNReal.ofReal M * ∫⁻ x, g_norm x ∂μ := by
        rw [lintegral_const_mul _ hm_intA, hRHS_eq, mul_assoc]

/-- Finite-horizon-hypothesis version of Calderón transference for integrable functions: if a
weak-type $(1, 1)$ maximal inequality holds on $\mathbb{R}$ for every finite horizon
$P \in \mathbb{N}$, every locally integrable $\varphi : \mathbb{R} \to \mathbb{R}$, and every
$\gamma' > 0$, then the full weak-type $(1, 1)$ supremum maximal inequality holds for every
integrable $f \in L^1(\mu)$ on every jointly measurable measure-preserving $\mathbb{R}$-flow
$(X, \mu, +ᵥ)$ with `[SFinite μ]`. -/
theorem calderon_transference_integrable_finHorizon {s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (P : ℕ) (φ : ℝ → ℝ), LocallyIntegrable φ volume → ∀ γ' : ℝ, 0 < γ' →
      upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ N t} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ') *
        funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ t|))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {f : X → ℝ} (hf : Integrable f μ) {γ : ℝ} (hγ : 0 < γ) :
    μ {x : X | (γ : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s f N.1 x : EReal)} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  have hex : ∀ γ' : ℝ, 0 < γ' →
      μ {x : X | ∃ N : ℕ, 1 ≤ N ∧ γ' ≤ flowSubseqAverage s f N x} ≤
        (ENNReal.ofReal C / ENNReal.ofReal γ') * ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    intro γ' hγ'
    rw [ofReal_integral_eq_lintegral_ofReal hf.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    let S : ℕ → Set X := fun P ↦ {x : X | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s f N x}
    have hS_mono : Monotone S := fun m n hmn x ⟨N, hN, hge⟩ ↦
      ⟨N, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hN).1, (Finset.mem_Icc.mp hN).2.trans hmn⟩, hge⟩
    have hS_union :
        {x : X | ∃ N : ℕ, 1 ≤ N ∧ γ' ≤ flowSubseqAverage s f N x} = ⋃ P : ℕ, S P := by
      ext x; simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, Finset.mem_Icc]
      exact ⟨fun ⟨N, h1, hge⟩ ↦ ⟨N, N, ⟨h1, le_rfl⟩, hge⟩,
        fun ⟨_, N, ⟨h1, _⟩, hge⟩ ↦ ⟨N, h1, hge⟩⟩
    rw [hS_union, hS_mono.measure_iUnion]
    exact iSup_le fun P ↦ calderon_transference_integrable_horizon hC hγ'
      (fun φ hφ ↦ hR P φ hφ γ' hγ') μ hf
  let γn : ℕ → ℝ := fun n ↦ γ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)
  have hγn_pos : ∀ n : ℕ, 0 < γn n := fun n ↦ by
    have hinv_lt : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
    exact mul_pos hγ (sub_pos.mpr hinv_lt)
  have hγn_lt : ∀ n : ℕ, γn n < γ := fun n ↦ by
    have hinv_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    dsimp only [γn]; nlinarith
  have hbound_n : ∀ n : ℕ,
      μ {x : X | (γ : EReal) ≤
          ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s f N.1 x : EReal)} ≤
        ENNReal.ofReal (C / γn n) * ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    intro n
    have hsub :
        {x : X | (γ : EReal) ≤ ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s f N.1 x : EReal)} ⊆
        {x : X | ∃ N : ℕ, 1 ≤ N ∧ γn n ≤ flowSubseqAverage s f N x} := by
      intro x hx
      by_contra hno
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hno
      have hle_sup :
          ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s f N.1 x : EReal) ≤ (γn n : EReal) :=
        iSup_le fun N ↦ EReal.coe_le_coe_iff.mpr (hno N.1 N.2).le
      have hlt : (γn n : EReal) < (γ : EReal) := EReal.coe_lt_coe_iff.mpr (hγn_lt n)
      exact hlt.not_ge (hx.trans hle_sup)
    refine (measure_mono hsub).trans ((hex (γn n) (hγn_pos n)).trans_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (hγn_pos n)]
  have hγn_tendsto : Tendsto γn atTop (nhds γ) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa [γn] using
      (tendsto_const_nhds (x := γ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / γn n) * ENNReal.ofReal (∫ x, |f x| ∂μ))
        atTop (nhds ((ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ x, |f x| ∂μ))) := by
    rw [← ENNReal.ofReal_div_of_pos hγ]
    exact ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto (C / γ)).comp
        (tendsto_const_nhds.div hγn_tendsto hγ.ne'))
      (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto hrhs_tendsto (Eventually.of_forall hbound_n)

/-- **Calderón transference for integrable functions**: if a weak-type $(1, 1)$
maximal inequality holds for all locally integrable functions $\varphi : \mathbb{R} \to \mathbb{R}$
and thresholds $\gamma' > 0$ with respect to upper Lebesgue density on $\mathbb{R}$, then the same
weak-type $(1, 1)$ maximal inequality holds for every integrable $f \in L^1(\mu)$ on every jointly
measurable measure-preserving $\mathbb{R}$-flow $(X, \mu, +ᵥ)$ with `[SFinite μ]`. -/
theorem calderon_transference_integrable {s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (φ : ℝ → ℝ), LocallyIntegrable φ volume → ∀ γ' : ℝ, 0 < γ' →
      upperLebesgueDensity {t : ℝ | (γ' : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s φ N.1 t : EReal)} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ') *
        funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ t|))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {f : X → ℝ} (hf : Integrable f μ) {γ : ℝ} (hγ : 0 < γ) :
    μ {x : X | (γ : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s f N.1 x : EReal)} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  refine calderon_transference_integrable_finHorizon hC (fun P φ hφ γ' hγ' ↦ ?_) μ hf hγ
  have hsub : {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ N t} ⊆
      {t : ℝ | (γ' : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s φ N.1 t : EReal)} := by
    rintro t ⟨N, hN, hge⟩
    exact (EReal.coe_le_coe_iff.mpr hge).trans
      (le_iSup (fun M : {M : ℕ // 1 ≤ M} ↦ (flowSubseqAverage s φ M.1 t : EReal))
        ⟨N, (Finset.mem_Icc.mp hN).1⟩)
  exact (upperLebesgueDensity_mono hsub).trans (hR φ hφ γ' hγ')

end CalderonTransference

end PaperLib.Dynamics
