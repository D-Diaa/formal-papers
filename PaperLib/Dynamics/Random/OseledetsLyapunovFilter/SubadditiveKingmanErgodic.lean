module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Borel–Cantelli Subexponential Growth, Birkhoff, and Kingman Subadditive Ergodic Theorems

This module provides self-contained proofs (under standard Lean axioms) of three foundational
almost-everywhere ergodic limit theorems over any probability-measure-preserving system
`(Ω, μ, T)` without assuming ergodicity:

- `Dynamics.LivsicOseledetsBSG.ae_tendsto_iterate_div_zero`: Borel–Cantelli subexponential growth
  `f (T^[n] ω) / n → 0` a.e. for every nonnegative `L¹` observable `f`.
- `Dynamics.LivsicOseledetsBSG.birkhoff_ae_tendsto_measurePreserving`: Birkhoff's pointwise ergodic
  theorem for `MeasurePreserving S μ μ`, yielding an `S`-invariant `L¹` limit `h` with
  `∫ h = ∫ f`.
- `Dynamics.LivsicOseledetsBSG.kingman_subadditive_ae_tendsto`: Kingman's subadditive ergodic
  theorem via Steele's maximal/greedy decomposition, yielding an integrable `T`-invariant a.e.
  limit `g` of `F n ω / n`.
-/

public section

namespace Dynamics.LivsicOseledetsBSG

open Filter MeasureTheory
open scoped Topology BigOperators

/-- Borel–Cantelli subexponential growth: for a nonnegative integrable observable `f` under a
measure-preserving map `T` on a probability space, `f (T^[n] ω) / n → 0` almost everywhere. -/
theorem ae_tendsto_iterate_div_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) := by
  let g : Ω → ℝ := fun ω ↦ max 0 (hf.aestronglyMeasurable.mk f ω)
  have hg_m : Measurable g := measurable_const.max hf.aestronglyMeasurable.measurable_mk
  have hfg : f =ᵐ[μ] g :=
    hf.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ by simp [g, ← hω, hf_nn ω]
  have hg_int : Integrable g μ := hf.congr hfg
  have hg_nn : ∀ ω, 0 ≤ g ω := fun _ ↦ le_max_left _ _
  have hiter : ∀ᵐ ω ∂μ, ∀ n : ℕ, f (T^[n] ω) = g (T^[n] ω) :=
    ae_all_iff.mpr fun n ↦ (hT.iterate n).quasiMeasurePreserving.ae_eq_comp hfg
  have heps : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      g (T^[n] ω) < (n : ℝ) * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    set ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by positivity
    let S : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) * ε ≤ g ω}
    have hS : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_le measurable_const hg_m
    have hsum : ∑' n : ℕ, μ (T^[n] ⁻¹' S n) ≠ ⊤ := by
      simp_rw [fun n ↦ (hT.iterate n).measure_preimage (hS n).nullMeasurableSet,
        fun n ↦ show μ (S n) = ∫⁻ ω, (S n).indicator (1 : Ω → ENNReal) ω ∂μ by
          rw [lintegral_indicator (hS n), Pi.one_def, lintegral_const, one_mul,
            Measure.restrict_apply_univ]]
      rw [← lintegral_tsum (f := fun n ω ↦ (S n).indicator (1 : Ω → ENNReal) ω)
        (fun n ↦ aemeasurable_const.indicator (hS n))]
      refine (lt_of_le_of_lt (lintegral_mono (g := fun ω ↦ ENNReal.ofReal (g ω / ε) + 1)
          fun ω ↦ ?_) ?_).ne
      · let N := Nat.floor (g ω / ε)
        rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn ↦ Set.indicator_of_notMem
          (not_le.mpr ((div_lt_iff₀ hε).mp (lt_of_lt_of_le (Nat.lt_floor_add_one _)
            (by exact_mod_cast (show N + 1 ≤ n by simpa [Finset.mem_range] using hn))))) _]
        calc ∑ n ∈ Finset.range (N + 1), (S n).indicator (1 : Ω → ENNReal) ω
            ≤ ∑ _n ∈ Finset.range (N + 1), (1 : ENNReal) :=
              Finset.sum_le_sum fun n _ ↦ Set.indicator_le_self _ _ _
          _ = (N : ENNReal) + 1 := by simp [Nat.cast_add]
          _ ≤ ENNReal.ofReal (g ω / ε) + 1 := by
              gcongr; rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (Nat.floor_le (div_nonneg (hg_nn ω) hε.le))
      · rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
        exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (lintegral_mono fun ω ↦ by
          simp [Real.eNorm_of_nonneg (div_nonneg (hg_nn ω) hε.le)])
          (hg_int.div_const ε).hasFiniteIntegral, measure_lt_top μ Set.univ⟩
    have hae : ∀ᵐ ω ∂μ, ω ∉ limsup (fun n ↦ T^[n] ⁻¹' S n) atTop := by
      rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero hsum
    exact hae.mono fun ω hω ↦ by
      have hω' : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T^[n] ω ∉ S n := by
        simpa [limsup_eq_iInf_iSup_of_nat, Set.mem_iInter, Set.mem_iUnion] using hω
      simp only [S, Set.mem_ofPred_eq, not_le] at hω'
      exact Filter.eventually_atTop.mpr hω'
  filter_upwards [hiter, ae_all_iff.mpr heps] with ω hω1 hω2
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω2 k); refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, sub_zero, hω1 n, abs_of_nonneg (div_nonneg (hg_nn _) hn_pos.le)]
  exact ((div_lt_div_of_pos_right (hN n (le_trans (le_max_left _ _) hn)) hn_pos).trans_eq
    (by field_simp)).trans hk

private theorem ae_eq_comp_of_le_comp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {φ : Ω → EReal} (hφ : Measurable φ) (hle : ∀ ω, φ ω ≤ φ (T ω)) :
    ∀ᵐ ω ∂μ, φ (T ω) = φ ω := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ, ¬ (φ ω ≤ (q : ℝ) ∧ ¬ φ (T ω) ≤ (q : ℝ)) := fun q ↦ by
    let S : Set Ω := {ω | φ ω ≤ (q : ℝ)}
    have hS : MeasurableSet S := measurableSet_le hφ measurable_const
    have hdiff : μ (S \ T ⁻¹' S) = 0 := by
      rw [measure_sdiff (fun ω hω ↦ le_trans (hle ω) hω) (hT.measurable hS).nullMeasurableSet
        (measure_ne_top μ _), hT.measure_preimage hS.nullMeasurableSet, tsub_self]
    rw [ae_iff]; convert hdiff using 2; ext ω; simp [S]
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  refine le_antisymm ?_ (hle ω); by_contra hgt; push Not at hgt
  obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hgt; exact hω q ⟨hq1.le, not_le.mpr hq2⟩

private theorem sum_ico_shift {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (a b k : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.Ico a b, f (T^[j] (T^[k] ω)) =
      ∑ j ∈ Finset.Ico (a + k) (b + k), f (T^[j] ω) :=
  Finset.sum_bij (fun j _ ↦ j + k) (fun _ hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - k, Finset.mem_Ico.mpr ⟨by simp at hj; omega, by simp at hj; omega⟩,
      by simp at hj; omega⟩) (fun _ _ ↦ by rw [← Function.iterate_add_apply])

private theorem greedy_subadditive_bound
    {Ω : Type*} (T : Ω → Ω) (F : ℕ → Ω → ℝ)
    (hF0 : ∀ ω, F 0 ω = 0) (hFsub : ∀ m n ω, F (m + n) ω ≤ F m ω + F n (T^[m] ω))
    (ψ : Ω → ℝ) (ε : ℝ) (hε : 0 < ε) (M : ℕ) (_hM : 1 ≤ M) :
    let B : Set Ω := {ω | ∀ k ∈ Finset.Icc 1 M, (k : ℝ) * (ψ ω + ε) < F k ω}
    let W : Ω → ℝ := fun ω ↦ |F 1 ω| + |ψ ω| + ε
    ∀ N : ℕ, ∀ ω : Ω, (∀ j : ℕ, ψ (T^[j] ω) = ψ ω) →
      F N ω ≤ (∑ j ∈ Finset.range N, (ψ (T^[j] ω) + ε)) +
        (∑ j ∈ Finset.range N, B.indicator W (T^[j] ω)) +
        (∑ j ∈ Finset.Ico (N - M) N, W (T^[j] ω)) := by
  intro B W N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ω hψ
    have hW_nn : ∀ x, 0 ≤ W x :=
      fun x ↦ by dsimp [W]; linarith [abs_nonneg (F 1 x), abs_nonneg (ψ x)]
    have hF1 : F 1 ω ≤ (ψ ω + ε) + W ω := by
      dsimp [W]; linarith [le_abs_self (F 1 ω), neg_le_abs (ψ ω)]
    have hψs : ∀ k j, ψ (T^[j] (T^[k] ω)) = ψ (T^[k] ω) := fun k j ↦ by
      rw [← Function.iterate_add_apply, hψ (j + k), hψ k]
    by_cases hN0 : N = 0
    · subst hN0; simp [hF0]
    · have hs1 : ∀ g : Ω → ℝ, ∑ j ∈ Finset.range N, g (T^[j] ω) =
          g ω + ∑ j ∈ Finset.range (N - 1), g (T^[j] (T ω)) := fun g ↦ by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply, add_comm]
      by_cases hcase : N < M ∨ ω ∈ B
      · have hstep := hFsub 1 (N - 1) ω
        rw [show 1 + (N - 1) = N by omega, Function.iterate_one] at hstep
        have hih := ih (N - 1) (by omega) (T ω) (fun j ↦ by simpa using hψs 1 j)
        rcases hcase with hNM | hB
        · have hB : ∑ j ∈ Finset.range (N - 1), B.indicator W (T^[j] (T ω)) ≤
              ∑ j ∈ Finset.range N, B.indicator W (T^[j] ω) := by
            rw [hs1 (B.indicator W)]
            linarith [Set.indicator_nonneg (fun x _ ↦ hW_nn x) (s := B) ω]
          have hW : W ω + ∑ j ∈ Finset.Ico ((N - 1) - M) (N - 1), W (T^[j] (T ω)) =
              ∑ j ∈ Finset.Ico (N - M) N, W (T^[j] ω) := by
            rw [show (N - 1) - M = 0 by omega, show N - M = 0 by omega,
              Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, ← hs1 W]
          linarith [hs1 (fun x ↦ ψ x + ε)]
        · have hW : ∑ j ∈ Finset.Ico ((N - 1) - M) (N - 1), W (T^[j] (T ω)) ≤
              ∑ j ∈ Finset.Ico (N - M) N, W (T^[j] ω) := by
            have := sum_ico_shift T W ((N - 1) - M) (N - 1) 1 ω
            rw [Function.iterate_one, show (N - 1) + 1 = N by omega] at this; rw [this]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ ↦ hW_nn _)
          have hBeq := hs1 (B.indicator W); rw [Set.indicator_of_mem hB] at hBeq
          linarith [hs1 (fun x ↦ ψ x + ε)]
      · push Not at hcase; rcases hcase with ⟨hNM, hB⟩
        simp only [B, Set.mem_ofPred_eq, not_forall, not_lt] at hB
        obtain ⟨k, hk_mem, hk_le⟩ := hB; rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hkM⟩
        have hstep := hFsub k (N - k) ω; rw [show k + (N - k) = N by omega] at hstep
        have hih := ih (N - k) (by omega) (T^[k] ω) (hψs k)
        have hFk : (k : ℝ) * (ψ ω + ε) = ∑ j ∈ Finset.range k, (ψ (T^[j] ω) + ε) := by
          rw [Finset.sum_congr rfl (fun j _ ↦ by rw [hψ j])]; simp; ring
        have hψ_eq : (∑ j ∈ Finset.range k, (ψ (T^[j] ω) + ε)) +
            ∑ j ∈ Finset.range (N - k), (ψ (T^[j] (T^[k] ω)) + ε) =
            ∑ j ∈ Finset.range N, (ψ (T^[j] ω) + ε) := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            sum_ico_shift T (fun x ↦ ψ x + ε) 0 (N - k) k ω, zero_add,
            show N - k + k = N by omega, Finset.sum_Ico_consecutive _ (Nat.zero_le k)
              (le_trans hkM hNM), Nat.Ico_zero_eq_range]
        have hB_le : ∑ j ∈ Finset.range (N - k), B.indicator W (T^[j] (T^[k] ω)) ≤
            ∑ j ∈ Finset.range N, B.indicator W (T^[j] ω) := by
          rw [← Nat.Ico_zero_eq_range, sum_ico_shift T (B.indicator W) 0 (N - k) k ω,
            zero_add, show N - k + k = N by omega]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun _ _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hW_nn x) _)
        have hW_le : ∑ j ∈ Finset.Ico ((N - k) - M) (N - k), W (T^[j] (T^[k] ω)) ≤
            ∑ j ∈ Finset.Ico (N - M) N, W (T^[j] ω) := by
          rw [sum_ico_shift T W ((N - k) - M) (N - k) k ω, show N - k + k = N by omega]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ ↦ hW_nn _)
        linarith

private lemma ereal_max_neg_bounds {x : EReal} {u K : ℝ} (_hu : 0 ≤ u) (hK : 0 ≤ K) (hx : x ≤ u) :
    -K ≤ (max x (-K : ℝ)).toReal ∧ (max x (-K : ℝ)).toReal ≤ u ∧
      x ≤ ((max x (-K : ℝ)).toReal : EReal) := by
  have hle_u : max x (-K : ℝ) ≤ (u : EReal) := max_le hx (EReal.coe_le_coe_iff.mpr (by linarith))
  have hcoe : ((max x (-K : ℝ)).toReal : EReal) = max x (-K : ℝ) :=
    EReal.coe_toReal (lt_of_le_of_lt hle_u (EReal.coe_lt_top u)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe (-K)) (le_max_right _ _)).ne'
  exact ⟨EReal.coe_le_coe_iff.mp (hcoe.symm ▸ le_max_right _ _),
    EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hle_u), hcoe.symm ▸ le_max_left _ _⟩

private lemma integrable_comp_mp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ f (T ω)) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hT)

private lemma integrable_sum_iterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (s : Finset ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ s, f (T^[j] ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    exact ((integrable_comp_mp (hT.iterate a) hf).add ih).congr
      (ae_of_all μ fun ω ↦ by simp only [Pi.add_apply, Finset.sum_insert ha])

private lemma integral_sum_iterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (s : Finset ℕ) :
    ∫ ω, (∑ j ∈ s, f (T^[j] ω)) ∂μ = (s.card : ℝ) * ∫ ω, f ω ∂μ := by
  have h1 : ∀ j : ℕ, ∫ ω, f (T^[j] ω) ∂μ = ∫ ω, f ω ∂μ := fun j ↦ by
    have hfm : AEStronglyMeasurable f (Measure.map T^[j] μ) := by
      rw [(hT.iterate j).map_eq]; exact hf.aestronglyMeasurable
    have hmap := integral_map (μ := μ) (φ := T^[j]) (hT.iterate j).measurable.aemeasurable hfm
    rw [(hT.iterate j).map_eq] at hmap; exact hmap.symm
  rw [integral_finsetSum s (f := fun j ω ↦ f (T^[j] ω))
    (fun j _ ↦ integrable_comp_mp (hT.iterate j) hf)]
  simp_rw [h1]; simp

private lemma ereal_liminf_neg (u : ℕ → EReal) :
    liminf (fun n ↦ -u n) atTop = -limsup u atTop :=
  le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun a ha ↦ liminf_le_of_frequently_le'
      ((frequently_lt_of_lt_limsup (u := u) (by isBoundedDefault)
        (by simpa [neg_neg] using EReal.neg_lt_neg_iff.mpr ha)).mono
        fun _ hn ↦ by simpa [neg_neg] using EReal.neg_le_neg_iff.mpr hn.le))
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le (by isBoundedDefault)
      ((eventually_lt_of_limsup_lt (u := u)
        (by simpa [neg_neg] using EReal.neg_lt_neg_iff.mpr ha) (by isBoundedDefault)).mono
        fun _ hn ↦ by simpa [neg_neg] using EReal.neg_le_neg_iff.mpr hn.le))

private lemma ae_tendsto_of_liminf_limsup_int_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : ℕ → Ω → ℝ}
    (hinf_fin : ∀ᵐ ω ∂μ, liminf (fun n ↦ (u n ω : EReal)) atTop ≠ ⊥ ∧
      liminf (fun n ↦ (u n ω : EReal)) atTop ≠ ⊤)
    (hsup_fin : ∀ᵐ ω ∂μ, limsup (fun n ↦ (u n ω : EReal)) atTop ≠ ⊥ ∧
      limsup (fun n ↦ (u n ω : EReal)) atTop ≠ ⊤)
    (hinf_int : Integrable (fun ω ↦ (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal) μ)
    (hsup_int : Integrable (fun ω ↦ (limsup (fun n ↦ (u n ω : EReal)) atTop).toReal) μ)
    (hle_int : ∫ ω, (limsup (fun n ↦ (u n ω : EReal)) atTop).toReal ∂μ ≤
      ∫ ω, (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal ∂μ) :
    (fun ω ↦ (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal) =ᵐ[μ]
        (fun ω ↦ (limsup (fun n ↦ (u n ω : EReal)) atTop).toReal) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop
        (𝓝 (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal) := by
  have hle_pt : ∀ᵐ ω ∂μ, (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal ≤
      (limsup (fun n ↦ (u n ω : EReal)) atTop).toReal := by
    filter_upwards [hinf_fin, hsup_fin] with ω ⟨hb1, ht1⟩ ⟨hb2, ht2⟩
    exact EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal ht1 hb1, EReal.coe_toReal ht2 hb2]; exact liminf_le_limsup)
  have h0 : ∫ ω, ((limsup (fun n ↦ (u n ω : EReal)) atTop).toReal -
      (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal) ∂μ = 0 := by
    rw [integral_sub hsup_int hinf_int]; linarith [integral_mono_ae hinf_int hsup_int hle_pt]
  have hae : (fun ω ↦ (liminf (fun n ↦ (u n ω : EReal)) atTop).toReal) =ᵐ[μ]
      (fun ω ↦ (limsup (fun n ↦ (u n ω : EReal)) atTop).toReal) :=
    ((integral_eq_zero_iff_of_nonneg_ae (hle_pt.mono fun _ h ↦ sub_nonneg.mpr h)
      (hsup_int.sub hinf_int)).mp h0).mono fun _ h ↦ by
        dsimp only [Pi.sub_apply, Pi.zero_apply] at h; linarith
  refine ⟨hae, ?_⟩; filter_upwards [hinf_fin, hsup_fin, hae] with ω ⟨hb1, ht1⟩ ⟨hb2, ht2⟩ heq
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le
    (by rw [EReal.coe_toReal ht1 hb1]) (by rw [heq, EReal.coe_toReal ht2 hb2]))

private theorem steeles_liminf_integral_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {F : ℕ → Ω → ℝ} (hFmeas : ∀ n, Measurable (F n))
    (hF0 : ∀ ω, F 0 ω = 0) (hFsub : ∀ m n ω, F (m + n) ω ≤ F m ω + F n (T^[m] ω))
    {H : Ω → ℝ} (hHmeas : Measurable H) (hHint : Integrable H μ) (hHnn : ∀ ω, 0 ≤ H ω)
    (hFdom : ∀ n ω, |F n ω| ≤ birkhoffSum T H n ω)
    {γ : ℝ} (hγ : ∀ n : ℕ, 1 ≤ n → γ ≤ (∫ ω, F n ω ∂μ) / (n : ℝ)) :
    let g_inf : Ω → EReal := fun ω ↦ liminf (fun n : ℕ ↦ ((F n ω / (n : ℝ) : ℝ) : EReal)) atTop
    (∀ᵐ ω ∂μ, g_inf ω ≠ ⊥ ∧ g_inf ω ≠ ⊤) ∧ Integrable (fun ω ↦ (g_inf ω).toReal) μ ∧
      γ ≤ ∫ ω, (g_inf ω).toReal ∂μ ∧ (∀ᵐ ω ∂μ, (g_inf (T ω)).toReal = (g_inf ω).toReal) := by
  intro g_inf
  have hFint : ∀ n, Integrable (F n) μ := fun n ↦
    (integrable_sum_iterate hT hHint (Finset.range n)).mono' (hFmeas n).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs, birkhoffSum] using hFdom n ω)
  have hg_meas : Measurable g_inf :=
    Measurable.liminf fun n ↦ measurable_coe_real_ereal.comp ((hFmeas n).div_const _)
  have hg_le_comp : ∀ ω, g_inf ω ≤ g_inf (T ω) := fun ω ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha_top | rfl
    · rcases lt_or_eq_of_le (bot_le : ⊥ ≤ a) with ha_bot | rfl
      · set r := a.toReal; rw [← EReal.coe_toReal ha_top.ne ha_bot.ne'] at ha ⊢
        obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt ha
        have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hq1
        have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((1 : ℝ) + (1 : ℝ) / (n : ℝ)))
              atTop (𝓝 ((1 : ℝ) / ((1 : ℝ) + 0))) := tendsto_const_nhds.div
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
            (by norm_num)
          rw [add_zero, div_one] at h1
          exact h1.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn
                              have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp)
        have htot : Tendsto (fun n : ℕ ↦ F 1 ω / ((n : ℝ) + 1) +
            ((n : ℝ) / ((n : ℝ) + 1)) * (q : ℝ)) atTop (𝓝 (0 + 1 * (q : ℝ))) :=
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
            (hdiv.mul tendsto_const_nhds)
        rw [zero_add, one_mul] at htot
        have hev := (tendsto_order.mp htot).2 r (EReal.coe_lt_coe_iff.mp hq2)
        refine liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦ ?_)
        obtain ⟨n, hn, hfn, hlin, hn1⟩ := (Filter.frequently_atTop.mp
          (hfreq.and_eventually (hev.and (eventually_ge_atTop 1)))) N
        refine ⟨n + 1, by omega, EReal.coe_le_coe_iff.mpr ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hsub := hFsub 1 n ω; rw [Nat.add_comm 1 n, Function.iterate_one] at hsub
        have hFn_lt := (div_lt_iff₀ hn_pos).mp (EReal.coe_lt_coe_iff.mp hfn)
        push_cast
        have hlt1 : F (n + 1) ω / ((n : ℝ) + 1) <
            F 1 ω / ((n : ℝ) + 1) + ((n : ℝ) / ((n : ℝ) + 1)) * (q : ℝ) := by
          calc F (n + 1) ω / ((n : ℝ) + 1) ≤ (F 1 ω + F n (T ω)) / ((n : ℝ) + 1) :=
                div_le_div_of_nonneg_right hsub hn1_pos.le
            _ < (F 1 ω + (q : ℝ) * (n : ℝ)) / ((n : ℝ) + 1) :=
                div_lt_div_of_pos_right (by linarith) hn1_pos
            _ = _ := by ring
        linarith
      · exact (not_lt_bot ha).elim
    · exact le_top
  have hg_inv := ae_eq_comp_of_le_comp hT hg_meas hg_le_comp
  let U_enn : Ω → ENNReal := fun ω ↦
    liminf (fun n : ℕ ↦ ENNReal.ofReal (birkhoffSum T H n ω / (n : ℝ))) atTop
  have hBmeas : ∀ n, Measurable (fun ω ↦ ENNReal.ofReal (birkhoffSum T H n ω / (n : ℝ))) := fun n ↦
    ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ ↦
      hHmeas.comp (hT.measurable.iterate j)).div_const _)
  have hU_enn_meas : Measurable U_enn := Measurable.liminf hBmeas
  have hU_lint_le : ∫⁻ ω, U_enn ω ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ := by
    refine le_trans (lintegral_liminf_le hBmeas)
      (liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_))
    by_cases hn : n = 0
    · subst hn; simp [birkhoffSum]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have heq : (fun ω ↦ ENNReal.ofReal (birkhoffSum T H n ω / (n : ℝ))) = fun ω ↦
          ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ j ∈ Finset.range n, ENNReal.ofReal (H (T^[j] ω)) := by
        ext ω; rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le)]
        congr 1; exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hHnn _
      rw [heq, lintegral_const_mul _ (f :=
        fun ω ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal (H (T^[j] ω)))
          (Finset.measurable_sum _ fun j _ ↦
            ENNReal.measurable_ofReal.comp (hHmeas.comp (hT.measurable.iterate j))),
        lintegral_finsetSum _ (f := fun j ω ↦ ENNReal.ofReal (H (T^[j] ω))) fun j _ ↦
          ENNReal.measurable_ofReal.comp (hHmeas.comp (hT.measurable.iterate j)),
        Finset.sum_congr rfl (fun j _ ↦ by
          simpa [Function.comp] using (hT.iterate j).lintegral_comp
            (ENNReal.measurable_ofReal.comp hHmeas)), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne',
        ENNReal.ofReal_one, one_mul]
  have hH_lint_lt : ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun ω ↦ by simp [Real.eNorm_of_nonneg (hHnn ω)])
      hHint.hasFiniteIntegral
  let U : Ω → ℝ := fun ω ↦ (U_enn ω).toReal
  have hU_meas : Measurable U := hU_enn_meas.ennreal_toReal
  have hU_nn : ∀ ω, 0 ≤ U ω := fun _ ↦ ENNReal.toReal_nonneg
  have hU_int : Integrable U μ := ⟨hU_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono
    fun ω ↦ by rw [Real.eNorm_of_nonneg (hU_nn ω)]; exact ENNReal.ofReal_toReal_le)
    (lt_of_le_of_lt hU_lint_le hH_lint_lt)⟩
  have hg_le_U : ∀ᵐ ω ∂μ, g_inf ω ≤ (U ω : EReal) := by
    filter_upwards [ae_lt_top hU_enn_meas (lt_of_le_of_lt hU_lint_le hH_lint_lt).ne] with ω hω
    refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha_top | rfl
    · have ha_bot : ⊥ < a := lt_of_le_of_lt bot_le (lt_of_le_of_lt (EReal.bot_lt_coe (U ω)).le ha)
      set r := a.toReal; rw [← EReal.coe_toReal ha_top.ne ha_bot.ne'] at ha ⊢
      have hUr : U ω < r := EReal.coe_lt_coe_iff.mp ha
      have hU_lt : U_enn ω < ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_toReal hω.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hU_nn ω) hUr)).mpr hUr
      exact liminf_le_of_frequently_le'
        ((frequently_lt_of_liminf_lt (by isBoundedDefault) hU_lt).mono fun n hn ↦
          EReal.coe_le_coe_iff.mpr (le_trans
            (div_le_div_of_nonneg_right (le_trans (le_abs_self _) (hFdom n ω)) (Nat.cast_nonneg n))
            ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hU_nn ω) hUr)).mp hn).le))
    · exact le_top
  have hg_ne_top : ∀ᵐ ω ∂μ, g_inf ω ≠ ⊤ :=
    hg_le_U.mono fun ω hω ↦ (lt_of_le_of_lt hω (EReal.coe_lt_top _)).ne
  have hψ_int_of : ∀ K : ℝ, 0 ≤ K → Integrable (fun ω ↦ (max (g_inf ω) (-K : ℝ)).toReal) μ :=
    fun K hK ↦ (hU_int.add (integrable_const K)).mono'
      (hg_meas.max measurable_const).ereal_toReal.aestronglyMeasurable <| by
        filter_upwards [hg_le_U] with ω hω
        obtain ⟨hlo, hhi, _⟩ := ereal_max_neg_bounds (hU_nn ω) hK hω
        rw [Real.norm_eq_abs]; change |(max (g_inf ω) (-K : ℝ)).toReal| ≤ U ω + K
        rw [abs_le]; exact ⟨by linarith [hU_nn ω], by linarith⟩
  have htrunc : ∀ K : ℝ, 0 ≤ K → γ ≤ ∫ ω, (max (g_inf ω) (-K : ℝ)).toReal ∂μ := fun K hK ↦ by
    let ψ : Ω → ℝ := fun ω ↦ (max (g_inf ω) (-K : ℝ)).toReal
    have hψ_meas : Measurable ψ := (hg_meas.max measurable_const).ereal_toReal
    have hψ_int : Integrable ψ μ := hψ_int_of K hK
    have hψ_inv : ∀ᵐ ω ∂μ, ∀ j : ℕ, ψ (T^[j] ω) = ψ ω := by
      have hall : ∀ᵐ ω ∂μ, ∀ j : ℕ, g_inf (T^[j + 1] ω) = g_inf (T^[j] ω) :=
        ae_all_iff.mpr fun j ↦ ((hT.iterate j).quasiMeasurePreserving.ae hg_inv).mono
          fun ω hω ↦ by simpa [Function.iterate_succ_apply'] using hω
      filter_upwards [hall] with ω hω j
      have hgj : g_inf (T^[j] ω) = g_inf ω := by
        induction j with | zero => rfl | succ j ih => rw [hω j, ih]
      simp [ψ, hgj]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let W : Ω → ℝ := fun ω ↦ |F 1 ω| + |ψ ω| + ε
    have hW_int : Integrable W μ := ((hFint 1).abs.add hψ_int.abs).add (integrable_const ε)
    have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ by
      dsimp [W]; linarith [abs_nonneg (F 1 ω), abs_nonneg (ψ ω)]
    let B : ℕ → Set Ω := fun M ↦ {ω | ∀ k ∈ Finset.Icc 1 M, (k : ℝ) * (ψ ω + ε) < F k ω}
    have hB_meas : ∀ M, MeasurableSet (B M) := fun M ↦ by
      rw [show B M = ⋂ k ∈ Finset.Icc 1 M, {ω | (k : ℝ) * (ψ ω + ε) < F k ω} by ext ω; simp [B]]
      exact Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_lt (measurable_const.mul (hψ_meas.add measurable_const)) (hFmeas k)
    have hM_bound : ∀ M : ℕ, 1 ≤ M → γ ≤ (∫ ω, ψ ω ∂μ) + ε + ∫ ω, (B M).indicator W ω ∂μ := by
      intro M hM
      have hN_bound : ∀ N : ℕ, 1 ≤ N →
          γ ≤ (∫ ω, ψ ω ∂μ) + ε + (∫ ω, (B M).indicator W ω ∂μ) +
            ((M : ℝ) / (N : ℝ)) * ∫ ω, W ω ∂μ := fun N hN ↦ by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hBW_int := hW_int.indicator (hB_meas M)
        have hψe : Integrable (fun ω ↦ ψ ω + ε) μ := by
          simpa only [Pi.add_def] using hψ_int.add (integrable_const ε)
        have hs1 := integrable_sum_iterate hT hψe (Finset.range N)
        have hs2 := integrable_sum_iterate hT hBW_int (Finset.range N)
        have hs3 := integrable_sum_iterate hT hW_int (Finset.Ico (N - M) N)
        have hs12 : Integrable (fun ω ↦ (∑ j ∈ Finset.range N, (ψ (T^[j] ω) + ε)) +
            ∑ j ∈ Finset.range N, (B M).indicator W (T^[j] ω)) μ := by
          simpa only [Pi.add_def] using hs1.add hs2
        have hint_le := integral_mono_ae (hFint N)
          (show Integrable (fun ω ↦ ((∑ j ∈ Finset.range N, (ψ (T^[j] ω) + ε)) +
            ∑ j ∈ Finset.range N, (B M).indicator W (T^[j] ω)) +
            ∑ j ∈ Finset.Ico (N -
              M) N, W (T^[j] ω)) μ by simpa only [Pi.add_def] using hs12.add hs3)
          (hψ_inv.mono fun ω hω ↦ greedy_subadditive_bound T F hF0 hFsub ψ ε hε M hM N ω hω)
        rw [integral_add hs12 hs3, integral_add hs1 hs2, integral_sum_iterate hT hψe,
          integral_sum_iterate hT hBW_int, integral_sum_iterate hT hW_int, Finset.card_range,
          Nat.card_Ico, integral_add hψ_int (integrable_const ε), integral_const] at hint_le
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint_le
        have hI3 : ((N - (N - M) : ℕ) : ℝ) * ∫ ω, W ω ∂μ ≤ (M : ℝ) * ∫ ω, W ω ∂μ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - (N - M) ≤ M))
            (integral_nonneg hW_nn)
        have hle_rhs : ∫ ω, F N ω ∂μ ≤
            (N : ℝ) * ((∫ ω, ψ ω ∂μ) + ε + ∫ ω, (B M).indicator W ω ∂μ) +
              (M : ℝ) * ∫ ω, W ω ∂μ := by linarith [hint_le, hI3]
        have hdiv := div_le_div_of_nonneg_right hle_rhs hN_pos.le
        rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne', ← div_mul_eq_mul_div] at hdiv
        linarith [hγ N hN]
      have htN : Tendsto (fun N : ℕ ↦ (∫ ω, ψ ω ∂μ) + ε + (∫ ω, (B M).indicator W ω ∂μ) +
          ((M : ℝ) / (N : ℝ)) * ∫ ω, W ω ∂μ)
          atTop (𝓝 ((∫ ω, ψ ω ∂μ) + ε + (∫ ω, (B M).indicator W ω ∂μ) + 0 * ∫ ω, W ω ∂μ)) :=
        tendsto_const_nhds.add
          ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul tendsto_const_nhds)
      rw [zero_mul, add_zero] at htN; exact ge_of_tendsto htN (eventually_atTop.mpr ⟨1, hN_bound⟩)
    have hBM_zero : Tendsto (fun M : ℕ ↦ ∫ ω, (B M).indicator W ω ∂μ) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_of_dominated_convergence W
        (fun M ↦ hW_int.aestronglyMeasurable.indicator (hB_meas M)) hW_int
        (fun M ↦ ae_of_all μ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ ↦ hW_nn x) _)]
          exact Set.indicator_le_self' (fun x _ ↦ hW_nn x) ω) ?_
      filter_upwards [hg_le_U] with ω hω
      obtain ⟨_, _, hle_ψ⟩ := ereal_max_neg_bounds (hU_nn ω) hK hω
      have hlt_ψ : g_inf ω < ((ψ ω + ε : ℝ) : EReal) :=
        lt_of_le_of_lt hle_ψ (EReal.coe_lt_coe_iff.mpr (by dsimp only [ψ]; linarith))
      obtain ⟨k, hk1, hk_lt⟩ := (Filter.frequently_atTop.mp (frequently_lt_of_liminf_lt
        (by isBoundedDefault) hlt_ψ)) 1
      have hk_real : F k ω ≤ (k : ℝ) * (ψ ω + ε) := by
        have := ((div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp
          (EReal.coe_lt_coe_iff.mp hk_lt)).le; linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with M hM
      rw [Set.indicator_of_notMem (fun hm ↦ by
        dsimp only [B, Set.mem_ofPred_eq] at hm
        exact not_lt.mpr hk_real (hm k (Finset.mem_Icc.mpr ⟨hk1, hM⟩)))]
    have htM := (tendsto_const_nhds (x := (∫ ω, ψ ω ∂μ) + ε)).add hBM_zero
    rw [add_zero] at htM; exact ge_of_tendsto htM (eventually_atTop.mpr ⟨1, hM_bound⟩)
  have hg_ne_bot : ∀ᵐ ω ∂μ, g_inf ω ≠ ⊥ := by
    let Ebot : Set Ω := {ω | g_inf ω = ⊥}
    have hEbot : MeasurableSet Ebot := measurableSet_eq_fun hg_meas measurable_const
    by_contra hnot
    have hpos : 0 < μ.real Ebot :=
      ENNReal.toReal_pos (fun h0 ↦ hnot (by rw [ae_iff]; simpa [Ebot] using h0))
        (measure_ne_top μ Ebot)
    set K := max 0 (((∫ ω, U ω ∂μ) - γ + 1) / μ.real Ebot)
    have hK : 0 ≤ K := le_max_left _ _
    have hle_pt : ∀ᵐ ω ∂μ, (max (g_inf ω) (-K : ℝ)).toReal ≤
      U ω - Ebot.indicator (fun _ ↦ K) ω := by
      filter_upwards [hg_le_U] with ω hω
      by_cases hbot : g_inf ω = ⊥
      · rw [Set.indicator_of_mem (show ω ∈ Ebot from hbot), hbot, max_eq_right bot_le,
          EReal.toReal_coe]; linarith [hU_nn ω]
      · rw [Set.indicator_of_notMem (show ω ∉ Ebot from hbot), sub_zero]
        exact (ereal_max_neg_bounds (hU_nn ω) hK hω).2.1
    have h1 := le_trans (htrunc K hK)
      (integral_mono_ae (hψ_int_of K hK) (hU_int.sub ((integrable_const K).indicator hEbot)) hle_pt)
    change γ ≤ ∫ ω, (U ω - Ebot.indicator (fun _ ↦ K) ω) ∂μ at h1
    rw [integral_sub hU_int ((integrable_const K).indicator hEbot),
      integral_indicator_const _ hEbot, smul_eq_mul, mul_comm] at h1
    have h2 : ((∫ ω, U ω ∂μ) - γ + 1) / μ.real Ebot * μ.real Ebot ≤ K * μ.real Ebot :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at h2; linarith
  let g : Ω → ℝ := fun ω ↦ (g_inf ω).toReal
  have hUg_nn : ∀ᵐ ω ∂μ, 0 ≤ U ω - g ω := by
    filter_upwards [hg_le_U, hg_ne_bot, hg_ne_top] with ω hω hbot htop
    linarith [EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_toReal htop hbot] : (g ω : EReal) ≤ U ω)]
  have hUg_lint : ∫⁻ ω, ENNReal.ofReal (U ω - g ω) ∂μ ≤ ENNReal.ofReal ((∫ ω, U ω ∂μ) - γ) := by
    let fK : ℕ → Ω → ENNReal := fun K ω ↦
      if g_inf ω = ⊥ ∨ g_inf ω = ⊤ then 0
      else ENNReal.ofReal (U ω - (max (g_inf ω) (-(K : ℝ) : ℝ)).toReal)
    have hbad : MeasurableSet {ω | g_inf ω = ⊥ ∨ g_inf ω = ⊤} :=
      (measurableSet_eq_fun hg_meas measurable_const).union
        (measurableSet_eq_fun hg_meas measurable_const)
    have hfK_meas : ∀ K, Measurable (fK K) := fun K ↦ Measurable.ite hbad measurable_const
      (ENNReal.measurable_ofReal.comp (hU_meas.sub (hg_meas.max measurable_const).ereal_toReal))
    have hmax_eq : ∀ {ω} (hb : g_inf ω ≠ ⊥) (ht : g_inf ω ≠ ⊤) (K : ℕ),
        (max (g_inf ω) (-(K : ℝ) : ℝ)).toReal = max (g ω) (-(K : ℝ)) := fun {ω} hb ht K ↦ by
      rw [← EReal.coe_toReal ht hb]
      by_cases h : g ω ≤ -(K : ℝ)
      · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), max_eq_right h, EReal.toReal_coe]
      · push Not at h
        rw [max_eq_left (EReal.coe_le_coe_iff.mpr h.le), max_eq_left h.le, EReal.toReal_coe]
    have hfK_mono : Monotone fK := fun a b hab ω ↦ by
      dsimp only [fK]; split_ifs with h
      · exact le_rfl
      · push Not at h; rw [hmax_eq h.1 h.2 a, hmax_eq h.1 h.2 b]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [max_le_max_left (g ω) (neg_le_neg (Nat.cast_le (α := ℝ).mpr hab))])
    have hfK_sup : ∀ᵐ ω ∂μ, ENNReal.ofReal (U ω - g ω) = ⨆ K : ℕ, fK K ω := by
      filter_upwards [hg_ne_bot, hg_ne_top] with ω hb ht
      refine le_antisymm ?_ (iSup_le fun K ↦ by
        simp only [fK, hb, ht, or_self, ↓reduceIte, hmax_eq hb ht K]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (g ω) (-(K : ℝ))]))
      obtain ⟨K, hK⟩ := exists_nat_ge (-g ω); refine le_iSup_of_le K ?_
      simp only [fK, hb, ht, or_self, ↓reduceIte, hmax_eq hb ht K,
        max_eq_left (by linarith : -(K : ℝ) ≤ g ω)]; exact le_rfl
    rw [lintegral_congr_ae hfK_sup, lintegral_iSup hfK_meas hfK_mono]
    refine iSup_le fun K ↦ ?_; have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hdiff_nn : ∀ᵐ ω ∂μ, 0 ≤ U ω - (max (g_inf ω) (-(K : ℝ) : ℝ)).toReal :=
      hg_le_U.mono fun ω hω ↦ by linarith [(ereal_max_neg_bounds (hU_nn ω) hK_nn hω).2.1]
    have hK_eq : ∫⁻ ω, fK K ω ∂μ =
        ∫⁻ ω, ENNReal.ofReal (U ω - (max (g_inf ω) (-(K : ℝ) : ℝ)).toReal) ∂μ :=
      lintegral_congr_ae (by filter_upwards [hg_ne_bot, hg_ne_top] with ω hb ht
                             simp [fK, hb, ht])
    have hsub_int : Integrable (fun ω ↦ U ω - (max (g_inf ω) (-(K : ℝ) : ℝ)).toReal) μ :=
      hU_int.sub (hψ_int_of K hK_nn)
    rw [hK_eq, ← ofReal_integral_eq_lintegral_ofReal hsub_int hdiff_nn,
      integral_sub hU_int (hψ_int_of K hK_nn)]
    exact ENNReal.ofReal_le_ofReal (by linarith [htrunc K hK_nn])
  have hUg_int : Integrable (fun ω ↦ U ω - g ω) μ :=
    ⟨(hU_meas.sub hg_meas.ereal_toReal).aestronglyMeasurable, by
      change ∫⁻ ω, ‖U ω - g ω‖ₑ ∂μ < ⊤
      rw [lintegral_congr_ae (hUg_nn.mono fun _ hω ↦ Real.eNorm_of_nonneg hω)]
      exact lt_of_le_of_lt hUg_lint ENNReal.ofReal_lt_top⟩
  have hg_int : Integrable g μ :=
    (show g = fun ω ↦ U ω - (U ω - g ω) by ext ω; ring) ▸ hU_int.sub hUg_int
  have hγ_le_g : γ ≤ ∫ ω, g ω ∂μ := by
    have h1 := hUg_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hUg_int hUg_nn, integral_sub hU_int hg_int] at h1
    have hU_ge_γ : γ ≤ ∫ ω, U ω ∂μ := le_trans (htrunc 0 le_rfl)
      (integral_mono_ae (hψ_int_of 0 le_rfl) hU_int
        (hg_le_U.mono fun ω hω ↦ (ereal_max_neg_bounds (hU_nn ω) le_rfl hω).2.1))
    linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h1]
  exact ⟨hg_ne_bot.and hg_ne_top, hg_int, hγ_le_g, hg_inv.mono fun _ hω ↦ by simp [hω]⟩

/-- Birkhoff pointwise ergodic theorem for a probability-measure-preserving transformation `S`
(without ergodicity): Birkhoff averages `birkhoffSum S f n ω / n` converge almost everywhere to an
`S`-invariant integrable function `h` with `∫ h = ∫ f`. -/
theorem birkhoff_ae_tendsto_measurePreserving
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Ω} (hS : MeasurePreserving S μ μ)
    {f : Ω → ℝ} (hfmeas : Measurable f) (hfint : Integrable f μ) :
    ∃ h : Ω → ℝ, Integrable h μ ∧ (∀ᵐ ω ∂μ, h (S ω) = h ω) ∧
      ∫ ω, h ω ∂μ = ∫ ω, f ω ∂μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ birkhoffSum S f n ω / (n : ℝ)) atTop (𝓝 (h ω)) := by
  have hm : ∀ g : Ω → ℝ, Measurable g → ∀ n, Measurable (birkhoffSum S g n) := fun g hg n ↦
    Finset.measurable_sum _ fun j _ ↦ hg.comp (hS.measurable.iterate j)
  have hd : ∀ g : Ω → ℝ, ∀ n ω, |birkhoffSum S g n ω| ≤ birkhoffSum S (fun x ↦ |g x|) n ω :=
    fun _ _ _ ↦ Finset.abs_sum_le_sum_abs _ _
  have hi : ∀ g : Ω → ℝ, Integrable g μ → ∀ n, 1 ≤ n →
      (∫ ω, birkhoffSum S g n ω ∂μ) / (n : ℝ) = ∫ ω, g ω ∂μ := fun g hg n hn ↦ by
    have h1 : ∫ ω, birkhoffSum S g n ω ∂μ = (n : ℝ) * ∫ ω, g ω ∂μ := by
      simpa [birkhoffSum] using integral_sum_iterate hS hg (Finset.range n)
    rw [h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have habs : Measurable (fun x ↦ |f x|) := continuous_abs.measurable.comp hfmeas
  obtain ⟨hfin₁, hint₁, hge₁, hinv₁⟩ := steeles_liminf_integral_ge hS (hm f hfmeas)
    (fun _ ↦ by simp [birkhoffSum]) (fun m n ω ↦ (birkhoffSum_add_right_apply S f m n ω).le)
    habs hfint.abs (fun _ ↦ abs_nonneg _) (hd f) (fun n hn ↦ (hi f hfint n hn).ge)
  obtain ⟨hfin₂, hint₂, hge₂, _⟩ := steeles_liminf_integral_ge hS (hm (-f) hfmeas.neg)
    (fun _ ↦ by simp [birkhoffSum]) (fun m n ω ↦ (birkhoffSum_add_right_apply S (-f) m n ω).le)
    habs hfint.abs (fun _ ↦ abs_nonneg _) (fun n ω ↦ by simpa [abs_neg] using hd (-f) n ω)
    (fun n hn ↦ (hi (-f) hfint.neg n hn).ge)
  have hneg : ∀ ω, liminf (fun n : ℕ ↦ ((birkhoffSum S (-f) n ω / (n : ℝ) : ℝ) : EReal)) atTop =
      -limsup (fun n ↦ ((birkhoffSum S f n ω / (n : ℝ) : ℝ) : EReal)) atTop := fun ω ↦ by
    rw [show (fun n : ℕ ↦ ((birkhoffSum S (-f) n ω / (n : ℝ) : ℝ) : EReal)) =
      fun n ↦ -((birkhoffSum S f n ω / (n : ℝ) : ℝ) : EReal) by
        ext n; simp [birkhoffSum_neg, neg_div], ereal_liminf_neg]
  have htr : ∀ x : EReal, (-x).toReal = -x.toReal := fun x ↦ by induction x using EReal.rec <;> simp
  have hsup_fin : ∀ᵐ ω ∂μ,
      limsup (fun n ↦ ((birkhoffSum S f n ω / (n : ℝ) : ℝ) : EReal)) atTop ≠ ⊥ ∧
      limsup (fun n ↦ ((birkhoffSum S f n ω / (n : ℝ) : ℝ) : EReal)) atTop ≠ ⊤ :=
    hfin₂.mono fun ω ⟨hb, ht⟩ ↦ ⟨fun h ↦ ht (by simp [hneg, h]), fun h ↦ hb (by simp [hneg, h])⟩
  have hsup_eq : (fun ω ↦ (limsup (fun n ↦ ((birkhoffSum S f n ω / (n : ℝ) : ℝ) : EReal))
      atTop).toReal) = fun ω ↦ -(liminf (fun n ↦
      ((birkhoffSum S (-f) n ω / (n : ℝ) : ℝ) : EReal)) atTop).toReal := by
    ext ω; rw [hneg ω, htr, neg_neg]
  have hle_int : ∫ ω, (limsup (fun n ↦ ((birkhoffSum S f n ω / (n : ℝ) : ℝ) : EReal))
      atTop).toReal ∂μ ≤ ∫ ω, f ω ∂μ := by
    rw [hsup_eq, integral_neg]
    have h2 : -∫ ω, f ω ∂μ ≤ ∫ ω, (liminf (fun n ↦
        ((birkhoffSum S (-f) n ω / (n : ℝ) : ℝ) : EReal)) atTop).toReal ∂μ := by
      simpa only [Pi.neg_apply, integral_neg] using hge₂
    linarith
  obtain ⟨hae, hlim⟩ := ae_tendsto_of_liminf_limsup_int_le (u :=
    fun n ω ↦ birkhoffSum S f n ω / (n : ℝ))
    hfin₁ hsup_fin hint₁ (hsup_eq ▸ hint₂.neg) (le_trans hle_int hge₁)
  exact ⟨_, hint₁, hinv₁, le_antisymm (by rw [integral_congr_ae hae]; exact hle_int) hge₁, hlim⟩

/-- Kingman's subadditive ergodic theorem: for a measurable subadditive cocycle `F` dominated by
the Birkhoff sums of a nonnegative `L¹` function `H` over a probability-measure-preserving map `T`,
`F n ω / n` converges almost everywhere to a `T`-invariant integrable function `g`. -/
theorem kingman_subadditive_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {F : ℕ → Ω → ℝ} (hFmeas : ∀ n, Measurable (F n))
    (hF0 : ∀ ω, F 0 ω = 0) (hFsub : ∀ m n ω, F (m + n) ω ≤ F m ω + F n (T^[m] ω))
    {H : Ω → ℝ} (hHmeas : Measurable H) (hHint : Integrable H μ) (hHnn : ∀ ω, 0 ≤ H ω)
    (hFdom : ∀ n ω, |F n ω| ≤ birkhoffSum T H n ω) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ᵐ ω ∂μ, g (T ω) = g ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (g ω)) := by
  have hBint : ∀ n, Integrable (birkhoffSum T H n) μ := fun n ↦
    integrable_sum_iterate hT hHint (Finset.range n)
  have hFint : ∀ n, Integrable (F n) μ := fun n ↦
    (hBint n).mono' (hFmeas n).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hFdom n ω)
  let S_vals : Set ℝ := (fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1
  have hS_bdd : BddBelow S_vals := ⟨-(∫ ω, H ω ∂μ), by
    rintro _ ⟨n, hn, rfl⟩; have hn1 : 1 ≤ n := Set.mem_Ici.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : -(∫ ω, birkhoffSum T H n ω ∂μ) ≤ ∫ ω, F n ω ∂μ := by
      rw [← integral_neg]
      exact integral_mono (hBint n).neg (hFint n) fun ω ↦ (abs_le.mp (hFdom n ω)).1
    have hBeq : ∫ ω, birkhoffSum T H n ω ∂μ = (n : ℝ) * ∫ ω, H ω ∂μ := by
      simpa [birkhoffSum] using integral_sum_iterate hT hHint (Finset.range n)
    rw [hBeq] at hlo
    calc -(∫ ω, H ω ∂μ) = (-(n : ℝ) * ∫ ω, H ω ∂μ) / (n : ℝ) := by field_simp
      _ ≤ (∫ ω, F n ω ∂μ) / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩
  set γ := sInf S_vals
  obtain ⟨hfin, hg_int, hγ_le_g, hg_inv⟩ := steeles_liminf_integral_ge hT hFmeas hF0 hFsub hHmeas
    hHint hHnn hFdom (fun n hn ↦ csInf_le hS_bdd ⟨n, hn, rfl⟩)
  let g_inf : Ω → EReal := fun ω ↦ liminf (fun n ↦ ((F n ω / (n : ℝ) : ℝ) : EReal)) atTop
  let g_sup : Ω → EReal := fun ω ↦ limsup (fun n ↦ ((F n ω / (n : ℝ) : ℝ) : EReal)) atTop
  have hH_subexp := ae_tendsto_iterate_div_zero hT hHint hHnn
  have hsup_le_k : ∀ k : ℕ, 1 ≤ k → ∃ hk : Ω → ℝ, Integrable hk μ ∧
      ∫ ω, hk ω ∂μ = (∫ ω, F k ω ∂μ) / (k : ℝ) ∧ ∀ᵐ ω ∂μ, g_sup ω ≤ (hk ω : EReal) := by
    intro k hk1
    obtain ⟨h, hh_int, _, hh_eq, hh_lim⟩ :=
      birkhoff_ae_tendsto_measurePreserving (hT.iterate k) (hFmeas k) (hFint k)
    refine ⟨fun ω ↦ h ω / (k : ℝ), hh_int.div_const _, by rw [integral_div, hh_eq], ?_⟩
    filter_upwards [hh_lim, hH_subexp] with ω hω_birk hω_H
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hbound : ∀ n : ℕ, 1 ≤ n → F n ω / (n : ℝ) ≤
        (birkhoffSum (T^[k]) (F k) (n / k) ω / ((n / k : ℕ) : ℝ)) *
          (((n / k : ℕ) : ℝ) / (n : ℝ)) +
        (∑ i ∈ Finset.range k, H (T^[n / k * k + i] ω)) / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hblk : ∀ q : ℕ, F (q * k) ω ≤ birkhoffSum (T^[k]) (F k) q ω := fun q ↦ by
        induction q with
        | zero => simp [hF0, birkhoffSum]
        | succ q ih =>
          rw [Nat.succ_mul, birkhoffSum_succ, Pi.add_apply, Function.comp_apply,
            ← Function.iterate_mul, Nat.mul_comm k q]; linarith [hFsub (q * k) k ω]
      have hrem : F (n % k) (T^[n / k * k] ω) ≤
          ∑ i ∈ Finset.range k, H (T^[n / k * k + i] ω) := by
        refine le_trans (le_trans (le_abs_self _) (hFdom (n % k) (T^[n / k * k] ω))) ?_
        change ∑ i ∈ Finset.range (n % k), H (T^[i] (T^[n / k * k] ω)) ≤ _
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Function.iterate_add_apply, Nat.add_comm]]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.mod_lt n (by omega)).le) (fun _ _ _ ↦ hHnn _)
      have hFn : F n ω ≤ birkhoffSum (T^[k]) (F k) (n / k) ω +
          ∑ i ∈ Finset.range k, H (T^[n / k * k + i] ω) := by
        have h1 := hFsub (n / k * k) (n % k) ω
        rw [Nat.div_add_mod'] at h1; linarith [hblk (n / k)]
      have hsp := div_le_div_of_nonneg_right hFn hn_pos.le; rw [add_div] at hsp
      by_cases hq : n / k = 0
      · simp only [hq, birkhoffSum_zero, Pi.zero_apply, zero_div, zero_mul, Nat.cast_zero] at hsp ⊢
        simpa using hsp
      · have : ((n / k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
        have : birkhoffSum (T^[k]) (F k) (n / k) ω / (n : ℝ) =
            (birkhoffSum (T^[k]) (F k) (n / k) ω / ((n / k : ℕ) : ℝ)) *
              (((n / k : ℕ) : ℝ) / (n : ℝ)) := by field_simp
        linarith
    have ht1 : Tendsto (fun n : ℕ ↦ birkhoffSum (T^[k]) (F k) (n / k) ω / ((n / k : ℕ) : ℝ))
        atTop (𝓝 (h ω)) := hω_birk.comp (tendsto_atTop_atTop.mpr fun m ↦
          ⟨m * k, fun n hn ↦ (Nat.le_div_iff_mul_le (by omega)).mpr hn⟩)
    have ht2 : Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ ((1 : ℝ) - (k : ℝ) / (n : ℝ)) / (k : ℝ)) (h := fun _ ↦ 1 / (k : ℝ))
        (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (k : ℝ)))).div_const _)
        tendsto_const_nhds
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hmod : (n : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by
              exact_mod_cast (show n ≤ n / k * k + k by
                have := Nat.div_add_mod' n k; have := Nat.mod_lt n (by omega : 0 < k); omega)
            rw [div_le_div_iff₀ hk_pos hn_pos]
            have : (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (k : ℝ) := by field_simp
            nlinarith)
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)) hk_pos, one_mul]
            exact_mod_cast Nat.div_mul_le_self n k)
    have ht3 : Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range k, H (T^[n / k * k + i] ω)) / (n : ℝ)) atTop (𝓝 0) := by
      have hterm : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ H (T^[n / k * k + i] ω) / (n : ℝ)) atTop (𝓝 0) :=
        fun i ↦ by
          have hidx : Tendsto (fun n : ℕ ↦ n / k * k + i) atTop atTop :=
            tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun n hn ↦ by
              have := Nat.div_add_mod' n k; have := Nat.mod_lt n (by omega : 0 < k); omega⟩
          have hcomp : Tendsto (fun n : ℕ ↦ H (T^[n / k * k + i] ω) / ((n / k * k + i : ℕ) : ℝ))
              atTop (𝓝 0) := hω_H.comp hidx
          refine squeeze_zero_norm' ?_ (by simpa using hcomp.const_mul (2 : ℝ))
          filter_upwards [eventually_ge_atTop (2 * k + i + 1)] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hm_le : n / k * k + i ≤ 2 * n := by have := Nat.div_mul_le_self n k; omega
          have hm_pos : (0 : ℝ) < ((n / k * k + i : ℕ) : ℝ) := by
            have := Nat.div_add_mod' n k; have := Nat.mod_lt n (by omega : 0 < k)
            exact_mod_cast (show 0 < n / k * k + i by omega)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hHnn _) hn_pos.le)]
          calc H (T^[n / k * k + i] ω) / (n : ℝ)
              = (H (T^[n / k * k + i] ω) / ((n / k * k + i : ℕ) : ℝ)) *
                  (((n / k * k + i : ℕ) : ℝ) / (n : ℝ)) := by field_simp
            _ ≤ (H (T^[n / k * k + i] ω) / ((n / k * k + i : ℕ) : ℝ)) * 2 :=
                mul_le_mul_of_nonneg_left ((div_le_iff₀ hn_pos).mpr (by exact_mod_cast hm_le))
                  (div_nonneg (hHnn _) hm_pos.le)
            _ = 2 * (H (T^[n / k * k + i] ω) /
                  (((n / k : ℕ) : ℝ) * (k : ℝ) + (i : ℝ))) := by
                rw [mul_comm]; push_cast; rfl
      have hsum : ∀ m : ℕ, Tendsto (fun n : ℕ ↦
          ∑ i ∈ Finset.range m, H (T^[n / k * k + i] ω) / (n : ℝ)) atTop (𝓝 0) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          simpa only [Finset.sum_range_succ, add_zero] using ih.add (hterm m)
      simpa only [Finset.sum_div] using hsum k
    have ht_rhs := (ht1.mul ht2).add ht3; rw [mul_one_div, add_zero] at ht_rhs
    rw [← (EReal.tendsto_coe.mpr ht_rhs).limsup_eq]
    exact limsup_le_limsup (eventually_atTop.mpr ⟨1,
      fun n hn ↦ EReal.coe_le_coe_iff.mpr (hbound n hn)⟩)
  obtain ⟨h_one, hh1_int, _, hsup_le_h1⟩ := hsup_le_k 1 le_rfl
  have hsup_meas : Measurable g_sup :=
    Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp ((hFmeas n).div_const _)
  have hsup_fin : ∀ᵐ ω ∂μ, g_sup ω ≠ ⊥ ∧ g_sup ω ≠ ⊤ :=
    (hfin.and hsup_le_h1).mono fun ω ⟨⟨hb, _⟩, hle⟩ ↦
      ⟨(lt_of_lt_of_le (lt_of_le_of_ne bot_le hb.symm) liminf_le_limsup).ne',
        (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne⟩
  have hsup_int : Integrable (fun ω ↦ (g_sup ω).toReal) μ :=
    (hg_int.abs.add hh1_int.abs).mono' hsup_meas.ereal_toReal.aestronglyMeasurable <| by
      filter_upwards [hfin, hsup_fin, hsup_le_h1] with ω ⟨hb1, ht1⟩ ⟨hb2, ht2⟩ h2
      have h1 : (g_inf ω).toReal ≤ (g_sup ω).toReal := EReal.coe_le_coe_iff.mp (by
        rw [EReal.coe_toReal ht1 hb1, EReal.coe_toReal ht2 hb2]; exact liminf_le_limsup)
      have h2' : (g_sup ω).toReal ≤ h_one ω :=
        EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_toReal ht2 hb2])
      rw [Real.norm_eq_abs]; change |(g_sup ω).toReal| ≤ |(g_inf ω).toReal| + |h_one ω|
      rw [abs_le]
      exact ⟨by linarith [neg_le_abs ((g_inf ω).toReal), abs_nonneg (h_one ω)],
        by linarith [le_abs_self (h_one ω), abs_nonneg ((g_inf ω).toReal)]⟩
  have hsup_le_γ : ∫ ω, (g_sup ω).toReal ∂μ ≤ γ := by
    refine le_csInf ⟨(∫ ω, F 1 ω ∂μ) / 1, ⟨1, Set.mem_Ici.mpr le_rfl, by simp⟩⟩ ?_
    rintro _ ⟨k, hk1, rfl⟩
    obtain ⟨hk, hhk_int, hhk_eq, hhk_le⟩ := hsup_le_k k (Set.mem_Ici.mp hk1)
    dsimp only; rw [← hhk_eq]
    exact integral_mono_ae hsup_int hhk_int (by
      filter_upwards [hsup_fin, hhk_le] with ω ⟨hb, ht⟩ hle
      exact EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_toReal ht hb]))
  exact ⟨fun ω ↦ (g_inf ω).toReal, hg_int, hg_inv,
    (ae_tendsto_of_liminf_limsup_int_le (u := fun n ω ↦ F n ω / (n : ℝ))
      hfin hsup_fin hg_int hsup_int (le_trans hsup_le_γ hγ_le_g)).2⟩

/-- Concrete non-degenerate witness for `kingman_subadditive_ae_tendsto` on the two-point swap
probability system `(Fin 2, 1/2 (δ₀ + δ₁), Equiv.swap 0 1)` with `F n x = birkhoffSum`,
explicitly verifying all Kingman hypotheses together with the exact almost-everywhere limit `2`. -/
theorem kingman_subadditive_swap_witness :
    let μ : Measure (Fin 2) := (1 / 2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)
    let T : Fin 2 → Fin 2 := Equiv.swap 0 1
    let H : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 1 else 3
    let F : ℕ → Fin 2 → ℝ := fun n x ↦ birkhoffSum T H n x
    MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ ∧
      (∀ n, Measurable (F n)) ∧ (∀ x, F 0 x = 0) ∧
      (∀ m n x, F (m + n) x ≤ F m x + F n (T^[m] x)) ∧
      Measurable H ∧ Integrable H μ ∧ (∀ x, 0 ≤ H x) ∧
      (∀ n x, |F n x| ≤ birkhoffSum T H n x) ∧
      ∃ g : Fin 2 → ℝ, Integrable g μ ∧ (∀ᵐ x ∂μ, g (T x) = g x) ∧
        (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x / (n : ℝ)) atTop (𝓝 (g x))) ∧
        (∀ᵐ x ∂μ, g x = 2) := by
  intro μ T H F
  have hT_meas : Measurable T := Measurable.of_discrete
  have hmp : MeasurePreserving T μ μ := by
    refine ⟨hT_meas, ?_⟩
    rw [Measure.map_smul, Measure.map_add _ _ hT_meas,
      Measure.map_dirac' hT_meas 0, Measure.map_dirac' hT_meas 1]
    · simp [μ, T, add_comm]
    · exact hT_meas.aemeasurable
  have hf_meas : Measurable H := Measurable.of_discrete
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_div]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hf_int : Integrable H μ := Integrable.of_finite
  have hFmeas : ∀ n, Measurable (F n) := fun _ ↦ Measurable.of_discrete
  have hF0 : ∀ x, F 0 x = 0 := fun _ ↦ by simp [F, birkhoffSum]
  have hFsub : ∀ m n x, F (m + n) x ≤ F m x + F n (T^[m] x) :=
    fun m n x ↦ (birkhoffSum_add_right_apply T H m n x).le
  have hHnn : ∀ x, 0 ≤ H x := fun i ↦ by dsimp [H]; split_ifs <;> norm_num
  have hFdom : ∀ n x, |F n x| ≤ birkhoffSum T H n x := fun n x ↦
    le_of_eq (abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hHnn (T^[j] x)))
  obtain ⟨g, hg_int, hg_inv, hg⟩ :=
    kingman_subadditive_ae_tendsto hmp hFmeas hF0 hFsub hf_meas hf_int hHnn hFdom
  have hexact : ∀ x : Fin 2, Tendsto (fun n : ℕ ↦ F n x / (n : ℝ)) atTop (𝓝 2) := fun x ↦ by
    have hsum : ∀ q : ℕ, F (2 * q) x = 4 * (q : ℝ) := fun q ↦ by
      induction q with
      | zero => simp [F, birkhoffSum]
      | succ q ih =>
        have h1 := birkhoffSum_add_right_apply T H (2 * q) 2 x
        have hev : ∀ k : ℕ, T^[2 * k] x = x := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, Function.iterate_add_apply, ihk,
              Function.iterate_succ_apply, Function.iterate_one]
            fin_cases x <;> simp [T]
        change F (2 * q + 2) x = F (2 * q) x + birkhoffSum T H 2 (T^[2 * q] x) at h1
        rw [Nat.mul_succ, h1, ih, birkhoffSum_succ, birkhoffSum_one, hev q]
        fin_cases x <;> simp [T, H] <;> ring
    have hdiff : ∀ n : ℕ, |F n x - 2 * (n : ℝ)| ≤ 3 := fun n ↦ by
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have heq : n = 2 * (n / 2) := by omega
        conv_lhs => rw [heq, hsum (n / 2)]
        rw [show (2 : ℝ) * ((2 * (n / 2) : ℕ) : ℝ) = 4 * ((n / 2 : ℕ) : ℝ) by push_cast; ring,
          sub_self, abs_zero]; norm_num
      · have heq : n = 2 * (n / 2) + 1 := by omega
        have h1 := birkhoffSum_add_right_apply T H (2 * (n / 2)) 1 x
        change F (2 * (n / 2) + 1) x = F (2 * (n / 2)) x + F 1 (T^[2 * (n / 2)] x) at h1
        rw [heq, h1, hsum (n / 2)]
        have hF1 : 1 ≤ F 1 (T^[2 * (n / 2)] x) ∧ F 1 (T^[2 * (n / 2)] x) ≤ 3 := by
          simp only [F, H, birkhoffSum_one]; split_ifs <;> norm_num
        rw [abs_le]; push_cast; constructor <;> linarith
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 3))
    refine ⟨max (N + 1) 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
    have hNn : N + 1 ≤ n := le_trans (le_max_left _ _) hn
    rw [Real.dist_eq, show F n x / (n : ℝ) - 2 = (F n x - 2 * (n : ℝ)) / (n : ℝ) by field_simp,
      abs_div, abs_of_pos hn_pos]
    have hd1 : |F n x - 2 * (n : ℝ)| / (n : ℝ) ≤ 3 * (1 / ((N : ℝ) + 1)) :=
      calc |F n x - 2 * (n : ℝ)| / (n : ℝ) ≤ 3 / (n : ℝ) :=
            div_le_div_of_nonneg_right (hdiff n) hn_pos.le
        _ = 3 * (1 / (n : ℝ)) := by ring
        _ ≤ 3 * (1 / ((N : ℝ) + 1)) := by gcongr; exact_mod_cast hNn
    exact hd1.trans_lt ((mul_lt_mul_of_pos_left hN (by norm_num : (0 : ℝ) < 3)).trans_eq (by ring))
  exact ⟨hmp, hprob, hFmeas, hF0, hFsub, hf_meas, hf_int, hHnn, hFdom,
    g, hg_int, hg_inv, hg, hg.mono fun x hx ↦ tendsto_nhds_unique hx (hexact x)⟩

end Dynamics.LivsicOseledetsBSG
