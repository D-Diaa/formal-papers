module

public import PaperLib.Probability.Ergodic.KingmanSubadditive

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Gouëzel–Karlsson Good-Times Theorem for Subadditive Cocycles

This module proves the Gouëzel–Karlsson good-times theorem for integrable subadditive cocycles on
finite measure-preserving and ergodic dynamical systems:

1. **Good-times theorem** (`MeasureTheory.exists_goodTimes_of_subadditiveCocycle`,
   `MeasureTheory.exists_goodTimes_of_ergodic`): on a finite measure-preserving system `(Ω, μ, T)`,
   for every integrable bounded-below subadditive cocycle `F` and `μ`-a.e. `ω`, there exist an
   antitone positive sequence `δ_m → 0` and `StrictMono n` with
   `F (n i - m) (T^[m] ω) - F (n i) ω ≤ -m * (subadditiveLimit T F μ ω - δ m)` (`1 ≤ m < n i`).

## Main declarations

- `MeasureTheory.exists_goodTimes_of_subadditiveCocycle`
- `MeasureTheory.exists_goodTimes_of_ergodic`
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

/-! ### 1. Good-Times Theorem for Subadditive Cocycles -/

namespace MeasureTheory

section GoodTimesHelpers

private def isSuffixRec (v : ℕ → ℝ) (Q q : ℕ) : Prop :=
  ∀ r : ℕ, q < r → r ≤ Q → v r ≤ v q

private lemma rising_sun_card_mul_le (g c : ℕ → ℝ) (Q : ℕ) {a : ℝ} (ha : 0 ≤ a)
    [DecidablePred (fun t : ℕ ↦ ¬ isSuffixRec (fun k ↦ g k - (k : ℝ) * a) Q t)]
    (hc_nn : ∀ t < Q, 0 ≤ c t) (hstep : ∀ t < Q, g t - g (t + 1) ≤ c t) :
    ∀ q ≤ Q,
      (((Finset.Ico q Q).filter (fun t ↦ ¬ isSuffixRec (fun k ↦ g k - (k : ℝ) * a) Q t)).card :
          ℝ) * a ≤ (∑ t ∈ Finset.Ico q Q, c t) + g Q - g q := by
  classical
  let v : ℕ → ℝ := fun k ↦ g k - (k : ℝ) * a
  suffices haux : ∀ d ≤ Q,
      (((Finset.Ico (Q - d) Q).filter (fun t ↦ ¬ isSuffixRec v Q t)).card : ℝ) * a ≤
        (∑ t ∈ Finset.Ico (Q - d) Q, c t) + g Q - g (Q - d) by
    intro q hq; simpa only [show Q - (Q - q) = q by omega] using haux (Q - q) (by omega)
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdQ
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · set q := Q - d
      have hqQ : q < Q := by omega
      by_cases hrec : isSuffixRec v Q q
      · have hfilt : (Finset.Ico q Q).filter (fun t ↦ ¬ isSuffixRec v Q t) =
            (Finset.Ico (q + 1) Q).filter (fun t ↦ ¬ isSuffixRec v Q t) := by
          rw [← Finset.insert_Ico_succ_left_eq_Ico hqQ, Finset.filter_insert,
            ite_eq_right_iff.mpr (fun h ↦ absurd hrec h)]
          simp only [Order.succ_eq_add_one]
        have hih := ih (d - 1) (by omega) (by omega)
        rw [show Q - (d - 1) = q + 1 by omega] at hih
        have hsum : ∑ t ∈ Finset.Ico q Q, c t = c q + ∑ t ∈ Finset.Ico (q + 1) Q, c t := by
          rw [← Finset.insert_Ico_succ_left_eq_Ico hqQ, Finset.sum_insert (by simp)]
          simp only [Order.succ_eq_add_one]
        rw [hfilt, hsum]; linarith [hstep q hqQ]
      · simp only [isSuffixRec, not_forall, not_le] at hrec
        obtain ⟨r, hqr, hrQ, hvr⟩ := hrec
        have hcard_nat : ((Finset.Ico q Q).filter (fun t ↦ ¬ isSuffixRec v Q t)).card ≤
            (r - q) + ((Finset.Ico r Q).filter (fun t ↦ ¬ isSuffixRec v Q t)).card := by
          rw [(Finset.Ico_union_Ico_eq_Ico hqr.le hrQ).symm, Finset.filter_union]
          have hle1 := (Finset.card_filter_le (Finset.Ico q r)
            (fun t ↦ ¬ isSuffixRec v Q t)).trans_eq (Nat.card_Ico q r)
          have hle2 := Finset.card_union_le
            ((Finset.Ico q r).filter (fun t ↦ ¬ isSuffixRec v Q t))
            ((Finset.Ico r Q).filter (fun t ↦ ¬ isSuffixRec v Q t))
          omega
        have hcard : (((Finset.Ico q Q).filter (fun t ↦ ¬ isSuffixRec v Q t)).card : ℝ) * a ≤
            ((r - q : ℕ) : ℝ) * a +
              (((Finset.Ico r Q).filter (fun t ↦ ¬ isSuffixRec v Q t)).card : ℝ) * a := by
          have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard_nat) ha
          push_cast at this; linarith
        have hih := ih (Q - r) (by omega) (by omega)
        rw [show Q - (Q - r) = r by omega] at hih
        have hv_lt : ((r - q : ℕ) : ℝ) * a < g r - g q := by
          rw [Nat.cast_sub hqr.le]; dsimp only [v] at hvr; linarith
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hqr.le)
          fun t ht _ ↦ hc_nn t (Finset.mem_Ico.mp ht).2
        linarith

private lemma ae_tendsto_comp_iterate_div_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf] with ω hb
  have hq : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
      ext n; have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hn]; ring
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      birkhoffAverage ℝ T f (n + 2) ω - birkhoffAverage ℝ T f (n + 1) ω) atTop (𝓝 0) := by
    simpa using (hq.mul (hb.comp (tendsto_add_atTop_nat 2))).sub
      (hb.comp (tendsto_add_atTop_nat 1))
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h1.congr fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [birkhoffAverage, smul_eq_mul, birkhoffSum_succ_apply T f (n + 1) ω]
  field_simp [hn1, hn2]; ring

private def gridGoodAt {Ω : Type*} (T : Ω → Ω) (G : ℕ → Ω → ℝ) (K : ℕ) (ε : ℝ) (n : ℕ)
    (x : Ω) : Prop :=
  ∀ p : ℕ, p ≤ n / K → G (n - p * K) (T^[p * K] x) - G n x ≤ ((p * K : ℕ) : ℝ) * ε

private lemma measurableSet_not_gridGoodAt {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω}
    (hT : Measurable T) {G : ℕ → Ω → ℝ} (hG : ∀ n, Measurable (G n)) (K : ℕ) (ε : ℝ) (n : ℕ) :
    MeasurableSet {x : Ω | ¬ gridGoodAt T G K ε n x} := by
  have heq : {x : Ω | ¬ gridGoodAt T G K ε n x} =
      ⋃ p ∈ Finset.range (n / K + 1),
        {x : Ω | ((p * K : ℕ) : ℝ) * ε < G (n - p * K) (T^[p * K] x) - G n x} := by
    ext x
    simp only [gridGoodAt, not_forall, not_le, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (n / K + 1))) fun p _ ↦
    measurableSet_lt measurable_const (((hG (n - p * K)).comp (hT.iterate (p * K))).sub (hG n))

private def blockSupObs {Ω : Type*} (G : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  if hK : 1 ≤ K then (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) (fun j ↦ |G j ω|) else 0

private lemma blockSupObs_nonneg {Ω : Type*} (G : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    0 ≤ blockSupObs G K ω := by
  dsimp only [blockSupObs]; split_ifs with hK
  · exact (abs_nonneg (G 1 ω)).trans
      (Finset.le_sup' (fun j ↦ |G j ω|) (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
  · exact le_rfl

private lemma abs_apply_le_blockSupObs {Ω : Type*} (G : ℕ → Ω → ℝ) {K j : ℕ} (hj1 : 1 ≤ j)
    (hjK : j ≤ K) (ω : Ω) : |G j ω| ≤ blockSupObs G K ω := by
  have hK : 1 ≤ K := hj1.trans hjK
  simp only [blockSupObs, hK, ↓reduceDIte]
  exact Finset.le_sup' (fun i ↦ |G i ω|) (Finset.mem_Icc.mpr ⟨hj1, hjK⟩)

private lemma integrable_blockSupObs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → ℝ} (hG_meas : ∀ n, Measurable (G n))
    (hG_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G n) μ) (K : ℕ) :
    Integrable (blockSupObs G K) μ := by
  by_cases hK : 1 ≤ K
  · have hmeas : Measurable (blockSupObs G K) := by
      rw [show blockSupObs G K =
        (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) (fun j ω ↦ |G j ω|) by
        ext ω; simp [blockSupObs, hK]]
      exact Finset.measurable_sup' _ fun j _ ↦ continuous_abs.measurable.comp (hG_meas j)
    refine Integrable.mono'
      (integrable_finsetSum (Finset.Icc 1 K) fun j hj ↦ (hG_int (Finset.mem_Icc.mp hj).1).abs)
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (blockSupObs_nonneg G K ω)]
    simp only [blockSupObs, hK, ↓reduceDIte, Finset.sup'_le_iff]
    exact fun j hj ↦ Finset.single_le_sum (f := fun i ↦ |G i ω|) (fun _ _ ↦ abs_nonneg _) hj
  · rw [show blockSupObs G K = 0 by ext ω; simp [blockSupObs, hK]]; exact integrable_zero _ _ _

private lemma gridGoodAt_sub_le_of_orbit {Ω : Type*} {T : Ω → Ω} {G : ℕ → Ω → ℝ}
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) {x : Ω}
    (horb : ∀ (j a b : ℕ), G (a + b) (T^[j] x) ≤ G a (T^[j] x) + G b (T^[j + a] x))
    {M : ℕ} (hM_K : 2 * K ≤ M)
    (hH : ∀ t : ℕ, M / 2 ≤ t → blockSupObs G K (T^[t] x) ≤ (ε / 2) * (t : ℝ))
    {n m : ℕ} (hgood : gridGoodAt T G K ε n x) (hm_lo : M ≤ m) (hm_hi : m < n) :
    G (n - m) (T^[m] x) - G n x ≤ 3 * ε * (m : ℝ) := by
  have hm_2K : 2 * K ≤ m := hM_K.trans hm_lo
  have hm_half : M / 2 ≤ m := by omega
  by_cases hm_q : m ≤ (n / K) * K
  · by_cases hmod : m % K = 0
    · have hpK : (m / K) * K = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hg := hgood (m / K) (Nat.div_le_div_right hm_hi.le)
      rw [hpK] at hg; exact hg.trans (by nlinarith [(by positivity : (0 : ℝ) ≤ m)])
    · have hlt_mul : m < (n / K) * K := lt_of_le_of_ne hm_q fun heq ↦ hmod (by simp [heq])
      have hdiv_lt : m / K < n / K := by
        by_contra hge; rw [not_lt] at hge
        exact not_le_of_gt hlt_mul ((Nat.mul_le_mul_right K hge).trans (Nat.div_mul_le_self m K))
      set p := m / K + 1
      have hp_le : p ≤ n / K := by omega
      have hpK_gt : m < p * K := by
        dsimp only [p]; linarith [Nat.lt_div_mul_add (a := m) (b := K) hK]
      have hpK_le : p * K ≤ m + K := by
        dsimp only [p]; rw [add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self m K) K
      have hpK_n : p * K ≤ n := (Nat.mul_le_mul_right K hp_le).trans (Nat.div_mul_le_self n K)
      have hstep := horb m (p * K - m) (n - p * K)
      rw [show (p * K - m) + (n - p * K) = n - m by omega,
        show m + (p * K - m) = p * K by omega] at hstep
      have hrem_le : G (p * K - m) (T^[m] x) ≤ (ε / 2) * (m : ℝ) :=
        (le_abs_self _).trans ((abs_apply_le_blockSupObs G (by omega) (by omega) (T^[m] x)).trans
          (hH m hm_half))
      have hg := hgood p hp_le
      have hpK_cast : ((p * K : ℕ) : ℝ) ≤ (m : ℝ) + (K : ℝ) := by exact_mod_cast hpK_le
      have hK_cast : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : K ≤ m)
      nlinarith
  · rw [not_le] at hm_q
    set q := n / K
    have hq_lt : n < (q + 1) * K := by
      have hdiv := Nat.lt_div_mul_add (a := n) (b := K) hK
      dsimp only [q]
      linarith
    have hq_lt' : n < q * K + K := by linarith [hq_lt, show (q + 1) * K = q * K + K by ring]
    have hqK_add : M < q * K + K := by linarith [hm_lo, hm_hi]
    have hqK_half : M / 2 ≤ q * K := by omega
    have h1 : G (n - m) (T^[m] x) ≤ (ε / 2) * (m : ℝ) :=
      (le_abs_self _).trans
        ((abs_apply_le_blockSupObs G (by omega) (by omega) (T^[m] x)).trans (hH m hm_half))
    have h2 : -G (n - q * K) (T^[q * K] x) ≤ (ε / 2) * ((q * K : ℕ) : ℝ) :=
      (neg_le_abs _).trans
        ((abs_apply_le_blockSupObs G (by omega) (by omega) (T^[q * K] x)).trans
          (hH (q * K) hqK_half))
    have hg := hgood q le_rfl
    have hqK_m : ((q * K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_q.le
    nlinarith

private lemma integral_comp_mp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, f (T ω) ∂μ = ∫ ω, f ω ∂μ := by
  rw [← integral_map hT.aemeasurable (hT.map_eq.symm ▸ hf.aestronglyMeasurable), hT.map_eq]

private lemma sum_Ico_mul_eq_sum_range {K : ℕ} (f : ℕ → ℝ) (Q : ℕ) :
    ∑ n ∈ Finset.Ico K ((Q + 1) * K), f n =
      ∑ c ∈ Finset.range K, ∑ u ∈ Finset.Icc 1 Q, f (u * K + c) := by
  rw [Finset.sum_comm]
  induction Q with
  | zero => simp
  | succ Q ih =>
    have h1 : Finset.Ico K ((Q + 2) * K) =
        Finset.Ico K ((Q + 1) * K) ∪ Finset.Ico ((Q + 1) * K) ((Q + 1) * K + K) := by
      have hK_le : K ≤ (Q + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos Q)
      rw [show (Q + 2) * K = (Q + 1) * K + K by ring]
      exact (Finset.Ico_union_Ico_eq_Ico hK_le (Nat.le_add_right _ _)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive K ((Q + 1) * K) ((Q + 1) * K + K)
    rw [h1, Finset.sum_union hdisj, ih,
      show Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_comm (∑ c ∈ Finset.range K, _)]
    congr 1
    simpa only [Nat.Ico_zero_eq_range, add_zero, add_comm _ ((Q + 1) * K)] using
      (Finset.sum_Ico_add' f 0 K ((Q + 1) * K)).symm

private lemma sum_measureReal_not_gridGoodAt_Ico_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {G : ℕ → Ω → ℝ} (hG_meas : ∀ n, Measurable (G n)) (hG0 : ∀ ω, G 0 ω = 0)
    (hG_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G n) μ)
    (horb_ae : ∀ᵐ ω ∂μ, ∀ (j a b : ℕ), G (a + b) (T^[j] ω) ≤ G a (T^[j] ω) + G b (T^[j + a] ω))
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) {Q : ℕ} (_hQ : 1 ≤ Q) :
    ((K : ℝ) * ε) * (∑ n ∈ Finset.Ico K ((Q + 1) * K),
        μ.real {x : Ω | ¬ gridGoodAt T G K ε n x}) ≤
      (K : ℝ) * (Q : ℝ) * (∫ ω, |G K ω| ∂μ) +
        (∑ c ∈ Finset.range K, ∫ ω, |G c ω| ∂μ) +
        (∑ c ∈ Finset.range K, ∫ ω, |G (Q * K + c) ω| ∂μ) := by
  classical
  have hG_int_all : ∀ n : ℕ, Integrable (G n) μ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [show G 0 = 0 from funext hG0]; exact integrable_zero _ _ _
    · exact hG_int (Nat.one_le_iff_ne_zero.mpr hn0)
  have hres_bound : ∀ c < K, ((K : ℝ) * ε) *
      (∑ u ∈ Finset.Icc 1 Q, μ.real {x : Ω | ¬ gridGoodAt T G K ε (u * K + c) x}) ≤
      (Q : ℝ) * (∫ ω, |G K ω| ∂μ) + (∫ ω, |G c ω| ∂μ) + (∫ ω, |G (Q * K + c) ω| ∂μ) := by
    intro c hcK
    let badInd : ℕ → Ω → ℝ := fun u ↦ {x : Ω | ¬ gridGoodAt T G K ε (u * K + c) x}.indicator 1
    have hbad_meas : ∀ u, MeasurableSet {x : Ω | ¬ gridGoodAt T G K ε (u * K + c) x} :=
      fun u ↦ measurableSet_not_gridGoodAt hT.measurable hG_meas K ε (u * K + c)
    have hpt : ∀ᵐ ω ∂μ, ((K : ℝ) * ε) * (∑ t ∈ Finset.Ico 0 Q, badInd (Q - t) (T^[t * K] ω)) ≤
        (∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) + |G c (T^[Q * K] ω)| +
          |G (Q * K + c) ω| := by
      filter_upwards [horb_ae] with ω horb
      let g : ℕ → ℝ := fun t ↦ G ((Q - t) * K + c) (T^[t * K] ω)
      let cFn : ℕ → ℝ := fun t ↦ |G K (T^[t * K] ω)|
      have hstep : ∀ t < Q, g t - g (t + 1) ≤ cFn t := fun t htQ ↦ by
        dsimp only [g, cFn]
        have h1 := horb (t * K) K ((Q - (t + 1)) * K + c)
        have hlen : K + ((Q - (t + 1)) * K + c) = (Q - t) * K + c := by
          rw [show Q - t = (Q - (t + 1)) + 1 by omega, add_mul, one_mul]; omega
        rw [hlen, show t * K + K = (t + 1) * K by ring] at h1
        linarith [le_abs_self (G K (T^[t * K] ω))]
      have hrs := rising_sun_card_mul_le g cFn Q (mul_nonneg (Nat.cast_nonneg K) hε.le)
        (fun _ _ ↦ abs_nonneg _) hstep 0 (Nat.zero_le Q)
      have heqv : ∀ t ∈ Finset.Ico 0 Q,
          (¬ isSuffixRec (fun k ↦ g k - (k : ℝ) * ((K : ℝ) * ε)) Q t) ↔
            ¬ gridGoodAt T G K ε ((Q - t) * K + c) (T^[t * K] ω) := by
        intro t ht; have htQ : t < Q := (Finset.mem_Ico.mp ht).2
        refine not_congr ?_
        have hdiv : ((Q - t) * K + c) / K = Q - t := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left K (Q - t)), Nat.mul_div_cancel _ hK,
            Nat.div_eq_of_lt hcK, add_zero]
        simp only [isSuffixRec, gridGoodAt, hdiv, g]; constructor
        · intro hrec p hp
          rcases eq_or_ne p 0 with rfl | hp0
          · simp
          · have hr := hrec (t + p) (by omega) (by omega)
            have hsub_eq : (Q - t) * K + c - p * K = (Q - t - p) * K + c := by
              have hle_mul : p * K ≤ (Q - t) * K := Nat.mul_le_mul_right K hp
              exact (Nat.sub_add_comm hle_mul).trans (by rw [Nat.sub_mul (Q - t) p K])
            rw [show Q - (t + p) = Q - t - p by omega] at hr
            rw [hsub_eq]
            rw [show (t + p) * K = p * K + t * K by ring, Function.iterate_add_apply] at hr
            push_cast at hr ⊢; linarith
        · intro hgood r htr hrQ
          have hg := hgood (r - t) (by omega)
          have hsub_eq : (Q - t) * K + c - (r - t) * K = (Q - r) * K + c := by
            have hle_mul : (r - t) * K ≤ (Q - t) * K := Nat.mul_le_mul_right K (by omega)
            rw [show Q - r = (Q - t) - (r - t) by omega]
            exact (Nat.sub_add_comm hle_mul).trans (by rw [Nat.sub_mul (Q - t) (r - t) K])
          rw [hsub_eq, ← Function.iterate_add_apply,
            show (r - t) * K + t * K = r * K by rw [← add_mul, Nat.sub_add_cancel htr.le],
            Nat.cast_mul, Nat.cast_sub htr.le] at hg
          linarith
      have hsum_ind : ∑ t ∈ Finset.Ico 0 Q, badInd (Q - t) (T^[t * K] ω) =
          (((Finset.Ico 0 Q).filter
            (fun t ↦ ¬ isSuffixRec (fun k ↦ g k - (k : ℝ) * ((K : ℝ) * ε)) Q t)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        dsimp only [badInd]
        by_cases hb : ¬ isSuffixRec (fun k ↦ g k - (k : ℝ) * ((K : ℝ) * ε)) Q t
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
            indicator_of_mem ((heqv t ht).mp hb), Pi.one_apply]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
            indicator_of_notMem ((heqv t ht).not.mp hb)]
      rw [mul_comm ((K : ℝ) * ε), hsum_ind]
      have hg0 : -g 0 ≤ |G (Q * K + c) ω| := by
        dsimp only [g]; simp only [Nat.sub_zero, zero_mul, Function.iterate_zero, id_eq]
        exact neg_le_abs _
      have hgQ : g Q ≤ |G c (T^[Q * K] ω)| := by
        dsimp only [g]; simp only [Nat.sub_self, zero_mul, zero_add]; exact le_abs_self _
      linarith
    have hint_lhs_term : ∀ t, Integrable (fun ω ↦ badInd (Q - t) (T^[t * K] ω)) μ := fun t ↦
      (hT.iterate (t * K)).integrable_comp_of_integrable
        ((integrable_const (1 : ℝ)).indicator (hbad_meas (Q - t)))
    have hint_lhs := (integrable_finsetSum (Finset.Ico 0 Q) fun t _ ↦ hint_lhs_term t).const_mul
      ((K : ℝ) * ε)
    have hint_k : ∀ t : ℕ, Integrable (fun ω ↦ |G K (T^[t * K] ω)|) μ := fun t ↦
      (hT.iterate (t * K)).integrable_comp_of_integrable (hG_int_all K).abs
    have hint_rhs1 : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) μ :=
      integrable_finsetSum (Finset.Ico 0 Q) fun t _ ↦ hint_k t
    have hint_rhs2 : Integrable (fun ω ↦ |G c (T^[Q * K] ω)|) μ :=
      (hT.iterate (Q * K)).integrable_comp_of_integrable (hG_int_all c).abs
    have hint_rhs3 : Integrable (fun ω ↦ |G (Q * K + c) ω|) μ := (hG_int_all (Q * K + c)).abs
    have hmono : ∫ ω, (((K : ℝ) * ε) *
        ∑ t ∈ Finset.Ico 0 Q, badInd (Q - t) (T^[t * K] ω)) ∂μ ≤
        ∫ ω, ((∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) + |G c (T^[Q * K] ω)| +
          |G (Q * K + c) ω|) ∂μ :=
      integral_mono_ae hint_lhs ((hint_rhs1.add hint_rhs2).add hint_rhs3) hpt
    have hlhs_eq : ∫ ω, (((K : ℝ) * ε) *
        ∑ t ∈ Finset.Ico 0 Q, badInd (Q - t) (T^[t * K] ω)) ∂μ =
        ((K : ℝ) * ε) * ∑ u ∈ Finset.Icc 1 Q,
          μ.real {x : Ω | ¬ gridGoodAt T G K ε (u * K + c) x} := by
      rw [integral_const_mul, integral_finsetSum (Finset.Ico 0 Q) fun t _ ↦ hint_lhs_term t]
      congr 1
      simp_rw [show ∀ t, ∫ ω, badInd (Q - t) (T^[t * K] ω) ∂μ =
          μ.real {x : Ω | ¬ gridGoodAt T G K ε ((Q - t) * K + c) x} from fun t ↦
        (integral_comp_mp (hT.iterate (t * K))
          ((integrable_const (1 : ℝ)).indicator (hbad_meas (Q - t)))).trans
          (integral_indicator_one (hbad_meas (Q - t)))]
      refine Finset.sum_bij (fun t _ ↦ Q - t) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ _ ↦ ?_)
        (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      · have := Finset.mem_Ico.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Ico.mp ht₁; have := Finset.mem_Ico.mp ht₂; omega
      · have := Finset.mem_Icc.mp hu
        exact ⟨Q - u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have hrhs_eq : ∫ ω, ((∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) + |G c (T^[Q * K] ω)| +
        |G (Q * K + c) ω|) ∂μ =
        (Q : ℝ) * (∫ ω, |G K ω| ∂μ) + (∫ ω, |G c ω| ∂μ) + (∫ ω, |G (Q * K + c) ω| ∂μ) := by
      have heq1 : (∫ ω, ((∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) + |G c (T^[Q * K] ω)| +
          |G (Q * K + c) ω|) ∂μ) =
          (∫ ω, ((∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) + |G c (T^[Q * K] ω)|) ∂μ) +
            ∫ ω, |G (Q * K + c) ω| ∂μ :=
        integral_add (hint_rhs1.add hint_rhs2) hint_rhs3
      have heq2 : (∫ ω, ((∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) + |G c (T^[Q * K] ω)|) ∂μ) =
          (∫ ω, (∑ t ∈ Finset.Ico 0 Q, |G K (T^[t * K] ω)|) ∂μ) +
            ∫ ω, |G c (T^[Q * K] ω)| ∂μ :=
        integral_add hint_rhs1 hint_rhs2
      rw [heq1, heq2, integral_finsetSum (Finset.Ico 0 Q) fun t _ ↦ hint_k t,
        integral_comp_mp (hT.iterate (Q * K)) (hG_int_all c).abs]
      simp_rw [show ∀ t, ∫ ω, |G K (T^[t * K] ω)| ∂μ = ∫ ω, |G K ω| ∂μ from fun t ↦
        integral_comp_mp (hT.iterate (t * K)) (hG_int_all K).abs]
      rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    linarith
  have hsum_c := Finset.sum_le_sum fun c hc ↦ hres_bound c (Finset.mem_range.mp hc)
  rw [← Finset.mul_sum, ← sum_Ico_mul_eq_sum_range
    (fun n ↦ μ.real {x : Ω | ¬ gridGoodAt T G K ε n x}) Q] at hsum_c
  have hrhs_sum : (∑ c ∈ Finset.range K,
      ((Q : ℝ) * (∫ ω, |G K ω| ∂μ) + (∫ ω, |G c ω| ∂μ) + (∫ ω, |G (Q * K + c) ω| ∂μ))) =
      (K : ℝ) * (Q : ℝ) * (∫ ω, |G K ω| ∂μ) +
        (∑ c ∈ Finset.range K, ∫ ω, |G c ω| ∂μ) +
        (∑ c ∈ Finset.range K, ∫ ω, |G (Q * K + c) ω| ∂μ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_assoc]
  linarith

private lemma eventually_avg_measureReal_not_gridGoodAt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {G : ℕ → Ω → ℝ} (hG_meas : ∀ n, Measurable (G n)) (hG0 : ∀ ω, G 0 ω = 0)
    (hG_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G n) μ)
    (hG_lim : Tendsto (fun n : ℕ ↦ (∫ ω, |G n ω| ∂μ) / (n : ℝ)) atTop (𝓝 0))
    (horb_ae : ∀ᵐ ω ∂μ, ∀ (j a b : ℕ), G (a + b) (T^[j] ω) ≤ G a (T^[j] ω) + G b (T^[j + a] ω))
    {K : ℕ} (hK : 1 ≤ K) {ε η : ℝ} (hε : 0 < ε)
    (hη : ε⁻¹ * ((∫ ω, |G K ω| ∂μ) / (K : ℝ)) < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, μ.real {x : Ω | ¬ gridGoodAt T G K ε n x}) ≤ η := by
  set δ := η - ε⁻¹ * ((∫ ω, |G K ω| ∂μ) / (K : ℝ))
  have hδ : 0 < δ := sub_pos.mpr hη
  let C_init : ℝ := ∑ c ∈ Finset.range K, ∫ ω, |G c ω| ∂μ
  have htail : ∀ c < K, Tendsto
      (fun Q : ℕ ↦ (∫ ω, |G ((Q + 1) * K + c) ω| ∂μ) / (((Q + 1) * K : ℕ) : ℝ))
      atTop (𝓝 0) := by
    intro c hcK
    have hidx : Tendsto (fun Q : ℕ ↦ (Q + 1) * K + c) atTop atTop :=
      tendsto_atTop_mono (fun Q ↦ by
        calc Q ≤ (Q + 1) * K := (Nat.le_succ Q).trans (Nat.le_mul_of_pos_right _ hK)
          _ ≤ (Q + 1) * K + c := Nat.le_add_right _ _) tendsto_id
    have hdom : Tendsto (fun Q : ℕ ↦ 2 * ((∫ ω, |G ((Q + 1) * K + c) ω| ∂μ) /
        (((Q + 1) * K + c : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using (hG_lim.comp hidx).const_mul 2
    refine squeeze_zero (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity))
      (fun Q ↦ ?_) hdom
    have hle2 : (((Q + 1) * K + c : ℕ) : ℝ) ≤ 2 * (((Q + 1) * K : ℕ) : ℝ) := by
      exact_mod_cast (show (Q + 1) * K + c ≤ 2 * ((Q + 1) * K) by
        calc (Q + 1) * K + c ≤ (Q + 1) * K + K := Nat.add_le_add_left hcK.le _
          _ ≤ (Q + 1) * K + (Q + 1) * K :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left K (by omega)) _
          _ = 2 * ((Q + 1) * K) := (two_mul _).symm)
    have hpos1 : (0 : ℝ) < (((Q + 1) * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hK)
    have hpos2 : (0 : ℝ) < (((Q + 1) * K + c : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos2]
    nlinarith [integral_nonneg (μ := μ) fun ω ↦ abs_nonneg (G ((Q + 1) * K + c) ω)]
  have hsum_zero : ∀ s : Finset ℕ, (∀ c ∈ s, Tendsto
      (fun Q : ℕ ↦ (∫ ω, |G ((Q + 1) * K + c) ω| ∂μ) / (((Q + 1) * K : ℕ) : ℝ))
      atTop (𝓝 0)) → Tendsto (fun Q : ℕ ↦ ∑ c ∈ s,
        (∫ ω, |G ((Q + 1) * K + c) ω| ∂μ) / (((Q + 1) * K : ℕ) : ℝ)) atTop (𝓝 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      simp_rw [Finset.sum_insert ha]
      simpa using (hs a (Finset.mem_insert_self a s)).add
        (ih fun c hc ↦ hs c (Finset.mem_insert_of_mem hc))
  have hsum_tail : Tendsto (fun Q : ℕ ↦ ((K : ℝ) * ε)⁻¹ *
      ∑ c ∈ Finset.range K, (∫ ω, |G ((Q + 1) * K + c) ω| ∂μ) / (((Q + 1) * K : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa using (hsum_zero (Finset.range K) fun c hc ↦
      htail c (Finset.mem_range.mp hc)).const_mul (((K : ℝ) * ε)⁻¹)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (hsum_tail.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))
  have hN_small : Tendsto (fun N : ℕ ↦
      (2 * (K : ℝ) * μ.real univ + C_init / ((K : ℝ) * ε)) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      (2 * (K : ℝ) * μ.real univ + C_init / ((K : ℝ) * ε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hN_small.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))
  filter_upwards [eventually_ge_atTop (max (N₁ + 1) ((Q₀ + 2) * K))] with N hN
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set Q := N / K - 1
  have hQ_ge : Q₀ + 1 ≤ Q := by
    have : Q₀ + 2 ≤ N / K := (Nat.le_div_iff_mul_le hK).mpr ((le_max_right _ _).trans hN)
    omega
  have hQ1 : 1 ≤ Q := by omega
  have hQK_le_N : (Q + 1) * K ≤ N := by
    rw [show Q + 1 = N / K by omega]; exact Nat.div_mul_le_self N K
  have hN_lt : N < (Q + 2) * K := by
    have hdiv := Nat.lt_div_mul_add (a := N) (b := K) hK
    have hq2 : Q + 2 = N / K + 1 := by omega
    rw [hq2, add_mul, one_mul]; exact hdiv
  have hK_le_QK1 : K ≤ (Q + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos Q)
  have hQK_le_QK1 : Q * K ≤ (Q + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ Q)
  have hQK_le_N' : Q * K ≤ N := hQK_le_QK1.trans hQK_le_N
  have hrem_le_K : N - (Q + 1) * K ≤ K := by
    have hq2 : (Q + 2) * K = (Q + 1) * K + K := by ring
    omega
  let f : ℕ → ℝ := fun n ↦ μ.real {x : Ω | ¬ gridGoodAt T G K ε n x}
  have hf_le : ∀ n, f n ≤ μ.real univ := fun _ ↦
    measureReal_mono (subset_univ _) (h₂ := measure_ne_top μ univ)
  have hsum_decomp : ∑ n ∈ Finset.range N, f n ≤
      2 * (K : ℝ) * μ.real univ + ∑ n ∈ Finset.Ico K ((Q + 1) * K), f n := by
    have hsplit1 : Finset.range N = Finset.range K ∪ Finset.Ico K N := by
      simp only [Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le K) (hK_le_QK1.trans hQK_le_N)).symm
    have hsplit2 : Finset.Ico K N = Finset.Ico K ((Q + 1) * K) ∪ Finset.Ico ((Q + 1) * K) N :=
      (Finset.Ico_union_Ico_eq_Ico hK_le_QK1 hQK_le_N).symm
    have hdisj1 : Disjoint (Finset.range K) (Finset.Ico K N) := by
      simp only [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 K N
    have hdisj2 := Finset.Ico_disjoint_Ico_consecutive K ((Q + 1) * K) N
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    have hb1 : ∑ n ∈ Finset.range K, f n ≤ (K : ℝ) * μ.real univ :=
      (Finset.sum_le_sum fun n _ ↦ hf_le n).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hb2 : ∑ n ∈ Finset.Ico ((Q + 1) * K) N, f n ≤ (K : ℝ) * μ.real univ :=
      (Finset.sum_le_sum fun n _ ↦ hf_le n).trans (by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrem_le_K) measureReal_nonneg)
    linarith
  have hKε_pos : 0 < (K : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hK) hε
  have hico_div : ∑ n ∈ Finset.Ico K ((Q + 1) * K), f n ≤
      (Q : ℝ) * ε⁻¹ * (∫ ω, |G K ω| ∂μ) + C_init / ((K : ℝ) * ε) +
        ((K : ℝ) * ε)⁻¹ * ∑ c ∈ Finset.range K, ∫ ω, |G (Q * K + c) ω| ∂μ := by
    have hico := (le_div_iff₀' hKε_pos).mpr
      (sum_measureReal_not_gridGoodAt_Ico_le hT hG_meas hG0 hG_int horb_ae hK hε hQ1)
    refine hico.trans_eq ?_
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hε0 : ε ≠ 0 := hε.ne'
    dsimp only [C_init]; field_simp [hK0, hε0]
  have hQ_div_N : (Q : ℝ) / (N : ℝ) ≤ (K : ℝ)⁻¹ := by
    rw [div_le_iff₀ hN_rpos]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (Q : ℝ) = (K : ℝ)⁻¹ * ((Q : ℝ) * (K : ℝ)) := by
      rw [← mul_assoc, mul_comm (K : ℝ)⁻¹ (Q : ℝ), mul_assoc, inv_mul_cancel₀ hK0, mul_one]
    rw [this]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQK_le_N')
      (inv_nonneg.mpr (Nat.cast_nonneg K))
  have hterm1 : ((Q : ℝ) * ε⁻¹ * (∫ ω, |G K ω| ∂μ)) / (N : ℝ) ≤
      ε⁻¹ * ((∫ ω, |G K ω| ∂μ) / (K : ℝ)) := by
    have hnn : 0 ≤ ε⁻¹ * ∫ ω, |G K ω| ∂μ :=
      mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ ↦ abs_nonneg _)
    calc ((Q : ℝ) * ε⁻¹ * (∫ ω, |G K ω| ∂μ)) / (N : ℝ)
        = (ε⁻¹ * ∫ ω, |G K ω| ∂μ) * ((Q : ℝ) / (N : ℝ)) := by ring
      _ ≤ (ε⁻¹ * ∫ ω, |G K ω| ∂μ) * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hQ_div_N hnn
      _ = ε⁻¹ * ((∫ ω, |G K ω| ∂μ) / (K : ℝ)) := by rw [div_eq_mul_inv, mul_assoc]
  have hterm_tail : (((K : ℝ) * ε)⁻¹ * ∑ c ∈ Finset.range K, ∫ ω, |G (Q * K + c) ω| ∂μ) /
      (N : ℝ) < δ / 3 := by
    have h1 := hQ₀ (Q - 1) (by omega)
    rw [show Q - 1 + 1 = Q by omega] at h1
    refine lt_of_le_of_lt ?_ h1
    rw [mul_div_assoc, Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
      div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _)
        (Nat.cast_pos.mpr (Nat.mul_pos hQ1 hK)) (by exact_mod_cast hQK_le_N'))
      (inv_nonneg.mpr hKε_pos.le)
  have hterm_init : (2 * (K : ℝ) * μ.real univ + C_init / ((K : ℝ) * ε)) / (N : ℝ) < δ / 3 := by
    have h2 := hN₁ (N - 1) (by have := (le_max_left _ _).trans hN; omega)
    rwa [show N - 1 + 1 = N by omega] at h2
  have hdiv := div_le_div_of_nonneg_right (hsum_decomp.trans (add_le_add le_rfl hico_div))
    hN_rpos.le
  rw [← div_eq_inv_mul]
  have hring : (2 * (K : ℝ) * μ.real univ + ((Q : ℝ) * ε⁻¹ * (∫ ω, |G K ω| ∂μ) +
      C_init / ((K : ℝ) * ε) +
      ((K : ℝ) * ε)⁻¹ * ∑ c ∈ Finset.range K, ∫ ω, |G (Q * K + c) ω| ∂μ)) / (N : ℝ) =
      (2 * (K : ℝ) * μ.real univ + C_init / ((K : ℝ) * ε)) / (N : ℝ) +
      ((Q : ℝ) * ε⁻¹ * (∫ ω, |G K ω| ∂μ)) / (N : ℝ) +
      (((K : ℝ) * ε)⁻¹ * ∑ c ∈ Finset.range K, ∫ ω, |G (Q * K + c) ω| ∂μ) / (N : ℝ) := by ring
  rw [hring] at hdiv; dsimp only [δ] at hterm_init hterm_tail; linarith

private lemma exists_goodScales_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {G : ℕ → Ω → ℝ} (hG_meas : ∀ n, Measurable (G n)) (hG0 : ∀ ω, G 0 ω = 0)
    (hG_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G n) μ)
    (hG_lim : Tendsto (fun n : ℕ ↦ (∫ ω, |G n ω| ∂μ) / (n : ℝ)) atTop (𝓝 0))
    (horb_ae : ∀ᵐ ω ∂μ, ∀ (j a b : ℕ), G (a + b) (T^[j] ω) ≤ G a (T^[j] ω) + G b (T^[j + a] ω)) :
    ∃ KSeq : ℕ → ℕ, (∀ r, 1 ≤ KSeq r) ∧
      ∀ᵐ ω ∂μ, ∃ r₀ : ℕ, ∀ R : ℕ, r₀ ≤ R → ∃ n : ℕ, R ≤ n ∧
        ∀ r : ℕ, r₀ ≤ r → r ≤ R →
          gridGoodAt T G (KSeq r) ((1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ r)) n ω := by
  let εSeq : ℕ → ℝ := fun r ↦ (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ r)
  have hε_pos : ∀ r, 0 < εSeq r := fun _ ↦ by positivity
  have hex_K : ∀ r : ℕ, ∃ K : ℕ, 1 ≤ K ∧
      (εSeq r)⁻¹ * ((∫ ω, |G K ω| ∂μ) / (K : ℝ)) < (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (r + 2)) := by
    intro r
    have hlim_r : Tendsto (fun K : ℕ ↦ (εSeq r)⁻¹ * ((∫ ω, |G K ω| ∂μ) / (K : ℝ)))
        atTop (𝓝 0) := by simpa using hG_lim.const_mul (εSeq r)⁻¹
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim_r.eventually
      (gt_mem_nhds (by positivity : 0 < (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (r + 2)))))
    exact ⟨max K₀ 1, le_max_right _ _, hK₀ (max K₀ 1) (le_max_left _ _)⟩
  let KSeq : ℕ → ℕ := fun r ↦ (hex_K r).choose
  have hK_ge : ∀ r, 1 ≤ KSeq r := fun r ↦ (hex_K r).choose_spec.1
  have hK_bound : ∀ r, (εSeq r)⁻¹ * ((∫ ω, |G (KSeq r) ω| ∂μ) / (KSeq r : ℝ)) <
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (r + 2)) := fun r ↦ (hex_K r).choose_spec.2
  let failSet : ℕ → ℕ → Set Ω := fun r₀ R ↦
    {x : Ω | ∀ n : ℕ, R ≤ n → ∃ r ∈ Finset.Icc r₀ R, ¬ gridGoodAt T G (KSeq r) (εSeq r) n x}
  have hfail_le : ∀ (r₀ R : ℕ), r₀ ≤ R → μ.real (failSet r₀ R) ≤ (1 / 4 : ℝ) ^ r₀ := by
    intro r₀ R _
    have hev_all : ∀ᶠ N : ℕ in atTop, ∀ r ∈ Finset.Icc r₀ R,
        (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N,
          μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x}) ≤ (1 / 4 : ℝ) ^ (r + 2) := by
      rw [Filter.eventually_all_finset]; intro r _
      exact eventually_avg_measureReal_not_gridGoodAt_le hT hG_meas hG0 hG_int hG_lim horb_ae
        (hK_ge r) (hε_pos r) ((hK_bound r).trans_le (by
          have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (r + 2) := by positivity
          linarith))
    have hsum_geom : ∑ r ∈ Finset.Icc r₀ R, ((1 / 4 : ℝ) ^ (r + 2)) ≤ (1 / 4 : ℝ) ^ r₀ := by
      have hsub : ∑ r ∈ Finset.Icc r₀ R, ((1 / 4 : ℝ) ^ (r + 2)) =
          ∑ k ∈ Finset.range (R - r₀ + 1), ((1 / 4 : ℝ) ^ (r₀ + k + 2)) := by
        refine Finset.sum_bij (fun r _ ↦ r - r₀)
          (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun k hk ↦ ⟨r₀ + k, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun r hr ↦ by
            have := Finset.mem_Icc.mp hr
            rw [show r₀ + (r - r₀) = r by omega])
      rw [hsub]
      simp only [show ∀ k : ℕ, (1 / 4 : ℝ) ^ (r₀ + k + 2) =
          ((1 / 4 : ℝ) ^ (r₀ + 2)) * ((1 / 4 : ℝ) ^ k)
          from fun k ↦ by rw [show r₀ + k + 2 = (r₀ + 2) + k by ring, pow_add],
        ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (R - r₀ + 1) := by positivity
      have hr0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r₀ := by positivity
      have hgeom_le : ((1 / 4 : ℝ) ^ (R - r₀ + 1) - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
        rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]; linarith
      rw [show (1 / 4 : ℝ) ^ (r₀ + 2) = ((1 / 4 : ℝ) ^ r₀) * (1 / 16) by rw [pow_add]; norm_num]
      nlinarith
    have hN_bound : ∀ᶠ N : ℕ in atTop,
        (((N : ℝ) - (R : ℝ)) / (N : ℝ)) * μ.real (failSet r₀ R) ≤ (1 / 4 : ℝ) ^ r₀ := by
      filter_upwards [hev_all, eventually_gt_atTop R] with N hN_r hNR
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpoint : ∀ n ∈ Finset.Ico R N, μ.real (failSet r₀ R) ≤
          ∑ r ∈ Finset.Icc r₀ R, μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} := by
        intro n hn
        have hsub : failSet r₀ R ⊆ ⋃ r ∈ Finset.Icc r₀ R,
            {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} := fun x hx ↦
          let ⟨r, hr, hnot⟩ := hx n (Finset.mem_Ico.mp hn).1; mem_iUnion₂.mpr ⟨r, hr, hnot⟩
        exact (measureReal_mono hsub (h₂ := measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le _ _)
      have hsum_ico : ((N : ℝ) - (R : ℝ)) * μ.real (failSet r₀ R) ≤
          ∑ r ∈ Finset.Icc r₀ R, ∑ n ∈ Finset.range N,
            μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} := by
        calc ((N : ℝ) - (R : ℝ)) * μ.real (failSet r₀ R)
            = ∑ _ ∈ Finset.Ico R N, μ.real (failSet r₀ R) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNR.le]
          _ ≤ ∑ n ∈ Finset.Ico R N, ∑ r ∈ Finset.Icc r₀ R,
              μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} := Finset.sum_le_sum hpoint
          _ = ∑ r ∈ Finset.Icc r₀ R, ∑ n ∈ Finset.Ico R N,
              μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} := Finset.sum_comm
          _ ≤ ∑ r ∈ Finset.Icc r₀ R, ∑ n ∈ Finset.range N,
              μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
              fun _ _ _ ↦ measureReal_nonneg
      calc (((N : ℝ) - (R : ℝ)) / (N : ℝ)) * μ.real (failSet r₀ R)
          = (N : ℝ)⁻¹ * (((N : ℝ) - (R : ℝ)) * μ.real (failSet r₀ R)) := by ring
        _ ≤ (N : ℝ)⁻¹ * ∑ r ∈ Finset.Icc r₀ R, ∑ n ∈ Finset.range N,
              μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} :=
            mul_le_mul_of_nonneg_left hsum_ico (inv_nonneg.mpr hN_pos.le)
        _ = ∑ r ∈ Finset.Icc r₀ R, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
              μ.real {x : Ω | ¬ gridGoodAt T G (KSeq r) (εSeq r) n x} := Finset.mul_sum _ _ _
        _ ≤ (1 / 4 : ℝ) ^ r₀ := (Finset.sum_le_sum hN_r).trans hsum_geom
    have hlim_lhs : Tendsto (fun N : ℕ ↦
        ((((N + 1 : ℕ) : ℝ) - (R : ℝ)) / ((N + 1 : ℕ) : ℝ)) * μ.real (failSet r₀ R))
        atTop (𝓝 (μ.real (failSet r₀ R))) := by
      have hq : Tendsto (fun N : ℕ ↦
          (((N + 1 : ℕ) : ℝ) - (R : ℝ)) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have heq : (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) - (R : ℝ)) / ((N + 1 : ℕ) : ℝ)) =
            fun N : ℕ ↦ 1 - (R : ℝ) * (1 / ((N : ℝ) + 1)) := by
          ext N; have h0 : ((N : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [h0]
        rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R : ℝ))
      simpa using hq.mul_const (μ.real (failSet r₀ R))
    exact le_of_tendsto hlim_lhs ((tendsto_add_atTop_nat 1).eventually hN_bound)
  refine ⟨KSeq, hK_ge, ?_⟩
  let unionFail : ℕ → Set Ω := fun r₀ ↦ ⋃ k : ℕ, failSet r₀ (r₀ + k)
  have hunion_le : ∀ r₀ : ℕ, μ.real (unionFail r₀) ≤ (1 / 4 : ℝ) ^ r₀ := fun r₀ ↦ by
    have hmono : Monotone (fun k : ℕ ↦ failSet r₀ (r₀ + k)) := fun k₁ k₂ hk x hx n hn ↦ by
      obtain ⟨r, hr, hnot⟩ := hx n (by omega)
      exact ⟨r, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by
        have := (Finset.mem_Icc.mp hr).2; omega⟩, hnot⟩
    have htr := (ENNReal.tendsto_toReal (measure_ne_top μ (unionFail r₀))).comp
      (tendsto_measure_iUnion_atTop (s := fun k : ℕ ↦ failSet r₀ (r₀ + k)) hmono)
    change Tendsto (fun k ↦ μ.real (failSet r₀ (r₀ + k))) atTop (𝓝 (μ.real (unionFail r₀))) at htr
    exact le_of_tendsto' htr fun k ↦ hfail_le r₀ (r₀ + k) (Nat.le_add_right r₀ k)
  have hnull : μ (⋂ r₀ : ℕ, unionFail r₀) = 0 := by
    have hreal0 : μ.real (⋂ r₀ : ℕ, unionFail r₀) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        fun r₀ ↦ (measureReal_mono (iInter_subset unionFail r₀)
          (h₂ := measure_ne_top μ _)).trans (hunion_le r₀)
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top μ _)
  have hae_compl : (⋂ r₀ : ℕ, unionFail r₀)ᶜ ∈ ae μ := by
    rw [mem_ae_iff, compl_compl]; exact hnull
  filter_upwards [hae_compl] with ω hω
  simp only [mem_compl_iff, mem_iInter, not_forall] at hω
  obtain ⟨r₀, hr₀⟩ := hω
  refine ⟨r₀, fun R hR ↦ ?_⟩
  have hnot : ω ∉ failSet r₀ (r₀ + (R - r₀)) := fun hm ↦ hr₀ (mem_iUnion.mpr ⟨R - r₀, hm⟩)
  rw [show r₀ + (R - r₀) = R by omega] at hnot
  simp only [failSet, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_not] at hnot
  obtain ⟨n, hnR, hgood⟩ := hnot
  exact ⟨n, hnR, fun r hr1 hr2 ↦ hgood r (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)⟩

private lemma exists_goodTimes_of_goodScales {Ω : Type*} {T : Ω → Ω} {G : ℕ → Ω → ℝ}
    {KSeq : ℕ → ℕ} (hK_ge : ∀ r, 1 ≤ KSeq r) {ω : Ω}
    (horb : ∀ (j a b : ℕ), G (a + b) (T^[j] ω) ≤ G a (T^[j] ω) + G b (T^[j + a] ω))
    {r₀ : ℕ} (hscales : ∀ R : ℕ, r₀ ≤ R → ∃ n : ℕ, R ≤ n ∧
      ∀ r : ℕ, r₀ ≤ r → r ≤ R →
        gridGoodAt T G (KSeq r) ((1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ r)) n ω)
    (hH : ∀ r : ℕ, Tendsto (fun t : ℕ ↦ blockSupObs G (KSeq r) (T^[t] ω) / (t : ℝ))
      atTop (𝓝 0)) :
    ∃ (δ : ℕ → ℝ) (n : ℕ → ℕ),
      Antitone δ ∧ (∀ m : ℕ, 0 < δ m) ∧ Tendsto δ atTop (𝓝 0) ∧ StrictMono n ∧
      ∀ i m : ℕ, 1 ≤ m → m < n i → G (n i - m) (T^[m] ω) - G (n i) ω ≤ (m : ℝ) * δ m := by
  classical
  let εSeq : ℕ → ℝ := fun r ↦ (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ r)
  have hε_pos : ∀ r, 0 < εSeq r := fun _ ↦ by positivity
  have hex_L : ∀ j : ℕ, ∃ L : ℕ, 2 * KSeq (r₀ + j) ≤ L ∧
      ∀ t : ℕ, L / 2 ≤ t →
        blockSupObs G (KSeq (r₀ + j)) (T^[t] ω) ≤ (εSeq (r₀ + j) / 2) * (t : ℝ) := by
    intro j
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((hH (r₀ + j)).eventually (gt_mem_nhds (by positivity : 0 < εSeq (r₀ + j) / 2)))
    refine ⟨max (2 * KSeq (r₀ + j)) (2 * (T₀ + 1)), le_max_left _ _, fun t ht_le ↦ ?_⟩
    have ht_T₀ : T₀ + 1 ≤ t := by
      have := le_max_right (2 * KSeq (r₀ + j)) (2 * (T₀ + 1)); omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_iff₀ ht_pos).mp (hT₀ t (by omega))).le
  let L : ℕ → ℕ := fun j ↦ (hex_L j).choose
  have hstep_good : ∀ (j n m : ℕ), gridGoodAt T G (KSeq (r₀ + j)) (εSeq (r₀ + j)) n ω →
      L j ≤ m → m < n → G (n - m) (T^[m] ω) - G n ω ≤ ((1 / 2 : ℝ) ^ j) * (m : ℝ) := by
    intro j n m hg hm1 hm2
    have hle := gridGoodAt_sub_le_of_orbit (hK_ge (r₀ + j)) (hε_pos (r₀ + j)) horb
      (hex_L j).choose_spec.1 (hex_L j).choose_spec.2 hg hm1 hm2
    have h3 : 3 * εSeq (r₀ + j) ≤ (1 / 2 : ℝ) ^ j := by
      dsimp only [εSeq]; rw [pow_add]
      have : (1 / 2 : ℝ) ^ r₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg m))
  let stepPair : ℕ → ℕ × ℕ := Nat.rec
    (let M₀ := max (L 0) 1; let R₀ := max r₀ (M₀ + 1)
     (M₀, (hscales R₀ (le_max_left _ _)).choose))
    (fun j prev ↦
      let M_next := max (L (j + 1)) (prev.2 + 1); let R_next := max (r₀ + (j + 1)) (M_next + 1)
      (M_next, (hscales R_next ((Nat.le_add_right r₀ _).trans (le_max_left _ _))).choose))
  let M : ℕ → ℕ := fun j ↦ (stepPair j).1
  let nSeq : ℕ → ℕ := fun j ↦ (stepPair j).2
  have hM_L : ∀ j, L j ≤ M j := fun j ↦ by cases j <;> exact le_max_left _ _
  have hM_lt_n : ∀ j, M j < nSeq j := fun j ↦ by
    cases j with
    | zero =>
      exact (Nat.lt_succ_self (M 0)).trans_le ((le_max_right _ _).trans
        (hscales (max r₀ (M 0 + 1)) (le_max_left _ _)).choose_spec.1)
    | succ j =>
      exact (Nat.lt_succ_self (M (j + 1))).trans_le ((le_max_right _ _).trans
        (hscales (max (r₀ + (j + 1)) (M (j + 1) + 1))
          ((Nat.le_add_right r₀ _).trans (le_max_left _ _))).choose_spec.1)
  have hn_lt_M : ∀ j, nSeq j < M (j + 1) :=
    fun j ↦ (Nat.lt_succ_self (nSeq j)).trans_le (le_max_right _ _)
  have hn_mono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ (hn_lt_M j).trans (hM_lt_n (j + 1))
  have hM_mono : StrictMono M :=
    strictMono_nat_of_lt_succ fun j ↦ (hM_lt_n j).trans (hn_lt_M j)
  have hn_good : ∀ (i k : ℕ), k ≤ i →
      gridGoodAt T G (KSeq (r₀ + k)) (εSeq (r₀ + k)) (nSeq i) ω := by
    intro i k hki
    cases i with
    | zero =>
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hki
      exact (hscales (max r₀ (M 0 + 1)) (le_max_left _ _)).choose_spec.2
        r₀ le_rfl (le_max_left _ _)
    | succ j =>
      exact (hscales (max (r₀ + (j + 1)) (M (j + 1) + 1))
        ((Nat.le_add_right r₀ _).trans (le_max_left _ _))).choose_spec.2
        (r₀ + k) (Nat.le_add_right r₀ k) ((Nat.add_le_add_left hki r₀).trans (le_max_left _ _))
  let C₀ : ℝ := max 1 (1 + ((Finset.range (M 0 + 1)).sup' Finset.nonempty_range_add_one
    (fun m ↦ |G (M 0 - m) (T^[m] ω)|)) + (M 0 : ℝ))
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  let jSet : ℕ → Finset ℕ := fun m ↦ insert 0 ((Finset.range (m + 1)).filter (fun j ↦ M j ≤ m))
  let jIdx : ℕ → ℕ := fun m ↦ (jSet m).max' (Finset.insert_nonempty _ _)
  have hmem_jSet : ∀ (m j : ℕ), M 0 ≤ m → (j ∈ jSet m ↔ M j ≤ m) := fun m j hm0 ↦ by
    simp only [jSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨_, hj⟩)
      · exact hm0
      · exact hj
    · intro hj; exact Or.inr ⟨Nat.lt_succ_of_le ((hM_mono.id_le j).trans hj), hj⟩
  let δ : ℕ → ℝ := fun m ↦ if M 0 ≤ m then (1 / 2 : ℝ) ^ (jIdx m) else C₀
  have hδ_anti : Antitone δ := by
    intro m₁ m₂ hm₁₂; dsimp only [δ]
    by_cases h₁ : M 0 ≤ m₁
    · have h₂ : M 0 ≤ m₂ := h₁.trans hm₁₂
      rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h₁ nh),
        ite_eq_left_iff.mpr (fun nh ↦ absurd h₂ nh)]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      refine Finset.le_max' (jSet m₂) (jIdx m₁) ((hmem_jSet m₂ (jIdx m₁) h₂).mpr ?_)
      exact ((hmem_jSet m₁ (jIdx m₁) h₁).mp (Finset.max'_mem _ _)).trans hm₁₂
    · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh h₁)]
      by_cases h₂ : M 0 ≤ m₂
      · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h₂ nh)]
        exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hC₀_ge1
      · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh h₂)]
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by
    dsimp only [δ]; split_ifs <;> [positivity; linarith]
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).eventually (gt_mem_nhds hε))
    refine ⟨M k, fun m hm ↦ ?_⟩
    have hm0 : M 0 ≤ m := (hM_mono.monotone (Nat.zero_le k)).trans hm
    have hk_le : k ≤ jIdx m := Finset.le_max' (jSet m) k ((hmem_jSet m k hm0).mpr hm)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos m),
      show δ m = (1 / 2 : ℝ) ^ (jIdx m) from
        ite_eq_left_iff.mpr (fun nh ↦ absurd hm0 nh)]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le).trans_lt (hk k le_rfl)
  refine ⟨δ, nSeq, hδ_anti, hδ_pos, hδ_lim, hn_mono, fun i m hm1 hm_lt ↦ ?_⟩
  by_cases hm0 : M 0 ≤ m
  · set j := jIdx m
    have hMj_le : M j ≤ m := (hmem_jSet m j hm0).mp (Finset.max'_mem _ _)
    have hm_lt_Mj1 : m < M (j + 1) := by
      by_contra hge; rw [not_lt] at hge
      have hle_j : j + 1 ≤ j := Finset.le_max' (jSet m) (j + 1) ((hmem_jSet m (j + 1) hm0).mpr hge)
      omega
    have hji : j ≤ i := by
      by_contra hij; rw [not_le] at hij
      have h1 : nSeq i < M (i + 1) := hn_lt_M i
      have h2 : M (i + 1) ≤ M j := hM_mono.monotone (by omega : i + 1 ≤ j)
      omega
    rw [show δ m = (1 / 2 : ℝ) ^ j from ite_eq_left_iff.mpr (fun nh ↦ absurd hm0 nh), mul_comm]
    exact hstep_good j (nSeq i) m (hn_good i j hji) ((hM_L j).trans hMj_le) hm_lt
  · have hM0_lt_ni : M 0 < nSeq i := (hM_lt_n 0).trans_le (hn_mono.monotone (Nat.zero_le i))
    have hsub := horb m (M 0 - m) (nSeq i - M 0)
    rw [show (M 0 - m) + (nSeq i - M 0) = nSeq i - m by omega,
      show m + (M 0 - m) = M 0 by omega] at hsub
    have hg0 := hstep_good 0 (nSeq i) (M 0) (hn_good i 0 (Nat.zero_le i)) (hM_L 0) hM0_lt_ni
    rw [pow_zero, one_mul] at hg0
    have hsup : G (M 0 - m) (T^[m] ω) ≤ (Finset.range (M 0 + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |G (M 0 - k) (T^[k] ω)|) :=
      (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |G (M 0 - k) (T^[k] ω)|)
        (Finset.mem_range.mpr (by omega)))
    have hle_C0 : G (nSeq i - m) (T^[m] ω) - G (nSeq i) ω ≤ C₀ := by
      have := le_max_right 1 (1 + ((Finset.range (M 0 + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |G (M 0 - k) (T^[k] ω)|)) + (M 0 : ℝ))
      linarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [show δ m = C₀ from ite_eq_right_iff.mpr (fun nh ↦ absurd nh hm0)]
    exact hle_C0.trans (by nlinarith)

end GoodTimesHelpers

section GoodTimesTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- **Gouëzel–Karlsson good-times theorem** for subadditive cocycles: on a finite measure space
`(Ω, μ)` with a `μ`-preserving map `T`, if `F` is an integrable subadditive cocycle whose
normalized expectations `(∫ ω, F n ω ∂μ) / n` (`n ≥ 1`) are bounded below, then for `μ`-almost
every `ω ∈ Ω`, there exist an antitone positive sequence `δ : ℕ → ℝ` converging to `0` and a
strictly increasing sequence `n : ℕ → ℕ` such that
`F (n i - m) (T^[m] ω) - F (n i) ω ≤ -(m : ℝ) * (subadditiveLimit T F μ ω - δ m)` for all
`i : ℕ` and `1 ≤ m < n i`. -/
theorem exists_goodTimes_of_subadditiveCocycle [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {F : ℕ → Ω → ℝ} (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∀ᵐ ω ∂μ, ∃ (δ : ℕ → ℝ) (n : ℕ → ℕ),
      Antitone δ ∧ (∀ m : ℕ, 0 < δ m) ∧ Tendsto δ atTop (𝓝 0) ∧ StrictMono n ∧
      ∀ i : ℕ, ∀ m : ℕ, 1 ≤ m → m < n i →
        F (n i - m) (T^[m] ω) - F (n i) ω ≤
          -(m : ℝ) * (subadditiveLimit T F μ ω - δ m) := by
  classical
  let Fstar : Ω → ℝ := subadditiveLimit T F μ
  have hFstar_int : Integrable Fstar μ := integrable_subadditiveLimit hT hF hbdd
  have hFstar_iter : ∀ (k : ℕ) (ω : Ω), Fstar (T^[k] ω) = Fstar ω := fun k ω ↦ by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (subadditiveLimit_comp_apply T F μ (T^[j] ω)).trans ih
  let G₀ : ℕ → Ω → ℝ := fun n ω ↦ if 1 ≤ n then F n ω - (n : ℝ) * Fstar ω else 0
  have hG₀_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G₀ n) μ := fun n hn ↦ by
    simp only [G₀, hn, ↓reduceIte]; exact (hF.integrable hn).sub (hFstar_int.const_mul (n : ℝ))
  let G : ℕ → Ω → ℝ := fun n ω ↦
    if hn : 1 ≤ n then (hG₀_int hn).aestronglyMeasurable.mk (G₀ n) ω else 0
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦ by
    by_cases hn : 1 ≤ n <;> simp only [G, hn, ↓reduceDIte]
    · exact (hG₀_int hn).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    · exact measurable_const
  have hG0 : ∀ ω, G 0 ω = 0 := fun _ ↦ by simp [G]
  have hGG₀ : ∀ ⦃n : ℕ⦄, 1 ≤ n → G n =ᵐ[μ] G₀ n := fun n hn ↦ by
    filter_upwards [(hG₀_int hn).aestronglyMeasurable.ae_eq_mk] with ω hmk
    simp only [G, hn, ↓reduceDIte, hmk]
  have hG_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G n) μ :=
    fun n hn ↦ (hG₀_int hn).congr (hGG₀ hn).symm
  have hG₀_coc : IsSubadditiveCocycle T G₀ μ := ⟨hG₀_int, fun m n hm hn ↦ by
    filter_upwards [hF.apply_add_ae_le hm hn] with ω hle
    have hmn : 1 ≤ m + n := by omega
    simp only [G₀, hm, hn, hmn, ↓reduceIte, hFstar_iter m ω]; push_cast; linarith⟩
  have hG_coc := hG₀_coc.congr_ae hT.quasiMeasurePreserving fun n hn ↦ (hGG₀ hn).symm
  have horb_ae : ∀ᵐ ω ∂μ, ∀ (j a b : ℕ),
      G (a + b) (T^[j] ω) ≤ G a (T^[j] ω) + G b (T^[j + a] ω) := by
    obtain ⟨Ω₀, hΩ₀_null, _, hΩ₀_orb⟩ := hG_coc.exists_forwardInvariant_ae_orbit_subadditive hT
    filter_upwards [mem_ae_iff.mpr hΩ₀_null] with ω hω j a b
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [hG0]
    · rcases eq_or_ne b 0 with rfl | hb0
      · simp [hG0]
      · exact hΩ₀_orb ω hω j (Nat.one_le_iff_ne_zero.mpr ha0) (Nat.one_le_iff_ne_zero.mpr hb0)
  have hGG₀_orb : ∀ᵐ ω ∂μ, ∀ (j n : ℕ), 1 ≤ n →
      G n (T^[j] ω) = F n (T^[j] ω) - (n : ℝ) * Fstar ω := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun n ↦ ?_
    by_cases hn : 1 ≤ n; swap; · exact Eventually.of_forall fun _ h ↦ (hn h).elim
    filter_upwards [(hT.iterate j).quasiMeasurePreserving.ae_eq_comp (hGG₀ hn)] with ω hω _
    simpa only [Function.comp_apply, G₀, hn, ↓reduceIte, hFstar_iter j ω] using hω
  have hG_lim : Tendsto (fun n : ℕ ↦ (∫ ω, |G n ω| ∂μ) / (n : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_sub_subadditiveLimit hT hF hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [← integral_div]; refine integral_congr_ae ?_
    filter_upwards [hGG₀ hn] with ω hω
    simp only [hω, G₀, hn, ↓reduceIte, Fstar]
    have hdiv_sub : F n ω / (n : ℝ) - subadditiveLimit T F μ ω =
        (F n ω - (n : ℝ) * subadditiveLimit T F μ ω) / (n : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    rw [hdiv_sub, abs_div, abs_of_pos hn_pos]
  obtain ⟨KSeq, hK_ge, hgood_scales_ae⟩ :=
    exists_goodScales_ae hT hG_meas hG0 hG_int hG_lim horb_ae
  have hH_ae : ∀ᵐ ω ∂μ, ∀ r : ℕ,
      Tendsto (fun t : ℕ ↦ blockSupObs G (KSeq r) (T^[t] ω) / (t : ℝ)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun r ↦
      ae_tendsto_comp_iterate_div_zero hT (integrable_blockSupObs hG_meas hG_int (KSeq r))
  filter_upwards [horb_ae, hGG₀_orb, hgood_scales_ae, hH_ae] with ω horb hGF ⟨r₀, hscales⟩ hH
  obtain ⟨δ, nSeq, h1, h2, h3, h4, h5⟩ :=
    exists_goodTimes_of_goodScales hK_ge horb hscales hH
  refine ⟨δ, nSeq, h1, h2, h3, h4, fun i m hm1 hm_lt ↦ ?_⟩
  have hG_bd := h5 i m hm1 hm_lt
  have h_a := hGF m (nSeq i - m) (by omega)
  have h_b := hGF 0 (nSeq i) (by omega)
  simp only [Function.iterate_zero, id_eq] at h_b
  rw [h_a, h_b, Nat.cast_sub hm_lt.le] at hG_bd
  dsimp only [Fstar] at hG_bd; linarith

/-- **Ergodic good-times theorem**: on a probability space `(Ω, μ)` with an ergodic map `T`, for
every integrable bounded-below subadditive cocycle `F` and `μ`-a.e. `ω ∈ Ω`, there exist an
antitone positive sequence `δ_m → 0` and `StrictMono n` such that
`F (n_i - m) (T^[m] ω) - F (n_i) ω ≤ -m * (subadditiveConstant F μ - δ m)` (`1 ≤ m < n_i`). -/
theorem exists_goodTimes_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {F : ℕ → Ω → ℝ} (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∀ᵐ ω ∂μ, ∃ (δ : ℕ → ℝ) (n : ℕ → ℕ),
      Antitone δ ∧ (∀ m : ℕ, 0 < δ m) ∧ Tendsto δ atTop (𝓝 0) ∧ StrictMono n ∧
      ∀ i : ℕ, ∀ m : ℕ, 1 ≤ m → m < n i →
        F (n i - m) (T^[m] ω) - F (n i) ω ≤
          -(m : ℝ) * (subadditiveConstant F μ - δ m) := by
  filter_upwards [exists_goodTimes_of_subadditiveCocycle hT.toMeasurePreserving hF hbdd,
    hT.subadditiveLimit_ae_eq_subadditiveConstant hF hbdd] with ω ⟨δ, n, h1, h2, h3, h4, h5⟩ heq
  exact ⟨δ, n, h1, h2, h3, h4, fun i m hm1 hm2 ↦ by simpa only [heq] using h5 i m hm1 hm2⟩

end GoodTimesTheorem

end MeasureTheory

end
