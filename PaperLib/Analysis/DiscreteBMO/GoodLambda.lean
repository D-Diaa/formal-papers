module

public import PaperLib.Analysis.DiscreteBMO.MaximalLp
public import PaperLib.Analysis.DiscreteBMO.Oscillation

/-!
# Pointwise Sharp-Maximal Domination and Discrete Good-λ Inequality

Pointwise domination `M^# a(m) ≤ 2 M a(m)` between the discrete sharp maximal operator and the
uncentered Hardy–Littlewood maximal operator, consequent `ℓ^p(ℤ)` finiteness of `M^# a` for
`1 < p` and `a ∈ ℓ^p(ℤ)`, and the discrete good-`λ` inequalities for the dyadic maximal
operators `M_d^{(1)}` (`N ≥ 1`) and `M_d^{(0)}` (`N ≥ 0`) against `M^#`.

## Main declarations

* `MeasureTheory.discreteSharpMaximalENorm_le_two_mul_discreteUncenteredMaximalENorm`,
  `MeasureTheory.discreteSharpMaximal_le_two_mul_discreteUncenteredMaximal`,
  `MeasureTheory.tsum_rpow_discreteSharpMaximalENorm_lt_top`,
  `MeasureTheory.memℓp_discreteSharpMaximal`: pointwise domination `M^# ≤ 2 M` and `ℓ^p`
  finiteness of `M^# a` for `1 < p`.
* Discrete good-`λ` inequalities in `ncard`, `encard` (`ℝ≥0∞`), `Measure.count`, and real-valued
  forms:
  `MeasureTheory.ncard_lt_discreteDyadicMaximalPosENorm_and_sharp_le`,
  `MeasureTheory.encard_lt_discreteDyadicMaximalPosENorm_and_sharp_le`,
  `MeasureTheory.count_lt_discreteDyadicMaximalPosENorm_and_sharp_le`,
  `MeasureTheory.ncard_lt_discreteDyadicMaximalENorm_and_sharp_le`,
  `MeasureTheory.encard_lt_discreteDyadicMaximalENorm_and_sharp_le`,
  `MeasureTheory.count_lt_discreteDyadicMaximalENorm_and_sharp_le` (and real-valued variants).
-/

public section

open Finset Filter Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Pointwise Domination `M^# ≤ 2 M` and `ℓ^p` Finiteness -/

/-- Pointwise domination of the discrete sharp maximal operator by twice the uncentered maximal
operator: `M^# a(m) ≤ 2 M a(m)` in `ℝ≥0∞`. -/
theorem discreteSharpMaximalENorm_le_two_mul_discreteUncenteredMaximalENorm
    (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm a m ≤ 2 * discreteUncenteredMaximalENorm a m := by
  refine discreteSharpMaximalENorm_le fun J hJ hm ↦ ?_
  have hosc : discreteMeanOsc a J ≤ 2 * discreteFracAvg 0 a J := by
    simpa only [sub_zero, discreteFracAvg_zero_alpha a hJ.nonempty] using
      discreteMeanOsc_le_two_mul_sub a hJ.nonempty 0
  calc
    ENNReal.ofReal (discreteMeanOsc a J)
      ≤ ENNReal.ofReal (2 * discreteFracAvg 0 a J) := ENNReal.ofReal_le_ofReal hosc
    _ = 2 * ENNReal.ofReal (discreteFracAvg 0 a J) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * discreteUncenteredMaximalENorm a m :=
        mul_le_mul' le_rfl (ofReal_discreteFracAvg_le_discreteUncenteredMaximalENorm hJ hm)

/-- Real-valued pointwise domination `M^# a(m) ≤ 2 M a(m)` whenever `M a(m) < ⊤`. -/
theorem discreteSharpMaximal_le_two_mul_discreteUncenteredMaximal {a : ℤ → ℝ} {m : ℤ}
    (ha : discreteUncenteredMaximalENorm a m < ⊤) :
    discreteSharpMaximal a m ≤ 2 * discreteUncenteredMaximal a m := by
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) ha).ne
    (discreteSharpMaximalENorm_le_two_mul_discreteUncenteredMaximalENorm a m)
  simpa [discreteSharpMaximal_def, discreteUncenteredMaximal_def, ENNReal.toReal_mul] using h

private lemma tsum_rpow_ofReal_abs_lt_top_of_memℓp {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : ∑' k : ℤ, ENNReal.ofReal |a k| ^ p < ⊤ := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hs : Summable fun k : ℤ ↦ |a k| ^ p := by
    simpa only [Real.norm_eq_abs, htoReal] using ha.summable (by rw [htoReal]; exact hp)
  have htsum :
      (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) = ENNReal.ofReal (∑' k : ℤ, |a k| ^ p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    exact tsum_congr fun k ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le
  rw [htsum]
  exact ENNReal.ofReal_lt_top

private lemma tsum_rpow_lt_top_of_lp_bound {F : (ℤ → ℝ) → ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hbound : ∃ C > 0, ∀ a : ℤ → ℝ, (∑' m : ℤ, F a m ^ p) ^ (1 / p) ≤
      ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p))
    {a : ℤ → ℝ} (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, F a m ^ p < ⊤ := by
  obtain ⟨_, _, hC⟩ := hbound
  have ha_top := tsum_rpow_ofReal_abs_lt_top_of_memℓp hp ha
  have hrpow := (hC a).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ha_top.ne))
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hrpow
  exact lt_irrefl ⊤ hrpow

private lemma bdd_abs_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : ∃ B : ℝ, ∀ k : ℤ, |a k| ≤ B := by
  obtain ⟨B, hB⟩ := (ha.of_exponent_ge le_top).bddAbove
  refine ⟨B, fun k ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hB ⟨k, rfl⟩

private lemma discreteUncenteredMaximalENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteUncenteredMaximalENorm a m < ⊤ := by
  obtain ⟨B, hB⟩ := bdd_abs_of_memℓp ha
  exact (discreteUncenteredMaximalENorm_le_of_bdd hB m).trans_lt ENNReal.ofReal_lt_top

private lemma discreteDyadicMaximalENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteDyadicMaximalENorm a m < ⊤ :=
  (discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm a m).trans_lt
    (discreteUncenteredMaximalENorm_lt_top_of_memℓp ha m)

private lemma discreteDyadicMaximalPosENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteDyadicMaximalPosENorm a m < ⊤ :=
  (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m).trans_lt
    (discreteDyadicMaximalENorm_lt_top_of_memℓp ha m)

private lemma discreteSharpMaximalENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteSharpMaximalENorm a m < ⊤ :=
  (discreteSharpMaximalENorm_le_two_mul_discreteUncenteredMaximalENorm a m).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (discreteUncenteredMaximalENorm_lt_top_of_memℓp ha m))

/-- Finiteness of `∑' m, (M^# a m) ^ p` whenever `1 < p` and `a ∈ ℓ^p(ℤ)`. -/
theorem tsum_rpow_discreteSharpMaximalENorm_lt_top {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hM : ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p < ⊤ :=
    tsum_rpow_lt_top_of_lp_bound hp0 (discreteUncenteredMaximal_lp_bound hp) ha
  have hle : ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ p) * ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_le_rpow
      (discreteSharpMaximalENorm_le_two_mul_discreteUncenteredMaximalENorm a m) hp0.le
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)

/-- Membership of `discreteSharpMaximal a` in `ℓ^p(ℤ)` whenever `1 < p` and `a ∈ ℓ^p(ℤ)`. -/
theorem memℓp_discreteSharpMaximal {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    Memℓp (discreteSharpMaximal a) (ENNReal.ofReal p) :=
  ((memℓp_discreteUncenteredMaximal hp ha).const_mul 2).mono fun m ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (discreteSharpMaximal_nonneg a m)]
    exact discreteSharpMaximal_le_two_mul_discreteUncenteredMaximal
      (discreteUncenteredMaximalENorm_lt_top_of_memℓp ha m)

/-! ### 2. Discrete Good-λ Inequality -/

private lemma good_lambda_cube {Nmin : ℕ} {M : (ℤ → ℝ) → ℤ → ℝ≥0∞} {a : ℤ → ℝ}
    {γ lam : ℝ} {q : ℕ × ℤ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hqcz : q ∈ discreteCZIntervals Nmin a 0 lam)
    (hfrom : ∀ m, ENNReal.ofReal (2 * lam) < M a m → ∃ N, Nmin ≤ N ∧ ∃ j,
      m ∈ discreteDyadicInterval N j ∧ 2 * lam < discreteFracAvg 0 a (discreteDyadicInterval N j))
    (hto : ∀ b N j m, Nmin ≤ N → m ∈ discreteDyadicInterval N j →
      ENNReal.ofReal (discreteFracAvg 0 b (discreteDyadicInterval N j)) ≤ M b m)
    (hweak : ∀ b : ℤ → ℝ,
      ENNReal.ofReal lam * Measure.count {m : ℤ | ENNReal.ofReal lam < M b m} ≤
        ∑' k : ℤ, ENNReal.ofReal |b k|)
    [DecidablePred fun n ↦ ENNReal.ofReal (2 * lam) < M a n ∧
      discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)] :
    (((discreteDyadicInterval q.1 q.2).filter fun n ↦
        ENNReal.ofReal (2 * lam) < M a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)).card : ℝ) ≤
      2 * γ * ((discreteDyadicInterval q.1 q.2).card : ℝ) := by
  let Iq := discreteDyadicInterval q.1 q.2
  let Sq := Iq.filter fun n ↦ ENNReal.ofReal (2 * lam) < M a n ∧
    discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)
  change (Sq.card : ℝ) ≤ 2 * γ * (Iq.card : ℝ)
  by_cases hSne : Sq.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hSne
    have hm₀' := Finset.mem_filter.mp hm₀
    have hm₀Iq : m₀ ∈ Iq := hm₀'.1
    have hm₀_sharp : discreteSharpMaximalENorm a m₀ ≤ ENNReal.ofReal (γ * lam) := hm₀'.2.2
    let Itilde := discreteDyadicInterval (q.1 + 1) (discreteDyadicParentIndex q.2)
    have hIq_sub : Iq ⊆ Itilde := discreteDyadicInterval_subset_parent q.1 q.2
    have hm₀_Itilde : m₀ ∈ Itilde := hIq_sub hm₀Iq
    have hItilde_int : IsDiscreteInterval Itilde :=
      isDiscreteInterval_discreteDyadicInterval (q.1 + 1) (discreteDyadicParentIndex q.2)
    have hItilde_ne : Itilde.Nonempty := hItilde_int.nonempty
    have hItilde_card : (Itilde.card : ℝ) = 2 * (Iq.card : ℝ) := by
      simp only [Itilde, Iq, card_discreteDyadicInterval, pow_succ']
      push_cast
      ring
    have hparent_avg : discreteFracAvg 0 a Itilde ≤ lam :=
      parent_discreteFracAvg_le_of_mem_discreteCZIntervals hqcz (Nat.lt_succ_self q.1) hIq_sub
    have havg_bound : |discreteIntervalAvg a Itilde| ≤ lam := by
      have h1 : |discreteIntervalAvg a Itilde| ≤ discreteIntervalAvg (fun k ↦ |a k|) Itilde :=
        abs_discreteIntervalAvg_le a Itilde
      have h2 : discreteIntervalAvg (fun k ↦ |a k|) Itilde = discreteFracAvg 0 a Itilde := by
        rw [discreteIntervalAvg_of_nonempty _ hItilde_ne, discreteFracAvg_zero_alpha a hItilde_ne]
      exact (h1.trans_eq h2).trans hparent_avg
    have hosc_Itilde : discreteMeanOsc a Itilde ≤ γ * lam := by
      have hle := (discreteMeanOsc_le_discreteSharpMaximalENorm hItilde_int hm₀_Itilde).trans
        hm₀_sharp
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ.le hlam.le)).mp hle
    have hsum_Iq : ∑ k ∈ Iq, |a k - discreteIntervalAvg a Itilde| ≤
        2 * γ * lam * (Iq.card : ℝ) := by
      have hsub_sum : ∑ k ∈ Iq, |a k - discreteIntervalAvg a Itilde| ≤
          ∑ k ∈ Itilde, |a k - discreteIntervalAvg a Itilde| :=
        Finset.sum_le_sum_of_subset_of_nonneg hIq_sub fun _ _ _ ↦ abs_nonneg _
      have hcard_pos : (0 : ℝ) < (Itilde.card : ℝ) := Nat.cast_pos.mpr hItilde_ne.card_pos
      have hosc_sum : ∑ k ∈ Itilde, |a k - discreteIntervalAvg a Itilde| =
          (Itilde.card : ℝ) * discreteMeanOsc a Itilde := by
        rw [discreteMeanOsc_of_nonempty a hItilde_ne, mul_div_cancel₀ _ hcard_pos.ne']
      calc
        ∑ k ∈ Iq, |a k - discreteIntervalAvg a Itilde|
          ≤ (Itilde.card : ℝ) * discreteMeanOsc a Itilde := hsub_sum.trans_eq hosc_sum
        _ ≤ (2 * (Iq.card : ℝ)) * (γ * lam) := by
            rw [hItilde_card]
            exact mul_le_mul_of_nonneg_left hosc_Itilde (by positivity)
        _ = 2 * γ * lam * (Iq.card : ℝ) := by ring
    let b : ℤ → ℝ := fun k ↦ if k ∈ Iq then a k - discreteIntervalAvg a Itilde else 0
    have hSq_sub : (Sq : Set ℤ) ⊆ {n : ℤ | ENNReal.ofReal lam < M b n} := by
      intro n hnS
      have hnS' := Finset.mem_filter.mp hnS
      have hnIq : n ∈ Iq := hnS'.1
      obtain ⟨N', hN', j', hnJ, hltJ⟩ := hfrom n hnS'.2.1
      let J := discreteDyadicInterval N' j'
      have hJ_sub : J ⊆ Iq := by
        rcases discreteDyadicInterval_nested_or_disjoint N' q.1 j' q.2 with h1 | h2 | hdisj
        · exact h1
        · have hcard : (Iq.card : ℕ) ≤ J.card := Finset.card_le_card h2
          simp only [Iq, J, card_discreteDyadicInterval] at hcard
          have hle : q.1 ≤ N' := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hj : q.2 = j' := by
              rw [← mem_discreteDyadicInterval_iff_index_eq.mp hnIq,
                ← mem_discreteDyadicInterval_iff_index_eq.mp hnJ, heq]
            simp only [J, Iq, heq, hj]
            exact subset_rfl
          · have hle_lam := parent_discreteFracAvg_le_of_mem_discreteCZIntervals hqcz hlt h2
            exact absurd (hltJ.trans_le hle_lam) (by linarith)
        · exact absurd hnIq (Finset.disjoint_left.mp hdisj hnJ)
      have hJ_ne : J.Nonempty := discreteDyadicInterval_nonempty N' j'
      have hJ_card_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ_ne.card_pos
      have havg_a_le : discreteFracAvg 0 a J ≤ discreteFracAvg 0 b J + lam := by
        rw [discreteFracAvg_zero_alpha a hJ_ne, discreteFracAvg_zero_alpha b hJ_ne]
        have hsum_a : ∑ k ∈ J, |a k| ≤ ∑ k ∈ J, (|b k| + lam) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkIq : k ∈ Iq := hJ_sub hk
          have hbk : b k = a k - discreteIntervalAvg a Itilde := by simp [b, hkIq]
          have htri : |a k| ≤ |b k| + |discreteIntervalAvg a Itilde| := by
            have hsplit : a k = b k + discreteIntervalAvg a Itilde := by rw [hbk]; ring
            calc
              |a k| = |b k + discreteIntervalAvg a Itilde| := by rw [hsplit]
              _ ≤ |b k| + |discreteIntervalAvg a Itilde| := abs_add_le _ _
          exact htri.trans (add_le_add le_rfl havg_bound)
        calc
          (∑ k ∈ J, |a k|) / (J.card : ℝ)
            ≤ (∑ k ∈ J, (|b k| + lam)) / (J.card : ℝ) :=
              div_le_div_of_nonneg_right hsum_a hJ_card_pos.le
          _ = (∑ k ∈ J, |b k|) / (J.card : ℝ) + lam := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
                mul_div_cancel_left₀ _ hJ_card_pos.ne']
      have hlt_b : lam < discreteFracAvg 0 b J := by linarith
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).mpr hlt_b).trans_le
        (hto b N' j' n hN' hnJ)
    have htsum_b : ∑' k : ℤ, ENNReal.ofReal |b k| =
        ENNReal.ofReal (∑ k ∈ Iq, |a k - discreteIntervalAvg a Itilde|) := by
      rw [tsum_eq_sum (s := Iq) fun k hk ↦ by simp [b, hk],
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [b, hk]
    have hweak_Sq : ENNReal.ofReal (lam * (Sq.card : ℝ)) ≤
        ENNReal.ofReal (2 * γ * lam * (Iq.card : ℝ)) := by
      calc
        ENNReal.ofReal (lam * (Sq.card : ℝ))
          = ENNReal.ofReal lam * Measure.count (Sq : Set ℤ) := by
            rw [ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_natCast, Measure.count_apply_finset]
        _ ≤ ENNReal.ofReal lam * Measure.count {n : ℤ | ENNReal.ofReal lam < M b n} :=
            mul_le_mul' le_rfl (measure_mono hSq_sub)
        _ ≤ ∑' k : ℤ, ENNReal.ofReal |b k| := hweak b
        _ = ENNReal.ofReal (∑ k ∈ Iq, |a k - discreteIntervalAvg a Itilde|) := htsum_b
        _ ≤ ENNReal.ofReal (2 * γ * lam * (Iq.card : ℝ)) := ENNReal.ofReal_le_ofReal hsum_Iq
    have hreal_Sq : lam * (Sq.card : ℝ) ≤ lam * (2 * γ * (Iq.card : ℝ)) := by
      have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hweak_Sq
      linarith
    exact le_of_mul_le_mul_left hreal_Sq hlam
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hγ.le) (Nat.cast_nonneg _)

private lemma good_lambda_core {Nmin : ℕ} {M : (ℤ → ℝ) → ℤ → ℝ≥0∞} {a : ℤ → ℝ}
    {p₀ γ lam : ℝ} (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀))
    (hγ : 0 < γ) (hlam : 0 < lam)
    (hdecomp : {m : ℤ | ENNReal.ofReal lam < M a m} =
      ⋃ q ∈ discreteCZIntervals Nmin a 0 lam, (discreteDyadicInterval q.1 q.2 : Set ℤ))
    (hfrom : ∀ m, ENNReal.ofReal (2 * lam) < M a m → ∃ N, Nmin ≤ N ∧ ∃ j,
      m ∈ discreteDyadicInterval N j ∧ 2 * lam < discreteFracAvg 0 a (discreteDyadicInterval N j))
    (hto : ∀ b N j m, Nmin ≤ N → m ∈ discreteDyadicInterval N j →
      ENNReal.ofReal (discreteFracAvg 0 b (discreteDyadicInterval N j)) ≤ M b m)
    (hweak : ∀ b : ℤ → ℝ,
      ENNReal.ofReal lam * Measure.count {m : ℤ | ENNReal.ofReal lam < M b m} ≤
        ∑' k : ℤ, ENNReal.ofReal |b k|) :
    {n : ℤ | ENNReal.ofReal lam < M a n}.Finite ∧
      {n : ℤ | ENNReal.ofReal (2 * lam) < M a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.Finite ∧
      ({n : ℤ | ENNReal.ofReal (2 * lam) < M a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.ncard : ℝ) ≤
        2 * γ * ({n : ℤ | ENNReal.ofReal lam < M a n}.ncard : ℝ) := by
  classical
  have hp₀_pos : (0 : ℝ) < 1 / p₀ := one_div_pos.mpr (zero_lt_one.trans_le hp₀)
  have hFfin : (discreteCZIntervals Nmin a 0 lam).Finite :=
    finite_discreteCZIntervals Nmin hp₀ hp₀_pos.le ha hlam
  let C : Finset (ℕ × ℤ) := hFfin.toFinset
  let E : Set ℤ := {n : ℤ | ENNReal.ofReal lam < M a n}
  let G : Set ℤ := {n : ℤ | ENNReal.ofReal (2 * lam) < M a n ∧
    discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}
  have hE_eq : E = ((C.biUnion fun q ↦ discreteDyadicInterval q.1 q.2 : Finset ℤ) : Set ℤ) := by
    rw [show E = {n : ℤ | ENNReal.ofReal lam < M a n} from rfl, hdecomp]
    ext n
    simp [C]
  have hE_fin : E.Finite := hE_eq ▸ Finset.finite_toSet _
  have hGE : G ⊆ E := fun n hn ↦
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hn.1)
  have hG_fin : G.Finite := hE_fin.subset hGE
  let S : (ℕ × ℤ) → Finset ℤ := fun q ↦ (discreteDyadicInterval q.1 q.2).filter
    fun n ↦ ENNReal.ofReal (2 * lam) < M a n ∧
      discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)
  have hG_eq : G = ((C.biUnion S : Finset ℤ) : Set ℤ) := by
    ext n
    simp only [G, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, S, Finset.mem_filter]
    constructor
    · rintro ⟨hnM, hnS⟩
      have hnE : n ∈ E := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hnM
      rw [hE_eq, Finset.mem_coe, Finset.mem_biUnion] at hnE
      obtain ⟨q, hqC, hnq⟩ := hnE
      exact ⟨q, hqC, hnq, hnM, hnS⟩
    · rintro ⟨_, _, _, hnM, hnS⟩
      exact ⟨hnM, hnS⟩
  have hpw : (C : Set (ℕ × ℤ)).PairwiseDisjoint fun q ↦ discreteDyadicInterval q.1 q.2 :=
    (pairwiseDisjoint_discreteCZIntervals Nmin a 0 lam).subset
      (fun q hq ↦ hFfin.mem_toFinset.mp hq)
  have hpwS : (C : Set (ℕ × ℤ)).PairwiseDisjoint S := fun q₁ hq₁ q₂ hq₂ hne ↦
    (hpw hq₁ hq₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  refine ⟨hE_fin, hG_fin, ?_⟩
  change (G.ncard : ℝ) ≤ 2 * γ * (E.ncard : ℝ)
  rw [hG_eq, hE_eq, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_biUnion hpwS, Finset.card_biUnion hpw, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun q hqC ↦
    good_lambda_cube hγ hlam (hFfin.mem_toFinset.mp hqC) hfrom hto hweak

private lemma encard_le_ofReal_mul_encard_of_ncard {S T : Set ℤ} (hS : S.Finite) (hT : T.Finite)
    {c : ℝ} (hc : 0 ≤ c) (h : (S.ncard : ℝ) ≤ c * (T.ncard : ℝ)) :
    (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal c * (T.encard : ℝ≥0∞) := by
  have hof : ENNReal.ofReal (S.ncard : ℝ) ≤ ENNReal.ofReal (c * (T.ncard : ℝ)) :=
    ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast] at hof
  simpa only [← ENat.toENNReal_coe, hS.cast_ncard_eq, hT.cast_ncard_eq] using hof

private lemma count_le_of_encard_le {S T : Set ℤ} {c : ℝ≥0∞}
    (h : (S.encard : ℝ≥0∞) ≤ c * (T.encard : ℝ≥0∞)) :
    Measure.count S ≤ c * Measure.count T := by
  rw [Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  exact h

private lemma good_lambda_pos_core {a : ℤ → ℝ} {p₀ γ lam : ℝ} (hp₀ : 1 ≤ p₀)
    (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    {n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a n}.Finite ∧
      {n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalPosENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.Finite ∧
      ({n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalPosENorm a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.ncard : ℝ) ≤
        2 * γ * ({n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a n}.ncard : ℝ) :=
  good_lambda_core (Nmin := 1) (M := discreteDyadicMaximalPosENorm) hp₀ ha hγ hlam
    (setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion hp₀ ha hlam)
    (fun m hm ↦ by
      obtain ⟨N, hN⟩ := (ofReal_lt_discreteDyadicMaximalPosENorm_iff (by linarith)).mp hm
      exact ⟨N + 1, Nat.succ_pos N, discreteDyadicIndex (N + 1) m,
        mem_discreteDyadicInterval_self (N + 1) m, hN⟩)
    (fun b _ _ _ hN hm ↦ ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm b hN hm)
    (fun b ↦ discreteDyadicMaximalPos_weak_one_one b hlam)

private lemma good_lambda_full_core {a : ℤ → ℝ} {p₀ γ lam : ℝ} (hp₀ : 1 ≤ p₀)
    (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    {n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a n}.Finite ∧
      {n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.Finite ∧
      ({n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalENorm a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.ncard : ℝ) ≤
        2 * γ * ({n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a n}.ncard : ℝ) :=
  good_lambda_core (Nmin := 0) (M := discreteDyadicMaximalENorm) hp₀ ha hγ hlam
    (setOf_lt_discreteDyadicMaximalENorm_eq_biUnion hp₀ ha hlam)
    (fun m hm ↦ by
      obtain ⟨N, hN⟩ := (ofReal_lt_discreteDyadicMaximalENorm_iff (by linarith)).mp hm
      exact ⟨N, Nat.zero_le N, discreteDyadicIndex N m, mem_discreteDyadicInterval_self N m, hN⟩)
    (fun b N _ _ _ hm ↦ ofReal_discreteFracAvg_le_discreteDyadicMaximalENorm b N hm)
    (fun b ↦ discreteDyadicMaximal_weak_one_one b hlam)

/-- Discrete good-`λ` inequality (`ncard` in `ℝ`) for the positive-scale dyadic maximal operator
`M_d^{(1)}`. -/
theorem ncard_lt_discreteDyadicMaximalPosENorm_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    ({n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalPosENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.ncard : ℝ) ≤
      2 * γ * ({n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a n}.ncard : ℝ) :=
  (good_lambda_pos_core hp₀ ha hγ hlam).2.2

/-- Discrete good-`λ` inequality (`encard` in `ℝ≥0∞`) for the positive-scale dyadic maximal
operator `M_d^{(1)}`. -/
theorem encard_lt_discreteDyadicMaximalPosENorm_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    ({n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalPosENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * γ) *
        ({n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a n}.encard : ℝ≥0∞) := by
  have h := good_lambda_pos_core hp₀ ha hγ hlam
  exact encard_le_ofReal_mul_encard_of_ncard h.2.1 h.1 (by positivity) h.2.2

/-- Discrete good-`λ` inequality (`Measure.count`) for the positive-scale dyadic maximal operator
`M_d^{(1)}`. -/
theorem count_lt_discreteDyadicMaximalPosENorm_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    Measure.count {n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalPosENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)} ≤
      ENNReal.ofReal (2 * γ) *
        Measure.count {n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a n} :=
  count_le_of_encard_le (encard_lt_discreteDyadicMaximalPosENorm_and_sharp_le hp₀ ha hγ hlam)

/-- Discrete good-`λ` inequality (`ncard` in `ℝ`) for the full dyadic maximal operator
`M_d^{(0)}`. -/
theorem ncard_lt_discreteDyadicMaximalENorm_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    ({n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.ncard : ℝ) ≤
      2 * γ * ({n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a n}.ncard : ℝ) :=
  (good_lambda_full_core hp₀ ha hγ hlam).2.2

/-- Discrete good-`λ` inequality (`encard` in `ℝ≥0∞`) for the full dyadic maximal operator
`M_d^{(0)}`. -/
theorem encard_lt_discreteDyadicMaximalENorm_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    ({n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * γ) *
        ({n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a n}.encard : ℝ≥0∞) := by
  have h := good_lambda_full_core hp₀ ha hγ hlam
  exact encard_le_ofReal_mul_encard_of_ncard h.2.1 h.1 (by positivity) h.2.2

/-- Discrete good-`λ` inequality (`Measure.count`) for the full dyadic maximal operator
`M_d^{(0)}`. -/
theorem count_lt_discreteDyadicMaximalENorm_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    Measure.count {n : ℤ | ENNReal.ofReal (2 * lam) < discreteDyadicMaximalENorm a n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)} ≤
      ENNReal.ofReal (2 * γ) *
        Measure.count {n : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a n} :=
  count_le_of_encard_le (encard_lt_discreteDyadicMaximalENorm_and_sharp_le hp₀ ha hγ hlam)

private lemma set_toReal_congr {a : ℤ → ℝ} {F : ℤ → ℝ≥0∞}
    (hF : ∀ m, F m < ⊤) (hS : ∀ m, discreteSharpMaximalENorm a m < ⊤)
    (γ lam : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) :
    {n : ℤ | 2 * lam < (F n).toReal ∧ discreteSharpMaximal a n ≤ γ * lam} =
      {n : ℤ | ENNReal.ofReal (2 * lam) < F n ∧
        discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)} ∧
    {n : ℤ | lam < (F n).toReal} = {n : ℤ | ENNReal.ofReal lam < F n} := by
  constructor <;> ext n
  · simp only [Set.mem_ofPred_eq, discreteSharpMaximal_def]
    rw [← ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hF n).ne,
      ← ENNReal.le_ofReal_iff_toReal_le (hS n).ne (by positivity)]
  · simp only [Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_lt_iff_lt_toReal hlam (hF n).ne]

/-- Real-valued discrete good-`λ` inequality (`ncard` in `ℝ`) for `discreteDyadicMaximalPos`. -/
theorem ncard_lt_discreteDyadicMaximalPos_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    ({n : ℤ | 2 * lam < discreteDyadicMaximalPos a n ∧
        discreteSharpMaximal a n ≤ γ * lam}.ncard : ℝ) ≤
      2 * γ * ({n : ℤ | lam < discreteDyadicMaximalPos a n}.ncard : ℝ) := by
  obtain ⟨h1, h2⟩ := set_toReal_congr (discreteDyadicMaximalPosENorm_lt_top_of_memℓp ha)
    (discreteSharpMaximalENorm_lt_top_of_memℓp ha) γ lam hγ.le hlam.le
  simp only [discreteDyadicMaximalPos_def]
  rw [h1, h2]
  exact ncard_lt_discreteDyadicMaximalPosENorm_and_sharp_le hp₀ ha hγ hlam

/-- Real-valued discrete good-`λ` inequality (`Measure.count`) for `discreteDyadicMaximalPos`. -/
theorem count_lt_discreteDyadicMaximalPos_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    Measure.count {n : ℤ | 2 * lam < discreteDyadicMaximalPos a n ∧
        discreteSharpMaximal a n ≤ γ * lam} ≤
      ENNReal.ofReal (2 * γ) * Measure.count {n : ℤ | lam < discreteDyadicMaximalPos a n} := by
  obtain ⟨h1, h2⟩ := set_toReal_congr (discreteDyadicMaximalPosENorm_lt_top_of_memℓp ha)
    (discreteSharpMaximalENorm_lt_top_of_memℓp ha) γ lam hγ.le hlam.le
  simp only [discreteDyadicMaximalPos_def]
  rw [h1, h2]
  exact count_lt_discreteDyadicMaximalPosENorm_and_sharp_le hp₀ ha hγ hlam

/-- Real-valued discrete good-`λ` inequality (`ncard` in `ℝ`) for `discreteDyadicMaximal`. -/
theorem ncard_lt_discreteDyadicMaximal_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    ({n : ℤ | 2 * lam < discreteDyadicMaximal a n ∧
        discreteSharpMaximal a n ≤ γ * lam}.ncard : ℝ) ≤
      2 * γ * ({n : ℤ | lam < discreteDyadicMaximal a n}.ncard : ℝ) := by
  obtain ⟨h1, h2⟩ := set_toReal_congr (discreteDyadicMaximalENorm_lt_top_of_memℓp ha)
    (discreteSharpMaximalENorm_lt_top_of_memℓp ha) γ lam hγ.le hlam.le
  simp only [discreteDyadicMaximal_def]
  rw [h1, h2]
  exact ncard_lt_discreteDyadicMaximalENorm_and_sharp_le hp₀ ha hγ hlam

/-- Real-valued discrete good-`λ` inequality (`Measure.count`) for `discreteDyadicMaximal`. -/
theorem count_lt_discreteDyadicMaximal_and_sharp_le {a : ℤ → ℝ} {p₀ γ lam : ℝ}
    (hp₀ : 1 ≤ p₀) (ha : Memℓp a (ENNReal.ofReal p₀)) (hγ : 0 < γ) (hlam : 0 < lam) :
    Measure.count {n : ℤ | 2 * lam < discreteDyadicMaximal a n ∧
        discreteSharpMaximal a n ≤ γ * lam} ≤
      ENNReal.ofReal (2 * γ) * Measure.count {n : ℤ | lam < discreteDyadicMaximal a n} := by
  obtain ⟨h1, h2⟩ := set_toReal_congr (discreteDyadicMaximalENorm_lt_top_of_memℓp ha)
    (discreteSharpMaximalENorm_lt_top_of_memℓp ha) γ lam hγ.le hlam.le
  simp only [discreteDyadicMaximal_def]
  rw [h1, h2]
  exact count_lt_discreteDyadicMaximalENorm_and_sharp_le hp₀ ha hγ hlam

end MeasureTheory
