module

public import PaperLib.Probability.ExtremeValue.LatticeLimits.Basic

import PaperLib.Probability.BorelCantelli.AdjacentDiff
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Convergence in Probability of Discrete Block Maxima and Galambos Borel–Cantelli Laws

This module builds on `PaperLib.Probability.ExtremeValue.LatticeLimits.Basic` to prove:

1. **Relative convergence in probability for discrete lattice maxima**
   (`\label{thm:evt-lattice-prob-limit}`):
   - Under `HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi` and quantile equivalence
     `f^←(e^{-y}/k) / (a k * y + b k) → 1`, we prove `b k → +∞`, `a k / b k → 0`,
     `b (k + 1) / b k → 1`, and relative convergence in probability
     `P.real {ω | |blockMax Y k ω / b k - 1| > ε} → 0` for any independent sequence `Y` with law
     `μ` (`tendsto_measureReal_abs_blockMax_div_sub_one`) as well as on finite product spaces
     `Measure.pi` (`tendsto_measureReal_pi_abs_sup_div_sub_one`).
2. **Galambos Borel–Cantelli block-maxima laws (Theorems 4.4.1 & 4.3.3)**:
   - Deterministic infinitely-often exceedance equivalence `setOf_forall_exists_lt_blockMax_eq`.
   - Galambos Theorem 4.4.1 zero–one law (`measure_frequently_lt_blockMax_eq_zero_iff`,
     `measure_frequently_lt_blockMax_eq_one_iff`) and eventual upper bound
     `ae_eventually_blockMax_le_of_summable`.
   - Galambos lower exceedance criteria: direct CDF-power summability
     (`ae_eventually_lt_blockMax_of_summable_cdf_pow`), exponential survival summability
     (`ae_eventually_lt_blockMax_of_summable_exp`), and Galambos's sharp weighted-exponential
     Theorem 4.3.3 (`ae_eventually_lt_blockMax_of_summable_mul_exp`) via backward Barndorff-Nielsen
     telescoping.

## Main declarations

* `ProbabilityTheory.tendsto_measureReal_abs_blockMax_div_sub_one`,
  `ProbabilityTheory.tendsto_measureReal_pi_abs_sup_div_sub_one`.
* `ProbabilityTheory.setOf_forall_exists_lt_blockMax_eq`,
  `ProbabilityTheory.measure_frequently_lt_blockMax_eq_zero_iff`,
  `ProbabilityTheory.measure_frequently_lt_blockMax_eq_one_iff`,
  `ProbabilityTheory.ae_eventually_blockMax_le_of_summable`,
  `ProbabilityTheory.ae_eventually_lt_blockMax_of_summable_cdf_pow`,
  `ProbabilityTheory.ae_eventually_lt_blockMax_of_summable_exp`,
  `ProbabilityTheory.ae_eventually_lt_blockMax_of_summable_mul_exp`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Relative Convergence in Probability of Discrete Block Maxima -/

section ConvergenceInProbability

private lemma pos_of_strictAntiOn_Ici_tendsto_zero' {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Ici 0)) (htend0 : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 < f t := by
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have hlt : f (t + 1) < f t := hanti ht ht1 (lt_add_one t)
  have hge0 : 0 ≤ f (t + 1) := le_of_tendsto htend0
    ((eventually_ge_atTop (t + 1)).mono fun s hs ↦ hanti.antitoneOn ht1 (ht1.trans hs) hs)
  linarith

private lemma apply_genInvDecreasing_of_lt_apply_one' {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) {y : ℝ} (hy0 : 0 < y) (hy1 : y < f 1) :
    f (genInvDecreasing f y) = y :=
  apply_genInvDecreasing_of_lt (hcont.mono Ioi_subset_Ici_self)
    (hanti.antitoneOn.mono Ioi_subset_Ici_self) htend0 zero_lt_one hy0 hy1

private lemma tendsto_genInvDecreasing_nhdsGT_zero' {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (genInvDecreasing f) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  let X : ℝ := max M 1
  have hX_pos : 0 < X := zero_lt_one.trans_le (le_max_right M 1)
  have hfX_pos : 0 < f X := pos_of_strictAntiOn_Ici_tendsto_zero' hanti htend0 hX_pos.le
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (f X), Iio_mem_nhds hfX_pos, fun y ⟨hy_lt, hy_pos⟩ ↦ ?_⟩
  exact (le_max_left M 1).trans
    (lt_genInvDecreasing_of_lt (hcont.mono Ioi_subset_Ici_self)
      (hanti.antitoneOn.mono Ioi_subset_Ici_self) htend0 hX_pos hy_pos hy_lt).le

private lemma genInvDecreasing_mul_sub_le_of_limsup_lt_one {f : ℝ → ℝ} {r_hi : ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) (hr_hi : r_hi < 1)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)))
    (hls : limsup (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop ≤ r_hi)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ m : ℕ, ∀ᶠ u : ℝ in 𝓝[>] 0,
      genInvDecreasing f (c * u) ≤ genInvDecreasing f u + ((m : ℝ) + 1) := by
  let ρ : ℝ := max ((r_hi + 1) / 2) (1 / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (by linarith) (by norm_num)
  have hr_lt_ρ : r_hi < ρ := (by linarith : r_hi < (r_hi + 1) / 2).trans_le (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (hls.trans_lt hr_lt_ρ) hbdd)
  have hstep : ∀ n ≥ N₀, ∀ m : ℕ, f ((n + m : ℕ) : ℝ) ≤ ρ ^ m * f (n : ℝ) := by
    intro n hn m
    induction m with
    | zero => simp
    | succ m ih =>
      have hnm_pos : 0 < f ((n + m : ℕ) : ℝ) :=
        pos_of_strictAntiOn_Ici_tendsto_zero' hanti htend0 (Nat.cast_nonneg _)
      have h1 : f ((n + m + 1 : ℕ) : ℝ) ≤ ρ * f ((n + m : ℕ) : ℝ) :=
        ((div_lt_iff₀ hnm_pos).mp (hN₀ (n + m) (Nat.le_add_right_of_le hn))).le
      calc f ((n + (m + 1) : ℕ) : ℝ)
          = f ((n + m + 1 : ℕ) : ℝ) := by rw [Nat.add_assoc]
        _ ≤ ρ * f ((n + m : ℕ) : ℝ) := h1
        _ ≤ ρ * (ρ ^ m * f (n : ℝ)) := mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ρ ^ (m + 1) * f (n : ℝ) := by rw [pow_succ']; ring
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc0 hρ1
  refine ⟨m, ?_⟩
  have hf1_pos : 0 < f 1 := pos_of_strictAntiOn_Ici_tendsto_zero' hanti htend0 zero_le_one
  have ht_top := tendsto_genInvDecreasing_nhdsGT_zero' hcont hanti htend0
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hf1_pos),
    ht_top.eventually_ge_atTop ((N₀ : ℝ) + 1)] with u hu0 hu1 htu
  have hfu : f (genInvDecreasing f u) = u :=
    apply_genInvDecreasing_of_lt_apply_one' hcont hanti htend0 hu0 hu1
  have htu_pos : 0 < genInvDecreasing f u := lt_of_lt_of_le (by positivity) htu
  let n := ⌊genInvDecreasing f u⌋₊
  have hn_ge : N₀ ≤ n := by
    have : (N₀ : ℝ) ≤ genInvDecreasing f u := by linarith
    exact (Nat.le_floor_iff htu_pos.le).mpr this
  have hfn1_lt : f ((n + 1 : ℕ) : ℝ) ≤ u := by
    rw [← hfu]
    exact hanti.antitoneOn htu_pos.le (Nat.cast_nonneg _)
      (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have hfm_le : f (genInvDecreasing f u + ((m : ℝ) + 1)) ≤ c * u := by
    have hle_arg : ((n + 1 + m : ℕ) : ℝ) ≤ genInvDecreasing f u + ((m : ℝ) + 1) := by
      push_cast
      linarith [Nat.floor_le htu_pos.le]
    calc f (genInvDecreasing f u + ((m : ℝ) + 1))
        ≤ f ((n + 1 + m : ℕ) : ℝ) :=
          hanti.antitoneOn (Nat.cast_nonneg _)
            (add_nonneg htu_pos.le (by positivity)) hle_arg
      _ ≤ ρ ^ m * f ((n + 1 : ℕ) : ℝ) := hstep (n + 1) (Nat.le_succ_of_le hn_ge) m
      _ ≤ ρ ^ m * u := mul_le_mul_of_nonneg_left hfn1_lt (pow_nonneg hρ0.le m)
      _ ≤ c * u := mul_le_mul_of_nonneg_right hm.le hu0.le
  exact genInvDecreasing_le_of_le (add_pos htu_pos (by positivity)) hfm_le

private lemma lattice_norm_asymptotics {μ : Measure ℝ} {f : ℝ → ℝ}
    {q_lo q_hi r_lo r_hi : ℝ} (h : HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi)
    {a b : ℕ → ℝ}
    (heq : ∀ y : ℝ, Tendsto (fun k : ℕ ↦
      genInvDecreasing f (exp (-y) / (k : ℝ)) / (a k * y + b k)) atTop (𝓝 1)) :
    Tendsto b atTop atTop ∧
      Tendsto (fun k : ℕ ↦ a k / b k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ b (k + 1) / b k) atTop (𝓝 1) ∧
      ∀ y : ℝ, Tendsto (fun k : ℕ ↦
        genInvDecreasing f (exp (-y) / ((k : ℝ) + 1)) / b k) atTop (𝓝 1) := by
  have hcont := h.continuousOn_f
  have hanti := h.strictAntiOn_f
  have htend0 := h.tendsto_f_atTop
  have ht_top (y : ℝ) : Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-y) / (k : ℝ))) atTop atTop :=
    (tendsto_genInvDecreasing_nhdsGT_zero' hcont hanti htend0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono fun k hk ↦ div_pos (exp_pos _) (Nat.cast_pos.mpr hk)⟩)
  have ht0_top : Tendsto (fun k : ℕ ↦ genInvDecreasing f (1 / (k : ℝ))) atTop atTop := by
    simpa only [neg_zero, exp_zero] using ht_top 0
  have h0 : Tendsto (fun k : ℕ ↦ genInvDecreasing f (1 / (k : ℝ)) / b k) atTop (𝓝 1) := by
    simpa using heq 0
  have hb_top : Tendsto b atTop atTop := by
    have hinv : Tendsto (fun k : ℕ ↦ b k / genInvDecreasing f (1 / (k : ℝ))) atTop (𝓝 1) := by
      have h1 := h0.inv₀ one_ne_zero
      rw [inv_one] at h1
      exact h1.congr fun k ↦ inv_div _ _
    have hmul := ht0_top.atTop_mul_pos zero_lt_one hinv
    refine hmul.congr' ((ht0_top.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
    exact mul_div_cancel₀ _ hk.ne'
  have hshift_div (c : ℝ) (hc0 : 0 < c) :
      Tendsto (fun k : ℕ ↦ genInvDecreasing f (c / (k : ℝ)) / genInvDecreasing f (1 / (k : ℝ)))
        atTop (𝓝 1) := by
    have h_case : ∀ {c' : ℝ}, 0 < c' → c' < 1 →
        Tendsto (fun k : ℕ ↦
          genInvDecreasing f (c' / (k : ℝ)) / genInvDecreasing f (1 / (k : ℝ))) atTop (𝓝 1) := by
      intro c' hc'0 hc'1
      obtain ⟨m, hm⟩ := genInvDecreasing_mul_sub_le_of_limsup_lt_one hcont hanti htend0
        h.r_hi_lt_one h.isBoundedUnder_step_div h.limsup_step_div_le_r_hi hc'0 hc'1
      have hu_nhds : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
          (eventually_gt_atTop 0).mono fun k hk ↦ div_pos zero_lt_one (Nat.cast_pos.mpr hk)⟩
      have h_upper : Tendsto (fun k : ℕ ↦
          1 + ((m : ℝ) + 1) / genInvDecreasing f (1 / (k : ℝ))) atTop (𝓝 1) := by
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := ((m : ℝ) + 1))).div_atTop ht0_top)
        rwa [add_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
      · filter_upwards [eventually_gt_atTop 0, ht0_top.eventually_gt_atTop 0]
          with k hk0 ht0
        rw [one_le_div ht0]
        exact antitoneOn_genInvDecreasing htend0
          (div_pos hc'0 (Nat.cast_pos.mpr hk0)) (div_pos zero_lt_one (Nat.cast_pos.mpr hk0))
          (div_le_div_of_nonneg_right hc'1.le (Nat.cast_nonneg k))
      · filter_upwards [hu_nhds.eventually hm, ht0_top.eventually_gt_atTop 0]
          with k hmk ht0
        have hrew : c' * (1 / (k : ℝ)) = c' / (k : ℝ) := by ring
        rw [hrew] at hmk
        rw [div_le_iff₀ ht0, add_mul, one_mul, div_mul_cancel₀ _ ht0.ne']
        exact hmk
    rcases lt_trichotomy c 1 with hlt | rfl | hgt
    · exact h_case hc0 hlt
    · exact tendsto_const_nhds.congr' ((ht0_top.eventually_gt_atTop 0).mono
        fun k hk ↦ (div_self hk.ne').symm)
    · have hc_inv0 : 0 < c⁻¹ := inv_pos.mpr hc0
      have hc_inv1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have h_u : Tendsto (fun k : ℕ ↦ c / (k : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
          (eventually_gt_atTop 0).mono fun k hk ↦ div_pos hc0 (Nat.cast_pos.mpr hk)⟩
      obtain ⟨m, hm⟩ := genInvDecreasing_mul_sub_le_of_limsup_lt_one hcont hanti htend0
        h.r_hi_lt_one h.isBoundedUnder_step_div h.limsup_step_div_le_r_hi hc_inv0 hc_inv1
      have htc_top : Tendsto (fun k : ℕ ↦ genInvDecreasing f (c / (k : ℝ))) atTop atTop :=
        (tendsto_genInvDecreasing_nhdsGT_zero' hcont hanti htend0).comp h_u
      have h_inv_lim : Tendsto (fun k : ℕ ↦
          genInvDecreasing f (1 / (k : ℝ)) / genInvDecreasing f (c / (k : ℝ))) atTop (𝓝 1) := by
        have h_upper : Tendsto (fun k : ℕ ↦
            1 + ((m : ℝ) + 1) / genInvDecreasing f (c / (k : ℝ))) atTop (𝓝 1) := by
          have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := ((m : ℝ) + 1))).div_atTop htc_top)
          rwa [add_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
        · filter_upwards [eventually_gt_atTop 0, htc_top.eventually_gt_atTop 0] with k hk0 htc0
          rw [one_le_div htc0]
          exact antitoneOn_genInvDecreasing htend0
            (div_pos zero_lt_one (Nat.cast_pos.mpr hk0)) (div_pos hc0 (Nat.cast_pos.mpr hk0))
            (div_le_div_of_nonneg_right hgt.le (Nat.cast_nonneg k))
        · filter_upwards [h_u.eventually hm, htc_top.eventually_gt_atTop 0] with k hmk htc0
          have hrew : c⁻¹ * (c / (k : ℝ)) = 1 / (k : ℝ) := by field_simp [hc0.ne']
          rw [hrew] at hmk
          rw [div_le_iff₀ htc0, add_mul, one_mul, div_mul_cancel₀ _ htc0.ne']
          exact hmk
      have hi := h_inv_lim.inv₀ one_ne_zero
      rw [inv_one] at hi
      exact hi.congr fun k ↦ inv_div _ _
  have hab_zero : Tendsto (fun k : ℕ ↦ a k / b k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-1) / (k : ℝ)) / (a k + b k))
        atTop (𝓝 1) := by simpa using heq 1
    have h2 : Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-1) / (k : ℝ)) / b k) atTop (𝓝 1) := by
      have hm := (hshift_div (exp (-1)) (exp_pos _)).mul h0
      rw [mul_one] at hm
      refine hm.congr' ((ht0_top.eventually_gt_atTop 0).mono fun k ht0 ↦ ?_)
      exact div_mul_div_cancel₀ ht0.ne'
    have h3 : Tendsto (fun k : ℕ ↦ (a k + b k) / b k) atTop (𝓝 1) := by
      have hd := h2.div h1 one_ne_zero
      rw [div_one] at hd
      refine hd.congr' (((ht_top 1).eventually_gt_atTop 0).mono fun k ht1 ↦ ?_)
      change (genInvDecreasing f (exp (-1) / (k : ℝ)) / b k) /
          (genInvDecreasing f (exp (-1) / (k : ℝ)) / (a k + b k)) = (a k + b k) / b k
      rw [div_div_div_eq, mul_comm (genInvDecreasing f (exp (-1) / (k : ℝ))),
        mul_div_mul_right _ _ ht1.ne']
    have hsub := h3.sub_const 1
    rw [sub_self] at hsub
    refine hsub.congr' ((hb_top.eventually_gt_atTop 0).mono fun k hbk ↦ ?_)
    dsimp only
    rw [add_div, div_self hbk.ne', add_sub_cancel_right]
  have ht_succ_div : Tendsto (fun k : ℕ ↦
      genInvDecreasing f (1 / ((k : ℝ) + 1)) / genInvDecreasing f (1 / (k : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hshift_div (1 / 2) (by norm_num)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0, ht0_top.eventually_gt_atTop 0]
        with k hk0 ht0
      rw [one_le_div ht0]
      exact antitoneOn_genInvDecreasing htend0
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1))
        (div_pos zero_lt_one (Nat.cast_pos.mpr hk0))
        (div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hk0) (by linarith))
    · filter_upwards [eventually_ge_atTop 1, ht0_top.eventually_gt_atTop 0]
        with k hk1 ht0
      refine div_le_div_of_nonneg_right ?_ ht0.le
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      exact antitoneOn_genInvDecreasing htend0
        (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hk_pos)
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1))
        (by rw [div_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * k) (by linarith)]; linarith)
  have hb_succ_div : Tendsto (fun k : ℕ ↦ b (k + 1) / b k) atTop (𝓝 1) := by
    have h0_succ : Tendsto (fun k : ℕ ↦ genInvDecreasing f (1 / ((k : ℝ) + 1)) / b (k + 1))
        atTop (𝓝 1) := by
      have hc := h0.comp (tendsto_add_atTop_nat 1)
      exact hc.congr fun k ↦ by simp
    have hnum : Tendsto (fun k : ℕ ↦ genInvDecreasing f (1 / ((k : ℝ) + 1)) / b k) atTop (𝓝 1) := by
      have hm := ht_succ_div.mul h0
      rw [mul_one] at hm
      refine hm.congr' ((ht0_top.eventually_gt_atTop 0).mono fun k ht0 ↦ ?_)
      exact div_mul_div_cancel₀ ht0.ne'
    have hd := hnum.div h0_succ one_ne_zero
    rw [div_one] at hd
    have ht_succ_top : Tendsto (fun k : ℕ ↦ genInvDecreasing f (1 / ((k : ℝ) + 1))) atTop atTop :=
      (ht0_top.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp
    refine hd.congr' ((ht_succ_top.eventually_gt_atTop 0).mono fun k ht1 ↦ ?_)
    change (genInvDecreasing f (1 / ((k : ℝ) + 1)) / b k) /
        (genInvDecreasing f (1 / ((k : ℝ) + 1)) / b (k + 1)) = b (k + 1) / b k
    rw [div_div_div_eq, mul_comm (genInvDecreasing f (1 / ((k : ℝ) + 1))),
      mul_div_mul_right _ _ ht1.ne']
  refine ⟨hb_top, hab_zero, hb_succ_div, fun y ↦ ?_⟩
  have hy_k : Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-y) / (k : ℝ)) / b k) atTop (𝓝 1) := by
    have hm := (hshift_div (exp (-y)) (exp_pos _)).mul h0
    rw [mul_one] at hm
    refine hm.congr' ((ht0_top.eventually_gt_atTop 0).mono fun k ht0 ↦ ?_)
    exact div_mul_div_cancel₀ ht0.ne'
  have hy_succ : Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-y) / ((k : ℝ) + 1)) / b (k + 1))
      atTop (𝓝 1) :=
    (hy_k.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp
  have hm := hy_succ.mul hb_succ_div
  rw [mul_one] at hm
  refine hm.congr' (((hb_top.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0).mono
    fun k hbk1 ↦ ?_)
  dsimp only [Function.comp_apply] at hbk1 ⊢
  exact div_mul_div_cancel₀ hbk1.ne'

/-- **Relative Convergence in Probability for Independent Sequences of Discrete Lattice Variables**:
under `HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi`, if `a b : ℕ → ℝ` satisfy
`genInvDecreasing f (exp (-y) / k) / (a k * y + b k) → 1` for every `y : ℝ`, then for any
independent sequence `Y : ℕ → Ω → ℝ` with common law `μ` and every `ε > 0`,
`P.real {ω | ε < |blockMax Y k ω / b k - 1|} → 0` as `k → ∞`. -/
theorem tendsto_measureReal_abs_blockMax_div_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} {f : ℝ → ℝ} {q_lo q_hi r_lo r_hi : ℝ}
    (h : HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {a b : ℕ → ℝ}
    (heq : ∀ y : ℝ, Tendsto (fun k : ℕ ↦
      genInvDecreasing f (exp (-y) / (k : ℝ)) / (a k * y + b k)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ P.real {ω | ε < |blockMax Y k ω / b k - 1|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨hb_top, _, _, hq_succ⟩ := lattice_norm_asymptotics h heq
  have hq_lo : 0 < q_lo := h.q_lo_pos
  have hq_hi : 0 < q_hi := hq_lo.trans_le h.q_lo_le_q_hi
  refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  let ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let x_hi : ℝ := -log (min (η / 6) (1 / 2))
  have hx_hi_exp : exp (-x_hi) = min (η / 6) (1 / 2) := by
    dsimp only [x_hi]; rw [neg_neg, exp_log (lt_min (by positivity) (by norm_num))]
  have h1_sub_hi : 1 - exp (-exp (-x_hi)) < η / 3 := by
    have hle : 1 - exp (-exp (-x_hi)) ≤ exp (-x_hi) := by
      linarith [add_one_le_exp (-exp (-x_hi))]
    have hlt : exp (-x_hi) < η / 3 := by
      rw [hx_hi_exp]
      exact (min_le_left _ _).trans_lt (by linarith)
    exact hle.trans_lt hlt
  let x_lo : ℝ := -log (max (-log (η / 6)) 1)
  have hx_lo_exp : exp (-x_lo) = max (-log (η / 6)) 1 := by
    dsimp only [x_lo]
    rw [neg_neg, exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  have hexp_lo : exp (-exp (-x_lo)) < η / 3 := by
    rw [hx_lo_exp]
    have hle : exp (-max (-log (η / 6)) 1) ≤ exp (-(-log (η / 6))) :=
      exp_le_exp.mpr (neg_le_neg (le_max_left _ _))
    rw [neg_neg, exp_log (by positivity)] at hle
    exact hle.trans_lt (by linarith)
  let u_hi : ℕ → ℝ := fun k ↦ genInvDecreasing f (exp (-x_hi) / (q_hi * ((k : ℝ) + 1))) + 1
  let u_lo : ℕ → ℝ := fun k ↦ genInvDecreasing f (exp (-x_lo) / (q_lo * ((k : ℝ) + 1)))
  have hu_hi_div : Tendsto (fun k : ℕ ↦ u_hi k / b k) atTop (𝓝 1) := by
    have h1 := hq_succ (x_hi + log q_hi)
    have h2 : Tendsto (fun k : ℕ ↦ 1 / b k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hb_top
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr' ((hb_top.eventually_gt_atTop 0).mono fun k _ ↦ ?_)
    have hexp_q : exp (-(x_hi + log q_hi)) / ((k : ℝ) + 1) =
        exp (-x_hi) / (q_hi * ((k : ℝ) + 1)) := by
      have hq_exp : exp (-log q_hi) = q_hi⁻¹ := by rw [exp_neg, exp_log hq_hi]
      rw [neg_add, exp_add, hq_exp]
      field_simp [hq_hi.ne']
    dsimp only [u_hi]
    rw [hexp_q, add_div]
  have hu_lo_div : Tendsto (fun k : ℕ ↦ u_lo k / b k) atTop (𝓝 1) := by
    refine (hq_succ (x_lo + log q_lo)).congr fun k ↦ ?_
    have hexp_q : exp (-(x_lo + log q_lo)) / ((k : ℝ) + 1) =
        exp (-x_lo) / (q_lo * ((k : ℝ) + 1)) := by
      have hq_exp : exp (-log q_lo) = q_lo⁻¹ := by rw [exp_neg, exp_log hq_lo]
      rw [neg_add, exp_add, hq_exp]
      field_simp [hq_lo.ne']
    dsimp only [u_lo]
    rw [hexp_q]
  have hcdf_hi : ∀ᶠ k : ℕ in atTop, 1 - cdf μ (u_hi k) ^ (k + 1) < η / 2 := by
    have hli := le_liminf_cdf_pow_genInvDecreasing_add_one h x_hi
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        cdf μ (genInvDecreasing f (exp (-x_hi) / (q_hi * (n : ℝ))) + 1) ^ n) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ pow_nonneg (cdf_nonneg μ _) _)⟩
    have hev := eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (by linarith : 1 - η / 2 < exp (-exp (-x_hi))) hli) hbdd_ge
    refine ((tendsto_add_atTop_nat 1).eventually hev).mono fun k hk ↦ ?_
    dsimp only [u_hi]
    push_cast at hk
    linarith
  have hcdf_lo : ∀ᶠ k : ℕ in atTop, cdf μ (u_lo k) ^ (k + 1) < η / 2 := by
    have hls := limsup_cdf_pow_genInvDecreasing_le h x_lo
    have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        cdf μ (genInvDecreasing f (exp (-x_lo) / (q_lo * (n : ℝ)))) ^ n) :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦
        pow_le_one₀ (cdf_nonneg μ _) (cdf_le_one μ _))⟩
    have hev := eventually_lt_of_limsup_lt
      (hls.trans_lt (by linarith : exp (-exp (-x_lo)) < η / 2)) hbdd_le
    refine ((tendsto_add_atTop_nat 1).eventually hev).mono fun k hk ↦ ?_
    dsimp only [u_lo]
    push_cast at hk
    exact hk
  have hev_all := hb_top.eventually_gt_atTop 0 |>.and
    (hu_hi_div.eventually (Iio_mem_nhds (by linarith : 1 < 1 + ε)) |>.and
      (hu_lo_div.eventually (Ioi_mem_nhds (by linarith : 1 - ε' < 1)) |>.and
        (hcdf_hi.and hcdf_lo)))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_all
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hbk_pos, hhi_div, hlo_div, hhi_cdf, hlo_cdf⟩ := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hu_hi_le : u_hi k ≤ (1 + ε) * b k := ((div_lt_iff₀ hbk_pos).mp hhi_div).le
  have hu_lo_ge : (1 - ε') * b k ≤ u_lo k := ((lt_div_iff₀ hbk_pos).mp hlo_div).le
  have hsub : {ω | ε < |blockMax Y k ω / b k - 1|} ⊆
      {ω | u_hi k < blockMax Y k ω} ∪ {ω | blockMax Y k ω ≤ u_lo k} := by
    intro ω hω
    rw [mem_ofPred_eq, lt_abs] at hω
    rcases hω with hgt | hlt
    · left
      have h1 : (1 + ε) * b k < blockMax Y k ω := (lt_div_iff₀ hbk_pos).mp (by linarith)
      exact hu_hi_le.trans_lt h1
    · right
      have h1 : blockMax Y k ω < (1 - ε) * b k := (div_lt_iff₀ hbk_pos).mp (by linarith)
      have h2 : (1 - ε) * b k ≤ (1 - ε') * b k :=
        mul_le_mul_of_nonneg_right (by linarith) hbk_pos.le
      exact h1.le.trans (h2.trans hu_lo_ge)
  have hgt_eq : P.real {ω | u_hi k < blockMax Y k ω} = 1 - cdf μ (u_hi k) ^ (k + 1) := by
    have hcompl : {ω | u_hi k < blockMax Y k ω} = {ω | blockMax Y k ω ≤ u_hi k}ᶜ := by
      ext ω; simp [not_le]
    have hmeas_le : NullMeasurableSet {ω | blockMax Y k ω ≤ u_hi k} P :=
      (aemeasurable_blockMax (fun j ↦ (hlaw j).aemeasurable) k).nullMeasurable
        measurableSet_Iic
    rw [hcompl, probReal_compl_eq_one_sub₀ hmeas_le,
      measureReal_blockMax_le_iid hindep hlaw]
  have hle_eq : P.real {ω | blockMax Y k ω ≤ u_lo k} = cdf μ (u_lo k) ^ (k + 1) :=
    measureReal_blockMax_le_iid hindep hlaw k (u_lo k)
  calc P.real {ω | ε < |blockMax Y k ω / b k - 1|}
      ≤ P.real ({ω | u_hi k < blockMax Y k ω} ∪ {ω | blockMax Y k ω ≤ u_lo k}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | u_hi k < blockMax Y k ω} + P.real {ω | blockMax Y k ω ≤ u_lo k} :=
        measureReal_union_le _ _
    _ = (1 - cdf μ (u_hi k) ^ (k + 1)) + cdf μ (u_lo k) ^ (k + 1) := by rw [hgt_eq, hle_eq]
    _ < η / 2 + η / 2 := add_lt_add hhi_cdf hlo_cdf
    _ = η := add_halves η

/-- **Relative Convergence in Probability on Finite Product Spaces (`Measure.pi`)**: under
`HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi`, if `a b : ℕ → ℝ` satisfy
`genInvDecreasing f (exp (-y) / k) / (a k * y + b k) → 1` for every `y : ℝ`, then for every
`ε > 0`, the `(k + 1)`-fold product probability of
`{y : Fin (k + 1) → ℝ | ε < |Finset.univ.sup' Finset.univ_nonempty y / b k - 1|}` tends to `0`. -/
theorem tendsto_measureReal_pi_abs_sup_div_sub_one {μ : Measure ℝ} {f : ℝ → ℝ}
    {q_lo q_hi r_lo r_hi : ℝ} (h : HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi)
    {a b : ℕ → ℝ}
    (heq : ∀ y : ℝ, Tendsto (fun k : ℕ ↦
      genInvDecreasing f (exp (-y) / (k : ℝ)) / (a k * y + b k)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
      (Measure.pi fun _ : Fin (k + 1) ↦ μ).real
        {y : Fin (k + 1) → ℝ | ε < |Finset.univ.sup' Finset.univ_nonempty y / b k - 1|})
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun Y P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i : ℕ, HasLaw (Y i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  refine (tendsto_measureReal_abs_blockMax_div_sub_one h hindep hlaw heq hε).congr fun k ↦ ?_
  let proj : (ℕ → ℝ) → (Fin (k + 1) → ℝ) := fun ω i ↦ ω i.1
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmap : P.map proj = Measure.pi fun _ : Fin (k + 1) ↦ μ := by
    have hi : iIndepFun (fun i : Fin (k + 1) ↦ Y i.1) P := hindep.precomp Fin.val_injective
    have hm : ∀ i : Fin (k + 1), AEMeasurable (Y i.1) P := fun i ↦ (hlaw i.1).aemeasurable
    simpa [proj, Y, (hlaw _).map_eq] using hi.map_fun_eq_pi_map hm
  let S : Set (Fin (k + 1) → ℝ) :=
    {y | ε < |Finset.univ.sup' Finset.univ_nonempty y / b k - 1|}
  have hS_meas : MeasurableSet S := by
    have hsup_meas : Measurable (fun y : Fin (k + 1) → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty y) := by
      simp_rw [Finset.sup'_univ_eq_ciSup]
      exact Measurable.iSup fun i ↦ measurable_pi_apply i
    exact measurableSet_Ioi.preimage
      (continuous_abs.measurable.comp ((hsup_meas.div_const (b k)).sub_const 1))
  rw [← hmap, map_measureReal_apply hproj_meas hS_meas]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, S, proj]
  have hbm_eq : blockMax Y k ω =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦ ω i.1 := by
    refine eq_of_forall_ge_iff fun x ↦ ?_
    simp only [blockMax_le_iff, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
      Fin.forall_iff, Nat.lt_succ_iff, Y]
  rw [hbm_eq]

end ConvergenceInProbability

/-! ### 2. Galambos Borel–Cantelli Block-Maxima Laws (Theorems 4.4.1 & 4.3.3) -/

section GalambosBorelCantelli

private lemma tsum_ofReal_ne_top_iff_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤ ↔ Summable f := by
  change (∑' n : ℕ, ((f n).toNNReal : ℝ≥0∞)) ≠ ⊤ ↔ Summable f
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact iff_of_eq (congrArg Summable (funext fun n ↦ Real.coe_toNNReal (f n) (hf n)))

private theorem iIndepFun_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℕ → Ω → ℝ} (h : iIndepFun X P) (hae : ∀ i, X i =ᵐ[P] Z i) : iIndepFun Z P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s sets hsets
  have h1 : (⋂ i ∈ s, Z i ⁻¹' sets i) =ᵐ[P] (⋂ i ∈ s, X i ⁻¹' sets i) := by
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω = Z i ω :=
      (ae_ball_iff (Finset.countable_toSet s)).mpr fun i _ ↦ hae i
    filter_upwards [hall] with ω hω
    exact ⟨fun hm ↦ mem_iInter₂.mpr fun i hi ↦ by
        simpa [hω i hi] using mem_iInter₂.mp hm i hi,
      fun hm ↦ mem_iInter₂.mpr fun i hi ↦ by
        simpa [← hω i hi] using mem_iInter₂.mp hm i hi⟩
  rw [measure_congr h1, h s hsets]
  refine Finset.prod_congr rfl fun i _ ↦ measure_congr ?_
  filter_upwards [hae i] with ω hω using by simp [hω]

/-- Deterministic identity between infinitely many block-maximum exceedances and infinitely many
single-variable exceedances along any nondecreasing sequence `u : ℕ → ℝ` tending to `+∞`. -/
theorem setOf_forall_exists_lt_blockMax_eq {Ω : Type*} (Y : ℕ → Ω → ℝ) {u : ℕ → ℝ}
    (hu_mono : Monotone u) (hu_top : Tendsto u atTop atTop) :
    {ω | ∀ N, ∃ k ≥ N, u k < blockMax Y k ω} = {ω | ∀ N, ∃ k ≥ N, u k < Y k ω} := by
  ext ω
  simp only [mem_ofPred_eq]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨K, hK⟩ := eventually_atTop.mp (hu_top.eventually_ge_atTop (blockMax Y N ω))
    obtain ⟨k, hk, hlt⟩ := h (max K (N + 1))
    obtain ⟨j, hjk, hj⟩ := lt_blockMax_iff.mp hlt
    by_cases hjN : j ≤ N
    · exact absurd (hj.trans_le (le_blockMax_of_le Y hjN ω))
        (not_lt_of_ge (hK k ((le_max_left _ _).trans hk)))
    · exact ⟨j, by omega, (hu_mono hjk).trans_lt hj⟩
  · obtain ⟨k, hk, hlt⟩ := h N
    exact ⟨k, hk, hlt.trans_le (le_blockMax_of_le Y le_rfl ω)⟩

private theorem measure_limsup_gt_iid_dichotomy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (u : ℕ → ℝ) :
    (Summable (fun k ↦ survivalFun μ (u k)) → P {ω | ∀ N, ∃ k ≥ N, u k < Y k ω} = 0) ∧
      (¬ Summable (fun k ↦ survivalFun μ (u k)) → P {ω | ∀ N, ∃ k ≥ N, u k < Y k ω} = 1) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y' : ℕ → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Y i)
  have hY'_meas (i : ℕ) : Measurable (Y' i) := (hlaw i).aemeasurable.measurable_mk
  have hY'_ae (i : ℕ) : Y i =ᵐ[P] Y' i := (hlaw i).aemeasurable.ae_eq_mk
  have hY'_law (i : ℕ) : HasLaw (Y' i) μ P := (hlaw i).congr (hY'_ae i).symm
  have hY'_indep : iIndepFun Y' P := iIndepFun_congr_ae hindep hY'_ae
  let A : ℕ → Set Ω := fun k ↦ {ω | u k < Y' k ω}
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_Ioi.preimage (hY'_meas k)
  have hA_indep : iIndepSet A P :=
    (iIndepSet_iff_meas_biInter hA_meas).mpr fun s ↦
      hY'_indep.measure_inter_preimage_eq_mul s fun _ _ ↦ measurableSet_Ioi
  have hA_prob (k : ℕ) : P (A k) = ENNReal.ofReal (survivalFun μ (u k)) := by
    rw [← ofReal_measureReal (μ := P),
      (hY'_law k).measureReal_eq (p := fun x ↦ u k < x) measurableSet_Ioi,
      Ioi_def, ← survivalFun_eq_measureReal_Ioi]
  have hset_ae : {ω | ∀ N, ∃ k ≥ N, u k < Y k ω} =ᵐ[P] limsup A atTop := by
    filter_upwards [ae_all_iff.mpr hY'_ae] with ω hω
    exact Iff.trans
      (forall_congr' fun N ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ by simp [A, hω k])
      (Filter.frequently_atTop.symm.trans mem_limsup_iff_frequently_mem.symm)
  rw [measure_congr hset_ae]
  have htsum : (∑' k, P (A k)) ≠ ⊤ ↔ Summable (fun k ↦ survivalFun μ (u k)) := by
    simp_rw [hA_prob]
    exact tsum_ofReal_ne_top_iff_summable fun k ↦ survivalFun_nonneg μ (u k)
  exact ⟨fun hs ↦ measure_limsup_atTop_eq_zero (htsum.mpr hs),
    fun hns ↦ measure_limsup_eq_one hA_meas hA_indep (not_ne_iff.mp (mt htsum.mp hns))⟩

/-- **Galambos Theorem 4.4.1 (zero-measure branch)**: for an independent sequence `Y : ℕ → Ω → ℝ`
with common probability law `μ` and a nondecreasing threshold sequence `u : ℕ → ℝ` tending to
`+∞`, `P {ω | ∀ N, ∃ k ≥ N, u k < blockMax Y k ω} = 0` iff
`Summable (fun k ↦ survivalFun μ (u k))`. -/
theorem measure_frequently_lt_blockMax_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {u : ℕ → ℝ}
    (hu_mono : Monotone u) (hu_top : Tendsto u atTop atTop) :
    P {ω | ∀ N, ∃ k ≥ N, u k < blockMax Y k ω} = 0 ↔
      Summable (fun k ↦ survivalFun μ (u k)) := by
  rw [setOf_forall_exists_lt_blockMax_eq Y hu_mono hu_top]
  obtain ⟨h0, h1⟩ := measure_limsup_gt_iid_dichotomy hindep hlaw u
  exact ⟨fun hz ↦ by_contra fun hns ↦ zero_ne_one (hz.symm.trans (h1 hns)), h0⟩

/-- **Galambos Theorem 4.4.1 (unit-measure branch)**: for an independent sequence `Y : ℕ → Ω → ℝ`
with common probability law `μ` and a nondecreasing threshold sequence `u : ℕ → ℝ` tending to
`+∞`, `P {ω | ∀ N, ∃ k ≥ N, u k < blockMax Y k ω} = 1` iff
`¬ Summable (fun k ↦ survivalFun μ (u k))`. -/
theorem measure_frequently_lt_blockMax_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {u : ℕ → ℝ}
    (hu_mono : Monotone u) (hu_top : Tendsto u atTop atTop) :
    P {ω | ∀ N, ∃ k ≥ N, u k < blockMax Y k ω} = 1 ↔
      ¬ Summable (fun k ↦ survivalFun μ (u k)) := by
  rw [setOf_forall_exists_lt_blockMax_eq Y hu_mono hu_top]
  obtain ⟨h0, h1⟩ := measure_limsup_gt_iid_dichotomy hindep hlaw u
  exact ⟨fun hone hs ↦ zero_ne_one ((h0 hs).symm.trans hone), h1⟩

/-- Almost-sure eventual upper bound `blockMax Y k ω ≤ u k` when
`Summable (fun k ↦ survivalFun μ (u k))`, `u` is nondecreasing, and `u → +∞`. -/
theorem ae_eventually_blockMax_le_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {u : ℕ → ℝ}
    (hu_mono : Monotone u) (hu_top : Tendsto u atTop atTop)
    (hsum : Summable (fun k ↦ survivalFun μ (u k))) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, blockMax Y k ω ≤ u k := by
  have hz : P {ω | ∀ N, ∃ k ≥ N, u k < blockMax Y k ω} = 0 :=
    (measure_frequently_lt_blockMax_eq_zero_iff hindep hlaw hu_mono hu_top).mpr hsum
  filter_upwards [compl_mem_ae_iff.mpr hz] with ω hω
  rw [mem_compl_iff, mem_ofPred_eq] at hω
  push Not at hω
  obtain ⟨N, hN⟩ := hω
  exact eventually_atTop.mpr ⟨N, hN⟩

/-- **Galambos lower bound (CDF-power criterion)**: for an independent sequence `Y : ℕ → Ω → ℝ`
with common probability law `μ`, if `Summable (fun k ↦ cdf μ (u k) ^ (k + 1))`, then almost surely
`u k < blockMax Y k ω` eventually. -/
theorem ae_eventually_lt_blockMax_of_summable_cdf_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {u : ℕ → ℝ}
    (hsum : Summable (fun k ↦ cdf μ (u k) ^ (k + 1))) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, u k < blockMax Y k ω := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let E : ℕ → Set Ω := fun k ↦ {ω | blockMax Y k ω ≤ u k}
  have htsum : (∑' k, P (E k)) ≠ ⊤ := by
    simp_rw [E, measure_blockMax_le_iid hindep hlaw]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  exact hω.mono fun k hk ↦ not_le.mp hk

/-- **Galambos lower bound (exponential survival criterion)**: if
`Summable (fun k : ℕ ↦ exp (-(((k : ℝ) + 1) * survivalFun μ (u k))))`, then almost surely
`u k < blockMax Y k ω` eventually. -/
theorem ae_eventually_lt_blockMax_of_summable_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {u : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ exp (-(((k : ℝ) + 1) * survivalFun μ (u k))))) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, u k < blockMax Y k ω := by
  refine ae_eventually_lt_blockMax_of_summable_cdf_pow hindep hlaw
    (Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (cdf_nonneg μ (u k)) _) (fun k ↦ ?_) hsum)
  have hle : cdf μ (u k) ≤ exp (-survivalFun μ (u k)) := by
    rw [survivalFun_def]
    simpa using add_one_le_exp (-(1 - cdf μ (u k)))
  have hpow := pow_le_pow_left₀ (cdf_nonneg μ (u k)) hle (k + 1)
  rwa [← exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_neg] at hpow

/-- **Galambos Theorem 4.3.3 (sharp weighted-exponential lower criterion)**: for an independent
sequence `Y : ℕ → Ω → ℝ` with common probability law `μ` and nondecreasing thresholds `u : ℕ → ℝ`,
if `¬ IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ((k : ℝ) + 1) * survivalFun μ (u k))` and
`Summable (fun k : ℕ ↦ survivalFun μ (u k) * exp (-(((k : ℝ) + 1) * survivalFun μ (u k))))`, then
almost surely `u k < blockMax Y k ω` eventually. -/
theorem ae_eventually_lt_blockMax_of_summable_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {u : ℕ → ℝ}
    (hu_mono : Monotone u)
    (hunbdd : ¬ IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ((k : ℝ) + 1) * survivalFun μ (u k)))
    (hsum : Summable (fun k : ℕ ↦ survivalFun μ (u k) *
      exp (-(((k : ℝ) + 1) * survivalFun μ (u k))))) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, u k < blockMax Y k ω := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y' : ℕ → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Y i)
  have hY'_meas (i : ℕ) : Measurable (Y' i) := (hlaw i).aemeasurable.measurable_mk
  have hY'_ae (i : ℕ) : Y i =ᵐ[P] Y' i := (hlaw i).aemeasurable.ae_eq_mk
  have hY'_law (i : ℕ) : HasLaw (Y' i) μ P := (hlaw i).congr (hY'_ae i).symm
  have hY'_indep : iIndepFun Y' P := iIndepFun_congr_ae hindep hY'_ae
  let E : ℕ → Set Ω := fun k ↦ {ω | blockMax Y' k ω ≤ u k}
  have hdiff_sub (k : ℕ) : E k \ E (k + 1) ⊆
      {ω | blockMax Y' k ω ≤ u k} ∩ {ω | u (k + 1) < Y' (k + 1) ω} := by
    rintro ω ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [mem_ofPred_eq, blockMax_succ, not_le, lt_max_iff] at h2
    exact h2.resolve_left (not_lt_of_ge (h1.trans (hu_mono (Nat.le_succ k))))
  have hdiff_le (k : ℕ) : P (E k \ E (k + 1)) ≤
      ENNReal.ofReal (survivalFun μ (u k) * exp (-(((k : ℝ) + 1) * survivalFun μ (u k)))) := by
    have hind_k : IndepFun (blockMax Y' k) (Y' (k + 1)) P := by
      have hp := hY'_indep.indepFun_prefix hY'_meas (k + 1)
      have hmax_fin : Measurable (fun z : Fin (k + 1) → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty z) := by
        simp_rw [Finset.sup'_univ_eq_ciSup]
        exact Measurable.iSup fun i ↦ measurable_pi_apply i
      have heq_bm : blockMax Y' k = (fun z : Fin (k + 1) → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty z) ∘ (fun ω (i : Fin (k + 1)) ↦ Y' i ω) := by
        ext ω
        simp only [Function.comp_apply]
        refine eq_of_forall_ge_iff fun x ↦ ?_
        simp only [blockMax_le_iff, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
          Fin.forall_iff, Nat.lt_succ_iff]
      rw [heq_bm]
      exact hp.comp hmax_fin measurable_id
    have hmul := hind_k.measure_inter_preimage_eq_mul (Iic (u k)) (Ioi (u (k + 1)))
      measurableSet_Iic measurableSet_Ioi
    refine (measure_mono (hdiff_sub k)).trans (le_of_eq_of_le hmul ?_)
    have h1 : P (blockMax Y' k ⁻¹' Iic (u k)) = ENNReal.ofReal (cdf μ (u k) ^ (k + 1)) :=
      measure_blockMax_le_iid hY'_indep hY'_law k (u k)
    have h2 : P (Y' (k + 1) ⁻¹' Ioi (u (k + 1))) =
        ENNReal.ofReal (survivalFun μ (u (k + 1))) := by
      change P {ω | u (k + 1) < Y' (k + 1) ω} = _
      rw [← ofReal_measureReal (μ := P),
        (hY'_law (k + 1)).measureReal_eq (p := fun x ↦ u (k + 1) < x) measurableSet_Ioi,
        Ioi_def, ← survivalFun_eq_measureReal_Ioi]
    rw [h1, h2, ← ENNReal.ofReal_mul (pow_nonneg (cdf_nonneg μ (u k)) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcdf_le : cdf μ (u k) ^ (k + 1) ≤ exp (-(((k : ℝ) + 1) * survivalFun μ (u k))) := by
      have hle : cdf μ (u k) ≤ exp (-survivalFun μ (u k)) := by
        rw [survivalFun_def]
        simpa using add_one_le_exp (-(1 - cdf μ (u k)))
      have hp := pow_le_pow_left₀ (cdf_nonneg μ (u k)) hle (k + 1)
      rwa [← exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_neg] at hp
    have hsurv_le : survivalFun μ (u (k + 1)) ≤ survivalFun μ (u k) :=
      antitone_survivalFun μ (hu_mono (Nat.le_succ k))
    calc cdf μ (u k) ^ (k + 1) * survivalFun μ (u (k + 1))
        ≤ exp (-(((k : ℝ) + 1) * survivalFun μ (u k))) * survivalFun μ (u k) :=
          mul_le_mul hcdf_le hsurv_le (survivalFun_nonneg μ _) (exp_pos _).le
      _ = survivalFun μ (u k) * exp (-(((k : ℝ) + 1) * survivalFun μ (u k))) := mul_comm _ _
  have htsum_diff : (∑' k, P (E k \ E (k + 1))) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hdiff_le)
  have hliminf_zero : liminf (fun k ↦ P (E k)) atTop = 0 := by
    refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) bot_le
    rcases eq_or_ne c ⊤ with rfl | hctop
    · exact (liminf_le_of_frequently_le'
        (Frequently.of_forall fun k ↦ (measure_mono (subset_univ (E k))).trans_eq
          measure_univ)).trans_lt ENNReal.one_lt_top
    · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
      let M : ℝ := max (-log (c.toReal / 2)) 1
      have hfreq : ∃ᶠ k : ℕ in atTop, M < ((k : ℝ) + 1) * survivalFun μ (u k) := by
        by_contra hnf
        rw [Filter.not_frequently] at hnf
        exact hunbdd ⟨M, eventually_map.mpr (hnf.mono fun _ hk ↦ not_lt.mp hk)⟩
      refine (liminf_le_of_frequently_le' (x := ENNReal.ofReal (c.toReal / 2)) ?_).trans_lt ?_
      · refine hfreq.mono fun k hk ↦ ?_
        rw [show P (E k) = ENNReal.ofReal (cdf μ (u k) ^ (k + 1)) from
          measure_blockMax_le_iid hY'_indep hY'_law k (u k)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : cdf μ (u k) ≤ exp (-survivalFun μ (u k)) := by
          rw [survivalFun_def]
          simpa using add_one_le_exp (-(1 - cdf μ (u k)))
        have hp := pow_le_pow_left₀ (cdf_nonneg μ (u k)) hle (k + 1)
        rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_neg] at hp
        refine hp.trans ((exp_le_exp.mpr ?_).trans_eq (exp_log (half_pos hc_pos)))
        linarith [le_max_left (-log (c.toReal / 2)) 1]
      · conv_rhs => rw [← ENNReal.ofReal_toReal hctop]
        exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (half_lt_self hc_pos)
  have hfin_ae : ∀ᵐ ω ∂P, {k | ω ∈ E k}.Finite :=
    MeasureTheory.ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_pred_ne_top
      hliminf_zero htsum_diff
  filter_upwards [hfin_ae, ae_all_iff.mpr hY'_ae] with ω hfin hω
  have hev_not : ∀ᶠ k in atTop, ω ∉ E k := by
    rw [← Nat.cofinite_eq_atTop]
    exact hfin.compl_mem_cofinite
  refine hev_not.mono fun k hk ↦ ?_
  have hbm_eq : blockMax Y k ω = blockMax Y' k ω := by
    refine eq_of_forall_ge_iff fun x ↦ ?_
    simp only [blockMax_le_iff]
    exact forall₂_congr fun j _ ↦ by rw [hω j]
  rw [hbm_eq]
  exact not_le.mp hk

end GalambosBorelCantelli

end ProbabilityTheory
