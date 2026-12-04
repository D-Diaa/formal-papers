module

public import PaperLib.Analysis.Asymptotics.ConvexDecayRates

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral and Discrete-Sum Asymptotics for Convex Decay Classes

Two-sided asymptotic equivalences between continuous integrals, finite partial sums, and
convergent tail series weighted by $t^{d-1}$ ($d \ge 1$) for $\Delta_2$-decay functions,
sub-exponential and exponential convex null-decay functions, and super-exponential convex
null-decay functions.

## Main declarations

* `Asymptotics.integral_sum_asymp_delta2`: bundled integral and discrete-sum asymptotics for
  $\Delta_2$-decay functions and tail asymptotics under power-decay lower bounds (with standalone
  projections `Asymptotics.integral_asymp_sum_delta2`, `Asymptotics.sum_asymp_delta2`,
  `Asymptotics.tail_integral_asymp_tsum_delta2`, and `Asymptotics.tail_tsum_asymp_delta2`).
* `Asymptotics.integral_sum_asymp_subExp_or_exp`: integral and discrete-sum asymptotics for
  sub-exponential and exponential convex null-decay functions.
* `Asymptotics.sum_asymp_superExp`: discrete-sum asymptotics for super-exponential convex
  null-decay functions.
-/

public section

open Filter MeasureTheory Set Topology

namespace Asymptotics

/-! ### 1. Calculus, Disjoint Interval Decomposition, and Summability Helpers -/

private lemma Icc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) : Icc a b ⊆ Ici t₀ :=
  fun _ hx ↦ ha.trans hx.1

private lemma uIcc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    uIcc a b ⊆ Ici t₀ := by
  rw [uIcc_of_le hab]; exact Icc_subset_Ici_of_le ha

private lemma tendsto_inv_atTop_of_tendsto_zero {f : ℝ → ℝ}
    (hlim : Tendsto f atTop (nhds 0)) (hpos : ∀ᶠ t in atTop, 0 < f t) :
    Tendsto (fun t ↦ (f t)⁻¹) atTop atTop :=
  Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim
      (hpos.mono fun _ ht ↦ mem_Ioi.mpr ht))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.add_one_le_exp (-1 / 2)
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    exact (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp (by linarith)
  exact (Real.le_log_iff_exp_le zero_lt_two).mpr h2

private lemma integral_inv_of_pos_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x⁻¹ = Real.log b - Real.log a := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume a b :=
    (continuousOn_inv₀.mono (fun x hx ↦ by
      rw [uIcc_of_le hab] at hx; change x ≠ 0; linarith [hx.1])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (Real.continuousOn_log.mono fun x hx ↦ by change x ≠ 0; linarith [hx.1])
    (fun x hx ↦ (Real.hasDerivAt_log (by linarith [hx.1])).hasDerivWithinAt) hint

private lemma intervalIntegrable_rpow_mul_antitone_rpow {ψ : ℝ → ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) (hanti : AntitoneOn ψ (Ici 1)) {d s a b : ℝ}
    (hs : 0 < s) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ t ^ (d - 1) * ψ t ^ s) volume a b := by
  have hant : AntitoneOn (fun t ↦ ψ t ^ s) (uIcc a b) :=
    fun x hx y hy hxy ↦ Real.rpow_le_rpow (hpos y (ha.trans (uIcc_of_le hab ▸ hy).1)).le
      (hanti (uIcc_subset_Ici_of_le ha hab hx) (uIcc_subset_Ici_of_le ha hab hy) hxy) hs.le
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (d - 1)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))
  simpa [mul_comm] using hant.intervalIntegrable.mul_continuousOn hcont

private lemma rpow_eq_rpow_sub_one_mul {x : ℝ} (hx : 0 < x) (d : ℝ) :
    x ^ d = x ^ (d - 1) * x := by
  calc x ^ d = x ^ ((d - 1) + 1) := by congr 1; ring
    _ = x ^ (d - 1) * x := by rw [Real.rpow_add hx, Real.rpow_one]

private lemma two_rpow_neg_sub_one_mul {x : ℝ} (hx : 0 ≤ x) (d : ℝ) :
    (2 : ℝ) ^ (-(d - 1)) * x ^ (d - 1) = (x / 2) ^ (d - 1) := by
  rw [div_eq_mul_inv, Real.mul_rpow hx (by positivity), Real.inv_rpow zero_le_two,
    Real.rpow_neg zero_le_two, mul_comm]

private lemma rpow_div_rpow_monotoneOn {ψ : ℝ → ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) (hanti : AntitoneOn ψ (Ici 1)) {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) :
    MonotoneOn (fun t ↦ t ^ (d - 1) / ψ t ^ s) (Ici 1) := by
  intro x hx y hy hxy
  have hy1 : 1 ≤ y := mem_Ici.mp hy
  exact div_le_div₀ (Real.rpow_nonneg (by linarith [mem_Ici.mp hx]) _)
    (Real.rpow_le_rpow (by linarith [mem_Ici.mp hx]) hxy (sub_nonneg.mpr hd))
    (Real.rpow_pos_of_pos (hpos y hy1) s)
    (Real.rpow_le_rpow (hpos y hy1).le (hanti hx hy hxy) hs.le)

private lemma integral_rpow_sub_one_of_pos_le {a b d : ℝ} (hd : 1 ≤ d) :
    ∫ t in a..b, t ^ (d - 1) = (b ^ d - a ^ d) / d := by
  rw [integral_rpow (Or.inl (by linarith : -1 < d - 1)), sub_add_cancel]

private lemma intervalIntegral_le_setIntegral_Ioi {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hint : IntegrableOn g (Ioi a)) (hnn : ∀ t > a, 0 ≤ g t) :
    ∫ t in a..b, g t ≤ ∫ t in Ioi a, g t := by
  rw [intervalIntegral.integral_of_le hab]; exact setIntegral_mono_set hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnn t (mem_Ioi.mp ht))
    (Filter.Eventually.of_forall fun _ h ↦ Ioc_subset_Ioi_self h)

private lemma rpow_le_mul_rpow {a x y s : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (h : x ≤ a * y) : x ^ s ≤ a ^ s * y ^ s :=
  (Real.rpow_le_rpow hx h hs).trans_eq (Real.mul_rpow ha hy)

private lemma rpow_le_exp_mul_rpow {x y c s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h : x ≤ Real.exp c * y) : x ^ s ≤ Real.exp (c * s) * y ^ s :=
  (rpow_le_mul_rpow (Real.exp_pos _).le hx hy hs h).trans_eq (by rw [← Real.exp_mul])

private lemma rpow_mul_antitone_rpow_dom_bound {ψ : ℝ → ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) {d s p u t : ℝ} (hs : 0 < s) (hu1 : 1 ≤ u)
    (hut : u ≤ t) (hpow : ψ t ≤ ψ u * (u / t) ^ p) :
    t ^ (d - 1) * ψ t ^ s ≤ (u ^ (p * s) * ψ u ^ s) * t ^ (d - 1 - p * s) := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hpows : ψ t ^ s ≤ ψ u ^ s * (u / t) ^ (p * s) := by
    rw [Real.rpow_mul (div_nonneg hu0.le ht0.le),
      ← Real.mul_rpow (hpos u hu1).le (Real.rpow_nonneg (div_nonneg hu0.le ht0.le) _)]
    exact Real.rpow_le_rpow (hpos t (hu1.trans hut)).le hpow hs.le
  calc t ^ (d - 1) * ψ t ^ s
      ≤ t ^ (d - 1) * (ψ u ^ s * (u / t) ^ (p * s)) :=
        mul_le_mul_of_nonneg_left hpows (Real.rpow_nonneg ht0.le _)
    _ = (u ^ (p * s) * ψ u ^ s) * (t ^ (d - 1) * t ^ (-(p * s))) := by
        rw [div_eq_mul_inv, Real.mul_rpow hu0.le (inv_nonneg.mpr ht0.le),
          Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]; ring
    _ = (u ^ (p * s) * ψ u ^ s) * t ^ (d - 1 - p * s) := by
        rw [← Real.rpow_add ht0, ← sub_eq_add_neg]

private lemma subExp_or_exp_nullDecay {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') : IsConvexNullDecay ψ ψ' :=
  hψ.elim (fun h ↦ (isSubExpConvexDecay_iff.mp h).1) (fun h ↦ (isExpConvexDecay_iff.mp h).1)

private lemma subExp_or_exp_antitoneOn_elasticity {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') :
    AntitoneOn (decayElasticity ψ ψ') (Ici 1) :=
  hψ.elim (fun h ↦ (isSubExpConvexDecay_iff.mp h).2.1) (fun h ↦ (isExpConvexDecay_iff.mp h).2.1)

private lemma subExp_or_exp_tendsto_elasticity {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') :
    Tendsto (decayElasticity ψ ψ') atTop (nhds 0) :=
  hψ.elim (fun h ↦ (isSubExpConvexDecay_iff.mp h).2.2.1)
    (fun h ↦ (isExpConvexDecay_iff.mp h).2.2.1)

private lemma subExp_or_exp_ratio_lower_bound {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ≥ 1, c₀ ≤ ψ t / |ψ' t| := by
  rcases hψ with hsub | hexp
  · obtain ⟨hnull, _, _, hmono, _⟩ := isSubExpConvexDecay_iff.mp hsub
    obtain ⟨hpos, _, _, _⟩ := isConvexNullDecay_iff.mp hnull
    exact ⟨ψ 1 / |ψ' 1|, div_pos (hpos 1 le_rfl)
      (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull le_rfl).ne), fun t ht ↦
      hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩
  · obtain ⟨_, _, _, c, _, hc, _, hbound⟩ := isExpConvexDecay_iff.mp hexp
    exact ⟨c, hc, fun t ht ↦ (hbound t ht).1⟩

private lemma delta2_power_bound {ψ ψ' : ℝ → ℝ} {t₀ β : ℝ}
    (hψ : IsDelta2Decay ψ) (hp : HasPowerDecayLowerBound ψ ψ' t₀ β)
    {u v : ℝ} (hu : t₀ ≤ u) (huv : u ≤ v) :
    ψ v ≤ ψ u * (u / v) ^ β := by
  obtain ⟨hpos, hanti, _, _, _⟩ := isDelta2Decay_iff.mp hψ
  obtain ⟨ht₀1, _, hconv, hderiv, hpow⟩ := hasPowerDecayLowerBound_iff.mp hp
  have hu1 : 1 ≤ u := ht₀1.trans hu
  have hv1 : 1 ≤ v := hu1.trans huv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hψ_deriv_nonpos : ∀ t ≥ t₀, ψ' t ≤ 0 := by
    intro t ht
    have ht1 : 1 ≤ t := ht₀1.trans ht
    have ha := hanti (mem_Ici.mpr ht1) (mem_Ici.mpr (by linarith : 1 ≤ t + 1)) (by linarith)
    have h1 := (convex_slope_deriv_bounds hconv hderiv ht (by linarith : t < t + 1)).1
    rw [show t + 1 - t = 1 by ring, div_one] at h1; linarith
  have hint_lhs := integral_deriv_div_self hpos ht₀1 hconv hderiv hu huv
  have hint_rhs : ∫ t in u..v, (-β * t⁻¹) = -β * (Real.log v - Real.log u) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos_le hu0 huv]
  have hle_int : ∫ t in u..v, (ψ' t / ψ t) ≤ ∫ t in u..v, (-β * t⁻¹) := by
    have hm2 : IntervalIntegrable (fun t : ℝ ↦ -β * t⁻¹) volume u v :=
      (continuousOn_inv₀.mono (fun t ht ↦ by
        rw [uIcc_of_le huv] at ht; change t ≠ 0; linarith [ht.1])).intervalIntegrable.const_mul (-β)
    refine intervalIntegral.integral_mono_on huv
      (intervalIntegrable_deriv_div_self hpos ht₀1 hconv hderiv hu huv) hm2 (fun t ht ↦ ?_)
    have htt₀ : t₀ ≤ t := hu.trans ht.1
    have hψt : 0 < ψ t := hpos t (ht₀1.trans htt₀)
    have hp1 := hpow t htt₀; rw [abs_of_nonpos (hψ_deriv_nonpos t htt₀)] at hp1
    rw [div_le_iff₀ hψt]
    calc ψ' t ≤ -(β * ψ t) / t := by rw [le_div_iff₀ (by linarith : 0 < t)]; linarith
      _ = -β * t⁻¹ * ψ t := by ring
  rw [hint_lhs, hint_rhs] at hle_int
  have hlog_v : Real.log (ψ v) ≤ Real.log (ψ u * (u / v) ^ β) := by
    rw [Real.log_mul (hpos u hu1).ne' (Real.rpow_pos_of_pos (div_pos hu0 hv0) β).ne',
      Real.log_rpow (div_pos hu0 hv0), Real.log_div hu0.ne' hv0.ne']; linarith
  exact (Real.log_le_log_iff (hpos v hv1)
    (mul_pos (hpos u hu1) (Real.rpow_pos_of_pos (div_pos hu0 hv0) β))).mp hlog_v

private lemma iUnion_Ioc_nat_add (a : ℝ) : (⋃ k : ℕ, Ioc (a + k) (a + k + 1)) = Ioi a := by
  ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  refine ⟨fun ⟨k, hk1, _⟩ ↦ by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith, fun hx ↦ ?_⟩
  set k : ℕ := ⌊x - a⌋₊
  have hk_le : (k : ℝ) ≤ x - a := Nat.floor_le (sub_nonneg.mpr hx.le)
  have hk_lt : x - a < (k : ℝ) + 1 := Nat.lt_floor_add_one (x - a)
  rcases eq_or_lt_of_le hk_le with heq | hlt
  · obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := by
      rcases eq_or_ne k 0 with h0 | hne
      · rw [h0] at heq; simp at heq; linarith
      · exact Nat.exists_eq_succ_of_ne_zero hne
    rw [hm] at heq; push_cast at heq; exact ⟨m, by linarith, by linarith⟩
  · exact ⟨k, by linarith, by linarith⟩

private lemma pairwise_disjoint_Ioc_nat_add (a : ℝ) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Ioc (a + k) (a + k + 1)) := by
  intro i j hij; wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  dsimp only [Function.onFun]; rw [disjoint_left]; intro x hxi hxj
  simp only [mem_Ioc] at hxi hxj
  have hij1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith

private lemma monotoneOn_sum_int_bounds {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 1))
    (hf_nn : ∀ t ≥ 1, 0 ≤ f t) {l : ℕ} (hl : 2 ≤ l) :
    ∑ k ∈ Finset.Icc 1 (l - 1), f k ≤ ∫ t in (1 : ℝ)..(l : ℝ), f t ∧
      ∫ t in (1 : ℝ)..(l : ℝ), f t ≤ ∑ k ∈ Finset.Icc 1 l, f k := by
  suffices ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, f k ≤ ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), f t ∧
        ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤ ∑ k ∈ Finset.Icc 1 (m + 1), f k by
    have h := this (l - 1) (by omega); rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at h
  intro m hm
  have hunit : ∀ n : ℕ, 1 ≤ n →
      f n ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f t ∧
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f t ≤ f ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
    have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    have hint : IntervalIntegrable f volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (hf_mono.mono (uIcc_subset_Ici_of_le hn1 hn2)).intervalIntegrable
    refine ⟨?_, ?_⟩
    · calc f n = ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), f n := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f t :=
            intervalIntegral.integral_mono_on hn2 intervalIntegrable_const hint
              (fun t ht ↦ hf_mono (mem_Ici.mpr hn1) (mem_Ici.mpr (hn1.trans ht.1)) ht.1)
    · calc ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f t
          ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), f ((n + 1 : ℕ) : ℝ) :=
            intervalIntegral.integral_mono_on hn2 hint intervalIntegrable_const
              (fun t ht ↦ hf_mono (mem_Ici.mpr (hn1.trans ht.1)) (mem_Ici.mpr (hn1.trans hn2)) ht.2)
        _ = f ((n + 1 : ℕ) : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    obtain ⟨h1, h2⟩ := hunit 1 le_rfl
    exact ⟨by simpa using h1, by norm_num at h2 ⊢; linarith [hf_nn 1 le_rfl]⟩
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 ≤ m + 1 + 1)
    have hsplit_int : ∫ t in (1 : ℝ)..((m + 1 + 1 : ℕ) : ℝ), f t =
        (∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), f t) +
          ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 1 + 1 : ℕ) : ℝ), f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hf_mono.mono (uIcc_subset_Ici_of_le le_rfl hm1)).intervalIntegrable)
        ((hf_mono.mono (uIcc_subset_Ici_of_le hm1 hm2)).intervalIntegrable)).symm
    obtain ⟨hu1, hu2⟩ := hunit (m + 1) (by omega)
    rw [hsplit_int, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    exact ⟨add_le_add ih.1 hu1, add_le_add ih.2 hu2⟩

private lemma tail_integral_asymp_tsum {g : ℝ → ℝ} {c₂ c₃ c₄ : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hg_nn : ∀ t ≥ 1, 0 ≤ g t)
    (hg_int_unit : ∀ m : ℕ, 1 ≤ m → IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ))
    (hg_int_Ioi : ∀ l : ℕ, 1 ≤ l → IntegrableOn g (Ioi (l : ℝ)))
    (hg_unit : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      g t ≤ c₂ * g m ∧ g ((m + 1 : ℕ) : ℝ) ≤ c₃ * g t)
    (hg_step0 : ∀ l : ℕ, 1 ≤ l → g l ≤ c₄ * g (l + 1)) :
    IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), g t)
      (fun l : ℕ ↦ ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ)) := by
  have hunit_bounds : ∀ m : ℕ, 1 ≤ m →
      g ((m + 1 : ℕ) : ℝ) ≤ c₃ * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ∧
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ≤ c₂ * g m := by
    intro m hm
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
    have hlen : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    refine ⟨?_, ?_⟩
    · calc g ((m + 1 : ℕ) : ℝ) = ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), g ((m + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (c₃ * g t) :=
            intervalIntegral.integral_mono_on hm1 intervalIntegrable_const
              ((hg_int_unit m hm).const_mul c₃) (fun t ht ↦ (hg_unit m hm t ht).2)
        _ = c₃ * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t := intervalIntegral.integral_const_mul _ _
    · calc ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t
          ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), (c₂ * g m) :=
            intervalIntegral.integral_mono_on hm1 (hg_int_unit m hm) intervalIntegrable_const
              (fun t ht ↦ (hg_unit m hm t ht).1)
        _ = c₂ * g m := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  have hint_decomp : ∀ l : ℕ, 1 ≤ l →
      ∫ t in Ioi (l : ℝ), g t =
        ∑' k : ℕ, ∫ t in ((l + k : ℕ) : ℝ)..((l + k + 1 : ℕ) : ℝ), g t := by
    intro l hl
    have hu : Ioi (l : ℝ) = ⋃ k : ℕ, Ioc ((l : ℝ) + k) ((l : ℝ) + k + 1) :=
      (iUnion_Ioc_nat_add l).symm
    rw [hu, MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ioc)
      (pairwise_disjoint_Ioc_nat_add l) (hu ▸ hg_int_Ioi l hl)]
    refine tsum_congr (fun k ↦ ?_)
    rw [intervalIntegral.integral_of_le (by exact_mod_cast (by omega : l + k ≤ l + k + 1))]
    push_cast; rfl
  have hsumm_int : ∀ l : ℕ, 1 ≤ l →
      Summable (fun k : ℕ ↦ ∫ t in ((l + k : ℕ) : ℝ)..((l + k + 1 : ℕ) : ℝ), g t) := by
    intro l hl; have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl
    refine summable_of_sum_range_le (c := ∫ t in Ioi (l : ℝ), g t) (fun k ↦ ?_) (fun N ↦ ?_)
    · refine intervalIntegral.integral_nonneg (by exact_mod_cast (by omega : l + k ≤ l + k + 1))
        (fun t ht ↦ hg_nn t (hl1.trans ?_))
      have : (l : ℝ) ≤ ((l + k : ℕ) : ℝ) := by exact_mod_cast (by omega : l ≤ l + k)
      linarith [ht.1]
    · have hsum_eq : ∑ k ∈ Finset.range N,
          ∫ t in ((l + k : ℕ) : ℝ)..((l + k + 1 : ℕ) : ℝ), g t =
          ∫ t in (l : ℝ)..((l + N : ℕ) : ℝ), g t := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          exact intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le
              (by exact_mod_cast (by omega : l ≤ l + N))).mpr
              ((hg_int_Ioi l hl).mono_set Ioc_subset_Ioi_self))
            (hg_int_unit (l + N) (by omega))
      rw [hsum_eq]
      exact intervalIntegral_le_setIntegral_Ioi (by exact_mod_cast (by omega : l ≤ l + N))
        (hg_int_Ioi l hl) (fun t ht ↦ hg_nn t (by linarith))
  set K₁ : ℝ := min (1 / c₃) (c₂ * (1 + c₄)); set K₂ : ℝ := c₂ * (1 + c₄)
  refine isAsympOrder_iff.mpr ⟨K₁, K₂, lt_min (one_div_pos.mpr hc₃) (mul_pos hc₂ (by linarith)),
    min_le_right _ _, 1, fun l hl ↦ ?_⟩
  have hsumm_g : Summable (fun k : ℕ ↦ g ((l + 1 + k : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ hg_nn _ (by exact_mod_cast (by omega : 1 ≤ l + 1 + k)))
      (fun k ↦ ?_) ((hsumm_int l hl).mul_left c₃)
    simpa only [show l + k + 1 = l + 1 + k by omega] using (hunit_bounds (l + k) (by omega)).1
  have htsum_le : ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) ≤ c₃ * ∫ t in Ioi (l : ℝ), g t := by
    rw [hint_decomp l hl, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_g ((hsumm_int l hl).mul_left c₃)
    simpa only [show l + k + 1 = l + 1 + k by omega] using (hunit_bounds (l + k) (by omega)).1
  have hint_le : ∫ t in Ioi (l : ℝ), g t ≤ K₂ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) := by
    rw [hint_decomp l hl, (hsumm_int l hl).tsum_eq_zero_add]
    have h0 : ∫ t in ((l + 0 : ℕ) : ℝ)..((l + 0 + 1 : ℕ) : ℝ), g t ≤ c₂ * g l := by
      simpa using (hunit_bounds l hl).2
    have htail : ∑' k : ℕ, ∫ t in ((l + (k + 1) : ℕ) : ℝ)..((l + (k + 1) + 1 : ℕ) : ℝ), g t ≤
        c₂ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((hsumm_int l hl).comp_injective (add_left_injective 1)) (hsumm_g.mul_left c₂)
      simpa only [show l + (k + 1) = l + 1 + k by omega,
        show l + (k + 1) + 1 = l + 1 + k + 1 by omega] using
        (hunit_bounds (l + 1 + k) (by omega)).2
    have hg0_le : g l ≤ c₄ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) := by
      have hterm0 : g ((l + 1 : ℕ) : ℝ) ≤ ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) := by
        simpa using hsumm_g.le_tsum 0
          (fun k _ ↦ hg_nn _ (by exact_mod_cast (by omega : 1 ≤ l + 1 + k)))
      rw [show ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 by push_cast; ring] at hterm0
      exact (hg_step0 l hl).trans (mul_le_mul_of_nonneg_left hterm0 hc₄.le)
    have hsum_add := add_le_add (h0.trans (mul_le_mul_of_nonneg_left hg0_le hc₂.le)) htail
    linarith [show K₂ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) =
      c₂ * (c₄ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ)) +
        c₂ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) by dsimp [K₂]; ring]
  refine ⟨?_, hint_le⟩
  have h1 : 1 / c₃ * ∑' k : ℕ, g ((l + 1 + k : ℕ) : ℝ) ≤ ∫ t in Ioi (l : ℝ), g t := by
    rw [one_div_mul_eq_div, div_le_iff₀ hc₃]; linarith
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (tsum_nonneg (fun k ↦ hg_nn _
    (by exact_mod_cast (by omega : 1 ≤ l + 1 + k))))).trans h1

private lemma antitoneOn_aestronglyMeasurable_Ioi {ψ : ℝ → ℝ} (hanti : AntitoneOn ψ (Ici 1))
    {l : ℝ} (hl : 1 ≤ l) : AEStronglyMeasurable ψ (volume.restrict (Ioi l)) := by
  have hu : Ioi l = ⋃ k : ℕ, Ioc (l + k) (l + k + 1) := (iUnion_Ioc_nat_add l).symm
  rw [hu, aestronglyMeasurable_iUnion_iff]; intro k
  have hk1 : 1 ≤ l + k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  exact (by rw [uIcc_of_le (by linarith)]; exact hanti.mono (Icc_subset_Ici_of_le hk1) :
    AntitoneOn ψ (uIcc (l + k) (l + k + 1))).intervalIntegrable.aestronglyMeasurable

private lemma aestronglyMeasurable_rpow_mul_antitone_rpow_Ioi {ψ : ℝ → ℝ}
    (hanti : AntitoneOn ψ (Ici 1)) {d s l : ℝ} (hl : 1 ≤ l) :
    AEStronglyMeasurable (fun t ↦ t ^ (d - 1) * ψ t ^ s) (volume.restrict (Ioi l)) :=
  (continuousOn_id.rpow_const (fun t ht ↦ Or.inl (by dsimp; linarith [mem_Ioi.mp ht])))
    |>.aestronglyMeasurable measurableSet_Ioi |>.mul
    ((antitoneOn_aestronglyMeasurable_Ioi hanti hl).aemeasurable.pow_const s).aestronglyMeasurable

private lemma rpow_mul_antitone_rpow_integrableOn_Ioi {ψ : ℝ → ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) (hanti : AntitoneOn ψ (Ici 1)) {d s p u₀ l : ℝ}
    (hs : 0 < s) (hu₀1 : 1 ≤ u₀) (hl1 : 1 ≤ l) (hlu₀ : l ≤ u₀) (hps : d < p * s)
    (hpow : ∀ t ≥ u₀, ψ t ≤ ψ u₀ * (u₀ / t) ^ p) :
    IntegrableOn (fun t ↦ t ^ (d - 1) * ψ t ^ s) (Ioi l) := by
  have hint_u₀ : IntegrableOn (fun t ↦ t ^ (d - 1) * ψ t ^ s) (Ioi u₀) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : d - 1 - p * s < -1)
      (by linarith : 0 < u₀)).const_mul (u₀ ^ (p * s) * ψ u₀ ^ s)).mono'
      ((aestronglyMeasurable_rpow_mul_antitone_rpow_Ioi hanti hl1).mono_set
        (Ioi_subset_Ioi hlu₀)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htu : u₀ ≤ t := le_of_lt (mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos (hpos t (hu₀1.trans htu)) s).le)]
    exact rpow_mul_antitone_rpow_dom_bound hpos hs hu₀1 htu (hpow t htu)
  rcases eq_or_lt_of_le hlu₀ with heq | hlt
  · rwa [heq]
  · rw [← Ioc_union_Ioi_eq_Ioi hlt.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
      (intervalIntegrable_rpow_mul_antitone_rpow hpos hanti hs hl1 hlt.le)).union hint_u₀

private lemma rpow_mul_antitone_rpow_unit_bounds {ψ : ℝ → ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) (hanti : AntitoneOn ψ (Ici 1)) {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s)
    (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
    t ^ (d - 1) * ψ t ^ s ≤ (2 : ℝ) ^ (d - 1) * ((m : ℝ) ^ (d - 1) * ψ m ^ s) ∧
      ((m + 1 : ℕ) : ℝ) ^ (d - 1) * ψ ((m + 1 : ℕ) : ℝ) ^ s ≤
        (2 : ℝ) ^ (d - 1) * (t ^ (d - 1) * ψ t ^ s) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have htm : (m : ℝ) ≤ t := ht.1
  have htm1 : t ≤ (m : ℝ) + 1 := by push_cast at ht; exact ht.2
  have hm1_ge1 : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  refine ⟨?_, ?_⟩
  · have hpow : t ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
      rw [← Real.mul_rpow zero_le_two hm_pos.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (sub_nonneg.mpr hd)
    have hψs : ψ t ^ s ≤ ψ m ^ s := Real.rpow_le_rpow (hpos t (hm1.trans htm)).le
      (hanti (mem_Ici.mpr hm1) (mem_Ici.mpr (hm1.trans htm)) htm) hs.le
    exact (mul_le_mul hpow hψs (Real.rpow_nonneg (hpos t (hm1.trans htm)).le _)
      (by positivity)).trans_eq (by ring)
  · have hpow : ((m + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * t ^ (d - 1) := by
      rw [← Real.mul_rpow zero_le_two (by linarith)]
      refine Real.rpow_le_rpow (by positivity) ?_ (sub_nonneg.mpr hd); push_cast; linarith
    have hψs : ψ ((m + 1 : ℕ) : ℝ) ^ s ≤ ψ t ^ s := Real.rpow_le_rpow (hpos _ hm1_ge1).le
      (hanti (mem_Ici.mpr (hm1.trans htm)) (mem_Ici.mpr hm1_ge1) (by push_cast; exact htm1)) hs.le
    exact (mul_le_mul hpow hψs (Real.rpow_nonneg (hpos _ hm1_ge1).le _)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by linarith) _))).trans_eq
      (by ring)

private lemma tail_tsum_cast_asymp {ψ : ℝ → ℝ} {d s : ℝ}
    (h : IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), t ^ (d - 1) * ψ t ^ s)
      (fun l : ℕ ↦ ∑' k : ℕ, (((l + 1 + k : ℕ) : ℝ) ^ (d - 1) * ψ ((l + 1 + k : ℕ) : ℝ) ^ s))) :
    IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), t ^ (d - 1) * ψ t ^ s)
      (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s)) := by
  refine isAsympOrder_trans h (isAsympOrder_iff.mpr ⟨1, 1, zero_lt_one, le_rfl, 0, fun l _ ↦ ?_⟩)
  have htsum_eq : ∑' k : ℕ, (((l + 1 + k : ℕ) : ℝ) ^ (d - 1) * ψ ((l + 1 + k : ℕ) : ℝ) ^ s) =
      ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s) := by
    refine tsum_congr (fun k ↦ ?_); push_cast; ring
  rw [htsum_eq]; exact ⟨by linarith, by linarith⟩

/-! ### 2. $\Delta_2$-Decay Integral and Discrete-Sum Asymptotics -/

/-- Integral and discrete-sum asymptotics for $\Delta_2$-decay functions (and power-decay tail
integrals and series): for $\psi$ with $\Delta_2$-decay, $d \ge 1$, and $s > 0$,
$\int_1^l t^{d-1}\psi(t)^{-s}\,\mathrm{d}t \asymp \sum_{k=1}^l k^{d-1}\psi(k)^{-s} \asymp
l^d \psi(l)^{-s}$; under a power-decay lower bound of exponent $\beta > d/s$,
$\int_l^\infty t^{d-1}\psi(t)^s\,\mathrm{d}t \asymp
\sum_{k=0}^\infty (l+1+k)^{d-1}\psi(l+1+k)^s \asymp l^d \psi(l)^s$. -/
theorem integral_sum_asymp_delta2 {ψ : ℝ → ℝ} (hψ : IsDelta2Decay ψ)
    {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) :
    IsAsympOrder (fun l : ℕ ↦ ∫ t in (1 : ℝ)..(l : ℝ), t ^ (d - 1) / ψ t ^ s)
      (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ (d - 1) / ψ k ^ s) ∧
    IsAsympOrder (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ (d - 1) / ψ k ^ s)
      (fun l : ℕ ↦ (l : ℝ) ^ d / ψ l ^ s) ∧
    (∀ {ψ' : ℝ → ℝ} {t₀ β : ℝ}, HasPowerDecayLowerBound ψ ψ' t₀ β → d / s < β →
      IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), t ^ (d - 1) * ψ t ^ s)
        (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s)) ∧
      IsAsympOrder (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s))
        (fun l : ℕ ↦ (l : ℝ) ^ d * ψ l ^ s)) := by
  obtain ⟨hpos, hanti, K₃, hK₃, hdouble⟩ := isDelta2Decay_iff.mp hψ
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  set f : ℝ → ℝ := fun t ↦ t ^ (d - 1) / ψ t ^ s
  have hf_mono : MonotoneOn f (Ici 1) := rpow_div_rpow_monotoneOn hpos hanti hd hs
  have hf_nn : ∀ t ≥ 1, 0 ≤ f t := fun t ht ↦
    div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_pos_of_pos (hpos t ht) s).le
  have hint_pow_on : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (d - 1)) volume a b := fun {a b} ha hab ↦
    (continuousOn_id.rpow_const (fun t ht ↦ Or.inl (by
      rw [uIcc_of_le hab] at ht; dsimp; linarith [ht.1]))).intervalIntegrable
  have hterm_ge : ∀ l : ℕ, 2 ≤ l →
      (2 : ℝ) ^ (-(d - 1)) * K₃ ^ (-s) * ((l : ℝ) ^ (d - 1) / ψ l ^ s) ≤
        ((l - 1 : ℕ) : ℝ) ^ (d - 1) / ψ ((l - 1 : ℕ) : ℝ) ^ s := by
    intro l hl
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hlm1 : 1 ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - 1)
    have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    have hpow : (2 : ℝ) ^ (-(d - 1)) * (l : ℝ) ^ (d - 1) ≤ ((l - 1 : ℕ) : ℝ) ^ (d - 1) := by
      rw [two_rpow_neg_sub_one_mul (by linarith) d]
      exact Real.rpow_le_rpow (by positivity) (by rw [hcast]; linarith) (sub_nonneg.mpr hd)
    have hψs : ψ ((l - 1 : ℕ) : ℝ) ^ s ≤ K₃ ^ s * ψ l ^ s :=
      rpow_le_mul_rpow (by linarith) (hpos _ hlm1).le (hpos l hl1).le hs.le
        ((hdouble _ hlm1).trans (mul_le_mul_of_nonneg_left
          (hanti (mem_Ici.mpr hl1) (mem_Ici.mpr (by linarith)) (by linarith)) (by linarith)))
    calc (2 : ℝ) ^ (-(d - 1)) * K₃ ^ (-s) * ((l : ℝ) ^ (d - 1) / ψ l ^ s)
        = ((2 : ℝ) ^ (-(d - 1)) * (l : ℝ) ^ (d - 1)) / (K₃ ^ s * ψ l ^ s) := by
            rw [Real.rpow_neg (by linarith : 0 ≤ K₃), ← div_eq_mul_inv]; ring
      _ ≤ ((l - 1 : ℕ) : ℝ) ^ (d - 1) / ψ ((l - 1 : ℕ) : ℝ) ^ s :=
          div_le_div₀ (Real.rpow_nonneg (by linarith) _) hpow
            (Real.rpow_pos_of_pos (hpos _ hlm1) s) hψs
  have h1 : IsAsympOrder (fun l : ℕ ↦ ∫ t in (1 : ℝ)..(l : ℝ), f t)
      (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, f k) := by
    set c₀ : ℝ := (2 : ℝ) ^ (-(d - 1)) * K₃ ^ (-s)
    have hc₀ : 0 < c₀ :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by linarith) _)
    refine isAsympOrder_iff.mpr ⟨c₀ / (1 + c₀), 1, div_pos hc₀ (by linarith), ?_, 2, fun l hl ↦ ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · obtain ⟨hlow, hhigh⟩ := monotoneOn_sum_int_bounds hf_mono hf_nn hl
      have hsum_split : ∑ k ∈ Finset.Icc 1 l, f k = (∑ k ∈ Finset.Icc 1 (l - 1), f k) + f l := by
        have h := Finset.sum_Icc_succ_top (by omega : 1 ≤ l - 1 + 1) (f := fun k : ℕ ↦ f k)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at h
      have hfl_le : c₀ * f l ≤ ∫ t in (1 : ℝ)..(l : ℝ), f t :=
        (hterm_ge l hl).trans ((Finset.single_le_sum (f := fun k : ℕ ↦ f k)
          (fun k hk ↦ hf_nn k (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hlow)
      refine ⟨?_, by linarith⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), hsum_split]; nlinarith
  have h2 : IsAsympOrder (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, f k)
      (fun l : ℕ ↦ (l : ℝ) ^ d / ψ l ^ s) := by
    refine isAsympOrder_trans (isAsympOrder_symm h1) ?_
    set c₁ : ℝ := K₃ ^ (-s) * ((1 - (2 : ℝ) ^ (-d)) / d)
    have h2d : (2 : ℝ) ^ (-d) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd0)
    have hc₁ : 0 < c₁ :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (div_pos (sub_pos.mpr h2d) hd0)
    refine isAsympOrder_iff.mpr ⟨c₁, 1 / d, hc₁, ?_, 2, fun l hl ↦ ?_⟩
    · have : c₁ ≤ 1 * ((1 - 0) / d) :=
        mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hK₃ (neg_nonpos.mpr hs.le))
          (div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos two_pos (-d)]) hd0.le)
          (div_nonneg (sub_nonneg.mpr h2d.le) hd0.le) zero_le_one
      linarith
    · have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hl0 : 0 < (l : ℝ) := by linarith
      have hint_f : IntervalIntegrable f volume (1 : ℝ) (l : ℝ) :=
        (hf_mono.mono (uIcc_subset_Ici_of_le le_rfl hl1)).intervalIntegrable
      refine ⟨?_, ?_⟩
      · have hl2 : 1 ≤ (l : ℝ) / 2 := by
          have : (2 : ℝ) ≤ l := by exact_mod_cast hl
          linarith
        have hmid_le : (l : ℝ) / 2 ≤ l := by linarith
        have hsplit : ∫ t in (1 : ℝ)..(l : ℝ), f t =
            (∫ t in (1 : ℝ)..((l : ℝ) / 2), f t) + ∫ t in ((l : ℝ) / 2)..(l : ℝ), f t :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hf_mono.mono (uIcc_subset_Ici_of_le le_rfl hl2)).intervalIntegrable)
            ((hf_mono.mono (uIcc_subset_Ici_of_le hl2 hmid_le)).intervalIntegrable)).symm
        have ha_nn : 0 ≤ ∫ t in (1 : ℝ)..((l : ℝ) / 2), f t :=
          intervalIntegral.integral_nonneg hl2 (fun t ht ↦ hf_nn t ht.1)
        have hb_ge : K₃ ^ (-s) / ψ l ^ s * ∫ t in ((l : ℝ) / 2)..(l : ℝ), t ^ (d - 1) ≤
            ∫ t in ((l : ℝ) / 2)..(l : ℝ), f t := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hmid_le ((hint_pow_on hl2 hmid_le).const_mul _)
            ((hf_mono.mono (uIcc_subset_Ici_of_le hl2 hmid_le)).intervalIntegrable) (fun t ht ↦ ?_)
          have ht1 : 1 ≤ t := hl2.trans ht.1
          have hψts : ψ t ^ s ≤ K₃ ^ s * ψ l ^ s :=
            rpow_le_mul_rpow (by linarith) (hpos t ht1).le (hpos l hl1).le hs.le
              ((hanti (mem_Ici.mpr hl2) (mem_Ici.mpr ht1) ht.1).trans
                (by simpa [two_mul] using hdouble ((l : ℝ) / 2) hl2))
          calc K₃ ^ (-s) / ψ l ^ s * t ^ (d - 1)
              = t ^ (d - 1) / (K₃ ^ s * ψ l ^ s) := by
                  rw [Real.rpow_neg (by linarith : 0 ≤ K₃), div_eq_mul_inv]; ring
            _ ≤ f t := div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
                (Real.rpow_pos_of_pos (hpos t ht1) s) hψts
        rw [integral_rpow_sub_one_of_pos_le hd,
          show (l : ℝ) ^ d - ((l : ℝ) / 2) ^ d = (1 - (2 : ℝ) ^ (-d)) * (l : ℝ) ^ d by
            rw [div_eq_mul_inv, Real.mul_rpow hl0.le (by positivity), Real.inv_rpow zero_le_two,
              Real.rpow_neg zero_le_two]; ring] at hb_ge
        calc c₁ * ((l : ℝ) ^ d / ψ l ^ s)
            = K₃ ^ (-s) / ψ l ^ s * ((1 - (2 : ℝ) ^ (-d)) * (l : ℝ) ^ d / d) := by ring
          _ ≤ ∫ t in (1 : ℝ)..(l : ℝ), f t := by linarith
      · have hub : ∫ t in (1 : ℝ)..(l : ℝ), f t ≤
            (1 / ψ l ^ s) * ∫ t in (1 : ℝ)..(l : ℝ), t ^ (d - 1) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hl1 hint_f
            ((hint_pow_on le_rfl hl1).const_mul _) (fun t ht ↦ ?_)
          have hψts : ψ l ^ s ≤ ψ t ^ s :=
            Real.rpow_le_rpow (hpos l hl1).le
              (hanti (mem_Ici.mpr ht.1) (mem_Ici.mpr hl1) ht.2) hs.le
          exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith [ht.1]) _)
            (Real.rpow_pos_of_pos (hpos l hl1) s) hψts).trans_eq (by ring)
        rw [integral_rpow_sub_one_of_pos_le hd, Real.one_rpow] at hub
        calc ∫ t in (1 : ℝ)..(l : ℝ), f t ≤ 1 / ψ l ^ s * (((l : ℝ) ^ d - 1) / d) := hub
          _ ≤ 1 / d * ((l : ℝ) ^ d / ψ l ^ s) := by
              have h1 : ((l : ℝ) ^ d - 1) / d ≤ (l : ℝ) ^ d / d :=
                div_le_div_of_nonneg_right (by linarith) hd0.le
              calc 1 / ψ l ^ s * (((l : ℝ) ^ d - 1) / d)
                  ≤ 1 / ψ l ^ s * ((l : ℝ) ^ d / d) :=
                    mul_le_mul_of_nonneg_left h1
                      (one_div_nonneg.mpr (Real.rpow_nonneg (hpos l hl1).le s))
                _ = 1 / d * ((l : ℝ) ^ d / ψ l ^ s) := by ring
  refine ⟨h1, h2, ?_⟩
  intro ψ' t₀ β hp hβ_gt
  obtain ⟨ht₀1, _, _, _, _⟩ := hasPowerDecayLowerBound_iff.mp hp
  set g : ℝ → ℝ := fun t ↦ t ^ (d - 1) * ψ t ^ s
  have hg_nn : ∀ t ≥ 1, 0 ≤ g t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_pos_of_pos (hpos t ht) s).le
  have hg_int_unit : ∀ m : ℕ, 1 ≤ m → IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
    fun m hm ↦ intervalIntegrable_rpow_mul_antitone_rpow hpos hanti hs
      (by exact_mod_cast hm) (by exact_mod_cast (by omega : m ≤ m + 1))
  have hβs_gt : d < β * s := by rwa [div_lt_iff₀ hs] at hβ_gt
  have hexp_lt : d - 1 - β * s < -1 := by linarith
  have hg_int_Ioi : ∀ l : ℕ, 1 ≤ l → IntegrableOn g (Ioi (l : ℝ)) := fun l hl ↦
    rpow_mul_antitone_rpow_integrableOn_Ioi hpos hanti hs (ht₀1.trans (le_max_left t₀ l))
      (by exact_mod_cast hl) (le_max_right t₀ l) hβs_gt
      (fun t ht ↦ delta2_power_bound hψ hp (le_max_left t₀ l) ht)
  have htail_bridge : IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), g t)
      (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s)) :=
    tail_tsum_cast_asymp <| tail_integral_asymp_tsum (g := g) (c₂ := 2 ^ (d - 1))
      (c₃ := 2 ^ (d - 1)) (c₄ := K₃ ^ s) (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by linarith) _)
      hg_nn hg_int_unit hg_int_Ioi
      (fun m hm _ ht ↦ rpow_mul_antitone_rpow_unit_bounds hpos hanti hd hs m hm ht)
      (fun l hl ↦ by
        have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl
        have hpow : (l : ℝ) ^ (d - 1) ≤ ((l + 1 : ℕ) : ℝ) ^ (d - 1) :=
          Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (sub_nonneg.mpr hd)
        have hψs : ψ l ^ s ≤ K₃ ^ s * ψ ((l + 1 : ℕ) : ℝ) ^ s :=
          rpow_le_mul_rpow (by linarith) (hpos l hl1).le
            (hpos _ (by exact_mod_cast (by omega : 1 ≤ l + 1))).le hs.le
            ((hdouble l hl1).trans (mul_le_mul_of_nonneg_left
              (hanti (mem_Ici.mpr (by exact_mod_cast (by omega : 1 ≤ l + 1)))
                (mem_Ici.mpr (by linarith)) (by push_cast; linarith)) (by linarith)))
        exact (mul_le_mul hpow hψs (Real.rpow_nonneg (hpos l hl1).le _)
          (by positivity)).trans_eq (by dsimp [g]; push_cast; ring))
  refine ⟨htail_bridge, isAsympOrder_trans (isAsympOrder_symm htail_bridge) ?_⟩
  set c_low : ℝ := K₃ ^ (-s) * ((2 ^ d - 1) / d)
  set c_high : ℝ := 1 / (β * s - d)
  have hc_low : 0 < c_low := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hd0)) hd0)
  have hc_high : 0 < c_high := one_div_pos.mpr (sub_pos.mpr hβs_gt)
  set N₀ : ℕ := max ⌈t₀⌉₊ 1
  refine isAsympOrder_iff.mpr ⟨min c_low c_high, c_high, lt_min hc_low hc_high,
    min_le_right _ _, N₀, fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hl)
  have hlt₀ : t₀ ≤ (l : ℝ) :=
    (Nat.le_ceil t₀).trans (by exact_mod_cast (le_trans (le_max_left _ _) hl))
  have hl0 : 0 < (l : ℝ) := by linarith
  have hnn : 0 ≤ (l : ℝ) ^ d * ψ l ^ s :=
    mul_nonneg (Real.rpow_nonneg hl0.le _) (Real.rpow_pos_of_pos (hpos l hl1) s).le
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans ?_, ?_⟩
  · have hl2 : (l : ℝ) ≤ 2 * (l : ℝ) := by linarith
    have hlow_Ioc : K₃ ^ (-s) * ψ l ^ s * ∫ t in (l : ℝ)..(2 * (l : ℝ)), t ^ (d - 1) ≤
        ∫ t in (l : ℝ)..(2 * (l : ℝ)), g t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hl2 ((hint_pow_on hl1 hl2).const_mul _)
        (intervalIntegrable_rpow_mul_antitone_rpow hpos hanti hs hl1 hl2) (fun t ht ↦ ?_)
      have ht1 : 1 ≤ t := hl1.trans ht.1
      have hψls : ψ l ^ s ≤ K₃ ^ s * ψ t ^ s :=
        rpow_le_mul_rpow (by linarith) (hpos l hl1).le (hpos t ht1).le hs.le
          ((hdouble l hl1).trans (mul_le_mul_of_nonneg_left
            (hanti (mem_Ici.mpr ht1) (mem_Ici.mpr (by linarith)) ht.2) (by linarith)))
      calc K₃ ^ (-s) * ψ l ^ s * t ^ (d - 1)
          = t ^ (d - 1) * (ψ l ^ s / K₃ ^ s) := by
              rw [Real.rpow_neg (by linarith : 0 ≤ K₃)]; ring
        _ ≤ t ^ (d - 1) * ψ t ^ s :=
            mul_le_mul_of_nonneg_left (by
              rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) s)]; linarith)
              (Real.rpow_nonneg (by linarith) _)
    rw [integral_rpow_sub_one_of_pos_le hd, Real.mul_rpow zero_le_two hl0.le] at hlow_Ioc
    calc c_low * ((l : ℝ) ^ d * ψ l ^ s)
        = K₃ ^ (-s) * ψ l ^ s * ((2 ^ d * (l : ℝ) ^ d - (l : ℝ) ^ d) / d) := by ring
      _ ≤ ∫ t in Ioi (l : ℝ), g t := hlow_Ioc.trans (intervalIntegral_le_setIntegral_Ioi hl2
          (hg_int_Ioi l (le_trans (le_max_right _ _) hl)) (fun t ht ↦ hg_nn t (by linarith)))
  · have hdom : IntegrableOn (fun t : ℝ ↦ ((l : ℝ) ^ (β * s) * ψ l ^ s) * t ^ (d - 1 - β * s))
        (Ioi (l : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt hl0).const_mul _
    have hmono := setIntegral_mono_on (hg_int_Ioi l (le_trans (le_max_right _ _) hl)) hdom
      measurableSet_Ioi (fun t ht ↦ ?_)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt hl0] at hmono
      rw [show d - 1 - β * s + 1 = d - β * s by ring] at hmono
      have hcalc : ((l : ℝ) ^ (β * s) * ψ l ^ s) * (-(l : ℝ) ^ (d - β * s) / (d - β * s)) =
          c_high * ((l : ℝ) ^ d * ψ l ^ s) := by
        rw [show -(l : ℝ) ^ (d - β * s) / (d - β * s) = (l : ℝ) ^ (d - β * s) / (β * s - d) by
          rw [← neg_div_neg_eq]; ring]
        calc ((l : ℝ) ^ (β * s) * ψ l ^ s) * ((l : ℝ) ^ (d - β * s) / (β * s - d))
            = ((l : ℝ) ^ (β * s) * (l : ℝ) ^ (d - β * s)) * ψ l ^ s * (1 / (β * s - d)) := by ring
          _ = c_high * ((l : ℝ) ^ d * ψ l ^ s) := by
              rw [← Real.rpow_add hl0, add_sub_cancel]; dsimp [c_high]; ring
      linarith
    · have htl : (l : ℝ) ≤ t := le_of_lt (mem_Ioi.mp ht)
      exact rpow_mul_antitone_rpow_dom_bound hpos hs hl1 htl (delta2_power_bound hψ hp hlt₀ htl)

/-! ### 3. Sub-Exponential and Exponential Convex Null-Decay Asymptotics -/

private lemma monotoneOn_sum_asymp_integral_of_top_le {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ici 1)) (hf_nn : ∀ t ≥ 1, 0 ≤ f t)
    {C : ℝ} {N₀ : ℕ} (hC : 0 < C) (hN₀ : 2 ≤ N₀)
    (htop : ∀ l : ℕ, N₀ ≤ l → f l ≤ C * ∫ t in (1 : ℝ)..(l : ℝ), f t) :
    IsAsympOrder (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, f k)
      (fun l : ℕ ↦ ∫ t in (1 : ℝ)..(l : ℝ), f t) := by
  refine isAsympOrder_iff.mpr ⟨1, 1 + C, zero_lt_one, by linarith, N₀, fun l hl ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := monotoneOn_sum_int_bounds hf_mono hf_nn (hN₀.trans hl)
  have hsum_split : ∑ k ∈ Finset.Icc 1 l, f k = (∑ k ∈ Finset.Icc 1 (l - 1), f k) + f l := by
    have h := Finset.sum_Icc_succ_top (by omega : 1 ≤ l - 1 + 1) (f := fun k : ℕ ↦ f k)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at h
  have hfl := htop l hl
  refine ⟨by linarith, ?_⟩
  rw [hsum_split]; linarith

private lemma subExp_or_exp_power_dom {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') {u t : ℝ} (hu : 1 ≤ u) (hut : u ≤ t) :
    ψ t ≤ ψ u * (u / t) ^ (decayElasticity ψ ψ' u)⁻¹ := by
  have hnull := subExp_or_exp_nullDecay hψ
  obtain ⟨hpos, _, _, _⟩ := isConvexNullDecay_iff.mp hnull
  have hanti_el := subExp_or_exp_antitoneOn_elasticity hψ
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hψu : 0 < ψ u := hpos u hu
  have hdu : 0 < |ψ' u| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hu).ne
  set p : ℝ := (decayElasticity ψ ψ' u)⁻¹
  have hp_eq : p = (ψ u / |ψ' u| / u)⁻¹ := by dsimp [p]; rw [div_mul_eq_div_div_swap]
  have hint_lhs := isConvexNullDecay_integral_abs_deriv_div_self hnull hu hut
  have hint_rhs : ∫ x in u..t, p * x⁻¹ = p * (Real.log t - Real.log u) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos_le hu0 hut]
  have hle_int : ∫ x in u..t, p * x⁻¹ ≤ ∫ x in u..t, (|ψ' x| / ψ x) := by
    have h2 : IntervalIntegrable (fun x : ℝ ↦ p * x⁻¹) volume u t :=
      (continuousOn_inv₀.mono (fun x hx ↦ by
        rw [uIcc_of_le hut] at hx; change x ≠ 0; linarith [hx.1])).intervalIntegrable.const_mul p
    refine intervalIntegral.integral_mono_on hut h2
      (intervalIntegrable_abs_deriv_div_self hnull hu hut) (fun x hx ↦ ?_)
    have hx1 : 1 ≤ x := hu.trans hx.1
    have hx0 : 0 < x := by linarith
    have hψx : 0 < ψ x := hpos x hx1
    have hdx : 0 < |ψ' x| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hx1).ne
    have hel_le := hanti_el (mem_Ici.mpr hu) (mem_Ici.mpr hx1) hx.1
    simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at hel_le
    have hinv_le : p ≤ |ψ' x| / ψ x * x := by
      have h3 := inv_anti₀ (div_pos (div_pos hψx hdx) hx0) hel_le
      rw [hp_eq]; convert h3 using 1; field_simp [hψx.ne', hdx.ne', hx0.ne']
    rw [le_div_iff₀ hψx]
    calc p * x⁻¹ * ψ x = (p * ψ x) / x := by ring
      _ ≤ (|ψ' x| / ψ x * x * ψ x) / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hψx.le) hx0.le
      _ = |ψ' x| := by field_simp [hψx.ne', hx0.ne']
  rw [hint_lhs, hint_rhs] at hle_int
  have hlog_t : Real.log (ψ t) ≤ Real.log (ψ u * (u / t) ^ p) := by
    rw [Real.log_mul hψu.ne' (Real.rpow_pos_of_pos (div_pos hu0 ht0) p).ne',
      Real.log_rpow (div_pos hu0 ht0), Real.log_div hu0.ne' ht0.ne']; linarith
  exact (Real.log_le_log_iff (hpos t (hu.trans hut))
    (mul_pos hψu (Real.rpow_pos_of_pos (div_pos hu0 ht0) p))).mp hlog_t

private lemma exp_neg_linear_integral_bound {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ t in a..b, Real.exp (-c * (b - t)) ≤ c⁻¹ := by
  have hcont : ContinuousOn (fun x ↦ c⁻¹ * Real.exp (-c * (b - x))) (Icc a b) :=
    continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hder : ∀ t ∈ Ioo a b,
      HasDerivWithinAt (fun x ↦ c⁻¹ * Real.exp (-c * (b - x)))
        (Real.exp (-c * (b - t))) (Ioi t) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ -c * (b - x)) c t := by
      convert ((hasDerivAt_id t).const_sub b).const_mul (-c) using 1
      · funext x; simp
      · ring
    convert (h1.exp.const_mul c⁻¹).hasDerivWithinAt using 1; field_simp [hc.ne']
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-c * (b - t))) volume a b :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont hder hint,
    show -c * (b - b) = 0 by ring, Real.exp_zero]
  have hnn : 0 ≤ c⁻¹ * Real.exp (-c * (b - a)) :=
    mul_nonneg (inv_nonneg.mpr hc.le) (Real.exp_pos _).le
  linarith

/-- Integral and discrete-sum asymptotics for sub-exponential and exponential convex
null-decay functions: for $\psi$ in either class, $d \ge 1$, and $s > 0$,
$\int_1^l t^{d-1}\psi(t)^{-s}\,\mathrm{d}t \asymp \sum_{k=1}^l k^{d-1}\psi(k)^{-s} \asymp
l^d \varepsilon(l) \psi(l)^{-s}$ and
$\int_l^\infty t^{d-1}\psi(t)^s\,\mathrm{d}t \asymp
\sum_{k=0}^\infty (l+1+k)^{d-1}\psi(l+1+k)^s \asymp l^d \psi(l)^s \varepsilon(l)$. -/
theorem integral_sum_asymp_subExp_or_exp {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ')
    {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) :
    IsAsympOrder (fun l : ℕ ↦ ∫ t in (1 : ℝ)..(l : ℝ), t ^ (d - 1) / ψ t ^ s)
      (fun l : ℕ ↦ (l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) ∧
    IsAsympOrder (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ (d - 1) / ψ k ^ s)
      (fun l : ℕ ↦ (l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) ∧
    IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), t ^ (d - 1) * ψ t ^ s)
      (fun l : ℕ ↦ (l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) ∧
    IsAsympOrder (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s))
      (fun l : ℕ ↦ (l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by
  have hnull := subExp_or_exp_nullDecay hψ
  obtain ⟨hpos, hconv, _, hderiv⟩ := isConvexNullDecay_iff.mp hnull
  have hanti_el := subExp_or_exp_antitoneOn_elasticity hψ
  have htend_el := subExp_or_exp_tendsto_elasticity hψ
  obtain ⟨c_h, hc_h, hratio_lb⟩ := subExp_or_exp_ratio_lower_bound hψ
  have hanti := isConvexNullDecay_antitoneOn hnull
  have hcont := isConvexNullDecay_continuousOn hnull
  have hel_pos : ∀ t ≥ 1, 0 < decayElasticity ψ ψ' t := fun t ht ↦
    div_pos (hpos t ht) (mul_pos (by linarith)
      (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht).ne))
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have h2_pow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := rpow_eq_rpow_sub_one_mul two_pos d
  set f : ℝ → ℝ := fun t ↦ t ^ (d - 1) / ψ t ^ s
  have hf_mono : MonotoneOn f (Ici 1) := rpow_div_rpow_monotoneOn hpos hanti hd hs
  have hf_nn : ∀ t ≥ 1, 0 ≤ f t := fun t ht ↦
    div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_pos_of_pos (hpos t ht) s).le
  have hint_f_unit : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable f volume a b :=
    fun a b ha hab ↦ (hf_mono.mono (uIcc_subset_Ici_of_le ha hab)).intervalIntegrable
  obtain ⟨N_el, hN_el⟩ := eventually_atTop.mp
    (htend_el.eventually (gt_mem_nhds (lt_min zero_lt_one (div_pos hs (by linarith : 0 < d + 1)))))
  have hgrow_ub : ∃ c_high : ℝ, 0 < c_high ∧ ∀ l : ℕ, 2 ≤ l →
      ∫ t in (1 : ℝ)..(l : ℝ), f t ≤
        c_high * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := by
    rcases hψ with hsub | hexp
    · obtain ⟨_, _, _, hmono, _⟩ := isSubExpConvexDecay_iff.mp hsub
      refine ⟨1 / s, one_div_pos.mpr hs, fun l hl ↦ ?_⟩
      have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hl0 : 0 < (l : ℝ) := by linarith
      have hl_pow : (l : ℝ) ^ d = (l : ℝ) ^ (d - 1) * (l : ℝ) := rpow_eq_rpow_sub_one_mul hl0 d
      have hψl : 0 < ψ l := hpos l hl1
      have hdl : 0 < |ψ' l| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hl1).ne
      set w : ℝ → ℝ := fun t ↦ t ^ (d - 1) * (ψ t / |ψ' t|)
      set F : ℝ → ℝ := fun t ↦ (1 / s) * ψ t ^ (-s)
      have hF_cont : ContinuousOn F (Icc 1 (l : ℝ)) :=
        continuousOn_const.mul ((hcont.mono (Icc_subset_Ici_of_le le_rfl)).rpow_const
          (fun t ht ↦ Or.inl (hpos t ht.1).ne'))
      have hF_deriv : ∀ t ∈ Ioo (1 : ℝ) (l : ℝ),
          HasDerivWithinAt F (|ψ' t| / ψ t ^ (s + 1)) (Ioi t) t := by
        intro t ht
        have ht1 : 1 ≤ t := ht.1.le
        have hψt : 0 < ψ t := hpos t ht1
        have hd1 : HasDerivWithinAt (fun x ↦ ψ x ^ (-s))
            ((-s) * ψ t ^ (-s - 1) * ψ' t) (Ioi t) t :=
          ((Real.hasDerivAt_rpow_const (Or.inl hψt.ne')).comp_hasDerivWithinAt t
            ((hderiv t ht1).mono Ioi_subset_Ici_self))
        convert hd1.const_mul (1 / s) using 1
        rw [abs_of_neg (isConvexNullDecay_deriv_neg hnull ht1),
          show (-s - 1 : ℝ) = -(s + 1) by ring, Real.rpow_neg hψt.le]
        field_simp [hs.ne', (Real.rpow_pos_of_pos hψt (s + 1)).ne']
      have hF'_int : IntervalIntegrable (fun t ↦ |ψ' t| / ψ t ^ (s + 1)) volume 1 (l : ℝ) := by
        have hm : IntervalIntegrable (fun t ↦ |ψ' t|) volume 1 (l : ℝ) :=
          ((isConvexNullDecay_antitoneOn_abs_deriv hnull).mono
            (uIcc_subset_Ici_of_le le_rfl hl1)).intervalIntegrable
        have hc' : ContinuousOn (fun t ↦ (ψ t ^ (s + 1))⁻¹) (uIcc 1 (l : ℝ)) := by
          rw [uIcc_of_le hl1]; exact (((hcont.mono (Icc_subset_Ici_of_le le_rfl)).rpow_const
            (fun t ht ↦ Or.inl (hpos t ht.1).ne')).inv₀
            (fun t ht ↦ (Real.rpow_pos_of_pos (hpos t ht.1) _).ne'))
        simpa [div_eq_mul_inv] using hm.mul_continuousOn hc'
      have heq_f : EqOn f (fun t ↦ w t * (|ψ' t| / ψ t ^ (s + 1))) (uIcc 1 (l : ℝ)) := by
        intro t ht; rw [uIcc_of_le hl1] at ht
        have hψt : 0 < ψ t := hpos t ht.1
        have hdt : 0 < |ψ' t| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht.1).ne
        dsimp [f, w]; rw [Real.rpow_add hψt, Real.rpow_one]
        field_simp [hψt.ne', hdt.ne', (Real.rpow_pos_of_pos hψt s).ne']
      have hw_le : ∀ t ∈ Icc (1 : ℝ) (l : ℝ), w t ≤ w l := fun t ht ↦
        mul_le_mul (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (sub_nonneg.mpr hd))
          (hmono (mem_Ici.mpr ht.1) (mem_Ici.mpr hl1) ht.2)
          (div_nonneg (hpos t ht.1).le (abs_nonneg _)) (Real.rpow_nonneg hl0.le _)
      have hF1_nn : 0 ≤ F 1 := mul_nonneg (one_div_nonneg.mpr hs.le)
        (Real.rpow_nonneg (hpos 1 le_rfl).le _)
      calc ∫ t in (1 : ℝ)..(l : ℝ), f t
          = ∫ t in (1 : ℝ)..(l : ℝ), w t * (|ψ' t| / ψ t ^ (s + 1)) :=
            intervalIntegral.integral_congr heq_f
        _ ≤ ∫ t in (1 : ℝ)..(l : ℝ), w l * (|ψ' t| / ψ t ^ (s + 1)) :=
            intervalIntegral.integral_mono_on hl1
              ((hint_f_unit 1 l le_rfl hl1).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc (heq_f.mono uIoc_subset_uIcc)))
              (hF'_int.const_mul _) (fun t ht ↦ mul_le_mul_of_nonneg_right (hw_le t ht)
                (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (hpos t ht.1) _).le))
        _ = w l * (F l - F 1) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hl1 hF_cont hF_deriv hF'_int]
        _ ≤ w l * F l := mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (Real.rpow_nonneg hl0.le _) (div_nonneg hψl.le hdl.le))
        _ = 1 / s * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := by
            dsimp [w, F]; rw [Real.rpow_neg hψl.le, hl_pow]
            field_simp [hs.ne', hl0.ne', hdl.ne', (Real.rpow_pos_of_pos hψl s).ne']
    · obtain ⟨_, _, _, K₄, K₅, hK₄, hK₄₅, hb⟩ := isExpConvexDecay_iff.mp hexp
      have hK₅ : 0 < K₅ := lt_of_lt_of_le hK₄ hK₄₅
      refine ⟨K₅ / (K₄ * s), div_pos hK₅ (mul_pos hK₄ hs), fun l hl ↦ ?_⟩
      have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hl0 : 0 < (l : ℝ) := by linarith
      have hl_pow : (l : ℝ) ^ d = (l : ℝ) ^ (d - 1) * (l : ℝ) := rpow_eq_rpow_sub_one_mul hl0 d
      have hψl : 0 < ψ l := hpos l hl1
      have hdl : 0 < |ψ' l| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hl1).ne
      have hK₄_le : K₄ ≤ (l : ℝ) * decayElasticity ψ ψ' l := by
        have h1 := (hb l hl1).1; rw [le_div_iff₀ hdl] at h1
        simp only [decayElasticity_apply]; field_simp [hl0.ne', hdl.ne']; linarith
      have hint_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(s / K₅) * ((l : ℝ) - t)))
          volume 1 (l : ℝ) :=
        (Real.continuous_exp.comp
          (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn.intervalIntegrable
      have hlin_bound : ∫ t in (1 : ℝ)..(l : ℝ), Real.exp (-(s / K₅) * ((l : ℝ) - t)) ≤ K₅ / s := by
        simpa [inv_div] using exp_neg_linear_integral_bound (div_pos hs hK₅) hl1
      calc ∫ t in (1 : ℝ)..(l : ℝ), f t
          ≤ ∫ t in (1 : ℝ)..(l : ℝ),
              ((l : ℝ) ^ (d - 1) / ψ l ^ s) * Real.exp (-(s / K₅) * ((l : ℝ) - t)) := by
            refine intervalIntegral.integral_mono_on hl1 (hint_f_unit 1 l le_rfl hl1)
              (hint_exp.const_mul _) (fun t ht ↦ ?_)
            have hexp1 := isConvexNullDecay_exp_le_of_ratio_le hnull ht.1 ht.2 hK₅
              (fun x hx ↦ (hb x (ht.1.trans hx.1)).2)
            have hψs : ψ l ^ s ≤ Real.exp (-(s / K₅) * ((l : ℝ) - t)) * ψ t ^ s := by
              have h3 := rpow_le_exp_mul_rpow hψl.le (hpos t ht.1).le hs.le hexp1
              convert h3 using 3; field_simp [hK₅.ne']
            have hdiv_le : 1 / ψ t ^ s ≤ Real.exp (-(s / K₅) * ((l : ℝ) - t)) / ψ l ^ s := by
              rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (hpos t ht.1) s)
                (Real.rpow_pos_of_pos hψl s), one_mul]; linarith
            calc f t ≤ (l : ℝ) ^ (d - 1) * (1 / ψ t ^ s) := by
                  rw [← div_eq_mul_one_div]; exact div_le_div_of_nonneg_right
                    (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (sub_nonneg.mpr hd))
                    (Real.rpow_pos_of_pos (hpos t ht.1) s).le
              _ ≤ (l : ℝ) ^ (d - 1) * (Real.exp (-(s / K₅) * ((l : ℝ) - t)) / ψ l ^ s) :=
                  mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hl0.le _)
              _ = (l : ℝ) ^ (d - 1) / ψ l ^ s * Real.exp (-(s / K₅) * ((l : ℝ) - t)) := by ring
        _ = ((l : ℝ) ^ (d - 1) / ψ l ^ s) *
              ∫ t in (1 : ℝ)..(l : ℝ), Real.exp (-(s / K₅) * ((l : ℝ) - t)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((l : ℝ) ^ (d - 1) / ψ l ^ s) * (K₅ / s) :=
            mul_le_mul_of_nonneg_left hlin_bound
              (div_nonneg (Real.rpow_nonneg hl0.le _) (Real.rpow_pos_of_pos hψl s).le)
        _ ≤ (K₅ / (K₄ * s)) * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := by
            have hmul : (l : ℝ) ^ (d - 1) * K₄ ≤ (l : ℝ) ^ d * decayElasticity ψ ψ' l := by
              rw [hl_pow, mul_assoc]
              exact mul_le_mul_of_nonneg_left hK₄_le (Real.rpow_nonneg hl0.le _)
            calc (l : ℝ) ^ (d - 1) / ψ l ^ s * (K₅ / s)
                = (K₅ / (K₄ * s)) * (((l : ℝ) ^ (d - 1) * K₄) / ψ l ^ s) := by
                    field_simp [hK₄.ne', hs.ne', (Real.rpow_pos_of_pos hψl s).ne']
              _ ≤ (K₅ / (K₄ * s)) * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right hmul (Real.rpow_pos_of_pos hψl s).le)
                    (div_nonneg hK₅.le (mul_nonneg hK₄.le hs.le))
  obtain ⟨c_high_g, hc_high_g, hgrow_ub_spec⟩ := hgrow_ub
  have hgrow_int : IsAsympOrder (fun l : ℕ ↦ ∫ t in (1 : ℝ)..(l : ℝ), f t)
      (fun l : ℕ ↦ (l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := by
    set c_low : ℝ := (2 : ℝ) ^ (-d) * Real.exp (-s)
    have hc_low : 0 < c_low := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
    refine isAsympOrder_iff.mpr ⟨min c_low c_high_g, c_high_g, lt_min hc_low hc_high_g,
      min_le_right _ _, max ⌈N_el⌉₊ 2, fun l hl ↦ ?_⟩
    have hl_ge2 : 2 ≤ l := le_trans (le_max_right _ _) hl
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hl0 : 0 < (l : ℝ) := by linarith
    have hl_pow : (l : ℝ) ^ d = (l : ℝ) ^ (d - 1) * (l : ℝ) := rpow_eq_rpow_sub_one_mul hl0 d
    have hl_Nel : N_el ≤ (l : ℝ) :=
      (Nat.le_ceil N_el).trans (by exact_mod_cast (le_trans (le_max_left _ _) hl))
    have hel_lt1 : decayElasticity ψ ψ' l < 1 :=
      lt_of_lt_of_le (hN_el l hl_Nel) (min_le_left _ _)
    have hψl : 0 < ψ l := hpos l hl1
    have hdl : 0 < |ψ' l| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hl1).ne
    set h_l : ℝ := ψ l / |ψ' l|
    have hh_l : 0 < h_l := div_pos hψl hdl
    have hhl_eq : h_l = (l : ℝ) * decayElasticity ψ ψ' l := by
      dsimp [h_l]; field_simp [hl0.ne', hdl.ne']
    have ha_ge : (l : ℝ) / 2 ≤ (l : ℝ) - (1 / 2) * h_l := by rw [hhl_eq]; nlinarith
    have ha1 : 1 ≤ (l : ℝ) - (1 / 2) * h_l := by
      have hl_ge2' : (2 : ℝ) ≤ l := by exact_mod_cast hl_ge2
      linarith
    have hab : (l : ℝ) - (1 / 2) * h_l ≤ (l : ℝ) := by linarith
    refine ⟨?_, hgrow_ub_spec l hl_ge2⟩
    have hsub_int : ∫ t in ((l : ℝ) - (1 / 2) * h_l)..(l : ℝ), f t ≤
        ∫ t in (1 : ℝ)..(l : ℝ), f t := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_f_unit 1 ((l : ℝ) - (1 / 2) * h_l) le_rfl ha1)
        (hint_f_unit ((l : ℝ) - (1 / 2) * h_l) l ha1 hab)
      have hnn : 0 ≤ ∫ t in (1 : ℝ)..((l : ℝ) - (1 / 2) * h_l), f t :=
        intervalIntegral.integral_nonneg ha1 (fun t ht ↦ hf_nn t ht.1)
      linarith
    have hsub_lb : c_low * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) ≤
        ∫ t in ((l : ℝ) - (1 / 2) * h_l)..(l : ℝ), f t := by
      calc c_low * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s)
          = ∫ _ in ((l : ℝ) - (1 / 2) * h_l)..(l : ℝ),
              ((2 : ℝ) ^ (-(d - 1)) * (l : ℝ) ^ (d - 1) / (Real.exp 1 * ψ l) ^ s) := by
              dsimp [c_low]; rw [intervalIntegral.integral_const, smul_eq_mul,
                show (l : ℝ) - ((l : ℝ) - (1 / 2) * h_l) = (1 / 2) * h_l by ring,
                Real.mul_rpow (Real.exp_pos _).le hψl.le, ← Real.exp_mul, one_mul, hl_pow,
                show (-d : ℝ) = -(d - 1) + (-1 : ℝ) by ring, Real.rpow_add two_pos,
                Real.rpow_neg_one, Real.exp_neg]
              dsimp [h_l]; field_simp [hl0.ne', hdl.ne', (Real.rpow_pos_of_pos hψl s).ne']
        _ ≤ ∫ t in ((l : ℝ) - (1 / 2) * h_l)..(l : ℝ), f t := by
            refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
              (hint_f_unit _ _ ha1 hab) (fun x hx ↦ ?_)
            have hx1 : 1 ≤ x := ha1.trans hx.1
            have hpow : (2 : ℝ) ^ (-(d - 1)) * (l : ℝ) ^ (d - 1) ≤ x ^ (d - 1) := by
              rw [two_rpow_neg_sub_one_mul hl0.le d]
              exact Real.rpow_le_rpow (by positivity) (ha_ge.trans hx.1) (sub_nonneg.mpr hd)
            have hψx_le : ψ x ≤ Real.exp 1 * ψ l := by
              have hexp1 := isConvexNullDecay_le_exp_of_ratio_ge hnull hx1 hx.2
                (half_pos hh_l) (fun y hy ↦ by
                  have hy1 : 1 ≤ y := hx1.trans hy.1
                  have hy0 : 0 < y := by linarith
                  have h1 := hanti_el (mem_Ici.mpr hy1) (mem_Ici.mpr hl1) hy.2
                  simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at h1
                  rw [div_le_div_iff₀ hl0 hy0] at h1; rw [← mul_le_mul_iff_of_pos_right hl0]
                  have : (l : ℝ) / 2 ≤ y := ha_ge.trans (hx.1.trans hy.1); nlinarith)
              have hle1 : -((l : ℝ) - x) / (h_l / 2) ≥ -1 := by
                rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_one (half_pos hh_l)]; linarith [hx.1]
              have h2 : Real.exp (-1) * ψ x ≤ ψ l :=
                (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle1) (hpos x hx1).le).trans hexp1
              rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1)] at h2; linarith
            exact div_le_div₀ (Real.rpow_nonneg (by linarith) _) hpow
              (Real.rpow_pos_of_pos (hpos x hx1) s)
              (Real.rpow_le_rpow (hpos x hx1).le hψx_le hs.le)
    have hnn_rhs : 0 ≤ (l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hl0.le _) (hel_pos l hl1).le)
        (Real.rpow_pos_of_pos hψl s).le
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn_rhs).trans (hsub_lb.trans hsub_int)
  have hgrow_sum : IsAsympOrder (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, f k)
      (fun l : ℕ ↦ (l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := by
    obtain ⟨K₁, K₂, hK₁, hK₁₂, N₁, hN₁⟩ := isAsympOrder_iff.mp hgrow_int
    refine isAsympOrder_trans
      (monotoneOn_sum_asymp_integral_of_top_le hf_mono hf_nn (div_pos one_pos (mul_pos hc_h hK₁))
        (le_max_right N₁ 2) (fun l hl ↦ ?_)) hgrow_int
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hl0 : 0 < (l : ℝ) := by linarith
    have hl_pow : (l : ℝ) ^ d = (l : ℝ) ^ (d - 1) * (l : ℝ) := rpow_eq_rpow_sub_one_mul hl0 d
    obtain ⟨hint_lb, _⟩ := hN₁ l (le_trans (le_max_left _ _) hl)
    have hfl_le : f l ≤ (1 / c_h) * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := by
      have hψl : 0 < ψ l := hpos l hl1
      have hdl : 0 < |ψ' l| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hl1).ne
      dsimp [f]; rw [div_mul_eq_div_div_swap, hl_pow,
        show (l : ℝ) ^ (d - 1) * (l : ℝ) * (ψ l / |ψ' l| / (l : ℝ)) =
          (l : ℝ) ^ (d - 1) * (ψ l / |ψ' l|) by field_simp [hl0.ne']]
      calc (l : ℝ) ^ (d - 1) / ψ l ^ s
          = (1 / c_h) * ((l : ℝ) ^ (d - 1) * c_h / ψ l ^ s) := by field_simp [hc_h.ne']
        _ ≤ (1 / c_h) * ((l : ℝ) ^ (d - 1) * (ψ l / |ψ' l|) / ψ l ^ s) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hratio_lb l hl1) (Real.rpow_nonneg hl0.le _))
              (Real.rpow_pos_of_pos hψl s).le) (one_div_nonneg.mpr hc_h.le)
    have h1 : (l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s ≤
        (1 / K₁) * ∫ t in (1 : ℝ)..(l : ℝ), f t := by
      rw [one_div_mul_eq_div, le_div_iff₀ hK₁]; linarith
    calc f l ≤ (1 / c_h) * ((l : ℝ) ^ d * decayElasticity ψ ψ' l / ψ l ^ s) := hfl_le
      _ ≤ (1 / c_h) * ((1 / K₁) * ∫ t in (1 : ℝ)..(l : ℝ), f t) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hc_h.le)
      _ = 1 / (c_h * K₁) * ∫ t in (1 : ℝ)..(l : ℝ), f t := by ring
  set g : ℝ → ℝ := fun t ↦ t ^ (d - 1) * ψ t ^ s
  have hg_nn : ∀ t ≥ 1, 0 ≤ g t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_pos_of_pos (hpos t ht) s).le
  have hg_int_unit : ∀ m : ℕ, 1 ≤ m → IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
    fun m hm ↦ intervalIntegrable_rpow_mul_antitone_rpow hpos hanti hs
      (by exact_mod_cast hm) (by exact_mod_cast (by omega : m ≤ m + 1))
  have hg_int_Ioi_of_Nel : ∀ u : ℝ, max N_el 1 ≤ u → IntegrableOn g (Ioi u) := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
    have hel_u : decayElasticity ψ ψ' u < s / (d + 1) :=
      lt_of_lt_of_le (hN_el u (le_trans (le_max_left _ _) hu)) (min_le_right _ _)
    have hmsu : d < (decayElasticity ψ ψ' u)⁻¹ * s := by
      rw [lt_div_iff₀ (by linarith : 0 < d + 1)] at hel_u
      rw [inv_mul_eq_div, lt_div_iff₀ (hel_pos u hu1)]; linarith [hel_pos u hu1]
    exact rpow_mul_antitone_rpow_integrableOn_Ioi hpos hanti hs hu1 hu1 le_rfl hmsu
      (fun t ht ↦ subExp_or_exp_power_dom hψ hu1 ht)
  have htail_int : IsAsympOrder (fun l : ℕ ↦ ∫ t in Ioi (l : ℝ), g t)
      (fun l : ℕ ↦ (l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by
    set c_low : ℝ := (2 : ℝ) ^ (-s - 1)
    set c_high : ℝ := (2 : ℝ) ^ (d + 2) / s
    have hc_low : 0 < c_low := Real.rpow_pos_of_pos two_pos _
    have hc_high : 0 < c_high := div_pos (Real.rpow_pos_of_pos two_pos _) hs
    refine isAsympOrder_iff.mpr ⟨min c_low c_high, c_high, lt_min hc_low hc_high,
      min_le_right _ _, max ⌈N_el⌉₊ 1, fun l hl ↦ ?_⟩
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hl)
    have hl0 : 0 < (l : ℝ) := by linarith
    have hl_pow : (l : ℝ) ^ d = (l : ℝ) ^ (d - 1) * (l : ℝ) := rpow_eq_rpow_sub_one_mul hl0 d
    have hl_Nel : N_el ≤ (l : ℝ) :=
      (Nat.le_ceil N_el).trans (by exact_mod_cast (le_trans (le_max_left _ _) hl))
    have hel_s : decayElasticity ψ ψ' l < s / (d + 1) :=
      lt_of_lt_of_le (hN_el l hl_Nel) (min_le_right _ _)
    have hψl : 0 < ψ l := hpos l hl1
    have hdl : 0 < |ψ' l| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hl1).ne
    set h_l : ℝ := ψ l / |ψ' l|
    have hh_l : 0 < h_l := div_pos hψl hdl
    have hhl_eq : h_l = (l : ℝ) * decayElasticity ψ ψ' l := by
      dsimp [h_l]; field_simp [hl0.ne', hdl.ne']
    set m : ℝ := (decayElasticity ψ ψ' l)⁻¹
    have hms_gt : d + 1 < m * s := by
      rw [lt_div_iff₀ (by linarith : 0 < d + 1)] at hel_s
      dsimp only [m]; rw [inv_mul_eq_div, lt_div_iff₀ (hel_pos l hl1)]; linarith [hel_pos l hl1]
    have hexp_lt : d - 1 - m * s < -1 := by linarith
    have hg_int_Ioi : IntegrableOn g (Ioi (l : ℝ)) := hg_int_Ioi_of_Nel l (max_le hl_Nel hl1)
    refine ⟨?_, ?_⟩
    · set b : ℝ := (l : ℝ) + (1 / 2) * h_l
      have hlb : (l : ℝ) ≤ b := by dsimp [b]; linarith
      have hψb_ge : (1 / 2) * ψ l ≤ ψ b := by
        have h1 := (convex_slope_deriv_bounds hconv hderiv hl1
          (by dsimp [b]; linarith : (l : ℝ) < b)).1
        have hneg := isConvexNullDecay_deriv_neg hnull hl1
        rw [le_div_iff₀ (by dsimp [b]; linarith : 0 < b - (l : ℝ))] at h1
        have hmul : ψ' l * (b - (l : ℝ)) = -(1 / 2) * ψ l := by
          dsimp [b, h_l]; rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring
        linarith
      have hlow_ab : c_low * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) ≤
          ∫ t in (l : ℝ)..b, g t := by
        calc c_low * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l)
            = ∫ _ in (l : ℝ)..b, ((l : ℝ) ^ (d - 1) * ((1 / 2) * ψ l) ^ s) := by
                dsimp [c_low]; rw [intervalIntegral.integral_const, smul_eq_mul,
                  show b - (l : ℝ) = (1 / 2) * h_l by dsimp [b]; ring,
                  Real.mul_rpow (by positivity) hψl.le, one_div, Real.inv_rpow zero_le_two,
                  show (-s - 1 : ℝ) = -s + (-1 : ℝ) by ring, Real.rpow_add two_pos,
                  Real.rpow_neg zero_le_two, Real.rpow_neg_one, hl_pow]
                dsimp [h_l]; field_simp [hl0.ne', hdl.ne']
          _ ≤ ∫ t in (l : ℝ)..b, g t := by
              refine intervalIntegral.integral_mono_on hlb intervalIntegrable_const
                (intervalIntegrable_rpow_mul_antitone_rpow hpos hanti hs hl1 hlb) (fun t ht ↦ ?_)
              have hψt_ge : (1 / 2) * ψ l ≤ ψ t :=
                hψb_ge.trans (hanti (mem_Ici.mpr (hl1.trans ht.1))
                  (mem_Ici.mpr (hl1.trans hlb)) ht.2)
              exact mul_le_mul (Real.rpow_le_rpow hl0.le ht.1 (sub_nonneg.mpr hd))
                (Real.rpow_le_rpow (by positivity) hψt_ge hs.le)
                (by positivity) (Real.rpow_nonneg (by linarith [ht.1]) _)
      have hnn_rhs : 0 ≤ (l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hl0.le _) (Real.rpow_pos_of_pos hψl s).le)
          (hel_pos l hl1).le
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn_rhs).trans
        (hlow_ab.trans (intervalIntegral_le_setIntegral_Ioi hlb hg_int_Ioi
          (fun t ht ↦ hg_nn t (by linarith))))
    · have hl2 : (l : ℝ) ≤ 2 * (l : ℝ) := by linarith
      have hint1 : IntegrableOn g (Ioc (l : ℝ) (2 * (l : ℝ))) :=
        hg_int_Ioi.mono_set Ioc_subset_Ioi_self
      have hint2 : IntegrableOn g (Ioi (2 * (l : ℝ))) :=
        hg_int_Ioi.mono_set (Ioi_subset_Ioi hl2)
      rw [show Ioi (l : ℝ) = Ioc (l : ℝ) (2 * (l : ℝ)) ∪ Ioi (2 * (l : ℝ)) from
        (Ioc_union_Ioi_eq_Ioi hl2).symm,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
      have hpart1 : ∫ t in Ioc (l : ℝ) (2 * (l : ℝ)), g t ≤
          ((2 : ℝ) ^ d / s) * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by
        have hdom1 : IntegrableOn (fun t : ℝ ↦
            ((2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) * ψ l ^ s * Real.exp (s / (2 * h_l) * (l : ℝ))) *
              Real.exp (-(s / (2 * h_l)) * t)) (Ioi (l : ℝ)) :=
          (integrableOn_exp_mul_Ioi
            (neg_lt_zero.mpr (div_pos hs (mul_pos two_pos hh_l))) (l : ℝ)).const_mul _
        have hle_Ioi1 : ∫ t in Ioc (l : ℝ) (2 * (l : ℝ)), g t ≤
            ∫ t in Ioi (l : ℝ),
              ((2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) * ψ l ^ s *
                Real.exp (s / (2 * h_l) * (l : ℝ))) * Real.exp (-(s / (2 * h_l)) * t) := by
          have h1 := setIntegral_mono_on hint1 (hdom1.mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc (fun t ht ↦ ?_)
          · refine h1.trans (setIntegral_mono_set hdom1 ?_
              (Filter.Eventually.of_forall fun _ h ↦ Ioc_subset_Ioi_self h))
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; positivity
          · have htl : (l : ℝ) ≤ t := ht.1.le
            have ht1 : 1 ≤ t := hl1.trans htl
            have hpow : t ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) := by
              rw [← Real.mul_rpow zero_le_two hl0.le]
              exact Real.rpow_le_rpow (by linarith) ht.2 (sub_nonneg.mpr hd)
            have hexp_le := isConvexNullDecay_exp_le_of_ratio_le hnull hl1 htl
              (mul_pos two_pos hh_l) (fun x hx ↦ by
                have hx1 : 1 ≤ x := hl1.trans hx.1
                have hx0 : 0 < x := by linarith
                have h2 := hanti_el (mem_Ici.mpr hl1) (mem_Ici.mpr hx1) hx.1
                simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at h2
                rw [div_le_div_iff₀ hx0 hl0] at h2; rw [← mul_le_mul_iff_of_pos_right hl0]
                have : x ≤ 2 * (l : ℝ) := hx.2.trans ht.2; nlinarith)
            have hpows : ψ t ^ s ≤ Real.exp (-s * (t - (l : ℝ)) / (2 * h_l)) * ψ l ^ s := by
              have h3 := rpow_le_exp_mul_rpow (hpos t ht1).le hψl.le hs.le hexp_le
              convert h3 using 3; ring
            have hexp_split : Real.exp (-s * (t - (l : ℝ)) / (2 * h_l)) =
                Real.exp (s / (2 * h_l) * (l : ℝ)) * Real.exp (-(s / (2 * h_l)) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc g t ≤ ((2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1)) *
                  (Real.exp (-s * (t - (l : ℝ)) / (2 * h_l)) * ψ l ^ s) :=
                  mul_le_mul hpow hpows (Real.rpow_nonneg (hpos t ht1).le _) (by positivity)
              _ = ((2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) * ψ l ^ s *
                    Real.exp (s / (2 * h_l) * (l : ℝ))) *
                    Real.exp (-(s / (2 * h_l)) * t) := by rw [hexp_split]; ring
        rw [integral_const_mul,
          integral_exp_mul_Ioi (neg_lt_zero.mpr (div_pos hs (mul_pos two_pos hh_l))) (l : ℝ)]
          at hle_Ioi1
        have hexp_c : Real.exp (s / (2 * h_l) * (l : ℝ)) *
            Real.exp (-(s / (2 * h_l)) * (l : ℝ)) = 1 := by
          rw [← Real.exp_add, show s / (2 * h_l) * (l : ℝ) + -(s / (2 * h_l)) * (l : ℝ) = 0 by
            ring, Real.exp_zero]
        have hcalc1 : ((2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) * ψ l ^ s *
            Real.exp (s / (2 * h_l) * (l : ℝ))) *
            (-Real.exp (-(s / (2 * h_l)) * (l : ℝ)) / -(s / (2 * h_l))) =
            ((2 : ℝ) ^ d / s) * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by
          rw [show -Real.exp (-(s / (2 * h_l)) * (l : ℝ)) / -(s / (2 * h_l)) =
            Real.exp (-(s / (2 * h_l)) * (l : ℝ)) * (2 * h_l / s) by field_simp [hs.ne', hh_l.ne'],
            ← mul_assoc, mul_assoc ((2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) * ψ l ^ s),
            hexp_c, mul_one, hhl_eq, h2_pow, hl_pow]; ring
        linarith
      have hpart2 : ∫ t in Ioi (2 * (l : ℝ)), g t ≤
          ((2 : ℝ) ^ (d + 1) / s) * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by
        have hdom2 : IntegrableOn (fun t : ℝ ↦ ((l : ℝ) ^ (m * s) * ψ l ^ s) * t ^ (d - 1 - m * s))
            (Ioi (2 * (l : ℝ))) :=
          (integrableOn_Ioi_rpow_of_lt hexp_lt (mul_pos two_pos hl0)).const_mul _
        have hmono2 := setIntegral_mono_on hint2 hdom2 measurableSet_Ioi (fun t ht ↦ ?_)
        · rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt (mul_pos two_pos hl0),
            show d - 1 - m * s + 1 = d - m * s by ring, Real.mul_rpow zero_le_two hl0.le]
            at hmono2
          have h2ms : (1 / 2 : ℝ) * (m * s) ≤ (2 : ℝ) ^ (m * s) := by
            rw [Real.rpow_def_of_pos two_pos]
            nlinarith [Real.add_one_le_exp (Real.log 2 * (m * s)),
              show (0 : ℝ) < m * s by linarith, half_le_log_two]
          have hinv_2ms : (2 : ℝ) ^ (-(m * s)) ≤ (2 / s) * decayElasticity ψ ψ' l := by
            rw [Real.rpow_neg zero_le_two, inv_le_comm₀ (Real.rpow_pos_of_pos two_pos _)
              (mul_pos (div_pos two_pos hs) (hel_pos l hl1)),
              show ((2 / s) * decayElasticity ψ ψ' l)⁻¹ = (1 / 2) * (m * s) by
                dsimp only [m]; field_simp [hs.ne', (hel_pos l hl1).ne']]
            exact h2ms
          have h2_bound : (2 : ℝ) ^ (d - m * s) / (m * s - d) ≤
              ((2 : ℝ) ^ (d + 1) / s) * decayElasticity ψ ψ' l := by
            calc (2 : ℝ) ^ (d - m * s) / (m * s - d)
                ≤ (2 : ℝ) ^ (d - m * s) / 1 :=
                  div_le_div_of_nonneg_left
                    (Real.rpow_nonneg zero_le_two _) zero_lt_one (by linarith)
              _ = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(m * s)) := by
                  rw [div_one, sub_eq_add_neg, Real.rpow_add two_pos]
              _ ≤ (2 : ℝ) ^ d * ((2 / s) * decayElasticity ψ ψ' l) :=
                  mul_le_mul_of_nonneg_left hinv_2ms (Real.rpow_nonneg zero_le_two _)
              _ = ((2 : ℝ) ^ (d + 1) / s) * decayElasticity ψ ψ' l := by
                  rw [Real.rpow_add two_pos, Real.rpow_one]; ring
          have hcalc2 : ((l : ℝ) ^ (m * s) * ψ l ^ s) *
              (-((2 : ℝ) ^ (d - m * s) * (l : ℝ) ^ (d - m * s)) / (d - m * s)) =
              ((l : ℝ) ^ d * ψ l ^ s) * ((2 : ℝ) ^ (d - m * s) / (m * s - d)) := by
            rw [show -((2 : ℝ) ^ (d - m * s) * (l : ℝ) ^ (d - m * s)) / (d - m * s) =
              ((2 : ℝ) ^ (d - m * s) * (l : ℝ) ^ (d - m * s)) / (m * s - d) by
                rw [← neg_div_neg_eq]; ring]
            calc ((l : ℝ) ^ (m * s) * ψ l ^ s) *
                  (((2 : ℝ) ^ (d - m * s) * (l : ℝ) ^ (d - m * s)) / (m * s - d))
                = ((l : ℝ) ^ (m * s) * (l : ℝ) ^ (d - m * s)) * ψ l ^ s *
                    ((2 : ℝ) ^ (d - m * s) / (m * s - d)) := by ring
              _ = ((l : ℝ) ^ d * ψ l ^ s) * ((2 : ℝ) ^ (d - m * s) / (m * s - d)) := by
                  rw [← Real.rpow_add hl0, add_sub_cancel]
          calc ∫ t in Ioi (2 * (l : ℝ)), g t
              ≤ ((l : ℝ) ^ d * ψ l ^ s) * ((2 : ℝ) ^ (d - m * s) / (m * s - d)) := by linarith
            _ ≤ ((l : ℝ) ^ d * ψ l ^ s) * (((2 : ℝ) ^ (d + 1) / s) * decayElasticity ψ ψ' l) :=
                mul_le_mul_of_nonneg_left h2_bound
                  (mul_nonneg (Real.rpow_nonneg hl0.le _) (Real.rpow_pos_of_pos hψl s).le)
            _ = ((2 : ℝ) ^ (d + 1) / s) *
                  ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by ring
        · exact rpow_mul_antitone_rpow_dom_bound hpos hs hl1
            (by linarith [mem_Ioi.mp ht])
            (subExp_or_exp_power_dom hψ hl1 (by linarith [mem_Ioi.mp ht]))
      have h2pow : (2 : ℝ) ^ d + (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 2) := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
        norm_num; linarith [Real.rpow_pos_of_pos two_pos d]
      have hnn : 0 ≤ ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) / s :=
        div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hl0.le _)
          (Real.rpow_pos_of_pos hψl s).le) (hel_pos l hl1).le) hs.le
      refine (add_le_add hpart1 hpart2).trans ?_
      calc ((2 : ℝ) ^ d / s) * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) +
            ((2 : ℝ) ^ (d + 1) / s) * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l)
          = ((2 : ℝ) ^ d + (2 : ℝ) ^ (d + 1)) *
              (((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) / s) := by ring
        _ ≤ c_high * ((l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) :=
            (mul_le_mul_of_nonneg_right h2pow hnn).trans_eq (by dsimp [c_high]; ring)
  have htail_sum : IsAsympOrder
      (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s))
      (fun l : ℕ ↦ (l : ℝ) ^ d * ψ l ^ s * decayElasticity ψ ψ' l) := by
    refine isAsympOrder_trans (isAsympOrder_symm (tail_tsum_cast_asymp ?_)) htail_int
    exact tail_integral_asymp_tsum (g := g) (c₂ := (2 : ℝ) ^ (d - 1))
      (c₃ := (2 : ℝ) ^ (d - 1)) (c₄ := Real.exp (s / c_h))
      (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
      hg_nn hg_int_unit (fun l hl ↦ by
        set M : ℕ := max l (max ⌈N_el⌉₊ 1)
        have hlM : (l : ℝ) ≤ M := by exact_mod_cast (le_max_left l _)
        have hM_Nel : N_el ≤ (M : ℝ) :=
          (Nat.le_ceil N_el).trans
            (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right l _)))
        have hM1 : 1 ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right l _))
        have hintM : IntegrableOn g (Ioi (M : ℝ)) := hg_int_Ioi_of_Nel M (max_le hM_Nel hM1)
        rcases eq_or_lt_of_le hlM with heq | hlt
        · rwa [heq]
        · rw [← Ioc_union_Ioi_eq_Ioi hlt.le]
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
            (intervalIntegrable_rpow_mul_antitone_rpow hpos hanti hs
              (by exact_mod_cast hl) hlt.le)).union hintM)
      (fun m hm _ ht ↦ rpow_mul_antitone_rpow_unit_bounds hpos hanti hd hs m hm ht)
      (fun l hl ↦ by
        have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl
        have hpow : (l : ℝ) ^ (d - 1) ≤ ((l + 1 : ℕ) : ℝ) ^ (d - 1) :=
          Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (sub_nonneg.mpr hd)
        have hexp_step := isConvexNullDecay_le_exp_of_ratio_ge hnull hl1
          (by push_cast; linarith : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ)) hc_h
          (fun x hx ↦ hratio_lb x (hl1.trans hx.1))
        rw [show ((l + 1 : ℕ) : ℝ) - (l : ℝ) = 1 by push_cast; ring,
          show -1 / c_h = -(1 / c_h) by ring, Real.exp_neg,
          inv_mul_le_iff₀ (Real.exp_pos _)] at hexp_step
        have hψs : ψ l ^ s ≤ Real.exp (s / c_h) * ψ ((l + 1 : ℕ) : ℝ) ^ s := by
          have h3 := rpow_le_exp_mul_rpow (hpos l hl1).le
            (hpos ((l + 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ l + 1))).le hs.le hexp_step
          convert h3 using 3; ring
        exact (mul_le_mul hpow hψs (Real.rpow_nonneg (hpos l hl1).le _)
          (by positivity)).trans_eq (by dsimp [g]; push_cast; ring))
  exact ⟨hgrow_int, hgrow_sum, htail_int, htail_sum⟩

/-! ### 4. Super-Exponential Convex Null-Decay Discrete-Sum Asymptotics -/

/-- Discrete-sum asymptotics for super-exponential convex null-decay functions: for $\psi$ in
the super-exponential class, $d \ge 1$, and $s > 0$,
$\sum_{k=1}^l k^{d-1}\psi(k)^{-s} \asymp l^{d-1}\psi(l)^{-s}$ and
$\sum_{k=0}^\infty (l+1+k)^{d-1}\psi(l+1+k)^s \asymp l^{d-1}\psi(l+1)^s$. -/
theorem sum_asymp_superExp {ψ ψ' : ℝ → ℝ} (hψ : IsSuperExpConvexDecay ψ ψ')
    {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) :
    IsAsympOrder (fun l : ℕ ↦ ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ (d - 1) / ψ k ^ s)
      (fun l : ℕ ↦ (l : ℝ) ^ (d - 1) / ψ l ^ s) ∧
    IsAsympOrder (fun l : ℕ ↦ ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s))
      (fun l : ℕ ↦ (l : ℝ) ^ (d - 1) * ψ (l + 1) ^ s) := by
  obtain ⟨hnull, hsuper_anti, hsuper_tend⟩ := isSuperExpConvexDecay_iff.mp hψ
  obtain ⟨hpos, _, _, _⟩ := isConvexNullDecay_iff.mp hnull
  have hanti := isConvexNullDecay_antitoneOn hnull; have hd0 : 0 < d := zero_lt_one.trans_le hd
  have h2_pow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := rpow_eq_rpow_sub_one_mul two_pos d
  have hq_tendsto : Tendsto (fun t ↦ |ψ' t| / ψ t) atTop atTop :=
    (tendsto_inv_atTop_of_tendsto_zero hsuper_tend
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using
        div_pos (hpos t ht) (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht).ne))).congr
      (fun t ↦ by rw [inv_div])
  have hstep_rpow : ∀ m : ℕ, 1 ≤ m →
      ψ ((m + 1 : ℕ) : ℝ) ^ s ≤ Real.exp (-s * (|ψ' m| / ψ m)) * ψ m ^ s := by
    intro m hm; have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hψm : 0 < ψ m := hpos m hm1
    have hdm : 0 < |ψ' m| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hm1).ne
    have h1 := isConvexNullDecay_exp_le_of_ratio_le hnull hm1
      (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) (div_pos hψm hdm)
      (fun x hx ↦ hsuper_anti (mem_Ici.mpr hm1) (mem_Ici.mpr (hm1.trans hx.1)) hx.1)
    rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring] at h1
    have hstep : ψ ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(|ψ' m| / ψ m)) * ψ m := by
      convert h1 using 2; field_simp [hψm.ne', hdm.ne']
    have hψm1 : 0 < ψ ((m + 1 : ℕ) : ℝ) := hpos _ (by exact_mod_cast (by omega : 1 ≤ m + 1))
    have h3 := rpow_le_exp_mul_rpow hψm1.le hψm.le hs.le hstep; convert h3 using 3; ring
  refine ⟨?_, ?_⟩
  · set a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (d - 1) / ψ k ^ s
    have ha_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ a k := fun k hk ↦
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (Real.rpow_pos_of_pos (hpos k (by exact_mod_cast hk)) s).le
    have ha_mono : ∀ j k : ℕ, 1 ≤ j → j ≤ k → a j ≤ a k := fun j k hj hjk ↦
      rpow_div_rpow_monotoneOn hpos hanti hd hs (mem_Ici.mpr (by exact_mod_cast hj))
        (mem_Ici.mpr (by exact_mod_cast (hj.trans hjk))) (by exact_mod_cast hjk)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hq_tendsto.eventually_gt_atTop (Real.log 2 / s))
    set N₀ : ℕ := max ⌈M₀⌉₊ 1
    have hratio_a : ∀ k : ℕ, N₀ ≤ k → a k ≤ (1 / 2) * a (k + 1) := by
      intro k hk; have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hk)
      have hk_M₀ : M₀ ≤ (k : ℝ) :=
        (Nat.le_ceil M₀).trans (by exact_mod_cast (le_trans (le_max_left _ _) hk))
      have hq_gt : Real.log 2 / s < |ψ' k| / ψ k := hM₀ k hk_M₀
      have hexp_le : Real.exp (-s * (|ψ' k| / ψ k)) ≤ 1 / 2 := by
        rw [show -s * (|ψ' k| / ψ k) = -(s * (|ψ' k| / ψ k)) by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (by norm_num), ← Real.log_le_iff_le_exp (by norm_num)]
        rw [div_lt_iff₀ hs] at hq_gt; linarith
      have hψk1 : 0 < ψ ((k + 1 : ℕ) : ℝ) := hpos _ (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hpow : (k : ℝ) ^ (d - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (d - 1) :=
        Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (sub_nonneg.mpr hd)
      dsimp [a]
      calc (k : ℝ) ^ (d - 1) / ψ k ^ s
          ≤ ((k + 1 : ℕ) : ℝ) ^ (d - 1) / ψ k ^ s :=
            div_le_div_of_nonneg_right hpow (Real.rpow_pos_of_pos (hpos k hk1) s).le
        _ ≤ Real.exp (-s * (|ψ' k| / ψ k)) *
              (((k + 1 : ℕ) : ℝ) ^ (d - 1) / ψ ((k + 1 : ℕ) : ℝ) ^ s) := by
            rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos (hpos k hk1) s)
              (Real.rpow_pos_of_pos hψk1 s)]
            exact (mul_le_mul_of_nonneg_left (hstep_rpow k (le_trans (le_max_right _ _) hk))
              (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
        _ ≤ (1 / 2) * (((k + 1 : ℕ) : ℝ) ^ (d - 1) / ψ ((k + 1 : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hexp_le
              (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_pos_of_pos hψk1 s).le)
    have htail_a : ∀ l : ℕ, N₀ ≤ l → ∑ k ∈ Finset.Icc N₀ l, a k ≤ 2 * a l := by
      intro l hl; induction l, hl using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        linarith [ha_nn N₀ (le_max_right _ _)]
      | succ l hl ih =>
        rw [Finset.sum_Icc_succ_top (by omega : N₀ ≤ l + 1)]; have hstep := hratio_a l hl; linarith
    set C_head : ℝ := ∑ k ∈ Finset.Icc 1 (N₀ - 1), a k
    have hN₀_pos : 0 < N₀ := by have := le_max_right ⌈M₀⌉₊ 1; omega
    have haN₀_pos : 0 < a N₀ := div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hN₀_pos) _)
      (Real.rpow_pos_of_pos (hpos N₀ (by exact_mod_cast (le_max_right _ _))) s)
    have hC_nn : 0 ≤ C_head := Finset.sum_nonneg (fun k hk ↦ ha_nn k (Finset.mem_Icc.mp hk).1)
    refine isAsympOrder_iff.mpr ⟨1, 2 + C_head / a N₀, zero_lt_one,
      by linarith [div_nonneg hC_nn haN₀_pos.le], N₀, fun l hl ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      exact Finset.single_le_sum (fun k hk ↦ ha_nn k (Finset.mem_Icc.mp hk).1)
        (Finset.mem_Icc.mpr ⟨le_trans (le_max_right _ _) hl, le_rfl⟩)
    · have hsplit : Finset.Icc 1 l = Finset.Icc 1 (N₀ - 1) ∪ Finset.Icc N₀ l := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N₀ - 1)) (Finset.Icc N₀ l) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhead_le : C_head ≤ (C_head / a N₀) * a l := by
        rw [div_mul_eq_mul_div, le_div_iff₀ haN₀_pos]
        exact mul_le_mul_of_nonneg_left (ha_mono N₀ l (le_max_right _ _) hl) hC_nn
      have htail_le := htail_a l hl; dsimp [C_head] at hhead_le; linarith
  · set b : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (d - 1) * ψ m ^ s
    have hb_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ b m := fun m hm ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        (Real.rpow_pos_of_pos (hpos m (by exact_mod_cast hm)) s).le
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
      (hq_tendsto.eventually_gt_atTop (Real.log ((2 : ℝ) ^ d) / s))
    set N₁ : ℕ := max ⌈M₁⌉₊ 1
    have hratio_b : ∀ m : ℕ, N₁ ≤ m → b (m + 1) ≤ (1 / 2) * b m := by
      intro m hm; have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hm)
      have hm_pos : 0 < (m : ℝ) := by linarith
      have hm_M₁ : M₁ ≤ (m : ℝ) :=
        (Nat.le_ceil M₁).trans (by exact_mod_cast (le_trans (le_max_left _ _) hm))
      have hq_gt : Real.log ((2 : ℝ) ^ d) / s < |ψ' m| / ψ m := hM₁ m hm_M₁
      have hexp_le : (2 : ℝ) ^ (d - 1) * Real.exp (-s * (|ψ' m| / ψ m)) ≤ 1 / 2 := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
        rw [div_lt_iff₀ hs, Real.log_lt_iff_lt_exp h2pos] at hq_gt
        have h1 : Real.exp (-s * (|ψ' m| / ψ m)) ≤ ((2 : ℝ) ^ d)⁻¹ := by
          rw [show -s * (|ψ' m| / ψ m) = -(s * (|ψ' m| / ψ m)) by ring, Real.exp_neg,
            inv_le_inv₀ (Real.exp_pos _) h2pos, mul_comm]; exact hq_gt.le
        calc (2 : ℝ) ^ (d - 1) * Real.exp (-s * (|ψ' m| / ψ m))
            ≤ (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d)⁻¹ :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two _)
          _ = 1 / 2 := by rw [h2_pow]; field_simp [(Real.rpow_pos_of_pos two_pos (d - 1)).ne']
      have hψm1 : 0 < ψ ((m + 1 : ℕ) : ℝ) := hpos _ (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hpow : ((m + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
        rw [← Real.mul_rpow zero_le_two hm_pos.le]
        refine Real.rpow_le_rpow (by positivity) ?_ (sub_nonneg.mpr hd); push_cast; linarith
      dsimp [b]
      calc ((m + 1 : ℕ) : ℝ) ^ (d - 1) * ψ ((m + 1 : ℕ) : ℝ) ^ s
          ≤ ((2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1)) * (Real.exp (-s * (|ψ' m| / ψ m)) * ψ m ^ s) :=
            mul_le_mul hpow (hstep_rpow m (le_trans (le_max_right _ _) hm))
              (Real.rpow_nonneg hψm1.le _) (by positivity)
        _ ≤ (1 / 2) * ((m : ℝ) ^ (d - 1) * ψ m ^ s) := by
            rw [show ((2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1)) *
              (Real.exp (-s * (|ψ' m| / ψ m)) * ψ m ^ s) =
              ((2 : ℝ) ^ (d - 1) * Real.exp (-s * (|ψ' m| / ψ m))) *
              ((m : ℝ) ^ (d - 1) * ψ m ^ s) by ring]
            exact mul_le_mul_of_nonneg_right hexp_le
              (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_pos_of_pos (hpos m hm1) s).le)
    have hgeom_b : ∀ l : ℕ, N₁ ≤ l → ∀ k : ℕ, b (l + 1 + k) ≤ (1 / 2 : ℝ) ^ k * b (l + 1) := by
      intro l hl k; induction k with
      | zero => simp
      | succ k ih =>
        rw [show l + 1 + (k + 1) = (l + 1 + k) + 1 by omega]
        calc b ((l + 1 + k) + 1) ≤ (1 / 2) * b (l + 1 + k) := hratio_b (l + 1 + k) (by omega)
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * b (l + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * b (l + 1) := by ring
    refine isAsympOrder_iff.mpr ⟨1, (2 : ℝ) ^ d, zero_lt_one,
      Real.one_le_rpow one_le_two hd0.le, N₁, fun l hl ↦ ?_⟩
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hl)
    have hl_pos : 0 < (l : ℝ) := by linarith
    have hsumm : Summable (fun k : ℕ ↦ b (l + 1 + k)) :=
      Summable.of_nonneg_of_le (fun k ↦ hb_nn _ (by omega)) (hgeom_b l hl)
        ((summable_geometric_two).mul_right _)
    have htsum_eq : ∑' k : ℕ, ((l + 1 + k : ℝ) ^ (d - 1) * ψ (l + 1 + k) ^ s) =
        ∑' k : ℕ, b (l + 1 + k) := by
      refine tsum_congr (fun k ↦ ?_); dsimp [b]; push_cast; ring
    rw [htsum_eq]
    have hψl1_nn : 0 ≤ ψ ((l + 1 : ℕ) : ℝ) ^ s :=
      Real.rpow_nonneg (hpos _ (by exact_mod_cast (by omega : 1 ≤ l + 1))).le s
    refine ⟨?_, ?_⟩
    · have h0 : b (l + 1) ≤ ∑' k : ℕ, b (l + 1 + k) :=
        hsumm.le_tsum 0 (fun k _ ↦ hb_nn _ (by omega))
      have hpow_ge : (l : ℝ) ^ (d - 1) ≤ ((l + 1 : ℕ) : ℝ) ^ (d - 1) :=
        Real.rpow_le_rpow hl_pos.le (by push_cast; linarith) (sub_nonneg.mpr hd)
      have hb_ge : 1 * ((l : ℝ) ^ (d - 1) * ψ ((l + 1 : ℕ) : ℝ) ^ s) ≤ b (l + 1) := by
        rw [one_mul]; dsimp [b]; exact mul_le_mul_of_nonneg_right hpow_ge hψl1_nn
      rw [show ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 by push_cast; ring] at hb_ge; exact hb_ge.trans h0
    · have htsum_le : ∑' k : ℕ, b (l + 1 + k) ≤ 2 * b (l + 1) :=
        (Summable.tsum_le_tsum (hgeom_b l hl) hsumm
          ((summable_geometric_two).mul_right _)).trans_eq
          (by rw [tsum_mul_right, tsum_geometric_two])
      have hpow_le : ((l + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (l : ℝ) ^ (d - 1) := by
        rw [← Real.mul_rpow zero_le_two hl_pos.le]
        refine Real.rpow_le_rpow (by positivity) ?_ (sub_nonneg.mpr hd); push_cast; linarith
      calc ∑' k : ℕ, b (l + 1 + k) ≤ 2 * b (l + 1) := htsum_le
        _ ≤ 2 * ((2 : ℝ) ^ (d - 1) * ((l : ℝ) ^ (d - 1) * ψ ((l + 1 : ℕ) : ℝ) ^ s)) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            dsimp [b]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow_le hψl1_nn
        _ = (2 : ℝ) ^ d * ((l : ℝ) ^ (d - 1) * ψ (l + 1) ^ s) := by
            rw [show ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 by push_cast; ring, h2_pow]; ring

end Asymptotics
