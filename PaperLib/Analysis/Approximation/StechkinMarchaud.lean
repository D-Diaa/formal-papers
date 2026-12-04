module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Stechkin–Marchaud Sequence Inequalities and Converse Localization

Discrete real-analytic sequence inequalities for inverse and strong-converse theorems in
approximation theory:

1. **Stechkin–Marchaud exponent & constant**: $b_m(a) := \log(m / a) / \log m \in (0, 1)$ for
   $1 < a < m$, satisfying $m^{b_m(a)} = m / a$ and $\lim_{m \to \infty} b_m(a) = 1$, with explicit
   positive constant `Real.stechkinConst`.
2. **Improved van Wickeren Stechkin–Marchaud sequence inequality**: telescoping $m$-adic shell
   bound from pairwise inequalities $\sigma_u \le (a v / u)^p \sigma_v + \tau_v$
   ($1 \le v \le u \le k$, $p \ge 0$, $\sigma_1 \le \tau_1$, $\tau \ge 0$), plus a sharp
   counterexample refuting the single-index hypothesis for $p > 0$.
3. **Weighted maxima, dyadic selection, $K$-functional bridge & power sums**: `Real.weightedMaxIcc`,
   dyadic minimum selection on $[\lceil k / 2 \rceil, k]$, $K$-functional Stechkin–Marchaud
   reduction, convergent/growing finite power-sum bounds, weighted-sum to weighted-maximum bridge
   ($\beta < \gamma$), and sub-saturation Lipschitz converse ($0 < \alpha < p$).
4. **Converse localization ($K = M k$), Type A bridges & tail counterexamples**: lower
   weighted-maximum bounds from ceiling dilation, $K = M k$ maximizer localization yielding
   $\omega_k \le C \sup_{v \ge k} \tau_v$, Type A converse bridges, and sharp counterexamples
   refuting the divergent tail $(q + 1/4)$-maximum and the $b < 1$ weak-sum-to-supremum step.
5. **Modulus discretization & $O$-equivalences**: equivalence of $\omega(k^{-1}) = O(k^{-\alpha})$
   and $\omega(\delta) = O(\delta^\alpha)$ ($\delta \to 0^+$), and full $O$-equivalences under
   either strong converse ($\alpha > 0$) or weak Stechkin–Marchaud sums ($0 < \alpha < p$).

## Main declarations

* `Real.stechkinExponent`, `Real.stechkinExponent_pos`, `Real.stechkinExponent_lt_one`,
  `Real.rpow_stechkinExponent`, `Real.tendsto_stechkinExponent_atTop`,
  `Real.exists_stechkinExponent_gt`, `Real.stechkinConst`, `Real.stechkinConst_pos`.
* `Real.le_stechkinConst_mul_sum`, `Real.le_mul_stechkinConst_mul_sum`,
  `Real.exists_stechkin_marchaud_seq`, `Real.exists_gt_stechkin_sum_of_single_index`,
  `Real.not_exists_stechkin_marchaud_seq_single_index`.
* `Real.weightedMaxIcc`, `Real.weightedMaxIcc_eq_sup'`, `Real.le_weightedMaxIcc`,
  `Real.weightedMaxIcc_le_iff`, `Real.weightedMaxIcc_nonneg`,
  `Real.exists_mem_Icc_eq_weightedMaxIcc`, `Real.weightedMaxIcc_rpow_neg_self`,
  `Real.rpow_neg_mul_weightedMaxIcc_antitone`, `Real.exists_mem_Icc_half_le_rpow_sum`,
  `Real.le_rpow_sum_of_kFunctional_bound`, `Real.sum_Icc_rpow_neg_sub_one_le`,
  `Real.sum_Icc_rpow_sub_one_le`, `Real.rpow_neg_mul_sum_le_weightedMaxIcc`,
  `Real.exists_stechkinExponent_sum_le_rpow_neg`.
* `Real.localizationScale`, `Real.strongConverseConst`, `Real.strongConverseConst_pos`,
  `Real.rpow_neg_mul_weightedMaxIcc_le_of_ceil_dilation`,
  `Real.le_sSup_Ici_of_weightedMaxIcc_upper`, `Real.bddAbove_Ici_of_almost_antitone`,
  `Real.sSup_Ici_le_of_almost_antitone`, `Real.weightedMaxIcc_upper_of_typeA`,
  `Real.le_sSup_Ici_of_typeA`, `Real.not_bddAbove_rpow_quarter_Ici_of_eventually_le`,
  `Real.exists_not_bddAbove_rpow_quarter_Ici`, `Real.exists_gt_sSup_Ici_of_weak_stechkin_sum`.
* `Real.isBigO_inv_nat_iff_isBigO_nhdsGT`, `Real.isBigO_rpow_neg_iff_isBigO_rpow_of_sSup_Ici`,
  `Real.isBigO_rpow_neg_iff_isBigO_rpow_of_stechkin_sum`.

## Source correspondence

* Y. Wang and F. Cao (arXiv:1409.3923), Lemma 3.3 (`\label{sec3lm3}`), Theorem 4.2
  (`\label{th42}`, `\label{sec4eq21}`, `\label{sec4eq25}`, `\label{sec4eq26}`), Corollary 4.1.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace Real

/-! ### Stechkin–Marchaud Exponent and Constant -/

section StechkinExponent

/-- For $a \in \mathbb{R}$ and integer scale $m \in \mathbb{N}$, the Stechkin–Marchaud exponent
$b_m(a) := \log(m / a) / \log m$. -/
noncomputable def stechkinExponent (a : ℝ) (m : ℕ) : ℝ := log ((m : ℝ) / a) / log (m : ℝ)

lemma stechkinExponent_def (a : ℝ) (m : ℕ) :
    stechkinExponent a m = log ((m : ℝ) / a) / log (m : ℝ) := rfl

@[simp, grind =] lemma stechkinExponent_zero_right (a : ℝ) : stechkinExponent a 0 = 0 := by
  simp [stechkinExponent_def]

@[simp, grind =] lemma stechkinExponent_one_right (a : ℝ) : stechkinExponent a 1 = 0 := by
  simp [stechkinExponent_def]

@[simp, grind =] lemma stechkinExponent_zero_left (m : ℕ) : stechkinExponent 0 m = 0 := by
  simp [stechkinExponent_def]

private lemma one_lt_nat_of_lt {a : ℝ} {m : ℕ} (ha : 1 < a) (hm : a < (m : ℝ)) : 1 < m := by
  exact_mod_cast ha.trans hm

private lemma stechkinExponent_eq_one_sub {a : ℝ} {m : ℕ} (ha : 0 < a) (hm : 1 < m) :
    stechkinExponent a m = 1 - log a / log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [stechkinExponent_def, log_div hm_pos.ne' ha.ne', sub_div,
    div_self (log_pos (by exact_mod_cast hm)).ne']

/-- Positivity of $b_m(a)$ for $1 < a < m$. -/
theorem stechkinExponent_pos {a : ℝ} {m : ℕ} (ha : 1 < a) (hm : a < (m : ℝ)) :
    0 < stechkinExponent a m :=
  div_pos (log_pos ((one_lt_div (zero_lt_one.trans ha)).mpr hm))
    (log_pos (by exact_mod_cast one_lt_nat_of_lt ha hm))

/-- Strict upper bound $b_m(a) < 1$ for $1 < a < m$. -/
theorem stechkinExponent_lt_one {a : ℝ} {m : ℕ} (ha : 1 < a) (hm : a < (m : ℝ)) :
    stechkinExponent a m < 1 := by
  have hm1 := one_lt_nat_of_lt ha hm
  rw [stechkinExponent_eq_one_sub (zero_lt_one.trans ha) hm1]
  exact sub_lt_self 1 (div_pos (log_pos ha) (log_pos (by exact_mod_cast hm1)))

/-- Exact base-power identity $m^{b_m(a)} = m / a$ for $0 < a$ and $1 < m$. -/
theorem rpow_stechkinExponent {a : ℝ} {m : ℕ} (ha : 0 < a) (hm : 1 < m) :
    (m : ℝ) ^ stechkinExponent a m = (m : ℝ) / a := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [stechkinExponent_def, rpow_def_of_pos hm_pos,
    mul_div_cancel₀ _ (log_pos (by exact_mod_cast hm)).ne', exp_log (div_pos hm_pos ha)]

/-- Convergence $\lim_{m \to \infty} b_m(a) = 1$ for every $a > 0$. -/
theorem tendsto_stechkinExponent_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (stechkinExponent a) atTop (𝓝 1) := by
  have hsub : Tendsto (fun m : ℕ ↦ 1 - log a / log (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact hsub.congr'
    ((eventually_gt_atTop 1).mono fun _ hm ↦ (stechkinExponent_eq_one_sub ha hm).symm)

/-- For $1 < a$ and $\theta < 1$, there exists an integer $m > a$ with $\theta < b_m(a)$. -/
theorem exists_stechkinExponent_gt {a θ : ℝ} (ha : 1 < a) (hθ : θ < 1) :
    ∃ m : ℕ, a < (m : ℝ) ∧ θ < stechkinExponent a m := by
  have hev := (tendsto_stechkinExponent_atTop (zero_lt_one.trans ha)).eventually (Ioi_mem_nhds hθ)
  obtain ⟨m, hm_gt, hm_θ⟩ := ((eventually_gt_atTop ⌊a⌋₊).and hev).exists
  exact ⟨m, (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast hm_gt), hm_θ⟩

/-- Explicit constant $4 m^{p + 1} \max(m^{b_m(a) p - 1}, 1)$ in the Stechkin–Marchaud
inequality. -/
noncomputable def stechkinConst (a p : ℝ) (m : ℕ) : ℝ :=
  4 * (m : ℝ) ^ (p + 1) * max ((m : ℝ) ^ (stechkinExponent a m * p - 1)) 1

lemma stechkinConst_def (a p : ℝ) (m : ℕ) :
    stechkinConst a p m =
      4 * (m : ℝ) ^ (p + 1) * max ((m : ℝ) ^ (stechkinExponent a m * p - 1)) 1 := rfl

@[simp, grind =] lemma stechkinConst_one_right (a p : ℝ) : stechkinConst a p 1 = 4 := by
  simp [stechkinConst_def]

/-- Positivity of `Real.stechkinConst` for every integer scale $m \ge 1$. -/
theorem stechkinConst_pos (a p : ℝ) {m : ℕ} (hm : 0 < m) : 0 < stechkinConst a p m := by
  rw [stechkinConst_def]
  have : (0 : ℝ) < max ((m : ℝ) ^ (stechkinExponent a m * p - 1)) 1 :=
    zero_lt_one.trans_le (le_max_right _ _)
  positivity

end StechkinExponent

/-! ### Discrete Stechkin–Marchaud Sequence Inequality -/

section StechkinMarchaudSeq

private lemma mem_Ioc_floor_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {j : ℕ} :
    j ∈ Ioc ⌊A⌋₊ ⌊B⌋₊ ↔ A < (j : ℝ) ∧ (j : ℝ) ≤ B := by
  rw [mem_Ioc, Nat.floor_lt hA, Nat.le_floor_iff hB]

private lemma min_rpow_le_rpow {A B x : ℝ} (hA : 0 < A) (hAx : A ≤ x) (hxB : x ≤ B) (γ : ℝ) :
    min (A ^ γ) (B ^ γ) ≤ x ^ γ := by
  rcases le_total 0 γ with hγ | hγ
  · exact (min_le_left _ _).trans (rpow_le_rpow hA.le hAx hγ)
  · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (hA.trans_le hAx) hxB hγ)

private lemma min_rpow_div_eq {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (γ : ℝ) :
    min ((x / c) ^ γ) (x ^ γ) = x ^ γ * min (c ^ (-γ)) 1 := by
  rw [div_rpow hx.le hc.le, div_eq_mul_inv, ← rpow_neg hc.le,
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ x ^ γ), mul_one]

private lemma inv_min_rpow_neg_one {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    (min (c ^ (-γ)) 1)⁻¹ = max (c ^ γ) 1 := by
  rcases le_total (c ^ (-γ)) 1 with hle | hle
  · have hge : 1 ≤ c ^ γ := by
      have h := (one_le_inv₀ (by positivity : 0 < c ^ (-γ))).mpr hle
      rwa [← rpow_neg hc.le, neg_neg] at h
    rw [min_eq_left hle, max_eq_left hge, ← rpow_neg hc.le, neg_neg]
  · have hle' : c ^ γ ≤ 1 := by
      have h := inv_le_one_of_one_le₀ hle; rwa [← rpow_neg hc.le, neg_neg] at h
    rw [min_eq_right hle, max_eq_right hle', inv_one]

/-- Unified shell-averaging lemma used for both $m$-adic Stechkin shells and dyadic selection. -/
private lemma rpow_mul_le_sum_of_bounds {B c d γ : ℝ} {S : Finset ℕ} {τ : ℕ → ℝ} {s : ℕ}
    (hB : 0 < B) (hc : 0 < c) (hd : 0 < d) (hτ : ∀ v, 0 ≤ τ v)
    (hS : ∀ j ∈ S, B / c ≤ (j : ℝ) ∧ (j : ℝ) ≤ B) (hcard : B / d ≤ (S.card : ℝ))
    (hmin : ∀ j ∈ S, τ s ≤ τ j) :
    B ^ γ * τ s ≤ d * max (c ^ (γ - 1)) 1 * ∑ j ∈ S, (j : ℝ) ^ (γ - 1) * τ j := by
  have hj_lb : ∀ j ∈ S, B ^ (γ - 1) * min (c ^ (-(γ - 1))) 1 * τ s ≤ (j : ℝ) ^ (γ - 1) * τ j := by
    intro j hj; obtain ⟨h1, h2⟩ := hS j hj
    have hpow := min_rpow_le_rpow (div_pos hB hc) h1 h2 (γ - 1)
    rw [min_rpow_div_eq hB hc (γ - 1)] at hpow
    exact mul_le_mul hpow (hmin j hj) (hτ s) (by positivity)
  have hsum : (S.card : ℝ) * (B ^ (γ - 1) * min (c ^ (-(γ - 1))) 1 * τ s) ≤
      ∑ j ∈ S, (j : ℝ) ^ (γ - 1) * τ j := by simpa [nsmul_eq_mul, mul_assoc] using sum_le_sum hj_lb
  have hmin_pos : 0 < min (c ^ (-(γ - 1))) 1 := lt_min (by positivity) zero_lt_one
  have hBγ : B * B ^ (γ - 1) = B ^ γ := by
    have hr := (rpow_add hB 1 (γ - 1)).symm; rwa [rpow_one, add_sub_cancel] at hr
  have hcard_mul : (d⁻¹ * min (c ^ (-(γ - 1))) 1) * (B ^ γ * τ s) ≤
      ∑ j ∈ S, (j : ℝ) ^ (γ - 1) * τ j :=
    le_trans (le_of_eq (by rw [← hBγ]; ring))
      ((mul_le_mul_of_nonneg_right hcard (by have := hτ s; positivity)).trans hsum)
  refine ((le_div_iff₀' (by positivity : 0 < d⁻¹ * min (c ^ (-(γ - 1))) 1)).mpr hcard_mul).trans_eq
    ?_
  rw [div_eq_mul_inv, mul_inv, inv_inv, inv_min_rpow_neg_one hc]; ring

private lemma rpow_pow_stechkinExponent_inv {a : ℝ} {m w : ℕ} (ha : 0 < a) (hm : 1 < m) (p : ℝ) :
    (((m : ℝ) ^ w) ^ (stechkinExponent a m * p))⁻¹ = ((a / (m : ℝ)) ^ p) ^ w := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [← rpow_natCast (m : ℝ) w, ← rpow_mul hm_pos.le, mul_comm (w : ℝ), rpow_mul hm_pos.le,
    rpow_natCast, ← inv_pow, rpow_mul hm_pos.le, rpow_stechkinExponent ha hm,
    ← inv_rpow (by positivity), inv_div]

private lemma floor_div_lt_floor {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx : (m : ℝ) ≤ x) :
    ⌊x / (m : ℝ)⌋₊ < ⌊x⌋₊ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hx_pos : 0 < x := hm_pos.trans_le hx
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiff : 1 ≤ x - x / (m : ℝ) := by
    calc (1 : ℝ) = (m : ℝ) / (m : ℝ) := (div_self hm_pos.ne').symm
      _ ≤ x * ((m : ℝ) - 1) / (m : ℝ) := by gcongr; nlinarith
      _ = x - x / (m : ℝ) := by field_simp
  by_contra! hle
  have : (⌊x⌋₊ : ℝ) ≤ (⌊x / (m : ℝ)⌋₊ : ℝ) := by exact_mod_cast hle
  linarith [Nat.lt_floor_add_one x, Nat.floor_le (div_nonneg hx_pos.le hm_pos.le)]

private lemma div_four_mul_le_card_Ioc_floor_div {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx : (m : ℝ) ≤ x) :
    x / (4 * (m : ℝ)) ≤ ((Ioc ⌊x / (m : ℝ)⌋₊ ⌊x⌋₊).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hx_pos : 0 < x := hm_pos.trans_le hx
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt := floor_div_lt_floor hm hx
  rw [Nat.card_Ioc, Nat.cast_sub hlt.le]
  rcases le_total x (4 * (m : ℝ)) with hx4 | hx4
  · have : (⌊x / (m : ℝ)⌋₊ : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hlt
    exact ((div_le_one (by positivity)).mpr hx4).trans (by linarith)
  · have : x / (4 * (m : ℝ)) ≤ x - 1 - x / (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : x / (m : ℝ) * (4 * (m : ℝ)) = 4 * x := by field_simp
      nlinarith
    linarith [Nat.lt_floor_add_one x, Nat.floor_le (div_nonneg hx_pos.le hm_pos.le)]

private lemma le_sum_rpow_of_chain {a p : ℝ} {k L : ℕ} {σ τ : ℕ → ℝ} {t : ℕ → ℕ}
    (ha : 0 < a) (ht0 : t 0 = k)
    (ht_mono : ∀ w ≤ L, 1 ≤ t (w + 1) ∧ t (w + 1) ≤ t w ∧ t w ≤ k)
    (hrec : ∀ u ∈ Icc 1 k, ∀ v ∈ Icc 1 u, σ u ≤ (a * (v : ℝ) / (u : ℝ)) ^ p * σ v + τ v) :
    σ k - (a ^ (L + 1) * (t (L + 1) : ℝ) / (k : ℝ)) ^ p * σ (t (L + 1)) ≤
      ∑ w ∈ range (L + 1), (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p * τ (t (w + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have := ht_mono 0 (Nat.zero_le L); exact_mod_cast (by omega : 0 < k)
  let φ : ℕ → ℝ := fun w ↦ (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p * σ (t w)
  have hsum := sum_le_sum fun w (hw : w ∈ range (L + 1)) ↦ show
      φ w - φ (w + 1) ≤ (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p * τ (t (w + 1)) by
    obtain ⟨h1, h2, h3⟩ := ht_mono w (Nat.lt_succ_iff.mp (mem_range.mp hw))
    have htw_pos : (0 : ℝ) < (t w : ℝ) := by exact_mod_cast (by omega : 0 < t w)
    have hmul := mul_le_mul_of_nonneg_left
      (hrec (t w) (mem_Icc.mpr ⟨h1.trans h2, h3⟩) (t (w + 1)) (mem_Icc.mpr ⟨h1, h2⟩))
      (by positivity : 0 ≤ (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p)
    have hprod : (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p * (a * (t (w + 1) : ℝ) / (t w : ℝ)) ^ p =
        (a ^ (w + 1) * (t (w + 1) : ℝ) / (k : ℝ)) ^ p := by
      rw [← mul_rpow (by positivity) (by positivity)]; congr 1; rw [pow_succ]; field_simp
    rw [mul_add, ← mul_assoc, hprod] at hmul; dsimp only [φ]; linarith
  rw [sum_range_sub' φ (L + 1)] at hsum
  have hφ0 : φ 0 = σ k := by simp [φ, ht0, div_self hk_pos.ne']
  simpa only [φ, hφ0] using hsum

private lemma le_div_pow_of_lt_log {m k w : ℕ} (hm : 1 < m) (hk : 1 ≤ k) (hw : w < Nat.log m k) :
    (m : ℝ) ≤ (k : ℝ) / (m : ℝ) ^ w := by
  have hpow : (m : ℝ) ^ (w + 1) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hw).trans (Nat.pow_log_le_self m (by omega))
  rw [le_div_iff₀ (by positivity)]; simpa [pow_succ, mul_comm] using hpow

private lemma mem_Icc_two_of_mem_Ioc_floor_div_pow {m k w j : ℕ} (hm : 1 < m) (hk : 1 ≤ k)
    (hw : w < Nat.log m k)
    (hj : j ∈ Ioc ⌊((k : ℝ) / (m : ℝ) ^ w) / (m : ℝ)⌋₊ ⌊(k : ℝ) / (m : ℝ) ^ w⌋₊) :
    j ∈ Icc 2 k := by
  have h1 : 1 ≤ ((k : ℝ) / (m : ℝ) ^ w) / (m : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa using le_div_pow_of_lt_log hm hk hw)
  obtain ⟨hj1, hj2⟩ := (mem_Ioc_floor_iff (by positivity) (by positivity)).mp hj
  exact mem_Icc.mpr ⟨by exact_mod_cast h1.trans_lt hj1, by
    exact_mod_cast hj2.trans
      (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hm.le)))⟩

private lemma rpow_pow_succ_mul_div_le {a p s : ℝ} {m k w : ℕ} (ha : 0 < a) (hp : 0 ≤ p)
    (hm : 0 < m) (hk : 0 < k) (hs : 0 ≤ s) (hs_le : s ≤ (k : ℝ) / (m : ℝ) ^ w) :
    (a ^ (w + 1) * s / (k : ℝ)) ^ p ≤ (m : ℝ) ^ p * ((a / (m : ℝ)) ^ p) ^ (w + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbase : a ^ (w + 1) * s / (k : ℝ) ≤ (m : ℝ) * (a / (m : ℝ)) ^ (w + 1) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by positivity))
      hk_pos.le).trans_eq (by rw [div_pow, pow_succ (m : ℝ) w]; field_simp)
  refine (rpow_le_rpow (by positivity) hbase hp).trans_eq ?_
  rw [mul_rpow hm_pos.le (by positivity), ← rpow_natCast _ (w + 1), ← rpow_mul (by positivity),
    mul_comm ((w + 1 : ℕ) : ℝ) p, rpow_mul (by positivity), rpow_natCast]

private lemma two_mul_rpow_div_pow_log_le {a p : ℝ} {m k : ℕ} (ha : 1 < a) (hm : a < (m : ℝ))
    (hp : 0 ≤ p) (hk : 1 ≤ k) :
    2 * ((a / (m : ℝ)) ^ p) ^ Nat.log m k ≤
      4 * (m : ℝ) * max ((m : ℝ) ^ (stechkinExponent a m * p - 1)) 1 *
        (k : ℝ) ^ (-(stechkinExponent a m * p)) := by
  have hm1 := one_lt_nat_of_lt ha hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set b := stechkinExponent a m
  have hkm : (k : ℝ) / (m : ℝ) ≤ (m : ℝ) ^ Nat.log m k := by
    rw [div_le_iff₀ hm_pos, mul_comm, ← pow_succ']
    exact_mod_cast (Nat.lt_pow_succ_log_self hm1 k).le
  have hbound : ((a / (m : ℝ)) ^ p) ^ Nat.log m k ≤ (m : ℝ) ^ (b * p) * (k : ℝ) ^ (-(b * p)) := by
    have hinv := (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (rpow_le_rpow (by positivity) hkm (mul_nonneg (stechkinExponent_pos ha hm).le hp))
    rw [rpow_pow_stechkinExponent_inv (zero_lt_one.trans ha) hm1 p,
      div_rpow hk_pos.le hm_pos.le, inv_div] at hinv
    conv_rhs at hinv => rw [div_eq_mul_inv, ← rpow_neg hk_pos.le]
    exact hinv
  have hm_bp : 2 * (m : ℝ) ^ (b * p) ≤ 4 * (m : ℝ) * max ((m : ℝ) ^ (b * p - 1)) 1 := by
    have h1 : (m : ℝ) ^ (b * p) = (m : ℝ) * (m : ℝ) ^ (b * p - 1) := by
      have hr := rpow_add hm_pos 1 (b * p - 1); rwa [rpow_one, add_sub_cancel] at hr
    rw [h1, ← mul_assoc]
    exact mul_le_mul (by linarith) (le_max_left _ _) (by positivity) (by positivity)
  exact (by linarith [mul_le_mul_of_nonneg_left hbound zero_le_two] :
    2 * ((a / (m : ℝ)) ^ p) ^ Nat.log m k ≤ (2 * (m : ℝ) ^ (b * p)) * (k : ℝ) ^ (-(b * p))).trans
    (mul_le_mul_of_nonneg_right hm_bp (by positivity))

private lemma sum_range_sum_Ioc_floor_div_pow_add_le {m k : ℕ} {f : ℕ → ℝ} (hm : 1 < m) (hk : 1 ≤ k)
    (hf : ∀ j, 0 ≤ f j) :
    (∑ w ∈ range (Nat.log m k),
        ∑ j ∈ Ioc ⌊((k : ℝ) / (m : ℝ) ^ w) / (m : ℝ)⌋₊ ⌊(k : ℝ) / (m : ℝ) ^ w⌋₊, f j) +
      f 1 ≤ ∑ j ∈ Icc 1 k, f j := by
  let x : ℕ → ℝ := fun w ↦ (k : ℝ) / (m : ℝ) ^ w
  let S : ℕ → Finset ℕ := fun w ↦ Ioc ⌊x w / (m : ℝ)⌋₊ ⌊x w⌋₊
  have hdisj : (range (Nat.log m k) : Set ℕ).PairwiseDisjoint S := by
    intro u hu v hv huv
    wlog hlt : u < v generalizing u v
    · exact (this hv hu huv.symm (by omega)).symm
    rw [Function.onFun, Finset.disjoint_left]; intro j hju hjv
    have hx_le : x v ≤ x u / (m : ℝ) := by
      rw [show x u / (m : ℝ) = x (u + 1) by simp only [x, pow_succ, div_div]]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast hm.le) hlt)
    have := Nat.floor_mono hx_le; have := (mem_Ioc.mp hju).1; have := (mem_Ioc.mp hjv).2; omega
  let U := (range (Nat.log m k)).biUnion S
  have h1_not : 1 ∉ U := fun hmem ↦ by
    rcases mem_biUnion.mp hmem with ⟨w, hw, hjw⟩
    have := (mem_Icc.mp (mem_Icc_two_of_mem_Ioc_floor_div_pow hm hk (mem_range.mp hw) hjw)).1; omega
  have hsub : insert 1 U ⊆ Icc 1 k := fun j hj ↦ by
    rcases mem_insert.mp hj with rfl | hjU
    · exact mem_Icc.mpr ⟨le_rfl, hk⟩
    · rcases mem_biUnion.mp hjU with ⟨w, hw, hjw⟩
      obtain ⟨h2, h3⟩ := mem_Icc.mp
        (mem_Icc_two_of_mem_Ioc_floor_div_pow hm hk (mem_range.mp hw) hjw)
      exact mem_Icc.mpr ⟨by omega, h3⟩
  rw [← sum_biUnion hdisj, add_comm, ← sum_insert h1_not]
  exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf j

/-- **Discrete Stechkin–Marchaud sequence inequality**: for $1 < a < m$, $p \ge 0$, $k \ge 1$,
and sequences $\sigma, \tau : \mathbb{N} \to \mathbb{R}$ with $\tau \ge 0$, $\sigma_1 \le \tau_1$,
and pairwise intermediate inequalities $\sigma_u \le (a v / u)^p \sigma_v + \tau_v$
($1 \le v \le u \le k$), we have
$\sigma_k \le C_m k^{-b_m p} \sum_{v=1}^k v^{b_m p - 1} \tau_v$,
where $b_m = \mathrm{stechkinExponent}(a, m)$ and $C_m = \mathrm{stechkinConst}(a, p, m)$. -/
theorem le_stechkinConst_mul_sum {a p : ℝ} {m k : ℕ} {σ τ : ℕ → ℝ}
    (ha : 1 < a) (hp : 0 ≤ p) (hm : a < (m : ℝ)) (hk : 1 ≤ k)
    (hτ : ∀ v, 0 ≤ τ v) (hσ1 : σ 1 ≤ τ 1)
    (hrec : ∀ u ∈ Icc 1 k, ∀ v ∈ Icc 1 u, σ u ≤ (a * (v : ℝ) / (u : ℝ)) ^ p * σ v + τ v) :
    σ k ≤ stechkinConst a p m * (k : ℝ) ^ (-(stechkinExponent a m * p)) *
      ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hm1 := one_lt_nat_of_lt ha hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set b := stechkinExponent a m
  set N := Nat.log m k
  let x : ℕ → ℝ := fun w ↦ (k : ℝ) / (m : ℝ) ^ w
  let S : ℕ → Finset ℕ := fun w ↦ Ioc ⌊x w / (m : ℝ)⌋₊ ⌊x w⌋₊
  have hS_min : ∀ w < N, ∃ s ∈ S w, ∀ j ∈ S w, τ s ≤ τ j := fun w hw ↦
    exists_min_image (S w) τ (nonempty_Ioc.mpr
      (floor_div_lt_floor hm1 (le_div_pow_of_lt_log hm1 hk hw)))
  classical
  let s : ℕ → ℕ := fun w ↦ if hw : w < N then (hS_min w hw).choose else 1
  let t : ℕ → ℕ := fun w ↦ if w = 0 then k else s (w - 1)
  have hs_spec : ∀ w (hw : w < N), s w ∈ S w ∧ ∀ j ∈ S w, τ (s w) ≤ τ j := fun w hw ↦ by
    simpa only [s, hw, ↓reduceDIte] using (hS_min w hw).choose_spec
  have ht_mono : ∀ w ≤ N, 1 ≤ t (w + 1) ∧ t (w + 1) ≤ t w ∧ t w ≤ k := by
    intro w hw; rcases eq_or_lt_of_le hw with rfl | hw_lt
    · rw [show t (N + 1) = 1 by simp [t, s]]
      rcases eq_or_ne N 0 with hN0 | hN_ne
      · simp [t, hN0, hk]
      · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
        obtain ⟨h2, h3⟩ := mem_Icc.mp (mem_Icc_two_of_mem_Ioc_floor_div_pow hm1 hk
          (Nat.sub_lt hN_pos zero_lt_one) (hs_spec (N - 1) (Nat.sub_lt hN_pos zero_lt_one)).1)
        simp only [t, hN_pos.ne', ↓reduceIte]; omega
    · rw [show t (w + 1) = s w by simp [t]]
      obtain ⟨h2_w, h3_w⟩ := mem_Icc.mp
        (mem_Icc_two_of_mem_Ioc_floor_div_pow hm1 hk hw_lt (hs_spec w hw_lt).1)
      rcases Nat.eq_zero_or_pos w with rfl | hw_pos
      · simp only [t, ↓reduceIte]; omega
      · have hw1_lt : w - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le w 1) hw_lt
        obtain ⟨_, h3_prev⟩ := mem_Icc.mp
          (mem_Icc_two_of_mem_Ioc_floor_div_pow hm1 hk hw1_lt (hs_spec (w - 1) hw1_lt).1)
        obtain ⟨hj_gt, _⟩ := (mem_Ioc_floor_iff (by positivity) (by positivity)).mp
          (hs_spec (w - 1) hw1_lt).1
        obtain ⟨_, hj_le⟩ := (mem_Ioc_floor_iff (by positivity) (by positivity)).mp
          (hs_spec w hw_lt).1
        have hx_eq : x (w - 1) / (m : ℝ) = x w := by
          simp only [x, div_div, ← pow_succ, Nat.sub_add_cancel hw_pos]
        have hlt_nat : s w < s (w - 1) := by exact_mod_cast hj_le.trans_lt (hx_eq ▸ hj_gt)
        simp only [t, hw_pos.ne', ↓reduceIte]; omega
  have htN1 : t (N + 1) = 1 := by simp [t, s]
  have hchain := le_sum_rpow_of_chain ha0 (by simp [t]) ht_mono hrec
  rw [htN1, Nat.cast_one] at hchain
  have hrem : (a ^ (N + 1) * 1 / (k : ℝ)) ^ p * σ 1 ≤
      (m : ℝ) ^ p * (((a / (m : ℝ)) ^ p) ^ N * τ 1) := by
    have h1_le : (1 : ℝ) ≤ (k : ℝ) / (m : ℝ) ^ N :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.pow_log_le_self m (by omega))
    have hpow := rpow_pow_succ_mul_div_le ha0 hp (zero_lt_one.trans hm1) hk zero_le_one h1_le
    have ham_le : (a / (m : ℝ)) ^ p ≤ 1 :=
      rpow_le_one (by positivity) ((div_le_one hm_pos).mpr hm.le) hp
    have hpow' : (a ^ (N + 1) * 1 / (k : ℝ)) ^ p ≤ (m : ℝ) ^ p * ((a / (m : ℝ)) ^ p) ^ N :=
      hpow.trans (mul_le_mul_of_nonneg_left
        (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ham_le) (by positivity))
    exact ((mul_le_mul_of_nonneg_left hσ1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hpow' (hτ 1))).trans_eq (mul_assoc _ _ _)
  have hcoeff : ∀ w ∈ range (N + 1), (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p * τ (t (w + 1)) ≤
      (m : ℝ) ^ p * (((a / (m : ℝ)) ^ p) ^ w * τ (t (w + 1))) := fun w hw ↦ by
    have hrpow : (a ^ w * (t w : ℝ) / (k : ℝ)) ^ p ≤ (m : ℝ) ^ p * ((a / (m : ℝ)) ^ p) ^ w := by
      rcases Nat.eq_zero_or_pos w with rfl | hw_pos
      · simp only [pow_zero, t, ↓reduceIte, one_mul, div_self hk_pos.ne', one_rpow, mul_one]
        exact one_le_rpow (by exact_mod_cast hm1.le) hp
      · obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw_pos.ne'
        obtain ⟨_, hj_le⟩ := (mem_Ioc_floor_iff (by positivity) (by positivity)).mp
          (hs_spec w' (by have := mem_range.mp hw; omega)).1
        simpa [t] using rpow_pow_succ_mul_div_le ha0 hp (zero_lt_one.trans hm1) hk
          (Nat.cast_nonneg _) hj_le
    exact (mul_le_mul_of_nonneg_right hrpow (hτ _)).trans_eq (mul_assoc _ _ _)
  have hstep : σ k ≤ (m : ℝ) ^ p * ((∑ w ∈ range N, ((a / (m : ℝ)) ^ p) ^ w * τ (t (w + 1))) +
      2 * ((a / (m : ℝ)) ^ p) ^ N * τ 1) := by
    have hsum_le := (sum_le_sum hcoeff).trans_eq (mul_sum _ _ _).symm
    rw [sum_range_succ, sum_range_succ, htN1, mul_add] at hsum_le
    rw [sum_range_succ, htN1] at hchain; linarith
  set M := 4 * (m : ℝ) * max ((m : ℝ) ^ (b * p - 1)) 1
  have hshells : ∀ w ∈ range N, ((a / (m : ℝ)) ^ p) ^ w * τ (t (w + 1)) ≤
      M * (k : ℝ) ^ (-(b * p)) * ∑ j ∈ S w, (j : ℝ) ^ (b * p - 1) * τ j := fun w hw ↦ by
    have hxw := le_div_pow_of_lt_log hm1 hk (mem_range.mp hw)
    have havg := rpow_mul_le_sum_of_bounds (γ := b * p) (hm_pos.trans_le hxw) hm_pos
      (by positivity : 0 < 4 * (m : ℝ)) hτ (fun j hj ↦ by
        obtain ⟨h1, h2⟩ := (mem_Ioc_floor_iff (by positivity) (by positivity)).mp hj
        exact ⟨h1.le, h2⟩)
      (div_four_mul_le_card_Ioc_floor_div hm1 hxw) (hs_spec w (mem_range.mp hw)).2
    have hxbp : (x w) ^ (b * p) = (k : ℝ) ^ (b * p) * ((a / (m : ℝ)) ^ p) ^ w := by
      rw [div_rpow hk_pos.le (by positivity), div_eq_mul_inv,
        rpow_pow_stechkinExponent_inv ha0 hm1 p]
    rw [hxbp, mul_assoc] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ (k : ℝ) ^ (-(b * p)))
    rw [← mul_assoc, ← rpow_add hk_pos, neg_add_cancel, rpow_zero, one_mul] at hmul
    simpa only [t, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, M, mul_left_comm, mul_assoc]
      using hmul
  have htail : 2 * ((a / (m : ℝ)) ^ p) ^ N * τ 1 ≤
      M * (k : ℝ) ^ (-(b * p)) * ((1 : ℝ) ^ (b * p - 1) * τ 1) := by
    rw [one_rpow, one_mul]
    exact mul_le_mul_of_nonneg_right (two_mul_rpow_div_pow_log_le ha hm hp hk) (hτ 1)
  have hunion := sum_range_sum_Ioc_floor_div_pow_add_le
    (f := fun j : ℕ ↦ (j : ℝ) ^ (b * p - 1) * τ j) hm1 hk
    (fun j ↦ mul_nonneg (by positivity) (hτ j))
  simp only [Nat.cast_one] at hunion
  have hM_nn : 0 ≤ M := by
    have : 0 < max ((m : ℝ) ^ (b * p - 1)) 1 := zero_lt_one.trans_le (le_max_right _ _); positivity
  have hcomb : (∑ w ∈ range N, ((a / (m : ℝ)) ^ p) ^ w * τ (t (w + 1))) +
      2 * ((a / (m : ℝ)) ^ p) ^ N * τ 1 ≤
      M * (k : ℝ) ^ (-(b * p)) * ∑ j ∈ Icc 1 k, (j : ℝ) ^ (b * p - 1) * τ j := by
    calc _ ≤ (∑ w ∈ range N, M * (k : ℝ) ^ (-(b * p)) * ∑ j ∈ S w, (j : ℝ) ^ (b * p - 1) * τ j) +
            M * (k : ℝ) ^ (-(b * p)) * ((1 : ℝ) ^ (b * p - 1) * τ 1) :=
          add_le_add (sum_le_sum hshells) htail
      _ = M * (k : ℝ) ^ (-(b * p)) * ((∑ w ∈ range N, ∑ j ∈ S w, (j : ℝ) ^ (b * p - 1) * τ j) +
            (1 : ℝ) ^ (b * p - 1) * τ 1) := by rw [← mul_sum, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left hunion (by positivity)
  have hconst : (m : ℝ) ^ p * M = stechkinConst a p m := by
    rw [stechkinConst_def, rpow_add hm_pos p 1, rpow_one]; dsimp only [M]; ring
  exact (hstep.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))).trans_eq
    (by rw [← hconst]; ring)

/-- Scaled-inhomogeneity form of `Real.le_stechkinConst_mul_sum` with $C_\tau \ge 0$. -/
theorem le_mul_stechkinConst_mul_sum {a p C_τ : ℝ} {m k : ℕ} {σ τ : ℕ → ℝ}
    (ha : 1 < a) (hp : 0 ≤ p) (hm : a < (m : ℝ)) (hk : 1 ≤ k) (hC : 0 ≤ C_τ)
    (hτ : ∀ v, 0 ≤ τ v) (hσ1 : σ 1 ≤ C_τ * τ 1)
    (hrec : ∀ u ∈ Icc 1 k, ∀ v ∈ Icc 1 u, σ u ≤ (a * (v : ℝ) / (u : ℝ)) ^ p * σ v + C_τ * τ v) :
    σ k ≤ C_τ * stechkinConst a p m * (k : ℝ) ^ (-(stechkinExponent a m * p)) *
      ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v := by
  have h := le_stechkinConst_mul_sum ha hp hm hk (fun v ↦ mul_nonneg hC (hτ v)) hσ1 hrec
  have hsum : (∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * (C_τ * τ v)) =
      C_τ * ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsum] at h; exact h.trans_eq (by ring)

/-- Sequence-indexed formulation of the discrete Stechkin–Marchaud inequality for $a > 1$ and
$p \ge 0$. -/
theorem exists_stechkin_marchaud_seq {a p : ℝ} (ha : 1 < a) (hp : 0 ≤ p) :
    ∃ b C : ℕ → ℝ, (∀ m, 0 < b m ∧ b m < 1) ∧ Tendsto b atTop (𝓝 1) ∧ (∀ m, 0 < C m) ∧
      ∀ (m k : ℕ) (σ τ : ℕ → ℝ), 1 ≤ k → (∀ v, 0 ≤ τ v) → σ 1 ≤ τ 1 →
        (∀ u ∈ Icc 1 k, ∀ v ∈ Icc 1 u, σ u ≤ (a * (v : ℝ) / (u : ℝ)) ^ p * σ v + τ v) →
        σ k ≤ C m * (k : ℝ) ^ (-(b m * p)) *
          ∑ v ∈ Icc 1 k, (v : ℝ) ^ (b m * p - 1) * τ v := by
  let m₀ : ℕ := ⌊a⌋₊ + 1
  have hm₀ : ∀ m : ℕ, a < ((m + m₀ : ℕ) : ℝ) := fun m ↦
    (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast Nat.le_add_left m₀ m)
  refine ⟨fun m ↦ stechkinExponent a (m + m₀), fun m ↦ stechkinConst a p (m + m₀),
    fun m ↦ ⟨stechkinExponent_pos ha (hm₀ m), stechkinExponent_lt_one ha (hm₀ m)⟩,
    (tendsto_stechkinExponent_atTop (zero_lt_one.trans ha)).comp (tendsto_add_atTop_nat m₀),
    fun m ↦ stechkinConst_pos a p (by positivity),
    fun m k σ τ hk hτ hσ1 hrec ↦ le_stechkinConst_mul_sum ha hp (hm₀ m) hk hτ hσ1 hrec⟩

/-- **Single-index Stechkin–Marchaud counterexample**: for any $a > 1$, $p > 0$, $b > 0$, and
$C \in \mathbb{R}$, there exist $k \ge 2$ and nonnegative $\sigma, \tau$ with $\sigma_1 = 0$
satisfying $\sigma_k \le (a v / k)^p \sigma_v + \tau_v$ ($1 \le v \le k$) while
$C k^{-b p} \sum_{v=1}^k v^{b p - 1} \tau_v < \sigma_k$. -/
theorem exists_gt_stechkin_sum_of_single_index {a p b : ℝ} (ha : 1 < a) (hp : 0 < p)
    (hb : 0 < b) (C : ℝ) :
    ∃ (k : ℕ) (σ τ : ℕ → ℝ), 2 ≤ k ∧ (∀ v, 0 ≤ σ v) ∧ (∀ v, 0 ≤ τ v) ∧ σ 1 = 0 ∧
      (∀ v ∈ Icc 1 k, σ k ≤ (a * (v : ℝ) / (k : ℝ)) ^ p * σ v + τ v) ∧
      C * (k : ℝ) ^ (-(b * p)) * ∑ v ∈ Icc 1 k, (v : ℝ) ^ (b * p - 1) * τ v < σ k := by
  have htend : Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ (-(b * p))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (mul_pos hb hp)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk2, hkC⟩ :=
    ((eventually_ge_atTop 2).and (htend.eventually (Iio_mem_nhds zero_lt_one))).exists
  let σ : ℕ → ℝ := fun v ↦ if v = 1 then 0 else if v = k then 1 else (k : ℝ) ^ p
  let τ : ℕ → ℝ := fun v ↦ if v = 1 then 1 else 0
  have hk_ne1 : k ≠ 1 := by omega
  have hσk : σ k = 1 := by simp [σ, hk_ne1]
  refine ⟨k, σ, τ, hk2, fun _ ↦ by dsimp only [σ]; split_ifs <;> positivity,
    fun _ ↦ by dsimp only [τ]; split_ifs <;> positivity, by simp [σ], ?_, ?_⟩
  · intro v hv; obtain ⟨hv1, hvk⟩ := mem_Icc.mp hv; rw [hσk]
    rcases eq_or_lt_of_le hv1 with rfl | hv_gt1
    · simp [σ, τ]
    · have hv_ne1 : v ≠ 1 := by omega
      rcases eq_or_lt_of_le hvk with rfl | hv_ltk
      · simp only [τ, hv_ne1, ↓reduceIte, add_zero, hσk, mul_one]
        rw [mul_div_cancel_right₀ a (by positivity)]; exact (one_lt_rpow ha hp).le
      · have hv_nek : v ≠ k := by omega
        simp only [σ, τ, hv_ne1, hv_nek, ↓reduceIte, add_zero]
        rw [← mul_rpow (by positivity) (by positivity), div_mul_cancel₀ _ (by positivity)]
        have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_gt1
        exact (one_lt_rpow (by nlinarith : 1 < a * (v : ℝ)) hp).le
  · have hsum : (∑ v ∈ Icc 1 k, (v : ℝ) ^ (b * p - 1) * τ v) = 1 := by
      rw [sum_eq_single 1 (fun v _ hv1 ↦ by simp [τ, hv1])
        (fun h1 ↦ (h1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim)]; simp [τ]
    rwa [hsum, mul_one, hσk]

/-- Nonexistence of uniform Stechkin–Marchaud sequences under the single-index hypothesis
($a > 1$, $p > 0$). -/
theorem not_exists_stechkin_marchaud_seq_single_index {a p : ℝ} (ha : 1 < a) (hp : 0 < p) :
    ¬ ∃ b C : ℕ → ℝ, (∀ m, 0 < b m ∧ b m < 1) ∧ Tendsto b atTop (𝓝 1) ∧
      ∀ (m k : ℕ) (σ τ : ℕ → ℝ), 1 ≤ k → (∀ v, 0 ≤ σ v) → (∀ v, 0 ≤ τ v) → σ 1 = 0 →
        (∀ v ∈ Icc 1 k, σ k ≤ (a * (v : ℝ) / (k : ℝ)) ^ p * σ v + τ v) →
        σ k ≤ C m * (k : ℝ) ^ (-(b m * p)) *
          ∑ v ∈ Icc 1 k, (v : ℝ) ^ (b m * p - 1) * τ v := by
  rintro ⟨b, C, hb, _, hbound⟩
  obtain ⟨k, σ, τ, hk2, hσ, hτ, hσ1, hrec, hlt⟩ :=
    exists_gt_stechkin_sum_of_single_index ha hp (hb 0).1 (C 0)
  linarith [hbound 0 k σ τ (by omega) hσ hτ hσ1 hrec]

end StechkinMarchaudSeq

/-! ### Weighted Maxima, Dyadic Selection, $K$-Functional Reduction, and Power Sums -/

section WeightedMaxAndPowerSums

/-- Finite weighted maximum $\max_{1 \le v \le k} v^\beta \tau_v$ (equal to $0$ when $k = 0$). -/
noncomputable def weightedMaxIcc (β : ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (Icc 1 k).sup' (nonempty_Icc.mpr hk) (fun v ↦ (v : ℝ) ^ β * τ v) else 0

lemma weightedMaxIcc_def (β : ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    weightedMaxIcc β τ k =
      if hk : 1 ≤ k then (Icc 1 k).sup' (nonempty_Icc.mpr hk) (fun v ↦ (v : ℝ) ^ β * τ v)
      else 0 := rfl

@[simp, grind =] lemma weightedMaxIcc_zero_right (β : ℝ) (τ : ℕ → ℝ) :
    weightedMaxIcc β τ 0 = 0 := by simp [weightedMaxIcc_def]

@[simp, grind =] lemma weightedMaxIcc_one_right (β : ℝ) (τ : ℕ → ℝ) :
    weightedMaxIcc β τ 1 = τ 1 := by simp [weightedMaxIcc_def]

lemma weightedMaxIcc_eq_sup' (β : ℝ) (τ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    weightedMaxIcc β τ k =
      (Icc 1 k).sup' (nonempty_Icc.mpr hk) (fun v ↦ (v : ℝ) ^ β * τ v) := by
  simp [weightedMaxIcc_def, hk]

lemma le_weightedMaxIcc {β : ℝ} {τ : ℕ → ℝ} {v k : ℕ} (hv : v ∈ Icc 1 k) :
    (v : ℝ) ^ β * τ v ≤ weightedMaxIcc β τ k := by
  rw [weightedMaxIcc_eq_sup' β τ ((mem_Icc.mp hv).1.trans (mem_Icc.mp hv).2)]
  exact le_sup' (f := fun u : ℕ ↦ (u : ℝ) ^ β * τ u) hv

lemma weightedMaxIcc_le_iff {β M : ℝ} {τ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    weightedMaxIcc β τ k ≤ M ↔ ∀ v ∈ Icc 1 k, (v : ℝ) ^ β * τ v ≤ M := by
  rw [weightedMaxIcc_eq_sup' β τ hk, sup'_le_iff]

lemma weightedMaxIcc_nonneg {β : ℝ} {τ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hτ : ∀ v, 0 ≤ τ v) :
    0 ≤ weightedMaxIcc β τ k :=
  (mul_nonneg (by positivity) (hτ 1)).trans (le_weightedMaxIcc (mem_Icc.mpr ⟨le_rfl, hk⟩))

@[simp, grind =] lemma weightedMaxIcc_zero_seq (β : ℝ) (k : ℕ) : weightedMaxIcc β 0 k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_antisymm ((weightedMaxIcc_le_iff hk).mpr fun _ _ ↦ by simp)
      (weightedMaxIcc_nonneg hk fun _ ↦ le_rfl)

/-- Attainment of `Real.weightedMaxIcc` at some $k_1 \in [1, k]$ for $k \ge 1$. -/
theorem exists_mem_Icc_eq_weightedMaxIcc (β : ℝ) (τ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ k₁ ∈ Icc 1 k, (k₁ : ℝ) ^ β * τ k₁ = weightedMaxIcc β τ k := by
  rw [weightedMaxIcc_eq_sup' β τ hk]
  obtain ⟨k₁, h1, h2⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hk) (fun v : ℕ ↦ (v : ℝ) ^ β * τ v)
  exact ⟨k₁, h1, h2.symm⟩

/-- Exact evaluation witness: $\max_{1 \le v \le k} v^\beta v^{-\beta} = 1$ for $k \ge 1$. -/
theorem weightedMaxIcc_rpow_neg_self (β : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    weightedMaxIcc β (fun v : ℕ ↦ (v : ℝ) ^ (-β)) k = 1 := by
  apply le_antisymm
  · refine (weightedMaxIcc_le_iff hk).mpr fun v hv ↦ ?_
    have hv_pos : (0 : ℝ) < (v : ℝ) := by have := (mem_Icc.mp hv).1; positivity
    rw [← rpow_add hv_pos, add_neg_cancel, rpow_zero]
  · simpa using le_weightedMaxIcc (β := β) (τ := fun v : ℕ ↦ (v : ℝ) ^ (-β))
      (mem_Icc.mpr ⟨le_rfl, hk⟩)

/-- Antitonicity of $k^{-\beta} \max_{1 \le v \le k} v^\beta \tau_v$ in $\beta$. -/
theorem rpow_neg_mul_weightedMaxIcc_antitone {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {τ : ℕ → ℝ}
    (hτ : ∀ v, 0 ≤ τ v) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-β₂) * weightedMaxIcc β₂ τ k ≤ (k : ℝ) ^ (-β₁) * weightedMaxIcc β₁ τ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hle : weightedMaxIcc β₂ τ k ≤ (k : ℝ) ^ (β₂ - β₁) * weightedMaxIcc β₁ τ k :=
    (weightedMaxIcc_le_iff hk).mpr fun v hv ↦ by
      have hv_pos : (0 : ℝ) < (v : ℝ) := by have := (mem_Icc.mp hv).1; positivity
      rw [show (v : ℝ) ^ β₂ * τ v = (v : ℝ) ^ (β₂ - β₁) * ((v : ℝ) ^ β₁ * τ v) by
        rw [← mul_assoc, ← rpow_add hv_pos, sub_add_cancel]]
      exact mul_le_mul (rpow_le_rpow hv_pos.le (by exact_mod_cast (mem_Icc.mp hv).2) (by linarith))
        (le_weightedMaxIcc hv) (mul_nonneg (by positivity) (hτ v)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (by rw [← mul_assoc, ← rpow_add hk_pos]; ring_nf)

/-- **Dyadic minimum selection**: for any $\gamma \in \mathbb{R}$, nonnegative $\tau$, and
$k \ge 1$, selects $l \in [\lceil k / 2 \rceil, k]$ minimizing $\tau$ on that interval with
$k / 2 \le l$ and
$\tau_l \le 2 \max(1, 2^{\gamma - 1}) k^{-\gamma} \sum_{v=1}^k v^{\gamma - 1} \tau_v$. -/
theorem exists_mem_Icc_half_le_rpow_sum (γ : ℝ) {τ : ℕ → ℝ} (hτ : ∀ v, 0 ≤ τ v)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ l ∈ Icc ((k + 1) / 2) k, (k : ℝ) / 2 ≤ (l : ℝ) ∧
      (∀ v ∈ Icc ((k + 1) / 2) k, τ l ≤ τ v) ∧
      τ l ≤ 2 * max 1 (2 ^ (γ - 1)) * (k : ℝ) ^ (-γ) *
        ∑ v ∈ Icc 1 k, (v : ℝ) ^ (γ - 1) * τ v := by
  set J := Icc ((k + 1) / 2) k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨l, hl_mem, hl_min⟩ := exists_min_image J τ (nonempty_Icc.mpr (by omega))
  have hk2 : ∀ v ∈ J, (k : ℝ) / 2 ≤ (v : ℝ) := fun v hv ↦ by
    have : (k : ℝ) ≤ 2 * (v : ℝ) := by
      exact_mod_cast (by have := (mem_Icc.mp hv).1; omega : k ≤ 2 * v)
    linarith
  refine ⟨l, hl_mem, hk2 l hl_mem, hl_min, ?_⟩
  have hcard : (k : ℝ) / 2 ≤ (J.card : ℝ) := by
    rw [Nat.card_Icc]
    have : (k : ℝ) ≤ 2 * ((k + 1 - (k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * (k + 1 - (k + 1) / 2))
    linarith
  have havg := rpow_mul_le_sum_of_bounds (γ := γ) hk_pos zero_lt_two zero_lt_two hτ
    (fun v hv ↦ ⟨hk2 v hv, by exact_mod_cast (mem_Icc.mp hv).2⟩) hcard hl_min
  have hsub : ∑ v ∈ J, (v : ℝ) ^ (γ - 1) * τ v ≤ ∑ v ∈ Icc 1 k, (v : ℝ) ^ (γ - 1) * τ v :=
    sum_le_sum_of_subset_of_nonneg (fun v hv ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hv).1; omega,
      (mem_Icc.mp hv).2⟩) fun v _ _ ↦ mul_nonneg (by positivity) (hτ v)
  have hmul := mul_le_mul_of_nonneg_left (havg.trans (mul_le_mul_of_nonneg_left hsub
    (by
      have : (0 : ℝ) < max (2 ^ (γ - 1)) 1 := zero_lt_one.trans_le (le_max_right _ _)
      positivity)))
    (by positivity : 0 ≤ (k : ℝ) ^ (-γ))
  rw [← mul_assoc, ← rpow_add hk_pos, neg_add_cancel, rpow_zero, one_mul, max_comm] at hmul
  exact hmul.trans_eq (by ring)

/-- **Discrete $K$-functional Stechkin–Marchaud reduction**: converts
$\omega_k \le C_K (\tau_l + (l / k)^p \sigma_l)$ ($l \in [1, k]$) and pairwise recursion on
$\sigma$ into a Stechkin–Marchaud sum bound on $\omega_k$. -/
theorem le_rpow_sum_of_kFunctional_bound {a p C_K C_τ : ℝ} {m k : ℕ} {ω σ τ : ℕ → ℝ}
    (ha : 1 < a) (hp : 0 < p) (hm : a < (m : ℝ)) (hk : 1 ≤ k)
    (hCK : 0 ≤ C_K) (hCτ : 0 ≤ C_τ)
    (hσ : ∀ v, 0 ≤ σ v) (hτ : ∀ v, 0 ≤ τ v) (hσ1 : σ 1 ≤ C_τ * τ 1)
    (hrec : ∀ u ∈ Icc 1 k, ∀ v ∈ Icc 1 u, σ u ≤ (a * (v : ℝ) / (u : ℝ)) ^ p * σ v + C_τ * τ v)
    (hK : ∀ l ∈ Icc 1 k, ω k ≤ C_K * (τ l + ((l : ℝ) / (k : ℝ)) ^ p * σ l)) :
    ω k ≤ C_K * (2 * max 1 (2 ^ (stechkinExponent a m * p - 1)) +
        2 ^ (stechkinExponent a m * p) * C_τ * stechkinConst a p m) *
      (k : ℝ) ^ (-(stechkinExponent a m * p)) *
      ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v := by
  set b := stechkinExponent a m
  have hbp : 0 < b * p := mul_pos (stechkinExponent_pos ha hm) hp
  obtain ⟨l, hl_J, hl_ge, _, hτ_l⟩ := exists_mem_Icc_half_le_rpow_sum (b * p) hτ hk
  have hl_1 : 1 ≤ l := by have := (mem_Icc.mp hl_J).1; omega
  have hl_k : l ≤ k := (mem_Icc.mp hl_J).2
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hσ_l := le_mul_stechkinConst_mul_sum ha hp.le hm hl_1 hCτ hτ hσ1
    (fun u hu v hv ↦ hrec u (mem_Icc.mpr ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.trans hl_k⟩) v hv)
  have hl_rpow : (l : ℝ) ^ (-(b * p)) ≤ 2 ^ (b * p) * (k : ℝ) ^ (-(b * p)) := by
    have hinv := (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (rpow_le_rpow (by positivity) hl_ge hbp.le)
    rw [div_rpow hk_pos.le zero_le_two, inv_div, div_eq_mul_inv,
      ← rpow_neg hl_pos.le, ← rpow_neg hk_pos.le] at hinv; exact hinv
  have hsum_sub : ∑ v ∈ Icc 1 l, (v : ℝ) ^ (b * p - 1) * τ v ≤
      ∑ v ∈ Icc 1 k, (v : ℝ) ^ (b * p - 1) * τ v :=
    sum_le_sum_of_subset_of_nonneg (fun v hv ↦ mem_Icc.mpr ⟨(mem_Icc.mp hv).1,
      (mem_Icc.mp hv).2.trans hl_k⟩) fun v _ _ ↦ mul_nonneg (by positivity) (hτ v)
  set S := ∑ v ∈ Icc 1 k, (v : ℝ) ^ (b * p - 1) * τ v
  have hC_pos := stechkinConst_pos a p (zero_lt_one.trans (one_lt_nat_of_lt ha hm))
  have hσ_bound : ((l : ℝ) / (k : ℝ)) ^ p * σ l ≤
      (2 ^ (b * p) * C_τ * stechkinConst a p m) * (k : ℝ) ^ (-(b * p)) * S := by
    have hratio : ((l : ℝ) / (k : ℝ)) ^ p ≤ 1 :=
      rpow_le_one (by positivity) ((div_le_one hk_pos).mpr (by exact_mod_cast hl_k)) hp.le
    calc ((l : ℝ) / (k : ℝ)) ^ p * σ l ≤ 1 * σ l := mul_le_mul_of_nonneg_right hratio (hσ l)
      _ ≤ C_τ * stechkinConst a p m * (l : ℝ) ^ (-(b * p)) *
            ∑ v ∈ Icc 1 l, (v : ℝ) ^ (b * p - 1) * τ v := by simpa using hσ_l
      _ ≤ C_τ * stechkinConst a p m * (2 ^ (b * p) * (k : ℝ) ^ (-(b * p))) * S :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl_rpow (by positivity)) hsum_sub
            (sum_nonneg fun v _ ↦ mul_nonneg (by positivity) (hτ v)) (by positivity)
      _ = (2 ^ (b * p) * C_τ * stechkinConst a p m) * (k : ℝ) ^ (-(b * p)) * S := by ring
  exact ((hK l (mem_Icc.mpr ⟨hl_1, hl_k⟩)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hτ_l hσ_bound) hCK)).trans_eq (by ring)

private lemma sum_Icc_one_add_rpow_sub_one_le {p : ℝ} (hp : p ≠ 0) (hp1 : p ≤ 1) (m : ℕ) :
    ∑ v ∈ Icc 1 (1 + m), (v : ℝ) ^ (p - 1) ≤ 1 + (((1 + m : ℕ) : ℝ) ^ p - 1) / p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc 1 (1 + (m + 1)) = insert (1 + m + 1) (Icc 1 (1 + m)) := by
      ext v; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    set a : ℝ := ((1 + m : ℕ) : ℝ); set b : ℝ := ((1 + m + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hab : a < b := by dsimp only [a, b]; exact_mod_cast Nat.lt_succ_self (1 + m)
    have hder : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t : ℝ ↦ t ^ p / p) (x ^ (p - 1)) x :=
      fun x hx ↦ by
        have hd := (hasDerivAt_rpow_const (p := p) (Or.inl (ha.trans_le hx.1).ne')).div_const p
        rwa [mul_div_cancel_left₀ _ hp] at hd
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p / p)
      (fun x ↦ x ^ (p - 1)) hab (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hder x (Set.Ioo_subset_Icc_self hx))
    have hba : b - a = 1 := by dsimp only [a, b]; push_cast; ring
    have hmvt : b ^ (p - 1) ≤ (b ^ p - a ^ p) / p := by
      have h1 : c ^ (p - 1) = (b ^ p - a ^ p) / p := by rw [hc, hba, div_one, sub_div]
      rw [← h1]; exact rpow_le_rpow_of_nonpos (ha.trans hac) hcb.le (by linarith)
    rw [show (1 + (m + 1) : ℕ) = 1 + m + 1 by omega]
    linarith [show (b ^ p - a ^ p) / p + (a ^ p - 1) / p = (b ^ p - 1) / p by ring]

/-- Convergent power-sum bound $\sum_{v=1}^k v^{-\delta - 1} \le 1 + \delta^{-1}$ ($\delta > 0$). -/
theorem sum_Icc_rpow_neg_sub_one_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∑ v ∈ Icc 1 k, (v : ℝ) ^ (-δ - 1) ≤ 1 + 1 / δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Order.lt_one_iff, Icc_eq_empty_of_lt, sum_empty, one_div]; positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hk_pos : 1 ≤ k)
  have ht := sum_Icc_one_add_rpow_sub_one_le (p := -δ) (by linarith) (by linarith) m
  rw [show (((1 + m : ℕ) : ℝ) ^ (-δ) - 1) / (-δ) =
    (1 / δ) * (1 - ((1 + m : ℕ) : ℝ) ^ (-δ)) by rw [div_neg]; ring] at ht
  nlinarith [show (0 : ℝ) ≤ ((1 + m : ℕ) : ℝ) ^ (-δ) by positivity, show 0 ≤ 1 / δ by positivity]

/-- Growing power-sum bound $\sum_{v=1}^k v^{\delta - 1} \le (1 + \delta^{-1}) k^\delta$
($\delta > 0$, $k \ge 1$). -/
theorem sum_Icc_rpow_sub_one_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ v ∈ Icc 1 k, (v : ℝ) ^ (δ - 1) ≤ (1 + 1 / δ) * (k : ℝ) ^ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hsum := sum_le_sum fun v (hv : v ∈ Icc 1 k) ↦
      rpow_le_rpow (by positivity) (show (v : ℝ) ≤ k by exact_mod_cast (mem_Icc.mp hv).2)
        (by linarith : 0 ≤ δ - 1)
    rw [sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul] at hsum
    have hk_mul : (k : ℝ) * (k : ℝ) ^ (δ - 1) = (k : ℝ) ^ δ := by
      have hr := (rpow_add hk_pos 1 (δ - 1)).symm; rwa [rpow_one, add_sub_cancel] at hr
    rw [hk_mul] at hsum
    have h1 : 1 ≤ 1 + 1 / δ := by linarith [show 0 ≤ 1 / δ by positivity]
    exact hsum.trans (by simpa using mul_le_mul_of_nonneg_right h1 (by positivity))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have ht := sum_Icc_one_add_rpow_sub_one_le (p := δ) hδ.ne' hδ1.le m
    have h1_le : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) ^ δ :=
      one_le_rpow (by exact_mod_cast (show 1 ≤ 1 + m by omega)) hδ.le
    rw [show (((1 + m : ℕ) : ℝ) ^ δ - 1) / δ = (1 / δ) * (((1 + m : ℕ) : ℝ) ^ δ - 1) by ring] at ht
    nlinarith [show 0 ≤ 1 / δ by positivity]

/-- **Weighted-sum to weighted-maximum bridge**: for $\beta < \gamma$, nonnegative $\tau$, and
$k \ge 1$,
$k^{-\gamma} \sum_{v=1}^k v^{\gamma - 1} \tau_v \le (1 + (\gamma - \beta)^{-1}) k^{-\beta}
\max_{1 \le v \le k} v^\beta \tau_v$. -/
theorem rpow_neg_mul_sum_le_weightedMaxIcc {β γ : ℝ} (hβγ : β < γ) {τ : ℕ → ℝ}
    (hτ : ∀ v, 0 ≤ τ v) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-γ) * ∑ v ∈ Icc 1 k, (v : ℝ) ^ (γ - 1) * τ v ≤
      (1 + 1 / (γ - β)) * (k : ℝ) ^ (-β) * weightedMaxIcc β τ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsum1 : ∑ v ∈ Icc 1 k, (v : ℝ) ^ (γ - 1) * τ v ≤
      (∑ v ∈ Icc 1 k, (v : ℝ) ^ (γ - β - 1)) * weightedMaxIcc β τ k := by
    rw [sum_mul]; refine sum_le_sum fun v hv ↦ ?_
    have hv_pos : (0 : ℝ) < (v : ℝ) := by have := (mem_Icc.mp hv).1; positivity
    rw [show (v : ℝ) ^ (γ - 1) * τ v = (v : ℝ) ^ (γ - β - 1) * ((v : ℝ) ^ β * τ v) by
      rw [← mul_assoc, ← rpow_add hv_pos]; ring_nf]
    exact mul_le_mul_of_nonneg_left (le_weightedMaxIcc hv) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_right
    (sum_Icc_rpow_sub_one_le (sub_pos.mpr hβγ) hk) (weightedMaxIcc_nonneg hk hτ)))
    (by positivity)).trans_eq ?_
  calc (k : ℝ) ^ (-γ) * ((1 + 1 / (γ - β)) * (k : ℝ) ^ (γ - β) * weightedMaxIcc β τ k)
      = (1 + 1 / (γ - β)) * ((k : ℝ) ^ (-γ) * (k : ℝ) ^ (γ - β)) * weightedMaxIcc β τ k := by ring
    _ = (1 + 1 / (γ - β)) * (k : ℝ) ^ (-β) * weightedMaxIcc β τ k := by
        rw [← rpow_add hk_pos]; ring_nf

/-- **Sub-saturation Lipschitz converse**: for $a > 1$ and $0 < \alpha < p$, there exist $m > a$
with $\alpha < b_m(a) p$ and $C > 0$ such that $\tau_v \le M v^{-\alpha}$ ($v \ge 1$) implies
$k^{-b_m(a) p} \sum_{v=1}^k v^{b_m(a) p - 1} \tau_v \le C M k^{-\alpha}$. -/
theorem exists_stechkinExponent_sum_le_rpow_neg {a p α : ℝ} (ha : 1 < a) (hα : 0 < α)
    (hαp : α < p) :
    ∃ (m : ℕ) (C : ℝ), a < (m : ℝ) ∧ α < stechkinExponent a m * p ∧ 0 < C ∧
      ∀ (τ : ℕ → ℝ) (M : ℝ) (k : ℕ), (∀ v, 0 ≤ τ v) → 0 ≤ M →
        (∀ v, 1 ≤ v → τ v ≤ M * (v : ℝ) ^ (-α)) → 1 ≤ k →
        (k : ℝ) ^ (-(stechkinExponent a m * p)) *
          ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v ≤
          C * M * (k : ℝ) ^ (-α) := by
  have hp : 0 < p := hα.trans hαp
  obtain ⟨m, ham, hθ⟩ := exists_stechkinExponent_gt ha ((div_lt_one hp).mpr hαp)
  have hα_lt : α < stechkinExponent a m * p := (div_lt_iff₀ hp).mp hθ
  set γ := stechkinExponent a m * p
  refine ⟨m, 1 + 1 / (γ - α), ham, hα_lt, by have := sub_pos.mpr hα_lt; positivity,
    fun τ M k hτ hM hτ_le hk ↦ ?_⟩
  have hw_le : weightedMaxIcc α τ k ≤ M := (weightedMaxIcc_le_iff hk).mpr fun v hv ↦ by
    have hv_pos : (0 : ℝ) < (v : ℝ) := by have := (mem_Icc.mp hv).1; positivity
    exact (mul_le_mul_of_nonneg_left (hτ_le v (mem_Icc.mp hv).1) (by positivity)).trans_eq
      (by rw [mul_left_comm, ← rpow_add hv_pos, add_neg_cancel, rpow_zero, mul_one])
  exact ((rpow_neg_mul_sum_le_weightedMaxIcc hα_lt hτ hk).trans
    (mul_le_mul_of_nonneg_left hw_le (by have := sub_pos.mpr hα_lt; positivity))).trans_eq
    (by ring)

end WeightedMaxAndPowerSums

/-! ### Converse Localization ($K = M k$), Type A Bridges, and Tail Counterexamples -/

section ConverseLocalization

/-- Explicit scale multiplier $\lfloor (2^q C_a C_b C_\beta)^{1 / (\beta - q)} \rfloor_+ + 1$
used in the $K = M k$ strong converse localization. -/
noncomputable def localizationScale (q β C_a C_b C_β : ℝ) : ℕ :=
  ⌊(2 ^ q * C_a * C_b * C_β) ^ (1 / (β - q))⌋₊ + 1

lemma localizationScale_def (q β C_a C_b C_β : ℝ) :
    localizationScale q β C_a C_b C_β =
      ⌊(2 ^ q * C_a * C_b * C_β) ^ (1 / (β - q))⌋₊ + 1 := rfl

@[simp, grind =] lemma localizationScale_self (q C_a C_b C_β : ℝ) :
    localizationScale q q C_a C_b C_β = 2 := by simp [localizationScale_def]

lemma localizationScale_pos (q β C_a C_b C_β : ℝ) : 0 < localizationScale q β C_a C_b C_β :=
  Nat.succ_pos _

/-- Explicit uniform constant $C_a M^q C_\beta$ (with $M = \mathrm{localizationScale}$) in the
strong converse inequality $\omega_k \le C \sup_{v \ge k} \tau_v$. -/
noncomputable def strongConverseConst (q β C_a C_b C_β : ℝ) : ℝ :=
  C_a * (localizationScale q β C_a C_b C_β : ℝ) ^ q * C_β

lemma strongConverseConst_def (q β C_a C_b C_β : ℝ) :
    strongConverseConst q β C_a C_b C_β =
      C_a * (localizationScale q β C_a C_b C_β : ℝ) ^ q * C_β := rfl

@[simp, grind =] lemma strongConverseConst_zero_right (q β C_a C_b : ℝ) :
    strongConverseConst q β C_a C_b 0 = 0 := by simp [strongConverseConst_def]

/-- Positivity of `Real.strongConverseConst` when $C_a, C_\beta > 0$. -/
theorem strongConverseConst_pos (q β : ℝ) {C_a C_b C_β : ℝ} (hCa : 0 < C_a) (hCβ : 0 < C_β) :
    0 < strongConverseConst q β C_a C_b C_β := by
  rw [strongConverseConst_def]
  have : (0 : ℝ) < (localizationScale q β C_a C_b C_β : ℝ) :=
    Nat.cast_pos.mpr (localizationScale_pos q β C_a C_b C_β)
  positivity

/-- **Lower weighted-maximum bound**: under ceiling dilation of order $q \ge 0$ and direct bound
$\tau_v \le C_b \omega_v$, for every $\beta \ge q$ and $k \ge 1$,
$k^{-\beta} \max_{1 \le v \le k} v^\beta \tau_v \le 2^q C_a C_b \omega_k$. -/
theorem rpow_neg_mul_weightedMaxIcc_le_of_ceil_dilation {q β C_a C_b : ℝ} {ω τ : ℕ → ℝ} {k : ℕ}
    (hq : 0 ≤ q) (hβ : q ≤ β) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (hω : ∀ v, 0 ≤ ω v) (hk : 1 ≤ k)
    (hdil : ∀ n t, 1 ≤ n → n ≤ t → ω n ≤ C_a * (⌈(t : ℝ) / (n : ℝ)⌉₊ : ℝ) ^ q * ω t)
    (hdir : ∀ v, 1 ≤ v → τ v ≤ C_b * ω v) :
    (k : ℝ) ^ (-β) * weightedMaxIcc β τ k ≤ 2 ^ q * C_a * C_b * ω k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbound : weightedMaxIcc β τ k ≤ (k : ℝ) ^ β * (2 ^ q * C_a * C_b * ω k) :=
    (weightedMaxIcc_le_iff hk).mpr fun v hv ↦ by
      obtain ⟨hv1, hvk⟩ := mem_Icc.mp hv
      have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
      have hceil : (⌈(k : ℝ) / (v : ℝ)⌉₊ : ℝ) ^ q ≤ 2 ^ q * ((k : ℝ) / (v : ℝ)) ^ q := by
        rw [← mul_rpow zero_le_two (by positivity)]
        refine rpow_le_rpow (by positivity) ?_ hq
        have h1 : 1 ≤ (k : ℝ) / (v : ℝ) := (one_le_div hv_pos).mpr (by exact_mod_cast hvk)
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) / (v : ℝ))]
      have hω_v : ω v ≤ 2 ^ q * C_a * ((k : ℝ) / (v : ℝ)) ^ q * ω k :=
        ((hdil v k hv1 hvk).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil hCa) (hω k))).trans_eq
          (by ring)
      have hv_rpow : (v : ℝ) ^ β * ((k : ℝ) / (v : ℝ)) ^ q ≤ (k : ℝ) ^ β := by
        rw [div_rpow hk_pos.le hv_pos.le, div_eq_mul_inv, ← rpow_neg hv_pos.le]
        calc (v : ℝ) ^ β * ((k : ℝ) ^ q * (v : ℝ) ^ (-q))
            = (v : ℝ) ^ (β - q) * (k : ℝ) ^ q := by
              rw [mul_comm ((k : ℝ) ^ q), ← mul_assoc, ← rpow_add hv_pos, sub_eq_add_neg]
          _ ≤ (k : ℝ) ^ (β - q) * (k : ℝ) ^ q := mul_le_mul_of_nonneg_right
              (rpow_le_rpow hv_pos.le (by exact_mod_cast hvk) (by linarith)) (by positivity)
          _ = (k : ℝ) ^ β := by rw [← rpow_add hk_pos, sub_add_cancel]
      have h1 := mul_le_mul_of_nonneg_left
        ((hdir v hv1).trans (mul_le_mul_of_nonneg_left hω_v hCb)) (by positivity : 0 ≤ (v : ℝ) ^ β)
      exact (by linarith : (v : ℝ) ^ β * τ v ≤
        ((v : ℝ) ^ β * ((k : ℝ) / (v : ℝ)) ^ q) * (2 ^ q * C_a * C_b * ω k)).trans
        (mul_le_mul_of_nonneg_right hv_rpow (by have := hω k; positivity))
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
    (by rw [← mul_assoc, ← rpow_add hk_pos, neg_add_cancel, rpow_zero, one_mul])

/-- **$K = M k$ Maximizer Localization (Strong Converse Inequality)**: given $0 \le q < \beta$,
ceiling dilation of order $q$, direct bound $\tau_v \le C_b \omega_v$, and upper $\beta$-weighted
maximum bound $\omega_t \le C_\beta t^{-\beta} \max_{1 \le v \le t} v^\beta \tau_v$, we have
$\omega_k \le \mathrm{strongConverseConst}(q, \beta, C_a, C_b, C_\beta) \sup_{v \ge k} \tau_v$
whenever $\{\tau_v \mid v \ge k\}$ is bounded above ($k \ge 1$). -/
theorem le_sSup_Ici_of_weightedMaxIcc_upper {q β C_a C_b C_β : ℝ} {ω τ : ℕ → ℝ} {k : ℕ}
    (hq : 0 ≤ q) (hβ : q < β) (hCa : 0 < C_a) (hCb : 0 < C_b) (hCβ : 0 < C_β)
    (hω : ∀ v, 0 ≤ ω v) (hτ : ∀ v, 0 ≤ τ v) (hk : 1 ≤ k)
    (hdil : ∀ n t, 1 ≤ n → n ≤ t → ω n ≤ C_a * (⌈(t : ℝ) / (n : ℝ)⌉₊ : ℝ) ^ q * ω t)
    (hdir : ∀ v, 1 ≤ v → τ v ≤ C_b * ω v)
    (hup : ∀ t, 1 ≤ t → ω t ≤ C_β * (t : ℝ) ^ (-β) * weightedMaxIcc β τ t)
    (hbdd : BddAbove (τ '' Set.Ici k)) :
    ω k ≤ strongConverseConst q β C_a C_b C_β * sSup (τ '' Set.Ici k) := by
  set M := localizationScale q β C_a C_b C_β
  have hM1 := localizationScale_pos q β C_a C_b C_β
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set K := M * k
  have hK1 : 1 ≤ K := Nat.mul_le_mul hM1 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hceil_K : ⌈(K : ℝ) / (k : ℝ)⌉₊ = M := by
    rw [show (K : ℝ) / (k : ℝ) = (M : ℝ) by
      dsimp only [K]; rw [Nat.cast_mul, mul_div_cancel_right₀ _ hk_pos.ne'], Nat.ceil_natCast]
  have hdil_kK : ω k ≤ C_a * (M : ℝ) ^ q * ω K := by
    simpa [hceil_K] using hdil k K hk (le_mul_of_one_le_left (Nat.zero_le k) hM1)
  have hsSup_nn : 0 ≤ sSup (τ '' Set.Ici k) :=
    (hτ k).trans (le_csSup hbdd (Set.mem_image_of_mem τ (Set.mem_Ici.mpr le_rfl)))
  obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ := exists_mem_Icc_eq_weightedMaxIcc β τ hK1
  obtain ⟨hk₁_1, hk₁_K⟩ := mem_Icc.mp hk₁_mem
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
  rcases eq_or_lt_of_le (hτ k₁) with hτ_zero | hτ_pos
  · have hωK : ω K ≤ 0 := by
      have := hup K hK1; rw [← hk₁_eq, ← hτ_zero, mul_zero, mul_zero] at this; exact this
    exact (hdil_kK.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hωK)).trans
      (mul_nonneg (strongConverseConst_pos q β hCa hCβ).le hsSup_nn)
  · set δ := β - q; have hδ : 0 < δ := sub_pos.mpr hβ
    set C₈ := 2 ^ q * C_a * C_b * C_β; have hC₈ : 0 < C₈ := by positivity
    have hM_gt : C₈ < (M : ℝ) ^ δ := by
      have hlt : C₈ ^ (1 / δ) < (M : ℝ) := by
        dsimp only [M]; rw [localizationScale_def]
        exact_mod_cast Nat.lt_floor_add_one (C₈ ^ (1 / δ))
      have hr := rpow_lt_rpow (by positivity) hlt hδ
      rwa [← rpow_mul hC₈.le, one_div_mul_cancel hδ.ne', rpow_one] at hr
    have hchain : (K : ℝ) ^ (-q) * ((k₁ : ℝ) ^ q * τ k₁) ≤
        C₈ * ((K : ℝ) ^ (-β) * ((k₁ : ℝ) ^ β * τ k₁)) := by
      calc (K : ℝ) ^ (-q) * ((k₁ : ℝ) ^ q * τ k₁) ≤ (K : ℝ) ^ (-q) * weightedMaxIcc q τ K :=
            mul_le_mul_of_nonneg_left (le_weightedMaxIcc hk₁_mem) (by positivity)
        _ ≤ 2 ^ q * C_a * C_b * ω K :=
            rpow_neg_mul_weightedMaxIcc_le_of_ceil_dilation hq le_rfl hCa.le hCb.le hω hK1 hdil hdir
        _ ≤ 2 ^ q * C_a * C_b * (C_β * (K : ℝ) ^ (-β) * weightedMaxIcc β τ K) :=
            mul_le_mul_of_nonneg_left (hup K hK1) (by positivity)
        _ = C₈ * ((K : ℝ) ^ (-β) * ((k₁ : ℝ) ^ β * τ k₁)) := by rw [← hk₁_eq]; dsimp only [C₈]; ring
    have hlhs : (K : ℝ) ^ (-q) * ((k₁ : ℝ) ^ q * τ k₁) = ((k₁ : ℝ) / (K : ℝ)) ^ q * τ k₁ := by
      rw [div_rpow hk₁_pos.le hK_pos.le, div_eq_mul_inv, ← rpow_neg hK_pos.le]; ring
    have hrhs : (K : ℝ) ^ (-β) * ((k₁ : ℝ) ^ β * τ k₁) =
        ((k₁ : ℝ) / (K : ℝ)) ^ δ * (((k₁ : ℝ) / (K : ℝ)) ^ q * τ k₁) := by
      rw [← mul_assoc (((k₁ : ℝ) / (K : ℝ)) ^ δ), ← rpow_add (div_pos hk₁_pos hK_pos),
        show δ + q = β by dsimp only [δ]; ring,
        div_rpow hk₁_pos.le hK_pos.le, div_eq_mul_inv, ← rpow_neg hK_pos.le]; ring
    rw [hlhs, hrhs, ← mul_assoc] at hchain
    have h1_lt : 1 < ((k₁ : ℝ) / (k : ℝ)) ^ δ := by
      have h1_le : 1 ≤ C₈ * ((k₁ : ℝ) / (K : ℝ)) ^ δ :=
        le_of_mul_le_mul_right (by simpa using hchain) (by positivity)
      refine (h1_le.trans_lt (mul_lt_mul_of_pos_right hM_gt (by positivity))).trans_eq ?_
      rw [← mul_rpow hM_pos.le (by positivity)]
      congr 1; dsimp only [K]; rw [Nat.cast_mul]; field_simp
    have hk_le_k₁ : k ≤ k₁ := by
      have hk_lt : (k : ℝ) < (k₁ : ℝ) := by
        by_contra! hle
        linarith [rpow_le_one (by positivity) ((div_le_one hk_pos).mpr hle) hδ.le]
      exact (by exact_mod_cast hk_lt : k < k₁).le
    have hratio_β : (K : ℝ) ^ (-β) * (k₁ : ℝ) ^ β ≤ 1 := by
      have hr := rpow_le_one (by positivity)
        ((div_le_one hK_pos).mpr (show (k₁ : ℝ) ≤ K by exact_mod_cast hk₁_K)) (by linarith : 0 ≤ β)
      rwa [div_rpow hk₁_pos.le hK_pos.le, div_eq_mul_inv, ← rpow_neg hK_pos.le, mul_comm] at hr
    have hωK : ω K ≤ C_β * sSup (τ '' Set.Ici k) := by
      have hτ_le := le_csSup hbdd (Set.mem_image_of_mem τ (Set.mem_Ici.mpr hk_le_k₁))
      have h1 := hup K hK1; rw [← hk₁_eq] at h1
      exact ((by linarith : ω K ≤ C_β * (((K : ℝ) ^ (-β) * (k₁ : ℝ) ^ β) * τ k₁)).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul hratio_β hτ_le hτ_pos.le zero_le_one) hCβ.le)).trans_eq (by ring)
    exact (hdil_kK.trans (mul_le_mul_of_nonneg_left hωK (by positivity))).trans_eq
      (by rw [strongConverseConst_def]; ring)

/-- Boundedness above of $\{\tau_v \mid v \ge k\}$ from direct bound and quasi-antitonicity. -/
theorem bddAbove_Ici_of_almost_antitone {C_b C_m : ℝ} {ω τ : ℕ → ℝ} {k : ℕ}
    (hCb : 0 ≤ C_b) (hdir : ∀ v, k ≤ v → τ v ≤ C_b * ω v)
    (hant : ∀ v, k ≤ v → ω v ≤ C_m * ω k) : BddAbove (τ '' Set.Ici k) :=
  ⟨C_b * (C_m * ω k), by
    rintro _ ⟨v, hv, rfl⟩
    exact (hdir v (Set.mem_Ici.mp hv)).trans (mul_le_mul_of_nonneg_left (hant v hv) hCb)⟩

/-- Lower converse direction $\sup_{v \ge k} \tau_v \le C_b C_m \omega_k$ from direct bound and
quasi-antitonicity. -/
theorem sSup_Ici_le_of_almost_antitone {C_b C_m : ℝ} {ω τ : ℕ → ℝ} {k : ℕ}
    (hCb : 0 ≤ C_b) (hdir : ∀ v, k ≤ v → τ v ≤ C_b * ω v)
    (hant : ∀ v, k ≤ v → ω v ≤ C_m * ω k) : sSup (τ '' Set.Ici k) ≤ C_b * C_m * ω k := by
  rw [csSup_le_iff (bddAbove_Ici_of_almost_antitone hCb hdir hant)
    ⟨τ k, Set.mem_image_of_mem τ (Set.mem_Ici.mpr le_rfl)⟩]
  rintro _ ⟨v, hv, rfl⟩
  exact ((hdir v (Set.mem_Ici.mp hv)).trans
    (mul_le_mul_of_nonneg_left (hant v hv) hCb)).trans_eq (by ring)

/-- **Type A to $\beta$-weighted maximum bridge**: converts $\omega_v \le C_0 \tau_v$ ($v \ge K_0$)
and $\omega_v \le C_1 \tau_1$ ($1 \le v < K_0$) into an upper $\beta$-weighted maximum bound for
every $\beta \ge 0$ and $k \ge 1$. -/
theorem weightedMaxIcc_upper_of_typeA {β C₀ C₁ : ℝ} {K₀ k : ℕ} {ω τ : ℕ → ℝ}
    (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hτ : ∀ v, 0 ≤ τ v) (hk : 1 ≤ k)
    (htypeA : ∀ v, K₀ ≤ v → ω v ≤ C₀ * τ v)
    (hbase : ∀ v, 1 ≤ v → v < K₀ → ω v ≤ C₁ * τ 1) :
    ω k ≤ max C₀ (C₁ * (max K₀ 1 : ℕ) ^ β) * (k : ℝ) ^ (-β) * weightedMaxIcc β τ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set Cβ := max C₀ (C₁ * (max K₀ 1 : ℕ) ^ β)
  rcases le_or_gt K₀ k with hkK | hkK
  · have hτk : τ k ≤ (k : ℝ) ^ (-β) * weightedMaxIcc β τ k := by
      calc τ k = (k : ℝ) ^ (-β) * ((k : ℝ) ^ β * τ k) := by
            rw [← mul_assoc, ← rpow_add hk_pos, neg_add_cancel, rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_weightedMaxIcc (mem_Icc.mpr ⟨hk, le_rfl⟩))
            (by positivity)
    exact ((htypeA k hkK).trans (mul_le_mul (le_max_left _ _) hτk (hτ k)
      (hC₀.trans (le_max_left _ _)))).trans_eq (by ring)
  · have hτ1 : τ 1 ≤ weightedMaxIcc β τ k := by
      simpa using le_weightedMaxIcc (β := β) (mem_Icc.mpr ⟨le_rfl, hk⟩)
    have hrpow : 1 ≤ ((max K₀ 1 : ℕ) : ℝ) ^ β * (k : ℝ) ^ (-β) := by
      have h2 := mul_le_mul_of_nonneg_right (rpow_le_rpow hk_pos.le
        (show (k : ℝ) ≤ ((max K₀ 1 : ℕ) : ℝ) by exact_mod_cast hkK.le.trans (le_max_left _ _)) hβ)
        (by positivity : 0 ≤ (k : ℝ) ^ (-β))
      rwa [← rpow_add hk_pos, add_neg_cancel, rpow_zero] at h2
    have h1 := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul hrpow hτ1 (hτ 1) (by positivity)) hC₁
    exact ((hbase k hk hkK).trans ((by linarith : C₁ * τ 1 ≤ (C₁ * ((max K₀ 1 : ℕ) : ℝ) ^ β) *
      ((k : ℝ) ^ (-β) * weightedMaxIcc β τ k)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (by positivity) (weightedMaxIcc_nonneg hk hτ))))).trans_eq (by ring)

/-- **Strong converse from Type A + $K = M k$ localization**: given ceiling dilation of order
$q \ge 0$, $\beta > q$, direct bound, and Type A + base bounds, yields
$\omega_k \le C \sup_{v \ge k} \tau_v$ whenever $\{\tau_v \mid v \ge k\}$ is bounded above. -/
theorem le_sSup_Ici_of_typeA {q β C_a C_b C₀ C₁ : ℝ} {K₀ k : ℕ} {ω τ : ℕ → ℝ}
    (hq : 0 ≤ q) (hβ : q < β) (hCa : 0 < C_a) (hCb : 0 < C_b) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hω : ∀ v, 0 ≤ ω v) (hτ : ∀ v, 0 ≤ τ v) (hk : 1 ≤ k)
    (hdil : ∀ n t, 1 ≤ n → n ≤ t → ω n ≤ C_a * (⌈(t : ℝ) / (n : ℝ)⌉₊ : ℝ) ^ q * ω t)
    (hdir : ∀ v, 1 ≤ v → τ v ≤ C_b * ω v)
    (htypeA : ∀ v, K₀ ≤ v → ω v ≤ C₀ * τ v)
    (hbase : ∀ v, 1 ≤ v → v < K₀ → ω v ≤ C₁ * τ 1)
    (hbdd : BddAbove (τ '' Set.Ici k)) :
    ω k ≤ strongConverseConst q β C_a C_b (max C₀ (C₁ * (max K₀ 1 : ℕ) ^ β)) *
      sSup (τ '' Set.Ici k) :=
  le_sSup_Ici_of_weightedMaxIcc_upper hq hβ hCa hCb (hC₀.trans_le (le_max_left _ _)) hω hτ hk
    hdil hdir (fun _ ht ↦ weightedMaxIcc_upper_of_typeA (hq.trans hβ.le) hC₀.le hC₁ hτ ht
      htypeA hbase) hbdd

/-- **Unboundedness of the $(q + 1/4)$-weighted tail set**: if $c > 0$ and $c v^{-q} \le \tau_v$
eventually, then $\{v^{q + 1/4} \tau_v \mid v \ge k\}$ is not bounded above. -/
theorem not_bddAbove_rpow_quarter_Ici_of_eventually_le {c q : ℝ} {τ : ℕ → ℝ} (hc : 0 < c)
    (hτ : ∀ᶠ v : ℕ in atTop, c * (v : ℝ) ^ (-q) ≤ τ v) (k : ℕ) :
    ¬ BddAbove ((fun v : ℕ ↦ (v : ℝ) ^ (q + 1 / 4) * τ v) '' Set.Ici k) := by
  rintro ⟨B, hB⟩
  have htend : Tendsto (fun v : ℕ ↦ c * (v : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨v, ⟨hvk, hvτ⟩, hvB⟩ :=
    (((eventually_ge_atTop (max k 1)).and hτ).and (htend.eventually_gt_atTop B)).exists
  have hv_pos : (0 : ℝ) < (v : ℝ) := by have : 1 ≤ v := (le_max_right k 1).trans hvk; positivity
  have hle_B : (v : ℝ) ^ (q + 1 / 4) * τ v ≤ B :=
    hB (Set.mem_image_of_mem _ (Set.mem_Ici.mpr ((le_max_left k 1).trans hvk)))
  have hge_c : c * (v : ℝ) ^ (1 / 4 : ℝ) ≤ (v : ℝ) ^ (q + 1 / 4) * τ v := by
    rw [show c * (v : ℝ) ^ (1 / 4 : ℝ) = (v : ℝ) ^ (q + 1 / 4) * (c * (v : ℝ) ^ (-q)) by
      rw [mul_left_comm, ← rpow_add hv_pos]; ring_nf]
    exact mul_le_mul_of_nonneg_left hvτ (by positivity)
  linarith

private lemma bddAbove_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range (fun v : ℕ ↦ (v : ℝ) ^ (-α))) := by
  refine ⟨1, ?_⟩; rintro _ ⟨v, rfl⟩
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · simp [zero_rpow (neg_ne_zero.mpr hα.ne')]
  · exact rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hv_pos) (by linarith)

private lemma rpow_neg_le_ceil_div_rpow_mul {γ δ : ℝ} (hγδ : γ ≤ δ) (hδ : 0 ≤ δ) {n t : ℕ}
    (hn : 1 ≤ n) (hnt : n ≤ t) :
    (n : ℝ) ^ (-γ) ≤ (⌈(t : ℝ) / (n : ℝ)⌉₊ : ℝ) ^ δ * (t : ℝ) ^ (-γ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by have : 1 ≤ t := hn.trans hnt; positivity
  rw [show (n : ℝ) ^ (-γ) = ((t : ℝ) / (n : ℝ)) ^ γ * (t : ℝ) ^ (-γ) by
    rw [div_rpow ht_pos.le hn_pos.le, div_eq_mul_inv, ← rpow_neg hn_pos.le,
      mul_right_comm, ← rpow_add ht_pos, add_neg_cancel, rpow_zero, one_mul]]
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_le ((one_le_div hn_pos).mpr (by exact_mod_cast hnt)) hγδ).trans
      (rpow_le_rpow (by positivity) (Nat.le_ceil _) hδ)) (by positivity)

/-- **Sequence-level counterexample to the tail $(q + 1/4)$-weighted maximum**: for $q > 0$ and
$k \ge 1$, exhibits $\omega = \tau$ satisfying ceiling dilation, finite-interval identities at
$q$ and $q + 1/4$, and $\tau_v \to 0$, while $\{v^{q + 1/4} \tau_v \mid v \ge k\}$ is unbounded. -/
theorem exists_not_bddAbove_rpow_quarter_Ici {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ω τ : ℕ → ℝ, 0 < ω k ∧ (∀ v, 0 ≤ ω v) ∧ (∀ v, 0 ≤ τ v) ∧
      (∀ n t, 1 ≤ n → n ≤ t → ω n ≤ (⌈(t : ℝ) / (n : ℝ)⌉₊ : ℝ) ^ q * ω t) ∧
      (∀ v, τ v ≤ ω v) ∧ (∀ v, ω v ≤ τ v) ∧
      Tendsto τ atTop (𝓝 0) ∧ BddAbove (Set.range τ) ∧
      ω k = (k : ℝ) ^ (-q) * weightedMaxIcc q τ k ∧
      ω k = (k : ℝ) ^ (-(q + 1 / 4)) * weightedMaxIcc (q + 1 / 4) τ k ∧
      ¬ BddAbove ((fun v : ℕ ↦ (v : ℝ) ^ (q + 1 / 4) * τ v) '' Set.Ici k) := by
  let τ : ℕ → ℝ := fun v ↦ (v : ℝ) ^ (-q)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  refine ⟨τ, τ, by dsimp only [τ]; positivity, fun _ ↦ by dsimp only [τ]; positivity,
    fun _ ↦ by dsimp only [τ]; positivity,
    fun _ _ hn hnt ↦ rpow_neg_le_ceil_div_rpow_mul le_rfl hq.le hn hnt,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop, bddAbove_range_rpow_neg hq,
    by rw [weightedMaxIcc_rpow_neg_self q hk, mul_one], ?_,
    not_bddAbove_rpow_quarter_Ici_of_eventually_le zero_lt_one
      (Eventually.of_forall fun _ ↦ by simp [τ]) k⟩
  have hw2 : weightedMaxIcc (q + 1 / 4) τ k = (k : ℝ) ^ (1 / 4 : ℝ) := by
    apply le_antisymm
    · refine (weightedMaxIcc_le_iff hk).mpr fun v hv ↦ ?_
      have hv_pos : (0 : ℝ) < (v : ℝ) := by have := (mem_Icc.mp hv).1; positivity
      dsimp only [τ]; rw [← rpow_add hv_pos, show q + 1 / 4 + -q = (1 / 4 : ℝ) by ring]
      exact rpow_le_rpow hv_pos.le (by exact_mod_cast (mem_Icc.mp hv).2) (by norm_num)
    · have hle := le_weightedMaxIcc (β := q + 1 / 4) (τ := τ) (mem_Icc.mpr ⟨hk, le_rfl⟩)
      dsimp only [τ] at hle
      rwa [← rpow_add hk_pos, show q + 1 / 4 + -q = (1 / 4 : ℝ) by ring] at hle
  rw [hw2, ← rpow_add hk_pos]; dsimp only [τ]; congr 1; ring

/-- **Insufficiency of sub-exponent Stechkin–Marchaud sums for saturation converses**: for $q > 0$,
$b < 1$, and $C \in \mathbb{R}$, exhibits $k \ge 1$ and $\omega, \tau \ge 0$ satisfying ceiling
dilation, $\tau_v \le \omega_v$, and $\omega_u \le u^{-b q} \sum_{v=1}^u v^{b q - 1} \tau_v$,
while both $C k^{-q} \max_{1 \le v \le k} v^q \tau_v < \omega_k$ and
$C \sup_{v \ge k} \tau_v < \omega_k$. -/
theorem exists_gt_sSup_Ici_of_weak_stechkin_sum {q b : ℝ} (hq : 0 < q) (hb1 : b < 1) (C : ℝ) :
    ∃ (k : ℕ) (ω τ : ℕ → ℝ), 1 ≤ k ∧ (∀ v, 0 ≤ ω v) ∧ (∀ v, 0 ≤ τ v) ∧
      (∀ n t, 1 ≤ n → n ≤ t → ω n ≤ (⌈(t : ℝ) / (n : ℝ)⌉₊ : ℝ) ^ q * ω t) ∧
      (∀ v, 1 ≤ v → τ v ≤ ω v) ∧
      (∀ u, 1 ≤ u → ω u ≤ (u : ℝ) ^ (-(b * q)) *
        ∑ v ∈ Icc 1 u, (v : ℝ) ^ (b * q - 1) * τ v) ∧
      BddAbove (Set.range τ) ∧
      C * (k : ℝ) ^ (-q) * weightedMaxIcc q τ k < ω k ∧
      C * sSup (τ '' Set.Ici k) < ω k := by
  let ω : ℕ → ℝ := fun u ↦ (u : ℝ) ^ (-(b * q))
  let τ : ℕ → ℝ := fun v ↦ (v : ℝ) ^ (-q)
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((1 - b) * q)) atTop atTop :=
    (tendsto_rpow_atTop (mul_pos (sub_pos.mpr hb1) hq)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hkC⟩ := ((eventually_ge_atTop 1).and (htend.eventually_gt_atTop C)).exists
  refine ⟨k, ω, τ, hk1, fun _ ↦ by dsimp only [ω]; positivity,
    fun _ ↦ by dsimp only [τ]; positivity,
    fun _ _ hn hnt ↦ rpow_neg_le_ceil_div_rpow_mul (by nlinarith) hq.le hn hnt,
    fun _ hv ↦ rpow_le_rpow_of_exponent_le (by exact_mod_cast hv) (by nlinarith), ?_,
    bddAbove_range_rpow_neg hq, ?_⟩
  · intro u hu
    have h1_le : (1 : ℝ) ≤ ∑ v ∈ Icc 1 u, (v : ℝ) ^ (b * q - 1) * τ v := by
      simpa [τ] using single_le_sum (f := fun v : ℕ ↦ (v : ℝ) ^ (b * q - 1) * τ v)
        (fun _ _ ↦ by dsimp only [τ]; positivity) (mem_Icc.mpr ⟨le_rfl, hu⟩)
    simpa [ω] using mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ (u : ℝ) ^ (-(b * q)))
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsSup_eq : sSup (τ '' Set.Ici k) = (k : ℝ) ^ (-q) := by
      have hle : ∀ y ∈ τ '' Set.Ici k, y ≤ (k : ℝ) ^ (-q) := by
        rintro _ ⟨v, hv, rfl⟩
        exact rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Set.mem_Ici.mp hv) (by linarith)
      exact le_antisymm
        (csSup_le ⟨τ k, Set.mem_image_of_mem τ (Set.mem_Ici.mpr le_rfl)⟩ hle)
        (le_csSup ⟨(k : ℝ) ^ (-q), hle⟩ (Set.mem_image_of_mem τ (Set.mem_Ici.mpr le_rfl)))
    have hlt : C * (k : ℝ) ^ (-q) < ω k := by
      refine (mul_lt_mul_of_pos_right hkC (by positivity : 0 < (k : ℝ) ^ (-q))).trans_eq ?_
      dsimp only [ω]; rw [← rpow_add hk_pos]; ring_nf
    exact ⟨by simpa [τ, weightedMaxIcc_rpow_neg_self q hk1] using hlt,
      by simpa [hsSup_eq] using hlt⟩

end ConverseLocalization

/-! ### Modulus Discretization and Asymptotic Order Equivalences -/

section ModulusDiscretization

/-- **Modulus discretization equivalence**: for $\omega$ nonnegative and monotone on $(0, \delta_0]$
and $\alpha \ge 0$, $\omega(k^{-1}) = O(k^{-\alpha})$ as $k \to \infty$ is equivalent to
$\omega(\delta) = O(\delta^\alpha)$ as $\delta \to 0^+$. -/
theorem isBigO_inv_nat_iff_isBigO_nhdsGT {ω : ℝ → ℝ} {δ₀ α : ℝ}
    (hδ₀ : 0 < δ₀) (hα : 0 ≤ α) (hω_nn : ∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ ω δ)
    (hω_mono : MonotoneOn ω (Set.Ioc 0 δ₀)) :
    (fun k : ℕ ↦ ω (k : ℝ)⁻¹) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-α)) ↔
      ω =O[𝓝[>] 0] (fun δ : ℝ ↦ δ ^ α) := by
  constructor
  · intro hO
    obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hC.bound
    set N := max (max K₀ 2) (⌈δ₀⁻¹⌉₊ + 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by positivity : 0 < N)
    refine IsBigO.of_bound (2 ^ α * C) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (inv_pos.mpr hN_pos))] with δ ⟨hδ_pos, hδ_lt⟩
    have hinv_gt : (N : ℝ) < δ⁻¹ := by
      have h := (inv_lt_inv₀ (inv_pos.mpr hN_pos) hδ_pos).mpr (hδ_lt.trans_le (min_le_right _ _))
      rwa [inv_inv] at h
    set k := ⌊δ⁻¹⌋₊
    have hk_ge_N : N ≤ k := (Nat.le_floor_iff (by positivity)).mpr hinv_gt.le
    have hk_ge_2 : 2 ≤ k := ((le_max_right K₀ 2).trans (le_max_left _ _)).trans hk_ge_N
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hδ_le_kinv : δ ≤ (k : ℝ)⁻¹ := by
      have h := (inv_le_inv₀ (inv_pos.mpr hδ_pos) hk_pos).mpr (Nat.floor_le (by positivity))
      rwa [inv_inv] at h
    have hkinv_le_δ₀ : (k : ℝ)⁻¹ ≤ δ₀ := (inv_le_comm₀ hk_pos hδ₀).mpr
      ((Nat.le_ceil δ₀⁻¹).trans_lt
        (by exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans hk_ge_N))).le
    have hk_bound := hK₀ k (((le_max_left K₀ 2).trans (le_max_left _ _)).trans hk_ge_N)
    rw [norm_of_nonneg (hω_nn _ ⟨inv_pos.mpr hk_pos, hkinv_le_δ₀⟩),
      norm_of_nonneg (by positivity)] at hk_bound
    have hrpow_k : (k : ℝ) ^ (-α) ≤ 2 ^ α * δ ^ α := by
      rw [rpow_neg hk_pos.le, ← inv_rpow hk_pos.le, ← mul_rpow zero_le_two hδ_pos.le]
      refine rpow_le_rpow (by positivity) ?_ hα
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_2
      have h := (inv_le_inv₀ hk_pos (by positivity)).mpr
        (show (2 * δ)⁻¹ ≤ (k : ℝ) by rw [mul_inv]; linarith [Nat.lt_floor_add_one δ⁻¹])
      rwa [inv_inv] at h
    rw [norm_of_nonneg (hω_nn δ ⟨hδ_pos, hδ_lt.le.trans (min_le_left _ _)⟩),
      norm_of_nonneg (by positivity)]
    exact ((hω_mono ⟨hδ_pos, hδ_lt.le.trans (min_le_left _ _)⟩
      ⟨inv_pos.mpr hk_pos, hkinv_le_δ₀⟩ hδ_le_kinv).trans
      (hk_bound.trans (mul_le_mul_of_nonneg_left hrpow_k hC_pos.le))).trans_eq (by ring)
  · intro hO
    have htend : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono fun _ hk ↦
          Set.mem_Ioi.mpr (inv_pos.mpr (by exact_mod_cast hk))⟩
    refine (hO.comp_tendsto htend).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    simp only [Function.comp_apply, inv_rpow hk_pos.le, rpow_neg hk_pos.le]

private lemma one_le_and_inv_mem_Ioc_of_ceil_lt {δ₀ : ℝ} {k : ℕ} (hδ₀ : 0 < δ₀)
    (hk : ⌈δ₀⁻¹⌉₊ + 1 ≤ k) : 1 ≤ k ∧ (k : ℝ)⁻¹ ∈ Set.Ioc 0 δ₀ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact ⟨by omega, inv_pos.mpr hk_pos, (inv_le_comm₀ hk_pos hδ₀).mpr
    ((Nat.le_ceil δ₀⁻¹).trans_lt (by exact_mod_cast hk)).le⟩

private lemma isBigO_inv_nat_of_le_mul {τ : ℕ → ℝ} {ω : ℝ → ℝ} {δ₀ C₁ : ℝ}
    (hδ₀ : 0 < δ₀) (hτ : ∀ v, 0 ≤ τ v) (hω_nn : ∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ ω δ)
    (hdir : ∀ k : ℕ, 1 ≤ k → τ k ≤ C₁ * ω (k : ℝ)⁻¹) :
    τ =O[atTop] (fun k : ℕ ↦ ω (k : ℝ)⁻¹) := by
  refine IsBigO.of_bound C₁ ?_
  filter_upwards [eventually_ge_atTop (⌈δ₀⁻¹⌉₊ + 1)] with k hk
  obtain ⟨hk1, hmem⟩ := one_le_and_inv_mem_Ioc_of_ceil_lt hδ₀ hk
  rw [norm_of_nonneg (hτ k), norm_of_nonneg (hω_nn _ hmem)]; exact hdir k hk1

/-- **Asymptotic order equivalence from direct and strong converse bounds**: under
$\tau_k \le C_1 \omega(k^{-1})$ and $\omega(k^{-1}) \le C_2 \sup_{v \ge k} \tau_v$,
$\tau_k = O(k^{-\alpha}) \iff \omega(\delta) = O(\delta^\alpha)$ for every $\alpha > 0$. -/
theorem isBigO_rpow_neg_iff_isBigO_rpow_of_sSup_Ici {τ : ℕ → ℝ} {ω : ℝ → ℝ}
    {δ₀ α C₁ C₂ : ℝ} (hδ₀ : 0 < δ₀) (hα : 0 < α) (hC₂ : 0 ≤ C₂)
    (hτ : ∀ v, 0 ≤ τ v) (hω_nn : ∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ ω δ)
    (hω_mono : MonotoneOn ω (Set.Ioc 0 δ₀))
    (hdir : ∀ k, 1 ≤ k → τ k ≤ C₁ * ω (k : ℝ)⁻¹)
    (hconv : ∀ k, 1 ≤ k → BddAbove (τ '' Set.Ici k) → ω (k : ℝ)⁻¹ ≤ C₂ * sSup (τ '' Set.Ici k)) :
    τ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-α)) ↔ ω =O[𝓝[>] 0] (fun δ : ℝ ↦ δ ^ α) := by
  rw [← isBigO_inv_nat_iff_isBigO_nhdsGT hδ₀ hα.le hω_nn hω_mono]
  refine ⟨fun hO ↦ ?_, (isBigO_inv_nat_of_le_mul hδ₀ hτ hω_nn hdir).trans⟩
  obtain ⟨M, hM_pos, hM⟩ := hO.exists_pos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hM.bound
  refine IsBigO.of_bound (C₂ * M) ?_
  filter_upwards [eventually_ge_atTop (max K₀ (⌈δ₀⁻¹⌉₊ + 1))] with k hk
  obtain ⟨hk1, hmem⟩ := one_le_and_inv_mem_Ioc_of_ceil_lt hδ₀ ((le_max_right _ _).trans hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have htail : ∀ y ∈ τ '' Set.Ici k, y ≤ M * (k : ℝ) ^ (-α) := by
    rintro _ ⟨v, hv, rfl⟩
    have hvb := hK₀ v (((le_max_left _ _).trans hk).trans (Set.mem_Ici.mp hv))
    rw [norm_of_nonneg (hτ v), norm_of_nonneg (by positivity)] at hvb
    exact hvb.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Set.mem_Ici.mp hv) (by linarith)) hM_pos.le)
  rw [norm_of_nonneg (hω_nn _ hmem), norm_of_nonneg (by positivity)]
  exact ((hconv k hk1 ⟨M * (k : ℝ) ^ (-α), htail⟩).trans (mul_le_mul_of_nonneg_left
    (csSup_le ⟨τ k, Set.mem_image_of_mem τ (Set.mem_Ici.mpr le_rfl)⟩ htail) hC₂)).trans_eq (by ring)

/-- **Sub-saturation asymptotic order equivalence from Stechkin–Marchaud sums ($0 < \alpha < p$)**:
under direct bound $\tau_k \le C_1 \omega(k^{-1})$ and weak Stechkin–Marchaud bounds on
$\omega(k^{-1})$, $\tau_k = O(k^{-\alpha}) \iff \omega(\delta) = O(\delta^\alpha)$. -/
theorem isBigO_rpow_neg_iff_isBigO_rpow_of_stechkin_sum {τ : ℕ → ℝ} {ω : ℝ → ℝ}
    {a p δ₀ α C₁ : ℝ} (ha : 1 < a) (hδ₀ : 0 < δ₀) (hα : 0 < α) (hαp : α < p)
    (hτ : ∀ v, 0 ≤ τ v) (hω_nn : ∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ ω δ)
    (hω_mono : MonotoneOn ω (Set.Ioc 0 δ₀))
    (hdir : ∀ k : ℕ, 1 ≤ k → τ k ≤ C₁ * ω (k : ℝ)⁻¹)
    (hsm : ∀ m : ℕ, a < (m : ℝ) → ∃ C_m ≥ 0, ∀ k : ℕ, 1 ≤ k →
      ω (k : ℝ)⁻¹ ≤ C_m * (k : ℝ) ^ (-(stechkinExponent a m * p)) *
        ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v) :
    τ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-α)) ↔ ω =O[𝓝[>] 0] (fun δ : ℝ ↦ δ ^ α) := by
  rw [← isBigO_inv_nat_iff_isBigO_nhdsGT hδ₀ hα.le hω_nn hω_mono]
  refine ⟨fun hO ↦ ?_, (isBigO_inv_nat_of_le_mul hδ₀ hτ hω_nn hdir).trans⟩
  obtain ⟨m, C_sub, ham, _, _, hsub⟩ := exists_stechkinExponent_sum_le_rpow_neg ha hα hαp
  obtain ⟨C_m, hCm_nn, hCm⟩ := hsm m ham
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hO.exists_pos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hM₀.bound
  let B : ℝ := max M₀ (weightedMaxIcc α τ (max K₀ 1))
  have hτ_global : ∀ v, 1 ≤ v → τ v ≤ B * (v : ℝ) ^ (-α) := fun v hv1 ↦ by
    have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
    rcases le_or_gt K₀ v with hvK | hvK
    · have hvb := hK₀ v hvK
      rw [norm_of_nonneg (hτ v), norm_of_nonneg (by positivity)] at hvb
      exact hvb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hw := le_weightedMaxIcc (β := α) (τ := τ) (k := max K₀ 1)
        (mem_Icc.mpr ⟨hv1, hvK.le.trans (le_max_left _ _)⟩)
      rw [show τ v = ((v : ℝ) ^ α * τ v) * (v : ℝ) ^ (-α) by
        rw [mul_comm _ (τ v), mul_assoc, ← rpow_add hv_pos, add_neg_cancel, rpow_zero, mul_one]]
      exact mul_le_mul_of_nonneg_right (hw.trans (le_max_right _ _)) (by positivity)
  refine IsBigO.of_bound (C_m * C_sub * B) ?_
  filter_upwards [eventually_ge_atTop (⌈δ₀⁻¹⌉₊ + 1)] with k hk
  obtain ⟨hk1, hmem⟩ := one_le_and_inv_mem_Ioc_of_ceil_lt hδ₀ hk
  rw [norm_of_nonneg (hω_nn _ hmem), norm_of_nonneg (by positivity)]
  exact ((by linarith [hCm k hk1] : ω (k : ℝ)⁻¹ ≤ C_m * ((k : ℝ) ^ (-(stechkinExponent a m * p)) *
    ∑ v ∈ Icc 1 k, (v : ℝ) ^ (stechkinExponent a m * p - 1) * τ v)).trans
    (mul_le_mul_of_nonneg_left
      (hsub τ B k hτ (hM₀_pos.le.trans (le_max_left _ _)) hτ_global hk1) hCm_nn)).trans_eq
    (by ring)

end ModulusDiscretization

end Real
