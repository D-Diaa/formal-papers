module

public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tauber's Theorem (1897) for Power Series and Abel–Tauber Equivalence

This module proves Tauber's 1897 theorem over real Banach spaces (if $n \cdot a_n \to 0$ and the
radial Abel limit $\lim_{r \to 1^-} \sum_{n=0}^\infty r^n \cdot a_n = S$ exists, then the ordered
partial sums converge to $S$), the exact real Abel–Tauber equivalence bridging
`Mathlib.Analysis.Complex.AbelLimit`, the unconditional specialization for nonnegative series, and
sharpness witnesses via Grandi's series $a_n = (-1)^n$.

## Main declarations

- `Asymptotics.summable_norm_pow_smul_of_tendsto_nsmul_zero`,
  `Asymptotics.summable_pow_smul_of_tendsto_nsmul_zero`: radius-of-convergence summability under
  Tauber's condition $n \cdot a_n \to 0$.
- `Asymptotics.tendsto_sum_range_of_tendsto_nsmul_zero_of_tendsto_tsum`,
  `Asymptotics.hasSum_conditional_of_tendsto_nsmul_zero_of_tendsto_tsum`: Tauber's 1897 theorem
  over real Banach spaces.
- `Asymptotics.tendsto_sum_range_iff_tendsto_tsum_powerSeries`,
  `Asymptotics.hasSum_conditional_iff_tendsto_tsum_powerSeries`,
  `Asymptotics.hasSum_of_tendsto_nsmul_zero_of_tendsto_tsum_of_nonneg`: real Abel–Tauber
  equivalence and nonnegative unconditional specialization.
- `Asymptotics.tendsto_tsum_neg_one_pow_mul_pow`, `Asymptotics.not_summable_neg_one_pow`,
  `Asymptotics.not_exists_tendsto_sum_range_neg_one_pow`: sharpness witnesses via $a_n = (-1)^n$.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Asymptotics

/-! ### Tauber's Theorem (1897) for Power Series and Abel–Tauber Equivalence -/

/-- Absolute summability inside the unit interval in Tauber's theorem: if $n \cdot a_n \to 0$ in a
seminormed real vector space $E$, then $\sum_{n=0}^\infty \|r^n \cdot a_n\|$ converges for every
$r \in \mathbb{R}$ with $|r| < 1$. -/
theorem summable_norm_pow_smul_of_tendsto_nsmul_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℕ → E}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • a n) atTop (𝓝 0)) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ ‖r ^ n • a n‖) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha.eventually (Metric.closedBall_mem_nhds 0 zero_lt_one))
  let M : ℝ := max 1 (∑ n ∈ Finset.range (N₀ + 1), ‖a n‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left M)
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg r) n)
  rcases lt_or_ge n (N₀ + 1) with hn | hn
  · exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (a k))
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd := hN₀ n (by omega)
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos] at hd
    exact ((le_mul_of_one_le_left (norm_nonneg _)
      (by exact_mod_cast (by omega : 1 ≤ n))).trans hd).trans (le_max_left _ _)

/-- Radius-of-convergence summability in Tauber's theorem: if $n \cdot a_n \to 0$ in a real Banach
space $E$, then $\sum_{n=0}^\infty r^n \cdot a_n$ converges in $E$ for every $r \in \mathbb{R}$
with $|r| < 1$. -/
theorem summable_pow_smul_of_tendsto_nsmul_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : ℕ → E}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • a n) atTop (𝓝 0)) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ r ^ n • a n) :=
  (summable_norm_pow_smul_of_tendsto_nsmul_zero ha hr).of_norm

private lemma one_sub_pow_le_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    1 - r ^ n ≤ (1 - r) * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ]
    nlinarith [pow_le_one₀ hr0 hr1 (n := k)]

/-- Tauber's Theorem (1897) for Banach-space power series: if $n \cdot a_n \to 0$ as $n \to \infty$
in a real Banach space $E$ and $\lim_{r \to 1^-} \sum_{n=0}^\infty r^n \cdot a_n = S$, then the
ordered partial sums converge to $S$, i.e. $\lim_{N \to \infty} \sum_{n=0}^{N-1} a_n = S$. -/
theorem tendsto_sum_range_of_tendsto_nsmul_zero_of_tendsto_tsum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : ℕ → E} {S : E}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • a n) atTop (𝓝 0))
    (hlim : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n • a n) (𝓝[<] 1) (𝓝 S)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 S) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have ha_norm : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖a n‖) atTop (𝓝 0) := by
    have h1 := ha.norm; rw [norm_zero] at h1
    exact h1.congr fun n ↦ by rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_norm (ε / 6) (by positivity)
  let C₁ : ℝ := ∑ k ∈ Finset.range N₁, (k : ℝ) * ‖a k‖
  have hr_tendsto : Tendsto (fun N : ℕ ↦ 1 - (N : ℝ)⁻¹) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      ((eventually_gt_atTop 0).mono fun N hN ↦ sub_lt_self 1 (inv_pos.mpr (by exact_mod_cast hN)))
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rwa [sub_zero] at h1
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hlim.comp hr_tendsto) (ε / 3) (by positivity)
  refine ⟨max 2 (max N₁ (max N₂ (⌈6 * C₁ / ε⌉₊ + 1))), fun N hN ↦ ?_⟩
  have hN_2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_N₂ : N₂ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_C₁ : 6 * C₁ / ε < N := by
    have hlt : 6 * C₁ / ε < (⌈6 * C₁ / ε⌉₊ + 1 : ℕ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    exact hlt.trans_le (by exact_mod_cast
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let r : ℝ := 1 - (N : ℝ)⁻¹
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    linarith [inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)]
  have hr1 : r < 1 := sub_lt_self 1 (inv_pos.mpr hN_pos)
  have hr_sub : 1 - r = (N : ℝ)⁻¹ := by dsimp only [r]; ring
  have h_summ := summable_pow_smul_of_tendsto_nsmul_zero ha (by rwa [abs_of_nonneg hr0])
  have h_head : ‖(∑ n ∈ Finset.range N, a n) - ∑ n ∈ Finset.range N, r ^ n • a n‖ < ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    have h_sum_le : ‖∑ n ∈ Finset.range N, (a n - r ^ n • a n)‖ ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (n : ℝ) * ‖a n‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm)
      rw [show a n - r ^ n • a n = (1 - r ^ n) • a n by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))]
      have h1 := one_sub_pow_le_mul hr0 hr1.le n; rw [hr_sub] at h1
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    have h_tail_sum : ∑ n ∈ Finset.Ico N₁ N, (n : ℝ) * ‖a n‖ ≤ (N : ℝ) * (ε / 6) := by
      calc ∑ n ∈ Finset.Ico N₁ N, (n : ℝ) * ‖a n‖
          ≤ ∑ _ ∈ Finset.Ico N₁ N, (ε / 6) := Finset.sum_le_sum fun n hn ↦ by
            have hd := hN₁ n (Finset.mem_Ico.mp hn).1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd; exact hd.le
        _ = ((N - N₁ : ℕ) : ℝ) * (ε / 6) := by simp
        _ ≤ (N : ℝ) * (ε / 6) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N N₁) (by positivity)
    have hC₁_lt : (N : ℝ)⁻¹ * C₁ < ε / 6 := by
      rw [inv_mul_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hε).mp hN_C₁]
    have h_split_sum : ∑ n ∈ Finset.range N, (n : ℝ) * ‖a n‖ =
        C₁ + ∑ n ∈ Finset.Ico N₁ N, (n : ℝ) * ‖a n‖ :=
      (Finset.sum_range_add_sum_Ico _ hN_N₁).symm
    calc ‖∑ n ∈ Finset.range N, (a n - r ^ n • a n)‖
        ≤ (N : ℝ)⁻¹ * (C₁ + (N : ℝ) * (ε / 6)) := h_sum_le.trans (mul_le_mul_of_nonneg_left
          (h_split_sum ▸ add_le_add le_rfl h_tail_sum) (inv_nonneg.mpr hN_pos.le))
      _ = (N : ℝ)⁻¹ * C₁ + ε / 6 := by field_simp [hN_pos.ne']
      _ < ε / 3 := by linarith
  have h_tail : ‖∑' k : ℕ, r ^ (k + N) • a (k + N)‖ < ε / 3 := by
    have h_geom : Summable (fun k : ℕ ↦ (ε / 6 / N) * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have h_term_le : ∀ k : ℕ, ‖r ^ (k + N) • a (k + N)‖ ≤ (ε / 6 / N) * r ^ k := fun k ↦ by
      have hkN_pos : (0 : ℝ) < (k + N : ℕ) := by exact_mod_cast (by omega : 0 < k + N)
      have hd := hN₁ (k + N) (hN_N₁.trans (Nat.le_add_left N k))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      have ha_le : ‖a (k + N)‖ ≤ ε / 6 / N := by
        calc ‖a (k + N)‖ = ((k + N : ℕ) : ℝ) * ‖a (k + N)‖ / (k + N : ℕ) := by
              field_simp [hkN_pos.ne']
          _ ≤ (ε / 6) / (k + N : ℕ) := div_le_div_of_nonneg_right hd.le hkN_pos.le
          _ ≤ ε / 6 / N := div_le_div_of_nonneg_left (by positivity) hN_pos
              (by exact_mod_cast Nat.le_add_left N k)
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hr0, pow_add]
      calc r ^ k * r ^ N * ‖a (k + N)‖
          ≤ r ^ k * 1 * (ε / 6 / N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) (pow_nonneg hr0 k))
              ha_le (norm_nonneg _) (by positivity)
        _ = ε / 6 / N * r ^ k := by ring
    have h_summ_shift := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_le h_geom
    have h_le : ‖∑' k : ℕ, r ^ (k + N) • a (k + N)‖ ≤ ε / 6 := by
      calc ‖∑' k : ℕ, r ^ (k + N) • a (k + N)‖
          ≤ ∑' k : ℕ, (ε / 6 / N) * r ^ k :=
            (norm_tsum_le_tsum_norm h_summ_shift).trans (h_summ_shift.tsum_le_tsum h_term_le h_geom)
        _ = (ε / 6 / N) * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        _ = ε / 6 := by rw [hr_sub, inv_inv]; field_simp [hN_pos.ne']
    linarith
  have h_abel : dist (∑' n : ℕ, r ^ n • a n) S < ε / 3 := hN₂ N hN_N₂
  rw [dist_eq_norm] at h_abel ⊢
  have h_decomp : (∑ n ∈ Finset.range N, a n) - S =
      ((∑ n ∈ Finset.range N, a n) - ∑ n ∈ Finset.range N, r ^ n • a n) -
        (∑' k : ℕ, r ^ (k + N) • a (k + N)) + ((∑' n : ℕ, r ^ n • a n) - S) := by
    rw [(h_summ.sum_add_tsum_nat_add N).symm]; abel
  exact ((h_decomp ▸ norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_lt
    (by linarith)

/-- Conditional `HasSum` formulation of Tauber's 1897 theorem over a real Banach space $E$. -/
theorem hasSum_conditional_of_tendsto_nsmul_zero_of_tendsto_tsum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : ℕ → E} {S : E}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • a n) atTop (𝓝 0))
    (hlim : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n • a n) (𝓝[<] 1) (𝓝 S)) :
    HasSum a S (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact tendsto_sum_range_of_tendsto_nsmul_zero_of_tendsto_tsum ha hlim

/-- Real Abel–Tauber Equivalence Theorem: under Tauber's condition $\lim_{n \to \infty} n a_n = 0$,
ordered partial-sum convergence $\lim_{N \to \infty} \sum_{n < N} a_n = S$ is equivalent to radial
Abel convergence $\lim_{r \to 1^-} \sum_{n=0}^\infty a_n r^n = S$. -/
theorem tendsto_sum_range_iff_tendsto_tsum_powerSeries {a : ℕ → ℝ} {S : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 S) ↔
      Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 S) :=
  ⟨Real.tendsto_tsum_powerSeries_nhdsWithin_lt, fun hlim ↦
    tendsto_sum_range_of_tendsto_nsmul_zero_of_tendsto_tsum ha
      (hlim.congr fun r ↦ tsum_congr fun n ↦ mul_comm (a n) (r ^ n))⟩

/-- Conditional `HasSum` form of the real Abel–Tauber Equivalence Theorem under $n a_n \to 0$. -/
theorem hasSum_conditional_iff_tendsto_tsum_powerSeries {a : ℕ → ℝ} {S : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0)) :
    HasSum a S (SummationFilter.conditional ℕ) ↔
      Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 S) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact tendsto_sum_range_iff_tendsto_tsum_powerSeries ha

/-- Unconditional `HasSum` specialization of Tauber's theorem for nonnegative real sequences. -/
theorem hasSum_of_tendsto_nsmul_zero_of_tendsto_tsum_of_nonneg {a : ℕ → ℝ} {S : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0))
    (hlim : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 S)) :
    HasSum a S :=
  (hasSum_iff_tendsto_nat_of_nonneg ha0 S).mpr
    ((tendsto_sum_range_iff_tendsto_tsum_powerSeries ha).mpr hlim)

/-- Non-tautology / sharpness witness for Tauber's condition: $a_n = (-1)^n$ has Abel limit $1 / 2$
as $r \to 1^-$. -/
theorem tendsto_tsum_neg_one_pow_mul_pow :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * r ^ n) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ (1 + r)⁻¹) 1 :=
    (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
  have hlim : Tendsto (fun r : ℝ ↦ (1 + r)⁻¹) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun r : ℝ ↦ (1 + r)⁻¹) (𝓝[<] 1) (𝓝 (1 + 1)⁻¹) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at h1; exact h1
  refine hlim.congr' ?_
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioo (-1 : ℝ) 2, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
      fun r hr ↦ ⟨hr.1.1, hr.2⟩⟩
  filter_upwards [hmem] with r hr
  have hgeom := tsum_geometric_of_norm_lt_one (show ‖-r‖ < 1 by
    rw [norm_neg, Real.norm_eq_abs, abs_lt]; exact hr)
  rw [sub_neg_eq_add] at hgeom
  exact hgeom.symm.trans (tsum_congr fun n ↦ by rw [neg_eq_neg_one_mul, mul_pow])

/-- Sharpness witness for Tauber's condition: $a_n = (-1)^n$ is not unconditionally summable. -/
theorem not_summable_neg_one_pow : ¬ Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n) := fun h ↦ by
  have h_norm := h.tendsto_atTop_zero.norm
  rw [norm_zero] at h_norm
  simp only [show ∀ n : ℕ, ‖(-1 : ℝ) ^ n‖ = 1 from fun _ ↦ by simp] at h_norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h_norm)

/-- Sharpness witness for Tauber's condition: the ordered partial sums $\sum_{n < N} (-1)^n$ do not
converge to any finite limit as $N \to \infty$. -/
theorem not_exists_tendsto_sum_range_neg_one_pow :
    ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have h_diff := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
  rw [sub_self] at h_diff
  have h_norm := (h_diff.congr fun N ↦ Finset.sum_range_succ_sub_sum (fun n ↦ (-1 : ℝ) ^ n)).norm
  rw [norm_zero] at h_norm
  simp only [show ∀ N : ℕ, ‖(-1 : ℝ) ^ N‖ = 1 from fun _ ↦ by simp] at h_norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h_norm)

end Asymptotics
