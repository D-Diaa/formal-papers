module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Martingale.Convergence

/-!
# Kronecker's Lemma and Sublinear Martingale-Difference Growth Estimates

This module develops deterministic summation-by-parts growth bounds (Kronecker's lemma in both
asymptotic `O(b_n)` and `o(b_n)` forms) together with almost-sure sublinear growth estimates for
inner-product martingale-difference partial sums in complete real inner product spaces:

1. **Kronecker's lemma (asymptotic and limit forms)**
   (`Real.isBigO_sum_of_tendsto_sum_div`, `Real.tendsto_inv_mul_sum_zero_of_tendsto_sum_div`):
   if `(b_n)` is monotone with `b_0 > 0` and `∑_{k < n} u_k / b_k` converges in `ℝ`, then
   `∑_{k < n} u_k = O(b_n)`, and if moreover `b_n → +∞`, then `b_n⁻¹ ∑_{k < n} u_k → 0`.
2. **Sublinear inner-product martingale-difference growth estimate**
   (`MeasureTheory.IsMartingaleDifference.ae_isBigO_sum_inner_rpow`): if `(e_k)` is a uniformly
   bounded martingale-difference sequence in a complete real inner product space `E` on a
   probability space and `(X_k)` is a predictable `E`-valued sequence with bounded stages, then
   for every `δ ∈ (0, 1 / 2)`,
   `∑_{k < n} ⟪X_k, e_k⟫_ℝ = O((1 + ∑_{k < n} ‖X_k‖^2)^{1/2 + δ})` almost surely.
3. **Linear-absorption corollary**
   (`MeasureTheory.IsMartingaleDifference.ae_eventually_abs_sum_inner_le`): specializing to
   `δ = 1 / 4` and applying Young's inequality yields an almost-sure pathwise bound
   `|∑_{k < n} ⟪X_k, e_k⟫_ℝ| ≤ η ∑_{k < n} ‖X_k‖^2 + C` for every `η > 0`.

## Main declarations

* `Real.isBigO_sum_of_tendsto_sum_div`
* `Real.tendsto_inv_mul_sum_zero_of_tendsto_sum_div`
* `MeasureTheory.IsMartingaleDifference.ae_isBigO_sum_inner_rpow`
* `MeasureTheory.IsMartingaleDifference.ae_eventually_abs_sum_inner_le`
-/

public section

open Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Real

section Kronecker

private lemma sum_by_parts_of_ne_zero {u b : ℕ → ℝ} (hb : ∀ k, b k ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, u k =
      b n * (∑ j ∈ Finset.range n, u j / b j) -
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (∑ j ∈ Finset.range (k + 1), u j / b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k ↦ (b (k + 1) - b k) * _),
      Finset.sum_range_succ (fun j ↦ u j / b j)]
    have hmul : b n * (u n / b n) = u n := mul_div_cancel₀ (u n) (hb n)
    linarith

private lemma abs_sum_range_le_of_tendsto_sum_div {u b : ℕ → ℝ} (hb_pos : 0 < b 0)
    (hb_mono : Monotone b) {L : ℝ}
    (hconv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k / b k) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |∑ k ∈ Finset.range n, u k| ≤ C * b n := by
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, u j / b j
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto T hconv).subset_closedBall (T 0)
  let M : ℝ := max (|T 0| + R) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hT_bdd : ∀ m : ℕ, |T m| ≤ M := fun m ↦ by
    have hd : dist (T m) (T 0) ≤ R := Metric.mem_closedBall.mp (hR (Set.mem_range_self m))
    rw [Real.dist_eq] at hd
    exact (by linarith [abs_sub_abs_le_abs_sub (T m) (T 0)] : |T m| ≤ |T 0| + R).trans
      (le_max_left _ _)
  have hb_all_pos : ∀ k : ℕ, 0 < b k := fun k ↦ hb_pos.trans_le (hb_mono (Nat.zero_le k))
  refine ⟨2 * M, by positivity, fun n ↦ ?_⟩
  rw [sum_by_parts_of_ne_zero (fun k ↦ (hb_all_pos k).ne') n]
  have h1 : |b n * T n| ≤ M * b n := by
    rw [abs_mul, abs_of_pos (hb_all_pos n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hT_bdd n) (hb_all_pos n).le
  have h2 : |∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)| ≤ M * (b n - b 0) := by
    calc
      |∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)|
          ≤ ∑ k ∈ Finset.range n, |(b (k + 1) - b k) * T (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, M * (b (k + 1) - b k) := Finset.sum_le_sum fun k _ ↦ by
          have hdiff : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_mono (Nat.le_succ k))
          rw [abs_mul, abs_of_nonneg hdiff, mul_comm]
          exact mul_le_mul_of_nonneg_right (hT_bdd (k + 1)) hdiff
      _ = M * ∑ k ∈ Finset.range n, (b (k + 1) - b k) := (Finset.mul_sum _ _ _).symm
      _ = M * (b n - b 0) := by rw [Finset.sum_range_sub b n]
  calc
    |b n * T n - ∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)|
        ≤ |b n * T n| + |∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)| := abs_sub _ _
    _ ≤ M * b n + M * (b n - b 0) := add_le_add h1 h2
    _ ≤ 2 * M * b n := by nlinarith

/-- **Kronecker's lemma (asymptotic `O(b_n)` form)**: if `b : ℕ → ℝ` is monotone with `0 < b 0`
and the partial sums `∑ k ∈ Finset.range n, u k / b k` converge in `ℝ`, then
`(fun n ↦ ∑ k ∈ Finset.range n, u k) =O[atTop] b`. -/
theorem isBigO_sum_of_tendsto_sum_div {u b : ℕ → ℝ} (hb_pos : 0 < b 0) (hb_mono : Monotone b)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k / b k) atTop (𝓝 L)) :
    (fun n ↦ ∑ k ∈ Finset.range n, u k) =O[atTop] b := by
  obtain ⟨L, hL⟩ := hconv
  obtain ⟨C, _, hC⟩ := abs_sum_range_le_of_tendsto_sum_div hb_pos hb_mono hL
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  have hb_nn : 0 ≤ b n := (hb_pos.trans_le (hb_mono (Nat.zero_le n))).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb_nn] using hC n

/-- **Kronecker's lemma (limit `o(b_n)` form)**: if `b : ℕ → ℝ` is monotone with `0 < b 0`,
diverges to `+∞`, and `∑ k ∈ Finset.range n, u k / b k` converges in `ℝ`, then
`(b n)⁻¹ * ∑ k ∈ Finset.range n, u k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_zero_of_tendsto_sum_div {u b : ℕ → ℝ} (hb_pos : 0 < b 0)
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k / b k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, u k) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hconv
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, u j / b j
  have hb_all_pos : ∀ k : ℕ, 0 < b k := fun k ↦ hb_pos.trans_le (hb_mono (Nat.zero_le k))
  have hinv_zero : Tendsto (fun n ↦ (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hinv_zero.const_mul (|L| * b 0)) (ε / 4)
    (by linarith)
  let K : ℝ := ∑ k ∈ Finset.range N₁, (b (k + 1) - b k) * |T (k + 1) - L|
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hinv_zero.const_mul K) (ε / 4) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_of_max_le_left hn
  have hn2 : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn3 : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hbn : 0 < b n := hb_all_pos n
  have hsplit_sum : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1) =
      L * (b n - b 0) + ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - L) := by
    simp_rw [show ∀ k, (b (k + 1) - b k) * T (k + 1) =
        L * (b (k + 1) - b k) + (b (k + 1) - b k) * (T (k + 1) - L) from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub b n]
  have hdecomp : (b n)⁻¹ * ∑ k ∈ Finset.range n, u k =
      (T n - L) + (L * b 0) * (b n)⁻¹ -
        (b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - L) := by
    rw [sum_by_parts_of_ne_zero (fun k ↦ (hb_all_pos k).ne') n, hsplit_sum]
    field_simp [hbn.ne']; ring
  have hterm1 : |T n - L| < ε / 4 := by simpa only [Real.dist_eq] using hN₁ n hn1
  have hterm2 : |(L * b 0) * (b n)⁻¹| < ε / 4 := by
    have h2 := hN₂ n hn2
    rw [Real.dist_eq, mul_zero, sub_zero, abs_mul, abs_mul, abs_abs, abs_of_pos hb_pos] at h2
    rwa [abs_mul, abs_mul, abs_of_pos hb_pos]
  have htail : |∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - L)| ≤ K + (ε / 4) * b n := by
    rw [← Finset.sum_range_add_sum_Ico _ hn1]
    have hhead : |∑ k ∈ Finset.range N₁, (b (k + 1) - b k) * (T (k + 1) - L)| ≤ K :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.le_succ k)))])
    have hrem : |∑ k ∈ Finset.Ico N₁ n, (b (k + 1) - b k) * (T (k + 1) - L)| ≤ (ε / 4) * b n := by
      calc
        |∑ k ∈ Finset.Ico N₁ n, (b (k + 1) - b k) * (T (k + 1) - L)|
            ≤ ∑ k ∈ Finset.Ico N₁ n, |(b (k + 1) - b k) * (T (k + 1) - L)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico N₁ n, (ε / 4) * (b (k + 1) - b k) := Finset.sum_le_sum fun k hk ↦ by
            have hdiff : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_mono (Nat.le_succ k))
            have hd := hN₁ (k + 1) ((Finset.mem_Ico.mp hk).1.trans (Nat.le_succ k))
            rw [Real.dist_eq] at hd; rw [abs_mul, abs_of_nonneg hdiff, mul_comm]
            exact mul_le_mul_of_nonneg_right hd.le hdiff
        _ = (ε / 4) * (b n - b N₁) := by
            rw [← Finset.mul_sum, Finset.sum_Ico_sub b hn1]
        _ ≤ (ε / 4) * b n := by nlinarith [(hb_all_pos N₁).le]
    exact (abs_add_le _ _).trans (add_le_add hhead hrem)
  have hterm3 : |(b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - L)| < ε / 2 := by
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hb_mono (Nat.le_succ k))) (abs_nonneg _)
    have h3 := hN₃ n hn3
    rw [Real.dist_eq, mul_zero, sub_zero, abs_mul, abs_of_nonneg hK_nn,
      abs_of_pos (inv_pos.mpr hbn)] at h3
    rw [abs_mul, abs_of_pos (inv_pos.mpr hbn)]
    have hmul := mul_le_mul_of_nonneg_left htail (inv_pos.mpr hbn).le
    have hid : (b n)⁻¹ * (K + (ε / 4) * b n) = K * (b n)⁻¹ + ε / 4 := by field_simp [hbn.ne']
    linarith
  rw [Real.dist_eq, sub_zero, hdecomp]
  have habs1 := abs_add_le (T n - L) ((L * b 0) * (b n)⁻¹)
  have habs2 := abs_sub ((T n - L) + (L * b 0) * (b n)⁻¹)
    ((b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - L))
  linarith

end Kronecker

end Real

namespace MeasureTheory

section SublinearGrowth

private lemma sub_div_rpow_le_rpow_sub {x y α : ℝ} (hα : 0 < α) (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ^ (1 + α) ≤ (x ^ (-α) - y ^ (-α)) / α := by
  have hy : 0 < y := hx.trans_le hxy
  let t : ℝ := y / x
  have ht : 0 < t := div_pos hy hx
  have hα1 : 0 < α + 1 := by linarith
  have hw : 1 / (α + 1) + α / (α + 1) = 1 := by field_simp [hα1.ne']; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    (Real.rpow_nonneg ht.le (α + 1)) zero_le_one hw
  rw [← Real.rpow_mul ht.le, mul_one_div_cancel hα1.ne', Real.rpow_one, Real.one_rpow,
    mul_one, mul_one] at hamgm
  have hber : α * (t - 1) ≤ t ^ (α + 1) - t := by
    have hmul := mul_le_mul_of_nonneg_left hamgm hα1.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hα1.ne', one_mul,
      mul_div_cancel₀ _ hα1.ne'] at hmul
    linarith
  have ht_sub : t - 1 = (y - x) / x := by dsimp only [t]; field_simp [hx.ne']
  have ht_pow : t ^ (α + 1) - t = y ^ (α + 1) * x ^ (-(α + 1)) - y * x⁻¹ := by
    dsimp only [t]
    rw [div_eq_mul_inv, Real.mul_rpow hy.le (inv_nonneg.mpr hx.le),
      Real.inv_rpow hx.le (α + 1), ← Real.rpow_neg hx.le (α + 1)]
  rw [ht_sub, ht_pow] at hber
  have hmulx := mul_le_mul_of_nonneg_right hber (Real.rpow_pos_of_pos hx (α + 1)).le
  have hlhs : α * ((y - x) / x) * x ^ (α + 1) = α * (y - x) * x ^ α := by
    rw [Real.rpow_add_one hx.ne']; field_simp [hx.ne']
  have hrhs : (y ^ (α + 1) * x ^ (-(α + 1)) - y * x⁻¹) * x ^ (α + 1) =
      y * y ^ α - y * x ^ α := by
    rw [sub_mul, mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one,
      Real.rpow_add_one hx.ne', Real.rpow_add_one hy.ne']
    field_simp [hx.ne']
  rw [hlhs, hrhs] at hmulx
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hya : 0 < y ^ α := Real.rpow_pos_of_pos hy α
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hy (1 + α)) hα, Real.rpow_neg hx.le,
    Real.rpow_neg hy.le, show y ^ (1 + α) = y * y ^ α by
      rw [add_comm, Real.rpow_add_one hy.ne', mul_comm]]
  have hdiv := mul_le_mul_of_nonneg_right hmulx (inv_nonneg.mpr hxa.le)
  have hlhs' : (α * (y - x) * x ^ α) * (x ^ α)⁻¹ = (y - x) * α := by field_simp [hxa.ne']
  have hrhs' : (y * y ^ α - y * x ^ α) * (x ^ α)⁻¹ = ((x ^ α)⁻¹ - (y ^ α)⁻¹) * (y * y ^ α) := by
    field_simp [hxa.ne', hya.ne']
  linarith [hdiv, hlhs', hrhs']

private lemma young_three_quarters {M η s : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hs : 0 ≤ s) :
    M * (1 + s) ^ ((3 : ℝ) / 4) ≤
      η * s + (η + M ^ (4 : ℝ) / (4 * ((4 / 3) * η) ^ (3 : ℝ))) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hconst : 0 ≤ η + (0 : ℝ) ^ (4 : ℝ) / (4 * ((4 / 3) * η) ^ (3 : ℝ)) := by positivity
    nlinarith
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    let a : ℝ := (4 / 3) * η
    have ha : 0 < a := by positivity
    let A : ℝ := M ^ (4 : ℝ) / a ^ (3 : ℝ)
    have hA : 0 ≤ A := by positivity
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 : ℝ) / 4) (w₂ := (1 : ℝ) / 4)
      (by norm_num) (by norm_num) (show 0 ≤ a * (1 + s) by positivity) hA (by norm_num)
    have hlhs : (a * (1 + s)) ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) =
        M * (1 + s) ^ ((3 : ℝ) / 4) := by
      dsimp only [A]
      rw [Real.mul_rpow ha.le (by linarith), Real.div_rpow (Real.rpow_nonneg hM _) (by positivity),
        ← Real.rpow_mul hM, ← Real.rpow_mul ha.le]
      norm_num
      field_simp [(Real.rpow_pos_of_pos ha _).ne']
    have hrhs : (3 : ℝ) / 4 * (a * (1 + s)) + (1 : ℝ) / 4 * A =
        η * s + (η + M ^ (4 : ℝ) / (4 * ((4 / 3) * η) ^ (3 : ℝ))) := by
      dsimp only [a, A]; ring
    linarith [hamgm, hlhs, hrhs]

/-- **Sublinear martingale-difference growth estimate (Lai–Wei / Chen–Guo)**: if `(e_k)` is a
uniformly bounded martingale-difference sequence in a complete real inner product space `E` on a
probability space and `(X_k)` is a predictable `E`-valued sequence whose stages are uniformly
bounded, then for every `δ ∈ (0, 1 / 2)`,
`∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ = O((1 + ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2) ^ (1 / 2 + δ))`
`μ`-almost everywhere. -/
theorem IsMartingaleDifference.ae_isBigO_sum_inner_rpow
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → E} (he : IsMartingaleDifference e ℱ μ)
    (he_bdd : ∃ C : ℝ, ∀ k ω, ‖e k ω‖ ≤ C)
    {X : ℕ → Ω → E} (hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k))
    (hX_bdd : ∀ k, ∃ B : ℝ, ∀ ω, ‖X k ω‖ ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᵐ ω ∂μ, (fun n ↦ ∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ) =O[atTop]
      (fun n ↦ (1 + ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2) ^ ((1 : ℝ) / 2 + δ)) := by
  obtain ⟨C, hC⟩ := he_bdd
  let p : ℝ := (1 : ℝ) / 2 + δ
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  let S : ℕ → Ω → ℝ := fun n ω ↦ 1 + ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2
  have hS_one_le : ∀ n ω, 1 ≤ S n ω := fun n ω ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_succ : ∀ n ω, S (n + 1) ω = S n ω + ‖X n ω‖ ^ 2 := fun n ω ↦ by
    dsimp only [S]; rw [Finset.sum_range_succ, add_assoc]
  have hS_mono : ∀ ω, Monotone (fun n ↦ S n ω) := fun ω ↦
    monotone_nat_of_le_succ fun n ↦ by linarith [hS_succ n ω, sq_nonneg ‖X n ω‖]
  have hS_meas : ∀ n, StronglyMeasurable[ℱ n] (S (n + 1)) := fun n ↦
    stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      ((hX_meas k).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).norm.pow 2)
  let b : ℕ → Ω → ℝ := fun n ω ↦ (S (n + 1) ω) ^ p
  have hb_one_le : ∀ n ω, 1 ≤ b n ω := fun n ω ↦ Real.one_le_rpow (hS_one_le (n + 1) ω) hp_pos.le
  have hb_mono : ∀ ω, Monotone (fun n ↦ b n ω) := fun ω m n hmn ↦
    Real.rpow_le_rpow (zero_le_one.trans (hS_one_le (m + 1) ω))
      (hS_mono ω (Nat.add_le_add_right hmn 1)) hp_pos.le
  have hb_meas : ∀ n, StronglyMeasurable[ℱ n] (b n) := fun n ↦
    ((hS_meas n).measurable.pow_const p).stronglyMeasurable
  let w : ℕ → Ω → ℝ := fun n ω ↦ (b n ω)⁻¹
  have hw_meas : StronglyAdapted ℱ w := fun n ↦ ((hb_meas n).measurable.inv).stronglyMeasurable
  have hw_bdd : ∀ n, ∃ K : ℝ, ∀ ω, |w n ω| ≤ K := fun n ↦ ⟨1, fun ω ↦ by
    have hb1 := hb_one_le n ω
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hb1))]
    exact inv_le_one_of_one_le₀ hb1⟩
  have hX_L2 : ∀ k, MemLp (X k) 2 μ := fun k ↦ by
    obtain ⟨B, hB⟩ := hX_bdd k
    exact MemLp.of_bound ((hX_meas k).mono (ℱ.le k)).aestronglyMeasurable B (ae_of_all _ hB)
  have he_L2 : ∀ k, MemLp (e k) 2 μ := fun k ↦
    MemLp.of_bound ((he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      C (ae_of_all _ (hC k))
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X k ω, e k ω⟫_ℝ
  have hY_md : IsMartingaleDifference Y ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (innerSL ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
        (((hX_meas k).mono (ℱ.mono (Nat.le_succ k))).prodMk (he.stronglyMeasurable_succ k)),
      fun k ↦ he.integrable_inner_left (hX_L2 k) (he_L2 k),
      fun k ↦ he.condExp_inner_left_ae_eq_zero (hX_meas k) (hX_L2 k) (he_L2 k)⟩
  let d : ℕ → Ω → ℝ := fun k ω ↦ w k ω * Y k ω
  have hd_md : IsMartingaleDifference d ℱ μ := by
    simpa only [d, smul_eq_mul] using hY_md.smul_adapted_of_bdd hw_meas hw_bdd
  have hY_sq : ∀ k ω, (Y k ω) ^ 2 ≤ C ^ 2 * ‖X k ω‖ ^ 2 := fun k ω ↦ by
    have hCS : |Y k ω| ≤ ‖X k ω‖ * ‖e k ω‖ := abs_real_inner_le_norm (X k ω) (e k ω)
    have he_sq : ‖e k ω‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg (e k ω), hC k ω]
    have hsq : (Y k ω) ^ 2 ≤ (‖X k ω‖ * ‖e k ω‖) ^ 2 := by
      rw [← sq_abs (Y k ω)]
      refine sq_le_sq.mpr ?_
      rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hCS
    nlinarith [sq_nonneg ‖X k ω‖]
  have hd_sq_le : ∀ k ω, (d k ω) ^ 2 ≤
      C ^ 2 * ((S (k + 1) ω - S k ω) / (S (k + 1) ω) ^ (1 + 2 * δ)) := fun k ω ↦ by
    have hbk_sq : (b k ω) ^ 2 = (S (k + 1) ω) ^ (1 + 2 * δ) := by
      dsimp only [b, p]
      rw [← Real.rpow_natCast ((S (k + 1) ω) ^ ((1 : ℝ) / 2 + δ)) 2,
        ← Real.rpow_mul (zero_le_one.trans (hS_one_le (k + 1) ω))]
      congr 1; push_cast; ring
    have hX_diff : ‖X k ω‖ ^ 2 = S (k + 1) ω - S k ω := by linarith [hS_succ k ω]
    dsimp only [d, w]
    rw [mul_pow, inv_pow, hbk_sq, div_eq_inv_mul, mul_left_comm, ← hX_diff]
    exact mul_le_mul_of_nonneg_left (hY_sq k ω) (inv_nonneg.mpr (Real.rpow_nonneg
      (zero_le_one.trans (hS_one_le (k + 1) ω)) _))
  have hsum_d_sq_le : ∀ n ω, ∑ k ∈ Finset.range n, (d k ω) ^ 2 ≤ C ^ 2 / (2 * δ) := fun n ω ↦ by
    have h2δ : 0 < 2 * δ := by positivity
    calc
      ∑ k ∈ Finset.range n, (d k ω) ^ 2
          ≤ ∑ k ∈ Finset.range n,
              C ^ 2 * ((S (k + 1) ω - S k ω) / (S (k + 1) ω) ^ (1 + 2 * δ)) :=
            Finset.sum_le_sum fun k _ ↦ hd_sq_le k ω
      _ = C ^ 2 * ∑ k ∈ Finset.range n,
            (S (k + 1) ω - S k ω) / (S (k + 1) ω) ^ (1 + 2 * δ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 2 * ∑ k ∈ Finset.range n,
            ((S k ω) ^ (-(2 * δ)) - (S (k + 1) ω) ^ (-(2 * δ))) / (2 * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            sub_div_rpow_le_rpow_sub h2δ (zero_lt_one.trans_le (hS_one_le k ω))
              (hS_mono ω (Nat.le_succ k))) (sq_nonneg C)
      _ = C ^ 2 * (((S 0 ω) ^ (-(2 * δ)) - (S n ω) ^ (-(2 * δ))) / (2 * δ)) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_range_sub' (fun k ↦ (S k ω) ^ (-(2 * δ))) n]
      _ ≤ C ^ 2 / (2 * δ) := by
          have hS0 : (S 0 ω) ^ (-(2 * δ)) = 1 := by
            simp only [S, Finset.range_zero, Finset.sum_empty, add_zero, Real.one_rpow]
          have hSn : 0 ≤ (S n ω) ^ (-(2 * δ)) :=
            Real.rpow_nonneg (zero_le_one.trans (hS_one_le n ω)) _
          rw [hS0, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by nlinarith [inv_pos.mpr h2δ]) (sq_nonneg C)
  have hd_L2 : ∀ k, MemLp (d k) 2 μ := fun k ↦ by
    obtain ⟨B, hB⟩ := hX_bdd k
    refine MemLp.of_bound
      ((hd_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (|C| * max B 0) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    have hw1 : (w k ω) ^ 2 ≤ 1 := by
      dsimp only [w]; rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (hb_one_le k ω))
    have hdk : (d k ω) ^ 2 ≤ C ^ 2 * ‖X k ω‖ ^ 2 := by
      dsimp only [d]; rw [mul_pow]; nlinarith [hY_sq k ω, sq_nonneg (w k ω), sq_nonneg (Y k ω)]
    have hXk : ‖X k ω‖ ^ 2 ≤ (max B 0) ^ 2 := by
      nlinarith [norm_nonneg (X k ω), hB ω, le_max_left B 0, le_max_right B 0]
    calc
      (d k ω) ^ 2 ≤ C ^ 2 * ‖X k ω‖ ^ 2 := hdk
      _ ≤ C ^ 2 * (max B 0) ^ 2 := mul_le_mul_of_nonneg_left hXk (sq_nonneg C)
      _ = (|C| * max B 0) ^ 2 := by rw [mul_pow, sq_abs]
  let M : ℕ → Ω → ℝ := martingaleSum d
  have hM_sub : Submartingale M ℱ μ := hd_md.martingale_martingaleSum.submartingale
  have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ by
    have hsum := memLp_weightedNoiseSum
      (w := fun _ _ ↦ (1 : ℝ)) (fun k ↦ by simpa only [one_smul] using hd_L2 k) n
    rwa [show weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d n = M n from
      funext (weightedNoiseSum_const_one d n)] at hsum
  let R : ℝ≥0∞ := (ENNReal.ofReal (C ^ 2 / (2 * δ))) ^ (1 / (2 : ℝ))
  have hR_ne_top : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let Rnn : ℝ≥0 := R.toNNReal
  have hM_bdd : ∀ n, eLpNorm (M n) 1 μ ≤ (Rnn : ℝ≥0∞) := fun n ↦ by
    have hint_sq : Integrable (fun ω ↦ ‖M n ω‖ ^ 2) μ := (hM_L2 n).integrable_norm_pow (by norm_num)
    have hsum_int : ∀ m : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range m, ‖d k ω‖ ^ 2) μ ∧
        ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ =
          ∫ ω, ∑ k ∈ Finset.range m, ‖d k ω‖ ^ 2 ∂μ := fun m ↦ by
      induction m with
      | zero => exact ⟨by simp, by simp⟩
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        refine ⟨ih.1.add ((hd_L2 m).integrable_norm_pow (by norm_num)), ?_⟩
        rw [ih.2, integral_add ih.1 ((hd_L2 m).integrable_norm_pow (by norm_num))]
    have hint_bound : ∫ ω, ‖M n ω‖ ^ 2 ∂μ ≤ C ^ 2 / (2 * δ) := by
      rw [hd_md.integral_norm_martingaleSum_sq_eq hd_L2 n, (hsum_int n).2]
      have hmono := integral_mono (hsum_int n).1 (integrable_const (C ^ 2 / (2 * δ)))
        (fun ω ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hsum_d_sq_le n ω)
      simpa only [integral_const, probReal_univ, one_smul] using hmono
    have hL2_eq : eLpNorm (M n) 2 μ = (ENNReal.ofReal (∫ ω, ‖M n ω‖ ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (hM_L2 n).aestronglyMeasurable,
        show ∫⁻ x, ‖M n x‖ₑ ^ ENNReal.toReal 2 ∂μ = ∫⁻ x, ‖‖M n x‖ ^ 2‖ₑ ∂μ from
          lintegral_congr fun _ ↦ by simp,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_sq]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [ENNReal.toReal_ofNat]
    calc
      eLpNorm (M n) 1 μ ≤ eLpNorm (M n) 2 μ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      _ = (ENNReal.ofReal (∫ ω, ‖M n ω‖ ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) := hL2_eq
      _ ≤ R := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_bound) (by norm_num)
      _ = (Rnn : ℝ≥0∞) := (ENNReal.coe_toNNReal hR_ne_top).symm
  filter_upwards [hM_sub.exists_ae_tendsto_of_bdd ((iSup_le hM_bdd).trans_lt ENNReal.coe_lt_top)]
    with ω ⟨L, hL⟩
  have hconv_ω : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Y k ω / b k ω) atTop (𝓝 L) :=
    hL.congr fun n ↦ by simp only [M, martingaleSum_def, d, w, div_eq_inv_mul]
  obtain ⟨K, hK0, hK⟩ := Real.abs_sum_range_le_of_tendsto_sum_div
    (zero_lt_one.trans_le (hb_one_le 0 ω)) (hb_mono ω) hconv_ω
  refine Asymptotics.IsBigO.of_bound (K + |C|) (Eventually.of_forall fun n ↦ ?_)
  have hSn_nn : 0 ≤ (S n ω) ^ p := Real.rpow_nonneg (zero_le_one.trans (hS_one_le n ω)) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hSn_nn]
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, abs_zero]; positivity
  | succ m =>
    rw [Finset.sum_range_succ]
    have hXm_sq : ‖X m ω‖ ^ 2 ≤ S (m + 1) ω := by
      have hle := Finset.single_le_sum (f := fun k ↦ ‖X k ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
      dsimp only [S]; linarith
    have hXm_le : ‖X m ω‖ ≤ (S (m + 1) ω) ^ p :=
      (by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hXm_sq :
        ‖X m ω‖ ≤ (S (m + 1) ω) ^ ((1 : ℝ) / 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (hS_one_le (m + 1) ω) (by dsimp [p]; linarith))
    have h2 : |⟪X m ω, e m ω⟫_ℝ| ≤ |C| * (S (m + 1) ω) ^ p :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hXm_le ((hC m ω).trans (le_abs_self C))
        (norm_nonneg _) hSn_nn).trans_eq (mul_comm _ _))
    calc
      |∑ k ∈ Finset.range m, ⟪X k ω, e k ω⟫_ℝ + ⟪X m ω, e m ω⟫_ℝ|
          ≤ |∑ k ∈ Finset.range m, ⟪X k ω, e k ω⟫_ℝ| + |⟪X m ω, e m ω⟫_ℝ| := abs_add_le _ _
      _ ≤ K * (S (m + 1) ω) ^ p + |C| * (S (m + 1) ω) ^ p := add_le_add (hK m) h2
      _ = (K + |C|) * (S (m + 1) ω) ^ p := by ring

/-- **Linear-absorption corollary of the sublinear martingale-difference growth bound**:
under the hypotheses of `MeasureTheory.IsMartingaleDifference.ae_isBigO_sum_inner_rpow`, for
`μ`-almost every `ω` and every `η > 0`, there exists a pathwise constant `C : ℝ` such that
`|∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ| ≤ η * ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2 + C` for all
`n : ℕ`. -/
theorem IsMartingaleDifference.ae_eventually_abs_sum_inner_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → E} (he : IsMartingaleDifference e ℱ μ)
    (he_bdd : ∃ C : ℝ, ∀ k ω, ‖e k ω‖ ≤ C)
    {X : ℕ → Ω → E} (hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k))
    (hX_bdd : ∀ k, ∃ B : ℝ, ∀ ω, ‖X k ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, ∀ n : ℕ,
      |∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ| ≤ η * (∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2) + C := by
  have hquarter := he.ae_isBigO_sum_inner_rpow he_bdd hX_meas hX_bdd
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1 / 2)
  filter_upwards [hquarter] with ω hO η hη
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨M, hM⟩ := hO
  rw [Filter.eventually_atTop] at hM
  obtain ⟨N, hN⟩ := hM
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let C₀ : ℝ := η + M₀ ^ (4 : ℝ) / (4 * ((4 / 3) * η) ^ (3 : ℝ))
  have hC₀ : 0 ≤ C₀ := by positivity
  let C : ℝ := C₀ + ∑ k ∈ Finset.range N, |∑ j ∈ Finset.range k, ⟪X j ω, e j ω⟫_ℝ|
  refine ⟨C, fun n ↦ ?_⟩
  let s : ℝ := ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hn : N ≤ n
  · have h1 := hN n hn
    rw [show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num] at h1
    have hpow_nn : 0 ≤ (1 + s) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow_nn] at h1
    have h2 : |∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ| ≤ M₀ * (1 + s) ^ ((3 : ℝ) / 4) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hpow_nn)
    have h3 : M₀ * (1 + s) ^ ((3 : ℝ) / 4) ≤ η * s + C₀ := young_three_quarters hM₀ hη hs
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |∑ j ∈ Finset.range k, ⟪X j ω, e j ω⟫_ℝ| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C]; linarith
  · push Not at hn
    have hle : |∑ j ∈ Finset.range n, ⟪X j ω, e j ω⟫_ℝ| ≤
        ∑ k ∈ Finset.range N, |∑ j ∈ Finset.range k, ⟪X j ω, e j ω⟫_ℝ| :=
      Finset.single_le_sum (f := fun k ↦ |∑ j ∈ Finset.range k, ⟪X j ω, e j ω⟫_ℝ|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
    dsimp only [C]; nlinarith

end SublinearGrowth

end MeasureTheory
