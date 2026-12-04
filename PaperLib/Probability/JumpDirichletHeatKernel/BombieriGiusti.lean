module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Abstract Iteration Lemmas and the Bombieri–Giusti Lemma

Provides the pure real-analysis and measure-theoretic iteration tools used in the De Giorgi–Moser
parabolic Harnack argument:
* `ProbabilityTheory.exists_giaquinta_absorption`: Giaquinta's iteration lemma absorbing a
  contractive term $\delta f(s')$ across shrinking parameters $s < s'$.
* `ProbabilityTheory.degiorgi_iteration_tendsto_zero`: geometric decay of a nonnegative sequence
  satisfying $Y_{n+1} \le C B^n Y_n^{1+\gamma}$.
* `ProbabilityTheory.moser_iteration_product_bound`: uniform upper bound for Moser $L^p$
  iterations $I_{k+1} \le (C B^k)^{1/(q \theta^k)} I_k$.
* `ProbabilityTheory.exists_bombieri_giusti`: the Bombieri–Giusti $L^\infty$ bound from an
  $L^q \to L^\infty$ reverse Hölder inequality ($q \in (0, q_0]$) and a weak-$L^1$ logarithmic
  tail estimate.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

section IterationTools

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hr0 n]
  simpa only [mul_one] using (le_inv_mul_iff₀ h1r).mpr hle

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hident : (1 - r) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k =
      (∑ k ∈ Finset.range n, r ^ (k + 1)) - (n : ℝ) * r ^ n := by
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hsum_eq : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul : (1 - r) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k ≤
      r * ∑ k ∈ Finset.range n, r ^ k := by
    rw [hident, hsum_eq]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg hr0 n)]
  have hstep := hmul.trans (mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 n) hr0)
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  have hmul2 := mul_le_mul_of_nonneg_right hstep h1r.le
  rw [mul_assoc r, inv_mul_cancel₀ h1r.ne', mul_one] at hmul2
  nlinarith

/-- **Giaquinta absorption lemma**: if $f \le M$ on $[s_0, s_1]$ and
$f(s) \le \delta f(s') + A (s' - s)^{-\kappa} + B$ for all $s_0 \le s < s' \le s_1$ with
$\delta \in [0, 1)$, then
$f(s) \le C_G(\delta, \kappa) A (s' - s)^{-\kappa} + (1 - \delta)^{-1} B$. -/
theorem exists_giaquinta_absorption {δ κ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hκ : 0 < κ) :
    ∃ C_G > 0, ∀ {s₀ s₁ A B M : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ M →
      ∀ {f : ℝ → ℝ}, (∀ s ∈ Icc s₀ s₁, f s ≤ M) →
        (∀ s s', s₀ ≤ s → s < s' → s' ≤ s₁ →
          f s ≤ δ * f s' + A / (s' - s) ^ κ + B) →
        ∀ s s', s₀ ≤ s → s < s' → s' ≤ s₁ →
          f s ≤ C_G * A / (s' - s) ^ κ + (1 - δ)⁻¹ * B := by
  let θ : ℝ := (1 + δ) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  have hδ_lt_θ : δ < θ := by dsimp only [θ]; linarith
  let τ : ℝ := θ ^ (1 / κ)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hθ_pos _
  have hτ_lt1 : τ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 (one_div_pos.mpr hκ)
  have hτ_pow : τ ^ κ = θ := by
    dsimp only [τ]
    rw [← Real.rpow_mul hθ_pos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  let lam : ℝ := δ / θ
  have hlam0 : 0 ≤ lam := div_nonneg hδ0 hθ_pos.le
  have hlam1 : lam < 1 := (div_lt_one hθ_pos).mpr hδ_lt_θ
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_lt1
  let C_G : ℝ := ((1 - τ) ^ κ)⁻¹ * (1 - lam)⁻¹
  have hC_G : 0 < C_G :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos h1mτ κ)) (inv_pos.mpr (sub_pos.mpr hlam1))
  refine ⟨C_G, hC_G, fun {s₀ s₁ A B M} hA hB hM {f} hf_le hf_iter s s' hs₀ hss' hs₁ ↦ ?_⟩
  have hss'_pos : 0 < s' - s := sub_pos.mpr hss'
  let t : ℕ → ℝ := fun n ↦ s' - τ ^ n * (s' - s)
  have ht0 : t 0 = s := by dsimp only [t]; simp
  have ht_mem : ∀ n, t n ∈ Icc s₀ s₁ := fun n ↦ by
    dsimp only [t]
    have hpow_le : τ ^ n ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt1.le
    have hpow_pos : 0 < τ ^ n := pow_pos hτ_pos n
    constructor <;> nlinarith
  have ht_lt : ∀ n, t n < t (n + 1) := fun n ↦ by
    dsimp only [t]
    have : τ ^ (n + 1) < τ ^ n := by
      rw [pow_succ]; nlinarith [pow_pos hτ_pos n]
    nlinarith
  have ht_diff : ∀ n, t (n + 1) - t n = (1 - τ) * τ ^ n * (s' - s) := fun n ↦ by
    dsimp only [t]; rw [pow_succ]; ring
  have hiter : ∀ n, f s ≤ δ ^ n * f (t n) +
      (A / ((1 - τ) ^ κ * (s' - s) ^ κ)) * (∑ k ∈ Finset.range n, lam ^ k) +
      B * (∑ k ∈ Finset.range n, δ ^ k) := by
    intro n
    induction n with
    | zero => simp [ht0]
    | succ m ih =>
      have hstep := hf_iter (t m) (t (m + 1)) (ht_mem m).1 (ht_lt m) (ht_mem (m + 1)).2
      have hpow_diff : (t (m + 1) - t m) ^ κ =
          (1 - τ) ^ κ * θ ^ m * (s' - s) ^ κ := by
        rw [ht_diff m, Real.mul_rpow (mul_nonneg h1mτ.le (pow_nonneg hτ_pos.le m)) hss'_pos.le,
          Real.mul_rpow h1mτ.le (pow_nonneg hτ_pos.le m)]
        have hτm : (τ ^ m) ^ κ = θ ^ m := by
          rw [← Real.rpow_natCast τ m, ← Real.rpow_mul hτ_pos.le, mul_comm (m : ℝ) κ,
            Real.rpow_mul hτ_pos.le, hτ_pow, Real.rpow_natCast]
        rw [hτm]
      have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hδ0 m)
      have hterm_eq : δ ^ m * (A / (t (m + 1) - t m) ^ κ) =
          (A / ((1 - τ) ^ κ * (s' - s) ^ κ)) * lam ^ m := by
        rw [hpow_diff]
        dsimp only [lam]
        rw [div_pow δ θ]
        field_simp [hθ_pos.ne', (Real.rpow_pos_of_pos h1mτ κ).ne',
          (Real.rpow_pos_of_pos hss'_pos κ).ne']
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpow_succ : δ ^ m * (δ * f (t (m + 1))) = δ ^ (m + 1) * f (t (m + 1)) := by
        rw [pow_succ]; ring
      linarith [ih, hmul, hterm_eq, hpow_succ]
  have hbound : ∀ n, f s ≤ δ ^ n * M + C_G * A / (s' - s) ^ κ + (1 - δ)⁻¹ * B := fun n ↦ by
    have h1 := hiter n
    have h2 : δ ^ n * f (t n) ≤ δ ^ n * M :=
      mul_le_mul_of_nonneg_left (hf_le (t n) (ht_mem n)) (pow_nonneg hδ0 n)
    have h3 : (A / ((1 - τ) ^ κ * (s' - s) ^ κ)) * (∑ k ∈ Finset.range n, lam ^ k) ≤
        C_G * A / (s' - s) ^ κ := by
      have hbase_nn : 0 ≤ A / ((1 - τ) ^ κ * (s' - s) ^ κ) :=
        div_nonneg hA (mul_nonneg (Real.rpow_nonneg h1mτ.le κ) (Real.rpow_nonneg hss'_pos.le κ))
      calc (A / ((1 - τ) ^ κ * (s' - s) ^ κ)) * (∑ k ∈ Finset.range n, lam ^ k)
          ≤ (A / ((1 - τ) ^ κ * (s' - s) ^ κ)) * (1 - lam)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv hlam0 hlam1 n) hbase_nn
        _ = C_G * A / (s' - s) ^ κ := by
            dsimp only [C_G]
            field_simp [(Real.rpow_pos_of_pos h1mτ κ).ne', (Real.rpow_pos_of_pos hss'_pos κ).ne',
              (sub_pos.mpr hlam1).ne']
    have h4 : B * (∑ k ∈ Finset.range n, δ ^ k) ≤ (1 - δ)⁻¹ * B := by
      rw [mul_comm (1 - δ)⁻¹ B]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hδ0 hδ1 n) hB
    linarith
  have htend : Tendsto (fun n : ℕ ↦ δ ^ n * M + C_G * A / (s' - s) ^ κ + (1 - δ)⁻¹ * B)
      atTop (𝓝 (0 * M + C_G * A / (s' - s) ^ κ + (1 - δ)⁻¹ * B)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const M).add_const _).add_const _
  rw [zero_mul, zero_add] at htend
  exact ge_of_tendsto' htend hbound

/-- **De Giorgi geometric convergence**: if $Y_n \ge 0$ satisfies $Y_{n+1} \le C B^n Y_n^{1+\gamma}$
with $C > 0$, $B > 1$, $\gamma > 0$, and $Y_0 \le C^{-1/\gamma} B^{-1/\gamma^2}$, then
$Y_n \to 0$. -/
theorem degiorgi_iteration_tendsto_zero {C B γ : ℝ} (hC : 0 < C) (hB : 1 < B) (hγ : 0 < γ)
    {Y : ℕ → ℝ} (hY_nn : ∀ n, 0 ≤ Y n)
    (hY_step : ∀ n, Y (n + 1) ≤ C * B ^ n * Y n ^ (1 + γ))
    (hY0 : Y 0 ≤ C ^ (-(1 / γ)) * B ^ (-(1 / γ ^ 2))) :
    Tendsto Y atTop (𝓝 0) := by
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  let μ : ℝ := B ^ (-(1 / γ))
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hB_pos _
  have hμ_lt1 : μ < 1 := by
    dsimp only [μ]
    rw [Real.rpow_neg hB_pos.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow hB (one_div_pos.mpr hγ))
  have hBμγ : B * μ ^ γ = 1 := by
    dsimp only [μ]
    rw [← Real.rpow_mul hB_pos.le, show -(1 / γ) * γ = -1 by field_simp [hγ.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hB_pos.ne']
  have hCY0 : C * Y 0 ^ γ ≤ μ := by
    have hpow := Real.rpow_le_rpow (hY_nn 0) hY0 hγ.le
    rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hC.le, ← Real.rpow_mul hB_pos.le,
      show -(1 / γ) * γ = -1 by field_simp [hγ.ne'],
      show -(1 / γ ^ 2) * γ = -(1 / γ) by field_simp [hγ.ne'],
      Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hC.le
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul
    exact hmul
  have hdecay : ∀ n, Y n ≤ μ ^ n * Y 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hpow_le : Y m ^ (1 + γ) ≤ (μ ^ m * Y 0) ^ (1 + γ) :=
        Real.rpow_le_rpow (hY_nn m) ih (by positivity)
      have hsplit : (μ ^ m * Y 0) ^ (1 + γ) =
          (μ ^ γ) ^ m * μ ^ m * Y 0 ^ γ * Y 0 := by
        rw [Real.mul_rpow (pow_nonneg hμ_pos.le m) (hY_nn 0),
          Real.rpow_add (pow_pos hμ_pos m), Real.rpow_one]
        have h1 : (μ ^ m) ^ γ = (μ ^ γ) ^ m := by
          rw [← Real.rpow_natCast μ m, ← Real.rpow_mul hμ_pos.le, mul_comm (m : ℝ) γ,
            Real.rpow_mul hμ_pos.le, Real.rpow_natCast]
        rw [h1]
        rcases eq_or_lt_of_le (hY_nn 0) with h0 | h0
        · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hγ.ne']; ring
        · rw [Real.rpow_add h0, Real.rpow_one]; ring
      calc Y (m + 1) ≤ C * B ^ m * Y m ^ (1 + γ) := hY_step m
        _ ≤ C * B ^ m * (μ ^ m * Y 0) ^ (1 + γ) :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC.le (pow_nonneg hB_pos.le m))
        _ = (C * Y 0 ^ γ) * (B * μ ^ γ) ^ m * μ ^ m * Y 0 := by
            rw [hsplit, mul_pow]; ring
        _ = (C * Y 0 ^ γ) * μ ^ m * Y 0 := by rw [hBμγ, one_pow, mul_one]
        _ ≤ μ * μ ^ m * Y 0 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCY0 (pow_nonneg hμ_pos.le m)) (hY_nn 0)
        _ = μ ^ (m + 1) * Y 0 := by rw [pow_succ]; ring
  refine squeeze_zero hY_nn hdecay ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_pos.le hμ_lt1).mul_const
    (Y 0)

/-- **Moser product bound**: if $I_k \ge 0$ satisfies $I_{k+1} \le (C B^k)^{1/(q \theta^k)} I_k$
with $C \ge 1$, $B \ge 1$, $q > 0$, $\theta > 1$, then for every $k \in \mathbb{N}$,
$I_k \le (C^{\theta/(\theta - 1)} B^{\theta/(\theta - 1)^2})^{1/q} I_0$. -/
theorem moser_iteration_product_bound {C B q θ : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hq : 0 < q) (hθ : 1 < θ)
    {I : ℕ → ℝ} (hI_nn : ∀ k, 0 ≤ I k)
    (hI_step : ∀ k, I (k + 1) ≤ (C * B ^ k) ^ (1 / (q * θ ^ k)) * I k) :
    ∀ k, I k ≤ (C ^ (θ / (θ - 1)) * B ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) * I 0 := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
  let r : ℝ := θ⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr hθ_pos.le
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hθ
  have hprod : ∀ k, I k ≤
      C ^ ((∑ j ∈ Finset.range k, r ^ j) / q) *
        B ^ ((∑ j ∈ Finset.range k, (j : ℝ) * r ^ j) / q) * I 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hfac : (C * B ^ m) ^ (1 / (q * θ ^ m)) =
          C ^ (r ^ m / q) * B ^ ((m : ℝ) * r ^ m / q) := by
        rw [Real.mul_rpow hC_pos.le (pow_nonneg hB_pos.le m), ← Real.rpow_natCast B m,
          ← Real.rpow_mul hB_pos.le]
        have hr_eq : 1 / (q * θ ^ m) = r ^ m / q := by
          dsimp only [r]; rw [inv_pow]; field_simp [hq.ne', (pow_pos hθ_pos m).ne']
        rw [hr_eq]
        congr 2; ring
      have hfac_nn : 0 ≤ C ^ (r ^ m / q) * B ^ ((m : ℝ) * r ^ m / q) :=
        mul_nonneg (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hB_pos.le _)
      calc I (m + 1)
          ≤ (C * B ^ m) ^ (1 / (q * θ ^ m)) * I m := hI_step m
        _ = (C ^ (r ^ m / q) * B ^ ((m : ℝ) * r ^ m / q)) * I m := by rw [hfac]
        _ ≤ (C ^ (r ^ m / q) * B ^ ((m : ℝ) * r ^ m / q)) *
            (C ^ ((∑ j ∈ Finset.range m, r ^ j) / q) *
              B ^ ((∑ j ∈ Finset.range m, (j : ℝ) * r ^ j) / q) * I 0) :=
            mul_le_mul_of_nonneg_left ih hfac_nn
        _ = (C ^ ((∑ j ∈ Finset.range m, r ^ j) / q) * C ^ (r ^ m / q)) *
            (B ^ ((∑ j ∈ Finset.range m, (j : ℝ) * r ^ j) / q) * B ^ ((m : ℝ) * r ^ m / q)) *
            I 0 := by ring
        _ = C ^ ((∑ j ∈ Finset.range (m + 1), r ^ j) / q) *
            B ^ ((∑ j ∈ Finset.range (m + 1), (j : ℝ) * r ^ j) / q) * I 0 := by
            rw [← Real.rpow_add hC_pos, ← Real.rpow_add hB_pos,
              Finset.sum_range_succ, Finset.sum_range_succ, add_div, add_div]
  intro k
  have h1mr : (1 - r)⁻¹ = θ / (θ - 1) := by
    dsimp only [r]; field_simp [hθ_pos.ne', (sub_pos.mpr hθ).ne']
  have hr_div : r / (1 - r) ^ 2 = θ / (θ - 1) ^ 2 := by
    dsimp only [r]; field_simp [hθ_pos.ne', (sub_pos.mpr hθ).ne']
  have hsum1 : (∑ j ∈ Finset.range k, r ^ j) / q ≤ (θ / (θ - 1)) / q :=
    div_le_div_of_nonneg_right ((geom_sum_le_inv hr0 hr1 k).trans_eq h1mr) hq.le
  have hsum2 : (∑ j ∈ Finset.range k, (j : ℝ) * r ^ j) / q ≤ (θ / (θ - 1) ^ 2) / q :=
    div_le_div_of_nonneg_right ((weighted_geom_sum_le hr0 hr1 k).trans_eq hr_div) hq.le
  have hrhs_eq : (C ^ (θ / (θ - 1)) * B ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) =
      C ^ ((θ / (θ - 1)) / q) * B ^ ((θ / (θ - 1) ^ 2) / q) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hB_pos.le, mul_one_div, mul_one_div]
  rw [hrhs_eq]
  exact (hprod k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC hsum1)
      (Real.rpow_le_rpow_of_exponent_le hB hsum2)
      (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hC_pos.le _)) (hI_nn 0))

/-- **Abstract Bombieri–Giusti lemma**: if a positive bounded measurable function $v$ on a nested
family of finite-measure sets $Q(s)$ ($s \in [1/2, 1]$) satisfies an $L^q \to L^\infty$ reverse
Hölder bound for $q \in (0, q_0]$ and a weak-$L^1$ upper tail bound on $\log v$, then
$\sup_{Q(1/2)} v \le C_{\mathrm{BG}}$ with $C_{\mathrm{BG}}$ depending only on
$C_0, \kappa, q_0, D_{\mathrm{vol}}, A_{\mathrm{tail}}$. -/
theorem exists_bombieri_giusti {C₀ κ q₀ D_vol A_tail : ℝ}
    (hC₀ : 1 ≤ C₀) (hκ : 0 < κ) (hq₀ : 0 < q₀) (hD_vol : 1 ≤ D_vol) (hA_tail : 0 ≤ A_tail) :
    ∃ C_BG ≥ (1 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q : ℝ → Set Ω} {v : Ω → ℝ} {M_v : ℝ},
        (∀ s ∈ Icc (1 / 2 : ℝ) 1, MeasurableSet (Q s)) →
        (∀ s s', (1 / 2 : ℝ) ≤ s → s ≤ s' → s' ≤ 1 → Q s ⊆ Q s') →
        0 < μ.real (Q (1 / 2)) → μ (Q 1) < ⊤ →
        μ.real (Q 1) ≤ D_vol * μ.real (Q (1 / 2)) →
        Measurable v → 0 < M_v →
        (∀ ω ∈ Q 1, 0 < v ω ∧ v ω ≤ M_v) →
        (∀ s s', (1 / 2 : ℝ) ≤ s → s < s' → s' ≤ 1 →
          ∀ q ∈ Ioc (0 : ℝ) q₀, ∀ ω ∈ Q s,
            v ω ≤ (C₀ / (s' - s) ^ κ) ^ (1 / q) *
              ((μ.real (Q s'))⁻¹ * ∫ y in Q s', v y ^ q ∂μ) ^ (1 / q)) →
        (∀ lam : ℝ, 0 < lam →
          μ.real (Q 1 ∩ {ω | lam < Real.log (v ω)}) ≤ A_tail * μ.real (Q 1) / lam) →
        ∀ ω ∈ Q (1 / 2), v ω ≤ C_BG := by
  obtain ⟨C_G, hC_G, hGia⟩ :=
    exists_giaquinta_absorption (δ := 3 / 4) (κ := 2 * κ) (by norm_num) (by norm_num)
      (mul_pos zero_lt_two hκ)
  let A' : ℝ := A_tail * D_vol
  have hA'_nn : 0 ≤ A' := mul_nonneg hA_tail (le_trans zero_le_one hD_vol)
  let A_BG : ℝ := 8 * A' * C₀ ^ 2 + 16 * C₀ ^ 2 / q₀
  have hA_BG_nn : 0 ≤ A_BG := by positivity
  let L_BG : ℝ := C_G * A_BG / ((1 / 2 : ℝ) ^ (2 * κ))
  have hL_BG_nn : 0 ≤ L_BG := div_nonneg (mul_nonneg hC_G.le hA_BG_nn) (by positivity)
  refine ⟨Real.exp L_BG, Real.one_le_exp hL_BG_nn,
    fun {Ω} _ {μ} {Q} {v} {M_v} hQ_meas hQ_mono hQhalf_pos hQ1_fin hD_le hv_meas hMv hv_bd
      hrev htail ↦ ?_⟩
  have hQ_fin : ∀ s ∈ Icc (1 / 2 : ℝ) 1, μ (Q s) ≠ ⊤ := fun s hs ↦
    ne_of_lt (lt_of_le_of_lt (measure_mono (hQ_mono _ _ hs.1 hs.2 le_rfl)) hQ1_fin)
  have hQ_pos : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 0 < μ.real (Q s) := fun s hs ↦
    lt_of_lt_of_le hQhalf_pos (measureReal_mono (hQ_mono _ _ le_rfl hs.1 hs.2) (hQ_fin s hs))
  let S : ℝ → ℝ := fun s ↦ sSup (insert (1 : ℝ) (v '' Q s))
  let φ : ℝ → ℝ := fun s ↦ Real.log (S s)
  have hS_bdd : ∀ s ∈ Icc (1 / 2 : ℝ) 1, BddAbove (insert (1 : ℝ) (v '' Q s)) := fun s hs ↦ by
    refine ⟨max 1 M_v, ?_⟩
    rintro y (rfl | ⟨ω, hω, rfl⟩)
    · exact le_max_left _ _
    · exact (hv_bd ω (hQ_mono _ _ hs.1 hs.2 le_rfl hω)).2.trans (le_max_right _ _)
  have hS_ge1 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 1 ≤ S s := fun s hs ↦
    le_csSup (hS_bdd s hs) (mem_insert 1 _)
  have hS_le_M : ∀ s ∈ Icc (1 / 2 : ℝ) 1, S s ≤ max 1 M_v := fun s hs ↦
    csSup_le (insert_nonempty _ _) (by
      rintro y (rfl | ⟨ω, hω, rfl⟩)
      · exact le_max_left _ _
      · exact (hv_bd ω (hQ_mono _ _ hs.1 hs.2 le_rfl hω)).2.trans (le_max_right _ _))
  have hv_le_S : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ ω ∈ Q s, v ω ≤ S s := fun s hs ω hω ↦
    le_csSup (hS_bdd s hs) (mem_insert_of_mem 1 ⟨ω, hω, rfl⟩)
  have hS_mono : ∀ s s', (1 / 2 : ℝ) ≤ s → s ≤ s' → s' ≤ 1 → S s ≤ S s' :=
    fun s s' hs hss' hs' ↦
      csSup_le_csSup (hS_bdd s' ⟨hs.trans hss', hs'⟩) (insert_nonempty _ _)
        (insert_subset_insert (image_mono (hQ_mono s s' hs hss' hs')))
  have hφ_nn : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 0 ≤ φ s := fun s hs ↦
    Real.log_nonneg (hS_ge1 s hs)
  have hφ_le_M : ∀ s ∈ Icc (1 / 2 : ℝ) 1, φ s ≤ Real.log (max 1 M_v) := fun s hs ↦
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (hS_ge1 s hs)) (hS_le_M s hs)
  have hφ_mono : ∀ s s', (1 / 2 : ℝ) ≤ s → s ≤ s' → s' ≤ 1 → φ s ≤ φ s' :=
    fun s s' hs hss' hs' ↦
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (hS_ge1 s ⟨hs, hss'.trans hs'⟩))
        (hS_mono s s' hs hss' hs')
  have hφ_iter : ∀ s s', (1 / 2 : ℝ) ≤ s → s < s' → s' ≤ 1 →
      φ s ≤ (3 / 4 : ℝ) * φ s' + A_BG / (s' - s) ^ (2 * κ) + 0 := by
    intro s s' hs hss' hs'
    rw [add_zero]
    have hs_mem : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨hs, hss'.le.trans hs'⟩
    have hs'_mem : s' ∈ Icc (1 / 2 : ℝ) 1 := ⟨hs.trans hss'.le, hs'⟩
    have hdiff_pos : 0 < s' - s := sub_pos.mpr hss'
    have hdiff_lt1 : s' - s < 1 := by linarith
    have hdiff_rpow_lt1 : (s' - s) ^ κ < 1 := Real.rpow_lt_one hdiff_pos.le hdiff_lt1 hκ
    have hdiff_rpow_pos : 0 < (s' - s) ^ κ := Real.rpow_pos_of_pos hdiff_pos κ
    let K : ℝ := 2 * C₀ / (s' - s) ^ κ
    have hK_gt2 : 2 < K := by
      dsimp only [K]
      rw [lt_div_iff₀ hdiff_rpow_pos]
      nlinarith
    have hK_pos : 0 < K := by linarith
    have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
    let T : ℝ := max (2 * A' * K ^ 2) (4 * Real.log K / q₀)
    have hT_le : T ≤ A_BG / (s' - s) ^ (2 * κ) := by
      have hK2 : K ^ 2 = 4 * C₀ ^ 2 / (s' - s) ^ (2 * κ) := by
        dsimp only [K]
        rw [div_pow, mul_pow, ← Real.rpow_natCast ((s' - s) ^ κ) 2,
          ← Real.rpow_mul hdiff_pos.le]
        congr 1
        · norm_num
        · congr 1; push_cast; ring
      have hlog_le_K2 : Real.log K ≤ K ^ 2 := by
        have h1 : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK_pos
        nlinarith
      refine max_le ?_ ?_
      · rw [hK2]
        have h1 : 2 * A' * (4 * C₀ ^ 2 / (s' - s) ^ (2 * κ)) =
            8 * A' * C₀ ^ 2 / (s' - s) ^ (2 * κ) := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right
          (by
            dsimp only [A_BG]
            have hnn : 0 ≤ 16 * C₀ ^ 2 / q₀ := by positivity
            linarith)
          (Real.rpow_nonneg hdiff_pos.le _)
      · calc 4 * Real.log K / q₀
            ≤ 4 * K ^ 2 / q₀ := by gcongr
          _ = 16 * C₀ ^ 2 / q₀ / (s' - s) ^ (2 * κ) := by rw [hK2]; ring
          _ ≤ A_BG / (s' - s) ^ (2 * κ) :=
              div_le_div_of_nonneg_right
                (by
                  dsimp only [A_BG]
                  have : 0 ≤ 8 * A' * C₀ ^ 2 := by positivity
                  linarith)
                (Real.rpow_nonneg hdiff_pos.le _)
    rcases le_or_gt (φ s') T with hle | hgt
    · calc φ s ≤ φ s' := hφ_mono s s' hs hss'.le hs'
        _ ≤ T := hle
        _ ≤ A_BG / (s' - s) ^ (2 * κ) := hT_le
        _ ≤ (3 / 4 : ℝ) * φ s' + A_BG / (s' - s) ^ (2 * κ) := by
            linarith [hφ_nn s' hs'_mem]
    · let lam : ℝ := φ s' / 2
      have hlam_gt1 : A' * K ^ 2 < lam := by
        have : 2 * A' * K ^ 2 < φ s' := lt_of_le_of_lt (le_max_left _ _) hgt
        dsimp only [lam]; linarith
      have hlam_gt2 : 2 * Real.log K / q₀ < lam := by
        have h1 : 4 * Real.log K / q₀ < φ s' := lt_of_le_of_lt (le_max_right _ _) hgt
        rw [show 4 * Real.log K / q₀ = 2 * (2 * Real.log K / q₀) by ring] at h1
        dsimp only [lam]; linarith
      have hlam_pos : 0 < lam := lt_trans (div_pos (mul_pos zero_lt_two hlogK_pos) hq₀) hlam_gt2
      let q : ℝ := 2 * Real.log K / lam
      have hq_pos : 0 < q := div_pos (mul_pos zero_lt_two hlogK_pos) hlam_pos
      have hq_le : q ≤ q₀ := by
        dsimp only [q]
        rw [div_le_iff₀ hlam_pos]
        have := (div_lt_iff₀ hq₀).mp hlam_gt2
        linarith
      have hqlam : q * lam = 2 * Real.log K := div_mul_cancel₀ _ hlam_pos.ne'
      have hexp_qlam : Real.exp (q * lam) = K ^ 2 := by
        rw [hqlam, mul_comm, Real.exp_mul, Real.exp_log hK_pos, ← Real.rpow_natCast]
        norm_num
      have hS'_exp : S s' = Real.exp (2 * lam) := by
        dsimp only [lam, φ]
        rw [mul_div_cancel₀ _ two_ne_zero,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (hS_ge1 s' hs'_mem))]
      have hvq_int : IntegrableOn (fun y ↦ v y ^ q) (Q s') μ := by
        refine (integrableOn_const (C := M_v ^ q) (hQ_fin s' hs'_mem)).mono'
          (hv_meas.pow_const q).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (hQ_meas s' hs'_mem)] with y hy
        have hy1 := hv_bd y (hQ_mono s' 1 hs'_mem.1 hs'_mem.2 le_rfl hy)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hy1.1.le q)]
        exact Real.rpow_le_rpow hy1.1.le hy1.2 hq_pos.le
      let E₁ : Set Ω := Q s' ∩ {y | lam < Real.log (v y)}
      let E₂ : Set Ω := Q s' ∩ {y | Real.log (v y) ≤ lam}
      have hE₁_meas : MeasurableSet E₁ :=
        (hQ_meas s' hs'_mem).inter
          (measurableSet_lt measurable_const (Real.measurable_log.comp hv_meas))
      have hE₂_meas : MeasurableSet E₂ :=
        (hQ_meas s' hs'_mem).inter
          (measurableSet_le (Real.measurable_log.comp hv_meas) measurable_const)
      have hE_disj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun y h1 h2 ↦
        not_le.mpr (show lam < Real.log (v y) from h1.2) (show Real.log (v y) ≤ lam from h2.2)
      have hE_union : Q s' = E₁ ∪ E₂ := by
        ext y; simp only [E₁, E₂, mem_union, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro hy; rcases lt_or_ge lam (Real.log (v y)) with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      have hsplit : ∫ y in Q s', v y ^ q ∂μ =
          (∫ y in E₁, v y ^ q ∂μ) + (∫ y in E₂, v y ^ q ∂μ) := by
        rw [hE_union, setIntegral_union hE_disj hE₂_meas
          (hvq_int.mono_set inter_subset_left) (hvq_int.mono_set inter_subset_left)]
      have hE₁_fin : μ E₁ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
        (measure_mono inter_subset_left) (lt_top_iff_ne_top.mpr (hQ_fin s' hs'_mem)))
      have hE₂_fin : μ E₂ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
        (measure_mono inter_subset_left) (lt_top_iff_ne_top.mpr (hQ_fin s' hs'_mem)))
      have hI₁ : ∫ y in E₁, v y ^ q ∂μ ≤ S s' ^ q * μ.real E₁ := by
        calc ∫ y in E₁, v y ^ q ∂μ
            ≤ ∫ _ in E₁, S s' ^ q ∂μ :=
              setIntegral_mono_on (hvq_int.mono_set inter_subset_left)
                (integrableOn_const hE₁_fin) hE₁_meas fun y hy ↦
                Real.rpow_le_rpow (hv_bd y (hQ_mono s' 1 hs'_mem.1 hs'_mem.2 le_rfl hy.1)).1.le
                  (hv_le_S s' hs'_mem y hy.1) hq_pos.le
          _ = S s' ^ q * μ.real E₁ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hI₂ : ∫ y in E₂, v y ^ q ∂μ ≤ Real.exp (q * lam) * μ.real (Q s') := by
        have h1 : ∫ y in E₂, v y ^ q ∂μ ≤ Real.exp (q * lam) * μ.real E₂ := by
          calc ∫ y in E₂, v y ^ q ∂μ
              ≤ ∫ _ in E₂, Real.exp (q * lam) ∂μ :=
                setIntegral_mono_on (hvq_int.mono_set inter_subset_left)
                  (integrableOn_const hE₂_fin) hE₂_meas fun y hy ↦ by
                  have hvy_pos := (hv_bd y (hQ_mono s' 1 hs'_mem.1 hs'_mem.2 le_rfl hy.1)).1
                  have hvy_le : v y ≤ Real.exp lam := by
                    rw [← Real.exp_log hvy_pos]; exact Real.exp_le_exp.mpr hy.2
                  calc v y ^ q ≤ Real.exp lam ^ q := Real.rpow_le_rpow hvy_pos.le hvy_le hq_pos.le
                    _ = Real.exp (q * lam) := by rw [← Real.exp_mul, mul_comm]
            _ = Real.exp (q * lam) * μ.real E₂ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (measureReal_mono inter_subset_left (hQ_fin s' hs'_mem)) (Real.exp_pos _).le)
      have hμE₁_le : μ.real E₁ ≤ (A' / lam) * μ.real (Q s') := by
        have hsub : E₁ ⊆ Q 1 ∩ {y | lam < Real.log (v y)} :=
          inter_subset_inter_left _ (hQ_mono s' 1 hs'_mem.1 hs'_mem.2 le_rfl)
        have hQ1_le : μ.real (Q 1) ≤ D_vol * μ.real (Q s') :=
          hD_le.trans (mul_le_mul_of_nonneg_left
            (measureReal_mono (hQ_mono _ _ le_rfl hs'_mem.1 hs'_mem.2) (hQ_fin s' hs'_mem))
            (le_trans zero_le_one hD_vol))
        calc μ.real E₁
            ≤ μ.real (Q 1 ∩ {y | lam < Real.log (v y)}) :=
              measureReal_mono hsub
                (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hQ1_fin))
          _ ≤ A_tail * μ.real (Q 1) / lam := htail lam hlam_pos
          _ ≤ A_tail * (D_vol * μ.real (Q s')) / lam := by gcongr
          _ = (A' / lam) * μ.real (Q s') := by dsimp only [A']; ring
      have hS'q : S s' ^ q = Real.exp (q * lam) * K ^ 2 := by
        rw [hS'_exp, ← Real.exp_mul, show 2 * lam * q = q * lam + q * lam by ring,
          Real.exp_add, hexp_qlam]
      have havg_le : (μ.real (Q s'))⁻¹ * ∫ y in Q s', v y ^ q ∂μ ≤ 2 * Real.exp (q * lam) := by
        have hQ'_pos : 0 < μ.real (Q s') := hQ_pos s' hs'_mem
        have hcomb : ∫ y in Q s', v y ^ q ∂μ ≤
            (S s' ^ q * (A' / lam) + Real.exp (q * lam)) * μ.real (Q s') := by
          have h1 := hI₁.trans (mul_le_mul_of_nonneg_left hμE₁_le
            (Real.rpow_nonneg (le_trans zero_le_one (hS_ge1 s' hs'_mem)) q))
          linarith
        have hfrac : A' / lam * K ^ 2 ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one hlam_pos]; exact hlam_gt1.le
        have hcoeff : S s' ^ q * (A' / lam) + Real.exp (q * lam) ≤ 2 * Real.exp (q * lam) := by
          rw [hS'q]
          have : Real.exp (q * lam) * K ^ 2 * (A' / lam) =
              Real.exp (q * lam) * (A' / lam * K ^ 2) := by ring
          rw [this]
          nlinarith [Real.exp_pos (q * lam)]
        calc (μ.real (Q s'))⁻¹ * ∫ y in Q s', v y ^ q ∂μ
            ≤ (μ.real (Q s'))⁻¹ * ((2 * Real.exp (q * lam)) * μ.real (Q s')) := by
              refine mul_le_mul_of_nonneg_left
                (hcomb.trans (mul_le_mul_of_nonneg_right hcoeff hQ'_pos.le))
                (inv_nonneg.mpr hQ'_pos.le)
          _ = 2 * Real.exp (q * lam) := by field_simp [hQ'_pos.ne']
      have hv_bound : ∀ ω ∈ Q s, v ω ≤ K ^ (1 / q) * Real.exp lam := fun ω hω ↦ by
        have h1 := hrev s s' hs hss' hs' q ⟨hq_pos, hq_le⟩ ω hω
        have havg_nn : 0 ≤ (μ.real (Q s'))⁻¹ * ∫ y in Q s', v y ^ q ∂μ :=
          mul_nonneg (inv_nonneg.mpr (hQ_pos s' hs'_mem).le)
            (setIntegral_nonneg (hQ_meas s' hs'_mem) fun y hy ↦
              Real.rpow_nonneg (hv_bd y (hQ_mono s' 1 hs'_mem.1 hs'_mem.2 le_rfl hy)).1.le q)
        calc v ω
            ≤ (C₀ / (s' - s) ^ κ) ^ (1 / q) *
                ((μ.real (Q s'))⁻¹ * ∫ y in Q s', v y ^ q ∂μ) ^ (1 / q) := h1
          _ ≤ (C₀ / (s' - s) ^ κ) ^ (1 / q) * (2 * Real.exp (q * lam)) ^ (1 / q) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow havg_nn havg_le (one_div_nonneg.mpr hq_pos.le))
                (Real.rpow_nonneg (div_nonneg (le_trans zero_le_one hC₀) hdiff_rpow_pos.le) _)
          _ = (C₀ / (s' - s) ^ κ) ^ (1 / q) * (2 ^ (1 / q) * Real.exp lam) := by
              rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul,
                show q * lam * (1 / q) = lam by field_simp [hq_pos.ne']]
          _ = ((C₀ / (s' - s) ^ κ) * 2) ^ (1 / q) * Real.exp lam := by
              rw [← mul_assoc, ← Real.mul_rpow
                (div_nonneg (le_trans zero_le_one hC₀) hdiff_rpow_pos.le) zero_le_two]
          _ = K ^ (1 / q) * Real.exp lam := by
              have : C₀ / (s' - s) ^ κ * 2 = K := by dsimp only [K]; ring
              rw [this]
      have hRHS_ge1 : 1 ≤ K ^ (1 / q) * Real.exp lam :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (by linarith) (one_div_nonneg.mpr hq_pos.le))
          (Real.one_le_exp hlam_pos.le)
      have hS_le : S s ≤ K ^ (1 / q) * Real.exp lam :=
        csSup_le (insert_nonempty _ _) (by
          rintro y (rfl | ⟨ω, hω, rfl⟩)
          · exact hRHS_ge1
          · exact hv_bound ω hω)
      have hφ_le : φ s ≤ (3 / 4 : ℝ) * φ s' := by
        have h1 : φ s ≤ Real.log (K ^ (1 / q) * Real.exp lam) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (hS_ge1 s hs_mem)) hS_le
        rw [Real.log_mul (Real.rpow_pos_of_pos hK_pos _).ne' (Real.exp_pos _).ne',
          Real.log_rpow hK_pos, Real.log_exp] at h1
        have hterm : 1 / q * Real.log K = lam / 2 := by
          dsimp only [q]; field_simp [hlogK_pos.ne', hlam_pos.ne']
        rw [hterm] at h1
        dsimp only [lam] at h1
        linarith
      linarith [div_nonneg hA_BG_nn (Real.rpow_nonneg hdiff_pos.le (2 * κ))]
  have hM_nn : 0 ≤ Real.log (max 1 M_v) := Real.log_nonneg (le_max_left _ _)
  have hfinal := hGia hA_BG_nn le_rfl hM_nn hφ_le_M hφ_iter (1 / 2) 1 le_rfl (by norm_num) le_rfl
  rw [mul_zero, add_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hfinal
  intro ω hω
  calc v ω ≤ S (1 / 2) := hv_le_S (1 / 2) ⟨le_rfl, by norm_num⟩ ω hω
    _ = Real.exp (φ (1 / 2)) :=
        (Real.exp_log (lt_of_lt_of_le zero_lt_one (hS_ge1 (1 / 2) ⟨le_rfl, by norm_num⟩))).symm
    _ ≤ Real.exp L_BG := Real.exp_le_exp.mpr hfinal

end IterationTools

end ProbabilityTheory
