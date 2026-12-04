module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.DyckLocalClt
public import PaperLib.Probability.BrownianMotion.BrownianExcursion.ExcursionDensity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Local Limit Ratios for Finite-Dimensional Dyck Excursion Masses

This module proves the uniform local central limit ratio theorem for the finite-dimensional
probability mass `dyckFddMass n t a` of uniform Łukasiewicz Dyck excursions on compact positive
boxes `∏ [δ, M]`:

1. **Entry and exit uniform local CLT** (`uniform_entry_local_clt`): combines
   `uniform_deMoivre_laplace` and `card_nonnegWalks_zero_left_real` (plus reversal symmetry
   `card_nonnegWalks_zero_right` at the right endpoint).
2. **Interior transition uniform local CLT** (`uniform_transition_local_clt`): combines
   `uniform_deMoivre_laplace` with the exact reflection formula `card_nonnegWalks` to obtain
   uniform convergence to `killedHeatKernel`.
3. **Full finite-dimensional local limit ratio** (`uniform_dyckFddMass_ratio`): combines all
   `m + 2` factors with `card_lukasiewiczWords_eval_eq` and `tendsto_catalan_scaled`.

## Main declarations

* `ProbabilityTheory.dyckFddMass`, `ProbabilityTheory.dyckFddMass_def`,
  `ProbabilityTheory.uniform_dyckFddMass_ratio`.

## References

* D. Aldous, *The Continuum Random Tree. III*, Ann. Probab. 21 (1993), 248–289,
  DOI:10.1214/aop/1176989404.
* W. D. Kaigh, *An invariance principle for random walk conditioned by a late return to zero*,
  Ann. Probab. 4 (1976), 115–121, DOI:10.1214/aop/1176996188.
* L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23 (1991),
  557–585, DOI:10.1017/s0001867800023739.

## Tags

Dyck excursion, local central limit theorem, finite-dimensional mass ratio, reflection principle
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Nat Real Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Elementary Uniform Continuity & Bounded-Product Helpers -/

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog hle : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Icc u v) := by fun_prop
    have hdiff : ∀ x ∈ Set.Ioo u v, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
      fun x _ ↦ by simpa using (hasDerivAt_id x).neg.exp
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Real.exp (-x))
      (fun x ↦ -Real.exp (-x)) hlt hcont hdiff
    have hslope : Real.exp (-v) - Real.exp (-u) = -Real.exp (-c) * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact ((eq_div_iff hne).mp hc_eq).symm
    have hce : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc.left])
    rw [abs_sub_comm, hslope, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) hce

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ B : ℝ) (ha₂ : |a₂| ≤ B) (hb₁ : |b₁| ≤ B) :
    |a₁ * b₁ - a₂ * b₂| ≤ B * |a₁ - a₂| + B * |b₁ - b₂| := by
  calc |a₁ * b₁ - a₂ * b₂|
      = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
    _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ |a₁ - a₂| * B + B * |b₁ - b₂| :=
        add_le_add (mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ha₂ (abs_nonneg _))
    _ = B * |a₁ - a₂| + B * |b₁ - b₂| := by ring

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * B ^ s.card * δ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hfa : |f a| ≤ B := hf a (Finset.mem_insert_self a s)
    have hfga : |f a - g a| ≤ δ := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, |f i| ≤ B := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, |g i| ≤ B := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, |f i - g i| ≤ δ := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hB0 : 0 ≤ B := by linarith
    have hpg : |∏ i ∈ s, g i| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      have hnn : ∀ t : Finset ι, (∀ i ∈ t, |g i| ≤ B) → ∏ i ∈ t, |g i| ≤ B ^ t.card := fun t ↦ by
        induction t using Finset.induction with
        | empty => intro _; simp
        | @insert x t hx iht =>
          intro hgt
          rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
          exact mul_le_mul (hgt x (Finset.mem_insert_self x t))
            (iht fun i hi ↦ hgt i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hB0
      exact hnn s hgs
    have hBpow_le : B ^ s.card ≤ B ^ (s.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hB0 _) hB
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |(f a - g a) * (∏ i ∈ s, g i) + f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := by ring_nf
      _ ≤ |(f a - g a) * (∏ i ∈ s, g i)| + |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, g i| + |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ δ * B ^ s.card + B * ((s.card : ℝ) * B ^ s.card * δ) :=
          add_le_add (mul_le_mul hfga hpg (abs_nonneg _) hδ)
            (mul_le_mul hfa (ih hfs hgs hfgs) (abs_nonneg _) hB0)
      _ ≤ δ * B ^ (s.card + 1) + (s.card : ℝ) * B ^ (s.card + 1) * δ := by
          have h1 : δ * B ^ s.card ≤ δ * B ^ (s.card + 1) :=
            mul_le_mul_of_nonneg_left hBpow_le hδ
          have h2 : B * ((s.card : ℝ) * B ^ s.card * δ) = (s.card : ℝ) * B ^ (s.card + 1) * δ := by
            rw [pow_succ]; ring
          linarith
      _ = ((s.card : ℝ) + 1) * B ^ (s.card + 1) * δ := by ring

theorem tendsto_inv_sqrt_two_mul :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) / 2) atTop (𝓝 0) := by
      simpa [zero_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
    exact h0.congr fun n ↦ by ring
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma tendsto_floor_div_two_mul (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ (⌊(2 * (n : ℝ)) * s⌋₊ : ℝ) / (2 * (n : ℝ))) atTop (𝓝 s) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have hnn : 0 ≤ (2 * (n : ℝ)) * s := by positivity
    have hlo : (⌊(2 * (n : ℝ)) * s⌋₊ : ℝ) ≤ (2 * (n : ℝ)) * s := Nat.floor_le hnn
    have hhi : (2 * (n : ℝ)) * s < (⌊(2 * (n : ℝ)) * s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]
      have : (-(1 / (2 * (n : ℝ))) + s) * (2 * (n : ℝ)) = (2 * (n : ℝ)) * s - 1 := by
        field_simp [hn_pos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
      have : ((1 : ℝ) / (2 * (n : ℝ)) + s) * (2 * (n : ℝ)) = (2 * (n : ℝ)) * s + 1 := by
        field_simp [hn_pos.ne']; ring
      linarith
  · have h0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) / 2) atTop (𝓝 0) := by
      simpa [zero_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
    exact h0.congr fun n ↦ by ring

/-! ### 2. Uniform Entry, Transition, and Full-Product Local CLT -/

/-- Uniform local CLT for nonnegative walks from `0` to `a` in `L n` steps with
`L n / (2 n) → s`. -/
private lemma uniform_entry_local_clt {s : ℝ} (hs : 0 < s) (L : ℕ → ℕ)
    (hL : Tendsto (fun n : ℕ ↦ (L n : ℝ) / (2 * (n : ℝ))) atTop (𝓝 s))
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a : ℕ, (L n + a) % 2 = 0 →
      δ ≤ (a : ℝ) / Real.sqrt (2 * (n : ℝ)) →
      (a : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M →
      |(2 * (n : ℝ)) * (((nonnegWalks (L n) 0 a).card : ℝ) / 2 ^ (L n)) -
          4 * excursionEntryDensity s ((a : ℝ) / Real.sqrt (2 * (n : ℝ)))| ≤ ε := by
  have hM_pos : 0 < M := lt_of_lt_of_le hδ hδM
  set M_dml : ℝ := 2 * M / Real.sqrt s + 1
  have hM_dml : 0 ≤ M_dml := by positivity
  set B_fac : ℝ := max 1 (max (Real.sqrt (2 / Real.pi) + 1) (8 * (M + 1) / (s * Real.sqrt s) + 1))
  have hB_pos : 0 < B_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set η : ℝ := min (1 / 4) (ε / (6 * B_fac))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨L₀, hL₀⟩ := uniform_deMoivre_laplace M_dml hM_dml (η / 2) (by positivity)
  set r : ℕ → ℝ := fun n ↦ (L n : ℝ) / (2 * (n : ℝ))
  have hr_close := Metric.tendsto_atTop.mp hL
    (min (s / 2) (η * s ^ 2 / (2 * (M ^ 2 + 1) * (Real.sqrt (2 / Real.pi) + 1))))
    (lt_min (by positivity) (by positivity))
  obtain ⟨N₁, hN₁⟩ := hr_close
  have hr_sqrt_tend : Tendsto (fun n : ℕ ↦ 1 / (r n * Real.sqrt (r n))) atTop
      (𝓝 (1 / (s * Real.sqrt s))) :=
    tendsto_const_nhds.div (hL.mul ((Real.continuous_sqrt.tendsto s).comp hL)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hr_sqrt_tend (η / (4 * (M + 1))) (by positivity)
  set θ_inv : ℝ := min (s / (4 * (M + 2)))
    (η * (s * Real.sqrt s) / (32 * (1 + 2 * (M + 1) * (M + 2) / s)))
  have hθ_pos : 0 < θ_inv := lt_min (by positivity) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp tendsto_inv_sqrt_two_mul θ_inv hθ_pos
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((L₀ : ℝ) / s + 2)
  let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) 2)
  refine ⟨N₀, fun n hn a hpar ha_lo ha_hi ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hsqrt2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_pos
  have hr_dist := hN₁ n (by omega)
  rw [Real.dist_eq] at hr_dist
  have hr_lo : s / 2 < r n := by
    have h1 := lt_of_lt_of_le hr_dist (min_le_left _ _)
    linarith [(abs_lt.mp h1).left]
  have hr_pos : 0 < r n := by linarith
  have hL_cast : (L n : ℝ) = r n * (2 * (n : ℝ)) := by
    dsimp [r]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
  have hL_ge_L₀ : L₀ ≤ L n := by
    have hN4_lt : (L₀ : ℝ) / s + 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₄ (by exact_mod_cast (by omega : N₄ ≤ n))
    have : (L₀ : ℝ) < (L n : ℝ) := by
      rw [hL_cast]
      have h1 : (L₀ : ℝ) < s * (n : ℝ) := by
        have := (div_lt_iff₀ hs).mp (show (L₀ : ℝ) / s < (n : ℝ) by linarith)
        linarith
      nlinarith only [h1, hr_lo, hn_pos]
    exact_mod_cast this.le
  have hinv_lt : 1 / Real.sqrt (2 * (n : ℝ)) < θ_inv := by
    have h := hN₃ n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
  set x : ℝ := (a : ℝ) / Real.sqrt (2 * (n : ℝ))
  have hx_pos : 0 < x := lt_of_lt_of_le hδ ha_lo
  have ha_eq : (a : ℝ) = x * Real.sqrt (2 * (n : ℝ)) := (div_mul_cancel₀ _ hsqrt2n_pos.ne').symm
  have ha_le_Ln : a ≤ L n := by
    have h1 : 1 / Real.sqrt (2 * (n : ℝ)) < s / (4 * (M + 2)) :=
      lt_of_lt_of_le hinv_lt (min_le_left _ _)
    have h2 : M < (s / 2) * Real.sqrt (2 * (n : ℝ)) := by
      have h3 : 4 * (M + 2) < s * Real.sqrt (2 * (n : ℝ)) := by
        have := (div_lt_div_iff₀ hsqrt2n_pos (by positivity : (0 : ℝ) < 4 * (M + 2))).mp h1
        linarith
      linarith
    have : (a : ℝ) < (L n : ℝ) := by
      rw [ha_eq, hL_cast]
      calc x * Real.sqrt (2 * (n : ℝ)) ≤ M * Real.sqrt (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right ha_hi hsqrt2n_pos.le
        _ < ((s / 2) * Real.sqrt (2 * (n : ℝ))) * Real.sqrt (2 * (n : ℝ)) :=
            mul_lt_mul_of_pos_right h2 hsqrt2n_pos
        _ = (s / 2) * (2 * (n : ℝ)) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
        _ < r n * (2 * (n : ℝ)) := mul_lt_mul_of_pos_right hr_lo hn_pos
    exact_mod_cast this.le
  rw [card_nonnegWalks_zero_left_real ha_le_Ln hpar]
  set k : ℕ := (L n + a) / 2
  have hk2 : 2 * k = L n + a := by omega
  have hLn_pos : (0 : ℝ) < (L n : ℝ) := by rw [hL_cast]; positivity
  have hsqrtLn_pos : 0 < Real.sqrt (L n : ℝ) := Real.sqrt_pos.mpr hLn_pos
  set F1 : ℝ := Real.sqrt (L n : ℝ) * (((L n).choose k : ℝ) / 2 ^ (L n))
  set F2 : ℝ := (2 * (n : ℝ)) * (((a : ℝ) + 1) / (((k : ℝ) + 1) * Real.sqrt (L n : ℝ)))
  have hlhs_eq : (2 * (n : ℝ)) *
      ((((L n).choose k : ℝ) * (((a : ℝ) + 1) / ((k : ℝ) + 1))) / 2 ^ (L n)) = F1 * F2 := by
    dsimp [F1, F2]
    field_simp [hsqrtLn_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity),
      (show (2 : ℝ) ^ (L n) ≠ 0 by positivity)]
  rw [hlhs_eq]
  set G1 : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2) / (2 * s))
  set G2 : ℝ := 2 * x / (s * Real.sqrt s)
  have hrhs_eq : 4 * excursionEntryDensity s x = G1 * G2 := by
    rw [excursionEntryDensity_def]
    dsimp [G1, G2]
    have hcube : Real.sqrt (2 * Real.pi * s ^ 3) = Real.sqrt (2 * Real.pi) * (s * Real.sqrt s) := by
      rw [show 2 * Real.pi * s ^ 3 = (2 * Real.pi) * (s ^ 2 * s) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    have hsq2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hsqdiv : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num) Real.pi
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hcube, hsq2pi, hsqdiv]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      hs.ne', (Real.sqrt_pos.mpr hs).ne']
    nlinarith only [hsq2]
  rw [hrhs_eq]
  have hs_half_sqrt : Real.sqrt s / 2 ≤ Real.sqrt (s / 2) := by
    rw [div_le_iff₀ two_pos]
    have hsq : (Real.sqrt s) ^ 2 ≤ (Real.sqrt (s / 2) * 2) ^ 2 := by
      rw [Real.sq_sqrt hs.le, mul_pow, Real.sq_sqrt (by positivity)]; linarith
    nlinarith only [hsq, Real.sqrt_nonneg s, Real.sqrt_nonneg (s / 2)]
  -- Bound `|F1 - G1| ≤ η`
  have hF1_close : |F1 - G1| ≤ η := by
    have h2k : 2 * (k : ℝ) - (L n : ℝ) = (a : ℝ) := by
      have : (2 : ℝ) * (k : ℝ) = (L n : ℝ) + (a : ℝ) := by exact_mod_cast hk2
      linarith
    have ha_dml : |2 * (k : ℝ) - (L n : ℝ)| ≤ M_dml * Real.sqrt (L n : ℝ) := by
      rw [h2k, abs_of_nonneg (Nat.cast_nonneg a), ha_eq, hL_cast, Real.sqrt_mul hr_pos.le]
      have hsr : Real.sqrt s / 2 ≤ Real.sqrt (r n) :=
        hs_half_sqrt.trans (Real.sqrt_le_sqrt hr_lo.le)
      have hM_le : M ≤ M_dml * Real.sqrt (r n) := by
        have h1 : 2 * M / Real.sqrt s ≤ M_dml := by dsimp [M_dml]; linarith
        calc M = (2 * M / Real.sqrt s) * (Real.sqrt s / 2) := by
              field_simp [(Real.sqrt_pos.mpr hs).ne']
          _ ≤ M_dml * Real.sqrt (r n) := mul_le_mul h1 hsr (by positivity) hM_dml
      calc x * Real.sqrt (2 * (n : ℝ))
          ≤ M * Real.sqrt (2 * (n : ℝ)) := mul_le_mul_of_nonneg_right ha_hi hsqrt2n_pos.le
        _ ≤ (M_dml * Real.sqrt (r n)) * Real.sqrt (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_le hsqrt2n_pos.le
        _ = M_dml * (Real.sqrt (r n) * Real.sqrt (2 * (n : ℝ))) := by ring
    have hdml := hL₀ (L n) hL_ge_L₀ k ha_dml
    rw [h2k] at hdml
    have hexp_eq : -((a : ℝ) ^ 2) / (2 * (L n : ℝ)) = -(x ^ 2 / (2 * r n)) := by
      rw [ha_eq, mul_pow, Real.sq_sqrt hn_pos.le, hL_cast]
      field_simp [hn_pos.ne', hr_pos.ne']
    have hexp_diff : |Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ))) -
        Real.exp (-(x ^ 2) / (2 * s))| ≤ η / (2 * (Real.sqrt (2 / Real.pi) + 1)) := by
      rw [hexp_eq, show -(x ^ 2) / (2 * s) = -(x ^ 2 / (2 * s)) by ring]
      refine (abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans ?_
      have hsub : x ^ 2 / (2 * r n) - x ^ 2 / (2 * s) = x ^ 2 * (s - r n) / (2 * r n * s) := by
        field_simp [hr_pos.ne', hs.ne']
      rw [hsub, abs_div, abs_mul, abs_of_nonneg (sq_nonneg x),
        abs_of_pos (show (0 : ℝ) < 2 * r n * s by positivity), abs_sub_comm]
      have hden_ge : s ^ 2 ≤ 2 * r n * s := by nlinarith only [hr_lo, hs]
      have hdist_r := lt_of_lt_of_le hr_dist (min_le_right _ _)
      have hx2 : x ^ 2 ≤ M ^ 2 + 1 := by
        have : x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hx_pos.le ha_hi 2
        linarith
      calc x ^ 2 * |r n - s| / (2 * r n * s)
          ≤ (M ^ 2 + 1) * |r n - s| / s ^ 2 := by
            have hnum : x ^ 2 * |r n - s| ≤ (M ^ 2 + 1) * |r n - s| :=
              mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs) hden_ge)
        _ ≤ (M ^ 2 + 1) * (η * s ^ 2 / (2 * (M ^ 2 + 1) * (Real.sqrt (2 / Real.pi) + 1))) /
              s ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdist_r.le (by positivity)) (sq_nonneg s)
        _ = η / (2 * (Real.sqrt (2 / Real.pi) + 1)) := by
            field_simp [hs.ne', (show M ^ 2 + 1 ≠ 0 by positivity),
              (show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
    have htri : |F1 - G1| ≤ |F1 - Real.sqrt (2 / Real.pi) *
          Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ)))| +
        Real.sqrt (2 / Real.pi) *
          |Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ))) - Real.exp (-(x ^ 2) / (2 * s))| := by
      have := abs_add_le (F1 - Real.sqrt (2 / Real.pi) *
          Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ))))
        (Real.sqrt (2 / Real.pi) *
          (Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ))) - Real.exp (-(x ^ 2) / (2 * s))))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
      simpa [G1, mul_sub] using this
    have hterm2 : Real.sqrt (2 / Real.pi) *
        |Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ))) - Real.exp (-(x ^ 2) / (2 * s))| ≤
        η / 2 := by
      calc Real.sqrt (2 / Real.pi) *
            |Real.exp (-((a : ℝ) ^ 2) / (2 * (L n : ℝ))) - Real.exp (-(x ^ 2) / (2 * s))|
          ≤ Real.sqrt (2 / Real.pi) * (η / (2 * (Real.sqrt (2 / Real.pi) + 1))) :=
            mul_le_mul_of_nonneg_left hexp_diff (Real.sqrt_nonneg _)
        _ ≤ (Real.sqrt (2 / Real.pi) + 1) * (η / (2 * (Real.sqrt (2 / Real.pi) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 2 := by
            field_simp [(show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
    linarith only [htri, hdml, hterm2]
  -- Bound `|F2 - G2| ≤ η`
  have hF2_close : |F2 - G2| ≤ η := by
    have hk_eq_real : (k : ℝ) = ((L n : ℝ) + (a : ℝ)) / 2 := by
      have : (2 : ℝ) * (k : ℝ) = (L n : ℝ) + (a : ℝ) := by exact_mod_cast hk2
      linarith
    set q : ℝ := ((a : ℝ) + 2) / (L n : ℝ)
    have hq_nn : 0 ≤ q := by positivity
    have hF2_rew : F2 = 2 * (x + 1 / Real.sqrt (2 * (n : ℝ))) /
        (r n * Real.sqrt (r n) * (1 + q)) := by
      dsimp [F2, q]
      rw [hk_eq_real, ha_eq, hL_cast, Real.sqrt_mul hr_pos.le]
      have hden1 : r n * (2 * (n : ℝ)) + x * Real.sqrt (2 * (n : ℝ)) + 2 ≠ 0 := by positivity
      have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hsqrt2n_pos.ne', hr_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne', hden1]
      nlinarith only [hsq]
    have hq_le : q ≤ (2 * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by
      dsimp [q]
      rw [ha_eq, hL_cast]
      have hsq1 : 1 ≤ Real.sqrt (2 * (n : ℝ)) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h2n_ge1)
      have h1 : x * Real.sqrt (2 * (n : ℝ)) + 2 ≤ (M + 2) * Real.sqrt (2 * (n : ℝ)) := by
        have hxa : x * Real.sqrt (2 * (n : ℝ)) ≤ M * Real.sqrt (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ha_hi hsqrt2n_pos.le
        linarith
      have h2 : s / 2 * (2 * (n : ℝ)) ≤ r n * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hr_lo.le hn_pos.le
      calc (x * Real.sqrt (2 * (n : ℝ)) + 2) / (r n * (2 * (n : ℝ)))
          ≤ ((M + 2) * Real.sqrt (2 * (n : ℝ))) / (s / 2 * (2 * (n : ℝ))) :=
            (div_le_div_of_nonneg_right h1 (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
        _ = (2 * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by
            field_simp [hn_pos.ne', hs.ne', hsqrt2n_pos.ne']
            exact Real.sq_sqrt hn_pos.le
    set F2_mid : ℝ := 2 * x / (r n * Real.sqrt (r n))
    have hdiff_12 : |F2 - F2_mid| ≤ η / 2 := by
      rw [hF2_rew]
      have hsub : 2 * (x + 1 / Real.sqrt (2 * (n : ℝ))) / (r n * Real.sqrt (r n) * (1 + q)) -
            2 * x / (r n * Real.sqrt (r n)) =
          (2 / Real.sqrt (2 * (n : ℝ)) - 2 * x * q) / (r n * Real.sqrt (r n) * (1 + q)) := by
        field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne', (show 1 + q ≠ 0 by positivity)]
        ring
      rw [hsub, abs_div, abs_of_pos (show (0 : ℝ) < r n * Real.sqrt (r n) * (1 + q) by positivity)]
      have hden_ge : s * Real.sqrt s / 4 ≤ r n * Real.sqrt (r n) * (1 + q) := by
        have h1 : s * Real.sqrt s / 4 ≤ s / 2 * Real.sqrt (s / 2) := by
          have := mul_le_mul_of_nonneg_left hs_half_sqrt (by positivity : (0 : ℝ) ≤ s / 2)
          linarith
        have h2 : s / 2 * Real.sqrt (s / 2) ≤ r n * Real.sqrt (r n) :=
          mul_le_mul hr_lo.le (Real.sqrt_le_sqrt hr_lo.le) (by positivity) hr_pos.le
        exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) (by linarith))
      have hnum_le : |2 / Real.sqrt (2 * (n : ℝ)) - 2 * x * q| ≤
          (2 + 4 * (M + 1) * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by
        have h1 : |2 / Real.sqrt (2 * (n : ℝ)) - 2 * x * q| ≤
            2 / Real.sqrt (2 * (n : ℝ)) + 2 * (M + 1) * q := by
          calc |2 / Real.sqrt (2 * (n : ℝ)) - 2 * x * q|
              ≤ |2 / Real.sqrt (2 * (n : ℝ))| + |2 * x * q| := abs_sub _ _
            _ = 2 / Real.sqrt (2 * (n : ℝ)) + 2 * x * q := by
                rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ 2 / Real.sqrt (2 * (n : ℝ)) + 2 * (M + 1) * q := by
                linarith [mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (show x ≤ M + 1 by linarith) zero_le_two) hq_nn]
        have h2 : 2 * (M + 1) * q ≤
            (4 * (M + 1) * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by
          calc 2 * (M + 1) * q
              ≤ 2 * (M + 1) * ((2 * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ)))) :=
                mul_le_mul_of_nonneg_left hq_le (by positivity)
            _ = (4 * (M + 1) * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by ring
        calc |2 / Real.sqrt (2 * (n : ℝ)) - 2 * x * q|
            ≤ 2 * (1 / Real.sqrt (2 * (n : ℝ))) +
                (4 * (M + 1) * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by
              have : 2 / Real.sqrt (2 * (n : ℝ)) = 2 * (1 / Real.sqrt (2 * (n : ℝ))) := by ring
              linarith
          _ = (2 + 4 * (M + 1) * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by ring
      have hinv2 : 1 / Real.sqrt (2 * (n : ℝ)) ≤
          η * (s * Real.sqrt s) / (32 * (1 + 2 * (M + 1) * (M + 2) / s)) :=
        (lt_of_lt_of_le hinv_lt (min_le_right _ _)).le
      calc |2 / Real.sqrt (2 * (n : ℝ)) - 2 * x * q| / (r n * Real.sqrt (r n) * (1 + q))
          ≤ ((2 + 4 * (M + 1) * (M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ)))) /
              (s * Real.sqrt s / 4) :=
            (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
        _ ≤ ((2 + 4 * (M + 1) * (M + 2) / s) *
              (η * (s * Real.sqrt s) / (32 * (1 + 2 * (M + 1) * (M + 2) / s)))) /
              (s * Real.sqrt s / 4) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv2 (by positivity)) (by positivity)
        _ = η / 4 := by
            have hne : 1 + 2 * (M + 1) * (M + 2) / s ≠ 0 := by positivity
            have h2eq : 2 + 4 * (M + 1) * (M + 2) / s = 2 * (1 + 2 * (M + 1) * (M + 2) / s) := by
              ring
            rw [h2eq]
            field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne', hne]
            norm_num
        _ ≤ η / 2 := by linarith
    have hdiff_23 : |F2_mid - G2| ≤ η / 2 := by
      dsimp [F2_mid, G2]
      have hrew : 2 * x / (r n * Real.sqrt (r n)) - 2 * x / (s * Real.sqrt s) =
          2 * x * (1 / (r n * Real.sqrt (r n)) - 1 / (s * Real.sqrt s)) := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity)]
      have hd := hN₂ n (by omega)
      rw [Real.dist_eq] at hd
      calc 2 * x * |1 / (r n * Real.sqrt (r n)) - 1 / (s * Real.sqrt s)|
          ≤ 2 * (M + 1) * (η / (4 * (M + 1))) :=
            mul_le_mul (by linarith) hd.le (abs_nonneg _) (by positivity)
        _ = η / 2 := by field_simp [(show M + 1 ≠ 0 by positivity)]; norm_num
    calc |F2 - G2| = |(F2 - F2_mid) + (F2_mid - G2)| := by ring_nf
      _ ≤ |F2 - F2_mid| + |F2_mid - G2| := abs_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hdiff_12 hdiff_23
      _ = η := by ring
  -- Combine `|F1 - G1| ≤ η` and `|F2 - G2| ≤ η`
  have hG1_bd : |G1| ≤ B_fac := by
    dsimp [G1]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-(x ^ 2) / (2 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
    calc Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2) / (2 * s))
        ≤ Real.sqrt (2 / Real.pi) * 1 := mul_le_mul_of_nonneg_left hexp1 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (2 / Real.pi) + 1 := by linarith
      _ ≤ B_fac := (le_max_left _ _).trans (le_max_right _ _)
  have hG2_bd : |G2| ≤ B_fac / 2 := by
    dsimp [G2]
    rw [abs_of_pos (by positivity)]
    have h1 : 2 * x / (s * Real.sqrt s) ≤ 2 * ((M + 1) / (s * Real.sqrt s)) := by
      calc 2 * x / (s * Real.sqrt s) ≤ 2 * (M + 1) / (s * Real.sqrt s) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * ((M + 1) / (s * Real.sqrt s)) := by ring
    have h2 : 8 * ((M + 1) / (s * Real.sqrt s)) + 1 ≤ B_fac := by
      rw [← mul_div_assoc]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ (M + 1) / (s * Real.sqrt s) := by positivity
    linarith only [h1, h2, hnn]
  have hF2_bd : |F2| ≤ B_fac := by
    have h1 : |F2| ≤ |G2| + |F2 - G2| := by
      have := abs_add_le G2 (F2 - G2); simpa using this
    have hη_le : η ≤ 1 / 4 := min_le_left _ _
    have hB1 : 1 ≤ B_fac := le_max_left _ _
    linarith only [h1, hG2_bd, hF2_close, hη_le, hB1]
  have hmul := abs_mul_sub_mul_le F1 F2 G1 G2 B_fac hG1_bd hF2_bd
  have hη_eps : B_fac * η + B_fac * η ≤ ε := by
    have h1 : η ≤ ε / (6 * B_fac) := min_le_right _ _
    have h2 : η * (6 * B_fac) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hη_pos, hB_pos]
  have hfin : B_fac * |F1 - G1| + B_fac * |F2 - G2| ≤ B_fac * η + B_fac * η :=
    add_le_add (mul_le_mul_of_nonneg_left hF1_close hB_pos.le)
      (mul_le_mul_of_nonneg_left hF2_close hB_pos.le)
  linarith only [hmul, hfin, hη_eps]

private lemma choose_le_choose_of_le_half {L j k : ℕ} (hjk : j ≤ k) (hk : 2 * k ≤ L) :
    L.choose j ≤ L.choose k := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · refine (ih (by omega) (by omega)).trans ?_
      have hrec := Nat.choose_succ_right_eq L k
      have hle : k + 1 ≤ L - k := by omega
      have hmul : L.choose k * (k + 1) ≤ L.choose (k + 1) * (k + 1) := by
        calc L.choose k * (k + 1) ≤ L.choose k * (L - k) := Nat.mul_le_mul_left _ hle
          _ = L.choose (k + 1) * (k + 1) := by linarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- Uniform local CLT for nonnegative transitions from `a` to `b` in `L n` steps with
`L n / (2 n) → s`. -/
private lemma uniform_transition_local_clt {s : ℝ} (hs : 0 < s) (L : ℕ → ℕ)
    (hL : Tendsto (fun n : ℕ ↦ (L n : ℝ) / (2 * (n : ℝ))) atTop (𝓝 s))
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a b : ℕ,
      (((L n : ℤ) + (b : ℤ) - (a : ℤ)) % 2 = 0) →
      δ ≤ (a : ℝ) / Real.sqrt (2 * (n : ℝ)) → (a : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M →
      δ ≤ (b : ℝ) / Real.sqrt (2 * (n : ℝ)) → (b : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M →
      |(Real.sqrt (2 * (n : ℝ)) / 2) * (((nonnegWalks (L n) a b).card : ℝ) / 2 ^ (L n)) -
          killedHeatKernel s ((a : ℝ) / Real.sqrt (2 * (n : ℝ)))
            ((b : ℝ) / Real.sqrt (2 * (n : ℝ)))| ≤ ε := by
  have hM_pos : 0 < M := lt_of_lt_of_le hδ hδM
  set M_dml : ℝ := 8 * (M + 1) / Real.sqrt s + 1
  have hM_dml : 0 ≤ M_dml := by positivity
  set r : ℕ → ℝ := fun n ↦ (L n : ℝ) / (2 * (n : ℝ))
  set η : ℝ := ε / (4 * (1 / Real.sqrt (2 * s) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨L₀, hL₀⟩ := uniform_deMoivre_laplace M_dml hM_dml (η / 2) (by positivity)
  have hcoeff_tend : Tendsto (fun n : ℕ ↦ 1 / (2 * Real.sqrt (r n))) atTop
      (𝓝 (1 / (2 * Real.sqrt s))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto s).comp hL))
      (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcoeff_tend
    (ε / (8 * (Real.sqrt (2 / Real.pi) + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL
    (min (s / 2) (η * s ^ 2 / (8 * ((2 * M + 2) ^ 2 + 1) * (Real.sqrt (2 / Real.pi) + 1))))
    (lt_min (by positivity) (by positivity))
  set θ_inv : ℝ := min (s / (8 * (M + 2)))
    (min 1 (η * s / (32 * (2 * M + 2) * (Real.sqrt (2 / Real.pi) + 1))))
  have hθ_pos : 0 < θ_inv := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp tendsto_inv_sqrt_two_mul θ_inv hθ_pos
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((L₀ : ℝ) / s + 2)
  let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) 2)
  refine ⟨N₀, fun n hn a b hpar ha_lo ha_hi hb_lo hb_hi ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hsqrt2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_pos
  have hr_dist := hN₂ n (by omega)
  rw [Real.dist_eq] at hr_dist
  have hr_lo : s / 2 < r n := by
    have h1 := lt_of_lt_of_le hr_dist (min_le_left _ _)
    linarith [(abs_lt.mp h1).left]
  have hr_pos : 0 < r n := by linarith
  have hL_cast : (L n : ℝ) = r n * (2 * (n : ℝ)) := by
    dsimp [r]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
  have hL_ge_L₀ : L₀ ≤ L n := by
    have hN4_lt : (L₀ : ℝ) / s + 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₄ (by exact_mod_cast (by omega : N₄ ≤ n))
    have : (L₀ : ℝ) < (L n : ℝ) := by
      rw [hL_cast]
      have h1 : (L₀ : ℝ) < s * (n : ℝ) := by
        have := (div_lt_iff₀ hs).mp (show (L₀ : ℝ) / s < (n : ℝ) by linarith)
        linarith
      nlinarith only [h1, hr_lo, hn_pos]
    exact_mod_cast this.le
  have hinv_lt : 1 / Real.sqrt (2 * (n : ℝ)) < θ_inv := by
    have h := hN₃ n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
  set x : ℝ := (a : ℝ) / Real.sqrt (2 * (n : ℝ))
  set y : ℝ := (b : ℝ) / Real.sqrt (2 * (n : ℝ))
  have hx_pos : 0 < x := lt_of_lt_of_le hδ ha_lo
  have hy_pos : 0 < y := lt_of_lt_of_le hδ hb_lo
  have ha_eq : (a : ℝ) = x * Real.sqrt (2 * (n : ℝ)) := (div_mul_cancel₀ _ hsqrt2n_pos.ne').symm
  have hb_eq : (b : ℝ) = y * Real.sqrt (2 * (n : ℝ)) := (div_mul_cancel₀ _ hsqrt2n_pos.ne').symm
  have hab2_le : a + b + 2 ≤ L n := by
    have h1 : 1 / Real.sqrt (2 * (n : ℝ)) < s / (8 * (M + 2)) :=
      lt_of_lt_of_le hinv_lt (min_le_left _ _)
    have hsq1 : 1 ≤ Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h2n_ge1)
    have h2 : 8 * (M + 2) < s * Real.sqrt (2 * (n : ℝ)) := by
      have := (div_lt_div_iff₀ hsqrt2n_pos (by positivity : (0 : ℝ) < 8 * (M + 2))).mp h1
      linarith
    have : ((a + b + 2 : ℕ) : ℝ) < (L n : ℝ) := by
      push_cast
      rw [ha_eq, hb_eq, hL_cast]
      calc x * Real.sqrt (2 * (n : ℝ)) + y * Real.sqrt (2 * (n : ℝ)) + 2
          ≤ (2 * M + 2) * Real.sqrt (2 * (n : ℝ)) := by
            have hxa := mul_le_mul_of_nonneg_right ha_hi hsqrt2n_pos.le
            have hyb := mul_le_mul_of_nonneg_right hb_hi hsqrt2n_pos.le
            linarith
        _ < ((s / 2) * Real.sqrt (2 * (n : ℝ))) * Real.sqrt (2 * (n : ℝ)) := by
            refine mul_lt_mul_of_pos_right ?_ hsqrt2n_pos
            linarith
        _ = (s / 2) * (2 * (n : ℝ)) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
        _ < r n * (2 * (n : ℝ)) := mul_lt_mul_of_pos_right hr_lo hn_pos
    exact_mod_cast this.le
  have hcard := card_nonnegWalks (L := L n) (a := a) (b := b) (by omega) (by omega) hpar
  set k₁ : ℕ := (L n + b - a) / 2
  set k₂ : ℕ := (L n + a + b + 2) / 2
  have hk₁2 : (2 : ℝ) * (k₁ : ℝ) - (L n : ℝ) = (b : ℝ) - (a : ℝ) := by
    have : 2 * k₁ + a = L n + b := by omega
    have hreal : (2 : ℝ) * (k₁ : ℝ) + (a : ℝ) = (L n : ℝ) + (b : ℝ) := by exact_mod_cast this
    linarith
  have hk₂2 : (2 : ℝ) * (k₂ : ℝ) - (L n : ℝ) = (a : ℝ) + (b : ℝ) + 2 := by
    have : 2 * k₂ = L n + a + b + 2 := by omega
    have hreal : (2 : ℝ) * (k₂ : ℝ) = (L n : ℝ) + (a : ℝ) + (b : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hch_le : (L n).choose k₂ ≤ (L n).choose k₁ := by
    rcases le_total a b with hab | hba
    · rw [← Nat.choose_symm (by omega : k₂ ≤ L n), ← Nat.choose_symm (by omega : k₁ ≤ L n)]
      exact choose_le_choose_of_le_half (by omega) (by omega)
    · rw [← Nat.choose_symm (by omega : k₂ ≤ L n)]
      exact choose_le_choose_of_le_half (by omega) (by omega)
  rw [hcard, Nat.cast_sub hch_le]
  set T₁ : ℝ := Real.sqrt (L n : ℝ) * (((L n).choose k₁ : ℝ) / 2 ^ (L n))
  set T₂ : ℝ := Real.sqrt (L n : ℝ) * (((L n).choose k₂ : ℝ) / 2 ^ (L n))
  have hlhs_rew : (Real.sqrt (2 * (n : ℝ)) / 2) *
      ((((L n).choose k₁ : ℝ) - ((L n).choose k₂ : ℝ)) / 2 ^ (L n)) =
      (1 / (2 * Real.sqrt (r n))) * (T₁ - T₂) := by
    dsimp [T₁, T₂]
    rw [hL_cast, Real.sqrt_mul hr_pos.le]
    field_simp [(Real.sqrt_pos.mpr hr_pos).ne', hsqrt2n_pos.ne',
      (show (2 : ℝ) ^ (L n) ≠ 0 by positivity)]
  rw [hlhs_rew]
  set E₁ : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (-((y - x) ^ 2) / (2 * s))
  set E₂ : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (-((y + x) ^ 2) / (2 * s))
  have hrhs_rew : killedHeatKernel s x y = (1 / (2 * Real.sqrt s)) * (E₁ - E₂) := by
    rw [killedHeatKernel_def, heatKernel_def, heatKernel_def]
    dsimp [E₁, E₂]
    have hcoeff : (Real.sqrt (2 * Real.pi * s))⁻¹ =
        (1 / (2 * Real.sqrt s)) * Real.sqrt (2 / Real.pi) := by
      have h1 : Real.sqrt (2 * Real.pi * s) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt s := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
        Real.sqrt_div (by norm_num) Real.pi
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [h1, h2]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr hs).ne']
      nlinarith only [hsq2]
    rw [hcoeff]; ring
  rw [hrhs_rew]
  have hs_half_sqrt : Real.sqrt s / 2 ≤ Real.sqrt (s / 2) := by
    rw [div_le_iff₀ two_pos]
    have hsq : (Real.sqrt s) ^ 2 ≤ (Real.sqrt (s / 2) * 2) ^ 2 := by
      rw [Real.sq_sqrt hs.le, mul_pow, Real.sq_sqrt (by positivity)]; linarith
    nlinarith only [hsq, Real.sqrt_nonneg s, Real.sqrt_nonneg (s / 2)]
  have hsr : Real.sqrt s / 2 ≤ Real.sqrt (r n) :=
    hs_half_sqrt.trans (Real.sqrt_le_sqrt hr_lo.le)
  have hdml_step : ∀ (k : ℕ) (z : ℝ), |z| ≤ 2 * M + 2 →
      |(2 * (k : ℝ) - (L n : ℝ)) / Real.sqrt (2 * (n : ℝ)) - z| ≤ 2 / Real.sqrt (2 * (n : ℝ)) →
      |Real.sqrt (L n : ℝ) * (((L n).choose k : ℝ) / 2 ^ (L n)) -
          Real.sqrt (2 / Real.pi) * Real.exp (-(z ^ 2) / (2 * s))| ≤ η := by
    intro k z hz_bd hdiff_z
    set z_n : ℝ := (2 * (k : ℝ) - (L n : ℝ)) / Real.sqrt (2 * (n : ℝ))
    have hzn_bd : |z_n| ≤ 2 * M + 4 := by
      have h1 : |z_n| ≤ |z| + |z_n - z| := by
        have := abs_add_le z (z_n - z); simpa using this
      have h2 : 1 / Real.sqrt (2 * (n : ℝ)) < 1 :=
        lt_of_lt_of_le (lt_of_lt_of_le hinv_lt (min_le_right _ _)) (min_le_left _ _)
      have h3 : 2 / Real.sqrt (2 * (n : ℝ)) = 2 * (1 / Real.sqrt (2 * (n : ℝ))) := by ring
      linarith
    have hk_dml : |2 * (k : ℝ) - (L n : ℝ)| ≤ M_dml * Real.sqrt (L n : ℝ) := by
      have h2k_eq : 2 * (k : ℝ) - (L n : ℝ) = z_n * Real.sqrt (2 * (n : ℝ)) :=
        (div_mul_cancel₀ _ hsqrt2n_pos.ne').symm
      rw [h2k_eq, abs_mul, abs_of_pos hsqrt2n_pos, hL_cast, Real.sqrt_mul hr_pos.le]
      have hM_le : 2 * M + 4 ≤ M_dml * Real.sqrt (r n) := by
        have h1 : 8 * (M + 1) / Real.sqrt s ≤ M_dml := by dsimp [M_dml]; linarith
        calc 2 * M + 4 ≤ (8 * (M + 1)) / 2 := by linarith
          _ = (8 * (M + 1) / Real.sqrt s) * (Real.sqrt s / 2) := by
              field_simp [(Real.sqrt_pos.mpr hs).ne']
          _ ≤ M_dml * Real.sqrt (r n) := mul_le_mul h1 hsr (by positivity) hM_dml
      calc |z_n| * Real.sqrt (2 * (n : ℝ))
          ≤ (2 * M + 4) * Real.sqrt (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hzn_bd hsqrt2n_pos.le
        _ ≤ (M_dml * Real.sqrt (r n)) * Real.sqrt (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_le hsqrt2n_pos.le
        _ = M_dml * (Real.sqrt (r n) * Real.sqrt (2 * (n : ℝ))) := by ring
    have hdml := hL₀ (L n) hL_ge_L₀ k hk_dml
    have hexp_eq : -((2 * (k : ℝ) - (L n : ℝ)) ^ 2) / (2 * (L n : ℝ)) = -(z_n ^ 2 / (2 * r n)) := by
      have h2k_eq : 2 * (k : ℝ) - (L n : ℝ) = z_n * Real.sqrt (2 * (n : ℝ)) :=
        (div_mul_cancel₀ _ hsqrt2n_pos.ne').symm
      rw [h2k_eq, mul_pow, Real.sq_sqrt hn_pos.le, hL_cast]
      field_simp [hn_pos.ne', hr_pos.ne']
    have hexp_diff : |Real.exp (-(z_n ^ 2 / (2 * r n))) - Real.exp (-(z ^ 2 / (2 * s)))| ≤
        η / (2 * (Real.sqrt (2 / Real.pi) + 1)) := by
      refine (abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans ?_
      have hsplit : z_n ^ 2 / (2 * r n) - z ^ 2 / (2 * s) =
          (z_n ^ 2 - z ^ 2) / (2 * r n) + z ^ 2 * (s - r n) / (2 * r n * s) := by
        field_simp [hr_pos.ne', hs.ne']; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have ht1 : |(z_n ^ 2 - z ^ 2) / (2 * r n)| ≤ η / (4 * (Real.sqrt (2 / Real.pi) + 1)) := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * r n by positivity),
          show z_n ^ 2 - z ^ 2 = (z_n + z) * (z_n - z) by ring, abs_mul]
        have hsum_bd : |z_n + z| ≤ 4 * (2 * M + 2) := by
          have := abs_add_le z_n z; linarith
        have hinv_bd : 1 / Real.sqrt (2 * (n : ℝ)) ≤
            η * s / (32 * (2 * M + 2) * (Real.sqrt (2 / Real.pi) + 1)) :=
          (lt_of_lt_of_le (lt_of_lt_of_le hinv_lt (min_le_right _ _)) (min_le_right _ _)).le
        have h2rn : s ≤ 2 * r n := by linarith
        calc |z_n + z| * |z_n - z| / (2 * r n)
            ≤ (4 * (2 * M + 2)) * (2 / Real.sqrt (2 * (n : ℝ))) / s := by
              have hnum := mul_le_mul hsum_bd hdiff_z (abs_nonneg _) (by positivity)
              exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) hs h2rn)
          _ = (8 * (2 * M + 2) / s) * (1 / Real.sqrt (2 * (n : ℝ))) := by ring
          _ ≤ (8 * (2 * M + 2) / s) *
                (η * s / (32 * (2 * M + 2) * (Real.sqrt (2 / Real.pi) + 1))) :=
              mul_le_mul_of_nonneg_left hinv_bd (by positivity)
          _ = η / (4 * (Real.sqrt (2 / Real.pi) + 1)) := by
              field_simp [hs.ne', (show 2 * M + 2 ≠ 0 by positivity),
                (show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
              norm_num
      have ht2 : |z ^ 2 * (s - r n) / (2 * r n * s)| ≤
          η / (4 * (Real.sqrt (2 / Real.pi) + 1)) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg z), abs_sub_comm,
          abs_of_pos (show (0 : ℝ) < 2 * r n * s by positivity)]
        have hz2 : z ^ 2 ≤ (2 * M + 2) ^ 2 + 1 := by
          have : z ^ 2 ≤ (2 * M + 2) ^ 2 := by
            rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz_bd 2
          linarith
        have hden_ge : s ^ 2 ≤ 2 * r n * s := by nlinarith only [hr_lo, hs]
        have hdist_r := lt_of_lt_of_le hr_dist (min_le_right _ _)
        calc z ^ 2 * |r n - s| / (2 * r n * s)
            ≤ ((2 * M + 2) ^ 2 + 1) * |r n - s| / s ^ 2 :=
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hz2 (abs_nonneg _)) (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs) hden_ge)
          _ ≤ ((2 * M + 2) ^ 2 + 1) *
                (η * s ^ 2 / (8 * ((2 * M + 2) ^ 2 + 1) * (Real.sqrt (2 / Real.pi) + 1))) /
                s ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdist_r.le (by positivity)) (sq_nonneg s)
          _ = η / (8 * (Real.sqrt (2 / Real.pi) + 1)) := by
              field_simp [hs.ne', (show (2 * M + 2) ^ 2 + 1 ≠ 0 by positivity),
                (show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
          _ ≤ η / (4 * (Real.sqrt (2 / Real.pi) + 1)) :=
              div_le_div_of_nonneg_left hη_pos.le (by positivity)
                (by linarith only [Real.sqrt_nonneg (2 / Real.pi)])
      have hsum : η / (4 * (Real.sqrt (2 / Real.pi) + 1)) +
          η / (4 * (Real.sqrt (2 / Real.pi) + 1)) = η / (2 * (Real.sqrt (2 / Real.pi) + 1)) := by
        field_simp [(show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
        ring
      linarith only [ht1, ht2, hsum]
    rw [hexp_eq] at hdml
    have htri : |Real.sqrt (L n : ℝ) * (((L n).choose k : ℝ) / 2 ^ (L n)) -
          Real.sqrt (2 / Real.pi) * Real.exp (-(z ^ 2) / (2 * s))| ≤
        |Real.sqrt (L n : ℝ) * (((L n).choose k : ℝ) / 2 ^ (L n)) -
          Real.sqrt (2 / Real.pi) * Real.exp (-(z_n ^ 2 / (2 * r n)))| +
        Real.sqrt (2 / Real.pi) *
          |Real.exp (-(z_n ^ 2 / (2 * r n))) - Real.exp (-(z ^ 2 / (2 * s)))| := by
      rw [show -(z ^ 2) / (2 * s) = -(z ^ 2 / (2 * s)) by ring]
      have := abs_add_le
        (Real.sqrt (L n : ℝ) * (((L n).choose k : ℝ) / 2 ^ (L n)) -
          Real.sqrt (2 / Real.pi) * Real.exp (-(z_n ^ 2 / (2 * r n))))
        (Real.sqrt (2 / Real.pi) *
          (Real.exp (-(z_n ^ 2 / (2 * r n))) - Real.exp (-(z ^ 2 / (2 * s)))))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
      simpa [mul_sub] using this
    have hterm2 : Real.sqrt (2 / Real.pi) *
        |Real.exp (-(z_n ^ 2 / (2 * r n))) - Real.exp (-(z ^ 2 / (2 * s)))| ≤ η / 2 := by
      calc Real.sqrt (2 / Real.pi) *
            |Real.exp (-(z_n ^ 2 / (2 * r n))) - Real.exp (-(z ^ 2 / (2 * s)))|
          ≤ Real.sqrt (2 / Real.pi) * (η / (2 * (Real.sqrt (2 / Real.pi) + 1))) :=
            mul_le_mul_of_nonneg_left hexp_diff (Real.sqrt_nonneg _)
        _ ≤ (Real.sqrt (2 / Real.pi) + 1) * (η / (2 * (Real.sqrt (2 / Real.pi) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 2 := by field_simp [(show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
    linarith only [htri, hdml, hterm2]
  have hT1 : |T₁ - E₁| ≤ η := by
    refine hdml_step k₁ (y - x) ?_ ?_
    · rw [abs_le]; constructor <;> linarith
    · rw [hk₁2, sub_div]
      change |y - x - (y - x)| ≤ _
      rw [sub_self, abs_zero]; positivity
  have hT2 : |T₂ - E₂| ≤ η := by
    refine hdml_step k₂ (y + x) ?_ ?_
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [hk₂2, show (a : ℝ) + (b : ℝ) + 2 = (b : ℝ) + (a : ℝ) + 2 by ring, add_div, add_div]
      change |y + x + 2 / Real.sqrt (2 * (n : ℝ)) - (y + x)| ≤ _
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have hdiff_TE : |(T₁ - T₂) - (E₁ - E₂)| ≤ 2 * η := by
    have := abs_add_le (T₁ - E₁) (-(T₂ - E₂))
    rw [abs_neg] at this
    have heq : (T₁ - E₁) + -(T₂ - E₂) = (T₁ - T₂) - (E₁ - E₂) := by ring
    rw [heq] at this
    linarith only [this, hT1, hT2]
  have hE_bd : |E₁ - E₂| ≤ 2 * (Real.sqrt (2 / Real.pi) + 1) := by
    have hE1_bd : |E₁| ≤ Real.sqrt (2 / Real.pi) := by
      dsimp [E₁]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hE2_bd : |E₂| ≤ Real.sqrt (2 / Real.pi) := by
      dsimp [E₂]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have := abs_sub E₁ E₂
    linarith only [this, hE1_bd, hE2_bd]
  have hcoeff_bd : 1 / (2 * Real.sqrt (r n)) ≤ 1 / Real.sqrt (2 * s) := by
    have h2r : Real.sqrt (2 * s) ≤ 2 * Real.sqrt (r n) := by
      have hsq : (Real.sqrt (2 * s)) ^ 2 ≤ (2 * Real.sqrt (r n)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hr_pos.le]; linarith
      nlinarith only [hsq, Real.sqrt_nonneg (2 * s), Real.sqrt_nonneg (r n)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) h2r
  have hcoeff_close : |1 / (2 * Real.sqrt (r n)) - 1 / (2 * Real.sqrt s)| ≤
      ε / (8 * (Real.sqrt (2 / Real.pi) + 1)) := by
    have h := hN₁ n (by omega)
    rw [Real.dist_eq] at h
    exact h.le
  have hsplit_fin :
      (1 / (2 * Real.sqrt (r n))) * (T₁ - T₂) - (1 / (2 * Real.sqrt s)) * (E₁ - E₂) =
        (1 / (2 * Real.sqrt (r n))) * ((T₁ - T₂) - (E₁ - E₂)) +
        (1 / (2 * Real.sqrt (r n)) - 1 / (2 * Real.sqrt s)) * (E₁ - E₂) := by ring
  rw [hsplit_fin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (r n)))]
  have hpart1 : (1 / (2 * Real.sqrt (r n))) * |(T₁ - T₂) - (E₁ - E₂)| ≤ ε / 2 := by
    calc (1 / (2 * Real.sqrt (r n))) * |(T₁ - T₂) - (E₁ - E₂)|
        ≤ (1 / Real.sqrt (2 * s)) * (2 * η) :=
          mul_le_mul hcoeff_bd hdiff_TE (abs_nonneg _) (by positivity)
      _ ≤ (1 / Real.sqrt (2 * s) + 1) * (2 * η) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by
          dsimp [η]
          field_simp [(show 1 / Real.sqrt (2 * s) + 1 ≠ 0 by positivity)]
          ring
  have hpart2 : |1 / (2 * Real.sqrt (r n)) - 1 / (2 * Real.sqrt s)| * |E₁ - E₂| ≤ ε / 2 := by
    calc |1 / (2 * Real.sqrt (r n)) - 1 / (2 * Real.sqrt s)| * |E₁ - E₂|
        ≤ (ε / (8 * (Real.sqrt (2 / Real.pi) + 1))) * (2 * (Real.sqrt (2 / Real.pi) + 1)) :=
          mul_le_mul hcoeff_close hE_bd (abs_nonneg _) (by positivity)
      _ = ε / 4 := by
          field_simp [(show Real.sqrt (2 / Real.pi) + 1 ≠ 0 by positivity)]
          ring
      _ ≤ ε / 2 := by linarith
  linarith only [hpart1, hpart2]

private lemma sum_sub_succ_eq_last_sub_zero {m : ℕ} (k : Fin (m + 1) → ℕ) (hk : Monotone k) :
    (∑ i : Fin m, (k i.succ - k i.castSucc)) = k (Fin.last m) - k 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hmono' : Monotone (fun j : Fin (m + 1) ↦ k j.castSucc) :=
      fun a b hab ↦ hk (Fin.castSucc_le_castSucc_iff.mpr hab)
    have h1 := ih (fun j ↦ k j.castSucc) hmono'
    have hzero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [hzero] at h1
    have h0 : k 0 ≤ k (Fin.last m).castSucc := hk (Fin.zero_le _)
    have h2 : k (Fin.last m).castSucc ≤ k (Fin.last (m + 1)) :=
      hk (Fin.le_last _)
    have hcast : ∀ j : Fin m, j.castSucc.succ = j.succ.castSucc := fun j ↦ Fin.ext rfl
    simp_rw [hcast]
    rw [h1]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [hlast]
    omega

/-- Exact finite-dimensional discrete probability mass on `lukasiewiczWords n` at times
`⌊2 * n * t i⌋₊`. -/
def dyckFddMass (n : ℕ) {m : ℕ} (t : Fin (m + 1) → unitInterval)
    (a : Fin (m + 1) → ℕ) : ℝ :=
  (((lukasiewiczWords n).filter fun w ↦
      ∀ i, binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ = (a i : ℤ)).card : ℝ) /
    (catalan n : ℝ)

/-- Definitional expansion of `dyckFddMass`. -/
theorem dyckFddMass_def (n : ℕ) {m : ℕ} (t : Fin (m + 1) → unitInterval)
    (a : Fin (m + 1) → ℕ) :
    dyckFddMass n t a =
      (((lukasiewiczWords n).filter fun w ↦
          ∀ i, binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ = (a i : ℤ)).card : ℝ) /
        (catalan n : ℝ) := by rfl

/-- **Uniform local CLT ratio for finite-dimensional Dyck excursion probabilities**:
on every compact positive box `∏ [δ, M]`, the rescaled mass `dyckFddMass n t a / (2 / √(2 n))^(m+1)`
converges uniformly to `excursionDensity t (a / √(2 n))`. -/
theorem uniform_dyckFddMass_ratio {m : ℕ} {t : Fin (m + 1) → unitInterval}
    (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ)) (ht1 : (t (Fin.last m) : ℝ) < 1)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a : Fin (m + 1) → ℕ,
      (∀ i, (⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊ + a i) % 2 = 0) →
      (∀ i, δ ≤ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))) →
      (∀ i, (a i : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M) →
      |dyckFddMass n t a / (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) -
          excursionDensity t (fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ)))| ≤ ε := by
  let k : ℕ → Fin (m + 1) → ℕ := fun n i ↦ ⌊(2 * (n : ℝ)) * (t i : ℝ)⌋₊
  have hk_tend : ∀ i : Fin (m + 1),
      Tendsto (fun n : ℕ ↦ (k n i : ℝ) / (2 * (n : ℝ))) atTop (𝓝 (t i : ℝ)) :=
    fun i ↦ tendsto_floor_div_two_mul (t i : ℝ) (t i).property.left
  -- For sufficiently large `n`, `k n` is strictly increasing and bounded by `2 * n`
  have hord_each : ∀ i : Fin m, ∃ N : ℕ, ∀ n ≥ N, k n i.castSucc < k n i.succ := by
    intro i
    have hdt : 0 < (t i.succ : ℝ) - (t i.castSucc : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_succ (i := i))))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((t i.succ : ℝ) - (t i.castSucc : ℝ)) + 1)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : 1 < (2 * (n : ℝ)) * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) := by
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
      have hNlt : 1 / ((t i.succ : ℝ) - (t i.castSucc : ℝ)) < (n : ℝ) := by linarith
      have := (div_lt_iff₀ hdt).mp hNlt
      linarith
    have h1 : (k n i.castSucc : ℝ) ≤ (2 * (n : ℝ)) * (t i.castSucc : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) (t i.castSucc).property.left)
    have h2 : (2 * (n : ℝ)) * (t i.succ : ℝ) < (k n i.succ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlt_real : (k n i.castSucc : ℝ) < (k n i.succ : ℝ) := by linarith
    exact_mod_cast hlt_real
  choose N_ord_f hN_ord_f using hord_each
  let N_ord : ℕ := max 2 (Finset.univ.sup N_ord_f)
  have hk_strict : ∀ n ≥ N_ord, StrictMono (k n) := fun n hn ↦
    Fin.strictMono_iff_lt_succ.mpr fun i ↦
      hN_ord_f i n ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_right _ _) hn))
  have hk_le_2n : ∀ n, k n (Fin.last m) ≤ 2 * n := fun n ↦ by
    rw [← Nat.cast_le (α := ℝ)]
    calc (k n (Fin.last m) : ℝ)
        ≤ (2 * (n : ℝ)) * (t (Fin.last m) : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity) (t (Fin.last m)).property.left)
      _ ≤ (2 * (n : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (t (Fin.last m)).property.right (by positivity)
      _ = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  -- Set uniform upper bound `B ≥ 1` for all `m + 2` limit factors on `[δ, M]`
  set B_ent0 : ℝ := 4 * M / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) + 1
  set B_ent1 : ℝ := 4 * M / Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) + 1
  set B_tr : ℝ := ∑ i : Fin m, (1 / Real.sqrt (2 * Real.pi *
      ((t i.succ : ℝ) - (t i.castSucc : ℝ))) + 1)
  set B : ℝ := max 1 (max B_ent0 (max B_ent1 B_tr)) + 1
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ max 1 (max B_ent0 (max B_ent1 B_tr)) := le_max_left _ _
    linarith
  have hB0 : 0 < B := by linarith
  set D_lim : ℝ := 8 / Real.sqrt (2 * Real.pi)
  have hD_pos : 0 < D_lim := by positivity
  set η : ℝ := min 1 (ε * D_lim / (4 * ((m + 2 : ℕ) : ℝ) * B ^ (m + 2)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  -- Local CLT thresholds for entry, transitions, exit, and Catalan denominator
  obtain ⟨N_ent0, hN_ent0⟩ := uniform_entry_local_clt ht0 (fun n ↦ k n 0) (hk_tend 0)
    hδ hδM hη_pos
  have hL_end_tend : Tendsto (fun n : ℕ ↦ ((2 * n - k n (Fin.last m) : ℕ) : ℝ) / (2 * (n : ℝ)))
      atTop (𝓝 (1 - (t (Fin.last m) : ℝ))) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub (hk_tend (Fin.last m))
    refine hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    dsimp only
    rw [Nat.cast_sub (hk_le_2n n), sub_div, Nat.cast_mul, Nat.cast_ofNat, div_self hn_pos.ne']
  obtain ⟨N_ent1, hN_ent1⟩ := uniform_entry_local_clt (sub_pos.mpr ht1)
    (fun n ↦ 2 * n - k n (Fin.last m)) hL_end_tend hδ hδM hη_pos
  have htr_each : ∀ i : Fin m, ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ℕ,
      ((((k n i.succ - k n i.castSucc : ℕ) : ℤ) + (b : ℤ) - (a : ℤ)) % 2 = 0) →
      δ ≤ (a : ℝ) / Real.sqrt (2 * (n : ℝ)) → (a : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M →
      δ ≤ (b : ℝ) / Real.sqrt (2 * (n : ℝ)) → (b : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ M →
      |(Real.sqrt (2 * (n : ℝ)) / 2) *
          (((nonnegWalks (k n i.succ - k n i.castSucc) a b).card : ℝ) /
            2 ^ (k n i.succ - k n i.castSucc)) -
          killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            ((a : ℝ) / Real.sqrt (2 * (n : ℝ))) ((b : ℝ) / Real.sqrt (2 * (n : ℝ)))| ≤ η := by
    intro i
    have hdt : 0 < (t i.succ : ℝ) - (t i.castSucc : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_succ (i := i))))
    have hL_tr : Tendsto (fun n : ℕ ↦ ((k n i.succ - k n i.castSucc : ℕ) : ℝ) / (2 * (n : ℝ)))
        atTop (𝓝 ((t i.succ : ℝ) - (t i.castSucc : ℝ))) := by
      refine ((hk_tend i.succ).sub (hk_tend i.castSucc)).congr'
        (Filter.eventually_atTop.mpr ⟨N_ord, fun n hn ↦ ?_⟩)
      have hle : k n i.castSucc ≤ k n i.succ := (hk_strict n hn (Fin.castSucc_lt_succ (i := i))).le
      dsimp only
      rw [Nat.cast_sub hle, sub_div]
    exact uniform_transition_local_clt hdt (fun n ↦ k n i.succ - k n i.castSucc) hL_tr
      hδ hδM hη_pos
  choose N_tr_f hN_tr_f using htr_each
  let N_tr : ℕ := Finset.univ.sup N_tr_f
  have hD_tend : Tendsto (fun n : ℕ ↦
      2 * ((2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) * ((catalan n : ℝ) / 2 ^ (2 * n))))
      atTop (𝓝 D_lim) := by
    have h := tendsto_catalan_scaled.const_mul (2 : ℝ)
    have hval : 2 * (4 / Real.sqrt (2 * Real.pi)) = D_lim := by dsimp [D_lim]; ring
    rwa [hval] at h
  obtain ⟨N_cat, hN_cat⟩ := Metric.tendsto_atTop.mp hD_tend
    (min (D_lim / 2) (ε * D_lim ^ 2 / (4 * B ^ (m + 2)))) (lt_min (by positivity) (by positivity))
  let N₀ : ℕ := max (max N_ord N_cat) (max (max N_ent0 N_ent1) N_tr)
  refine ⟨N₀, fun n hn a hpar ha_lo ha_hi ↦ ?_⟩
  have hn_ord : N_ord ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : 2 ≤ n := le_trans (le_max_left _ _) hn_ord
    exact_mod_cast (by omega : 0 < 2 * n)
  have hsqrt2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_pos
  set x : Fin (m + 1) → ℝ := fun i ↦ (a i : ℝ) / Real.sqrt (2 * (n : ℝ))
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le hδ (ha_lo i)
  -- Express numerator and denominator as products of `m + 2` factors
  let F : Fin (m + 2) → ℝ := Fin.cons
    ((2 * (n : ℝ)) * (((nonnegWalks (k n 0) 0 (a 0)).card : ℝ) / 2 ^ (k n 0)))
    (Fin.snoc
      (fun i : Fin m ↦ (Real.sqrt (2 * (n : ℝ)) / 2) *
        (((nonnegWalks (k n i.succ - k n i.castSucc) (a i.castSucc) (a i.succ)).card : ℝ) /
          2 ^ (k n i.succ - k n i.castSucc)))
      ((2 * (n : ℝ)) * (((nonnegWalks (2 * n - k n (Fin.last m)) (a (Fin.last m)) 0).card : ℝ) /
        2 ^ (2 * n - k n (Fin.last m)))))
  let G : Fin (m + 2) → ℝ := Fin.cons
    (4 * excursionEntryDensity (t 0 : ℝ) (x 0))
    (Fin.snoc
      (fun i : Fin m ↦ killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
        (x i.castSucc) (x i.succ))
      (4 * excursionEntryDensity (1 - (t (Fin.last m) : ℝ)) (x (Fin.last m))))
  set D_cat : ℝ := 2 * ((2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) *
      ((catalan n : ℝ) / 2 ^ (2 * n)))
  have hD_dist := hN_cat n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  rw [Real.dist_eq] at hD_dist
  have hD_lo : D_lim / 2 < D_cat := by
    have h1 := lt_of_lt_of_le hD_dist (min_le_left _ _)
    linarith [(abs_lt.mp h1).left]
  have hD_cat_pos : 0 < D_cat := by linarith
  -- Exact algebraic identity: `dyckFddMass / (2 / √(2 n))^(m+1) = (∏ F) / D_cat`
  have hlhs_eq : dyckFddMass n t a / (2 / Real.sqrt (2 * (n : ℝ))) ^ (m + 1) =
      (∏ j : Fin (m + 2), F j) / D_cat := by
    have hprodF : ∏ j : Fin (m + 2), F j =
        ((2 * (n : ℝ)) * (((nonnegWalks (k n 0) 0 (a 0)).card : ℝ) / 2 ^ (k n 0))) *
        ((∏ i : Fin m, (Real.sqrt (2 * (n : ℝ)) / 2) *
          (((nonnegWalks (k n i.succ - k n i.castSucc) (a i.castSucc) (a i.succ)).card : ℝ) /
            2 ^ (k n i.succ - k n i.castSucc))) *
          ((2 * (n : ℝ)) * (((nonnegWalks (2 * n - k n (Fin.last m)) (a (Fin.last m)) 0).card : ℝ) /
            2 ^ (2 * n - k n (Fin.last m))))) := by
      rw [Fin.prod_univ_succ]
      simp only [F, Fin.cons_zero, Fin.cons_succ]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hpow2 : (2 : ℝ) ^ (k n 0) *
        (∏ i : Fin m, (2 : ℝ) ^ (k n i.succ - k n i.castSucc)) *
        (2 : ℝ) ^ (2 * n - k n (Fin.last m)) = (2 : ℝ) ^ (2 * n) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add,
        sum_sub_succ_eq_last_sub_zero (k n) (hk_strict n hn_ord).monotone]
      have h0 : k n 0 ≤ k n (Fin.last m) := (hk_strict n hn_ord).monotone (Fin.zero_le _)
      have h1 : k n (Fin.last m) ≤ 2 * n := hk_le_2n n
      congr 1; omega
    have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := by
      have h := succ_mul_catalan_eq_centralBinom n
      exact_mod_cast Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
    unfold dyckFddMass
    rw [card_lukasiewiczWords_eval_eq (k n) a (hk_strict n hn_ord) (hk_le_2n n), hprodF]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_div_distrib]
    dsimp [D_cat]
    set c0 : ℝ := ((nonnegWalks (k n 0) 0 (a 0)).card : ℝ)
    set c1 : ℝ := ∏ i : Fin m,
      ((nonnegWalks (k n i.succ - k n i.castSucc) (a i.castSucc) (a i.succ)).card : ℝ)
    set c2 : ℝ := ((nonnegWalks (2 * n - k n (Fin.last m)) (a (Fin.last m)) 0).card : ℝ)
    set p0 : ℝ := (2 : ℝ) ^ (k n 0)
    set p1 : ℝ := ∏ i : Fin m, (2 : ℝ) ^ (k n i.succ - k n i.castSucc)
    set p2 : ℝ := (2 : ℝ) ^ (2 * n - k n (Fin.last m))
    set q : ℝ := Real.sqrt (2 * (n : ℝ))
    set cat : ℝ := (catalan n : ℝ)
    have hq_sq : q ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hp0 : p0 ≠ 0 := by positivity
    have hp1 : p1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    have hp2 : p2 ≠ 0 := by positivity
    have h2n_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hscale :
        ((2 * (n : ℝ)) * ((q / 2) ^ m * (2 * (n : ℝ)))) / (2 * ((2 * (n : ℝ)) * q)) =
          1 / (2 / q) ^ (m + 1) := by
      rw [← hq_sq, div_pow, div_pow, pow_succ (2 : ℝ) m, pow_succ q m]
      field_simp [hsqrt2n_pos.ne']
    have hpow2' : p0 * p1 * p2 = (2 : ℝ) ^ (2 * n) := hpow2
    rw [← hpow2', ← hq_sq] at *
    have hdiv_ne : (2 / q) ^ (m + 1) ≠ 0 := by positivity
    calc c0 * c1 * c2 / cat / (2 / q) ^ (m + 1)
        = (c0 * c1 * c2 / (p0 * p1 * p2)) * ((1 / (2 / q) ^ (m + 1)) / (cat / (p0 * p1 * p2))) := by
          field_simp [hcat_pos.ne', hdiv_ne, hp0, hp1, hp2]
      _ = (c0 * c1 * c2 / (p0 * p1 * p2)) *
            (((q ^ 2 * ((q / 2) ^ m * q ^ 2)) / (2 * (q ^ 2 * q))) / (cat / (p0 * p1 * p2))) := by
          rw [hscale]
      _ = q ^ 2 * (c0 / p0) * ((q / 2) ^ m * (c1 / p1) * (q ^ 2 * (c2 / p2))) /
            (2 * (q ^ 2 * q * (cat / (p0 * p1 * p2)))) := by
          field_simp [hcat_pos.ne', hp0, hp1, hp2, hsqrt2n_pos.ne']
  -- Exact identity for `excursionDensity t x = (∏ G) / D_lim`
  have hrhs_eq : excursionDensity t x = (∏ j : Fin (m + 2), G j) / D_lim := by
    rw [excursionDensity_of_pos t hx_pos]
    have hprodG : ∏ j : Fin (m + 2), G j =
        (4 * excursionEntryDensity (t 0 : ℝ) (x 0)) *
        ((∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (x i.castSucc) (x i.succ)) *
          (4 * excursionEntryDensity (1 - (t (Fin.last m) : ℝ)) (x (Fin.last m)))) := by
      rw [Fin.prod_univ_succ]
      simp only [G, Fin.cons_zero, Fin.cons_succ]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprodG]
    dsimp [D_lim]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
    ring
  -- Factorwise closeness `|F j - G j| ≤ η` and upper bounds `|G j| ≤ B - 1`, `|F j| ≤ B`
  have hFG : ∀ j : Fin (m + 2), |F j - G j| ≤ η := by
    refine Fin.cases ?_ (fun j ↦ ?_)
    · simpa [F, G, x] using hN_ent0 n
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn))
        (a 0) (hpar 0) (ha_lo 0) (ha_hi 0)
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [F, G, Fin.cons_succ, Fin.snoc_last, card_nonnegWalks_zero_right]
        have hpar_end : (2 * n - k n (Fin.last m) + a (Fin.last m)) % 2 = 0 := by
          have h1 := hpar (Fin.last m); have h2 := hk_le_2n n; dsimp only [k] at h1 h2 ⊢; omega
        simpa [x] using hN_ent1 n
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
            (le_trans (le_max_right _ _) hn))
          (a (Fin.last m)) hpar_end (ha_lo (Fin.last m)) (ha_hi (Fin.last m))
      · simp only [F, G, Fin.cons_succ, Fin.snoc_castSucc]
        have hpar_tr : ((((k n i.succ - k n i.castSucc : ℕ) : ℤ) +
            (a i.succ : ℤ) - (a i.castSucc : ℤ)) % 2 = 0) := by
          have h1 := hpar i.castSucc
          have h2 := hpar i.succ
          have hle := (hk_strict n hn_ord (Fin.castSucc_lt_succ (i := i))).le
          dsimp only [k] at h1 h2 hle ⊢
          omega
        simpa [x] using hN_tr_f i n
          ((Finset.le_sup (Finset.mem_univ i)).trans
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
          (a i.castSucc) (a i.succ) hpar_tr (ha_lo i.castSucc) (ha_hi i.castSucc)
          (ha_lo i.succ) (ha_hi i.succ)
  have hG_bd : ∀ j : Fin (m + 2), |G j| ≤ B - 1 := by
    refine Fin.cases ?_ (fun j ↦ ?_)
    · simp only [G, Fin.cons_zero]
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (excursionEntryDensity_nonneg (hx_pos 0).le)),
        excursionEntryDensity_def]
      have hexp : Real.exp (-(x 0) ^ 2 / (2 * (t 0 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have h1 : 4 * (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) *
            Real.exp (-(x 0) ^ 2 / (2 * (t 0 : ℝ)))) ≤ B_ent0 := by
        dsimp [B_ent0]
        have h2 : 4 * (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3)) ≤
            4 * M / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith [ha_hi 0]) (Real.sqrt_nonneg _)
        have h3 : 4 * (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) *
              Real.exp (-(x 0) ^ 2 / (2 * (t 0 : ℝ)))) ≤
            4 * (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3)) := by
          have := mul_le_mul_of_nonneg_left hexp
            (show 0 ≤ x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) by positivity)
          linarith
        linarith
      have hB_le : B_ent0 ≤ B - 1 := by
        dsimp [B]
        linarith [le_trans (le_max_left B_ent0 (max B_ent1 B_tr))
          (le_max_right (1 : ℝ) (max B_ent0 (max B_ent1 B_tr)))]
      exact h1.trans hB_le
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [G, Fin.cons_succ, Fin.snoc_last]
        have h1mt : 0 < 1 - (t (Fin.last m) : ℝ) := sub_pos.mpr ht1
        rw [abs_of_nonneg (mul_nonneg (by norm_num)
          (excursionEntryDensity_nonneg (hx_pos (Fin.last m)).le)), excursionEntryDensity_def]
        have hexp : Real.exp (-(x (Fin.last m)) ^ 2 / (2 * (1 - (t (Fin.last m) : ℝ)))) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have h1 : 4 * (x (Fin.last m) / Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) *
              Real.exp (-(x (Fin.last m)) ^ 2 / (2 * (1 - (t (Fin.last m) : ℝ))))) ≤ B_ent1 := by
          dsimp [B_ent1]
          have h2 : 4 * (x (Fin.last m) /
                Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3)) ≤
              4 * M / Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (by linarith [ha_hi (Fin.last m)]) (Real.sqrt_nonneg _)
          have h3 : 4 * (x (Fin.last m) /
                Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) *
                Real.exp (-(x (Fin.last m)) ^ 2 / (2 * (1 - (t (Fin.last m) : ℝ))))) ≤
              4 * (x (Fin.last m) /
                Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3)) := by
            have := mul_le_mul_of_nonneg_left hexp
              (show 0 ≤ x (Fin.last m) /
                Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) by positivity)
            linarith
          linarith
        have hB_le : B_ent1 ≤ B - 1 := by
          dsimp [B]
          linarith [le_trans (le_max_left B_ent1 B_tr) (le_trans (le_max_right B_ent0 _)
            (le_max_right 1 _))]
        exact h1.trans hB_le
      · simp only [G, Fin.cons_succ, Fin.snoc_castSucc]
        have hdt : 0 < (t i.succ : ℝ) - (t i.castSucc : ℝ) :=
          sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_succ (i := i))))
        rw [abs_of_nonneg (killedHeatKernel_nonneg hdt (hx_pos i.castSucc).le (hx_pos i.succ).le),
          killedHeatKernel_def]
        have hle_hk : heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (x i.succ - x i.castSucc) -
            heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (x i.succ + x i.castSucc) ≤
            1 / Real.sqrt (2 * Real.pi * ((t i.succ : ℝ) - (t i.castSucc : ℝ))) := by
          have h2nn := heatKernel_nonneg ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            (x i.succ + x i.castSucc)
          have h1le : heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (x i.succ - x i.castSucc) ≤
              1 / Real.sqrt (2 * Real.pi * ((t i.succ : ℝ) - (t i.castSucc : ℝ))) := by
            rw [heatKernel_def, one_div]
            exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
              (Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          linarith
        have hsum_le : 1 / Real.sqrt (2 * Real.pi * ((t i.succ : ℝ) - (t i.castSucc : ℝ))) + 1 ≤
            B_tr :=
          Finset.single_le_sum (f := fun j : Fin m ↦ 1 / Real.sqrt (2 * Real.pi *
              ((t j.succ : ℝ) - (t j.castSucc : ℝ))) + 1)
            (fun j _ ↦ by positivity) (Finset.mem_univ i)
        have hB_le : B_tr ≤ B - 1 := by
          dsimp [B]
          linarith [le_trans (le_max_right B_ent1 B_tr) (le_trans (le_max_right B_ent0 _)
            (le_max_right 1 _))]
        linarith
  have hF_bd : ∀ j : Fin (m + 2), |F j| ≤ B := fun j ↦ by
    have h1 : |F j| ≤ |G j| + |F j - G j| := by
      have := abs_add_le (G j) (F j - G j); simpa using this
    have hη1 : η ≤ 1 := min_le_left _ _
    linarith [h1, hG_bd j, hFG j, hη1]
  have hprod_diff : |∏ j : Fin (m + 2), F j - ∏ j : Fin (m + 2), G j| ≤
      ((m + 2 : ℕ) : ℝ) * B ^ (m + 2) * η := by
    have h := abs_prod_sub_prod_le (Finset.univ : Finset (Fin (m + 2))) F G hB1 hη_pos.le
      (fun j _ ↦ hF_bd j) (fun j _ ↦ by linarith [hG_bd j]) (fun j _ ↦ hFG j)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hprodG_bd : |∏ j : Fin (m + 2), G j| ≤ B ^ (m + 2) := by
    rw [Finset.abs_prod]
    have hnn_prod : ∀ s : Finset (Fin (m + 2)), ∏ j ∈ s, |G j| ≤ B ^ s.card := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
        exact mul_le_mul (by linarith [hG_bd j]) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          hB0.le
    simpa [Finset.card_univ, Fintype.card_fin] using hnn_prod Finset.univ
  rw [hlhs_eq, hrhs_eq]
  have hdiv_sub : (∏ j : Fin (m + 2), F j) / D_cat - (∏ j : Fin (m + 2), G j) / D_lim =
      (∏ j : Fin (m + 2), F j - ∏ j : Fin (m + 2), G j) / D_cat +
      (∏ j : Fin (m + 2), G j) * (D_lim - D_cat) / (D_cat * D_lim) := by
    field_simp [hD_cat_pos.ne', hD_pos.ne']; ring
  rw [hdiv_sub]
  refine (abs_add_le _ _).trans ?_
  have hterm1 : |(∏ j : Fin (m + 2), F j - ∏ j : Fin (m + 2), G j) / D_cat| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hD_cat_pos]
    have hη_le : η ≤ ε * D_lim / (4 * ((m + 2 : ℕ) : ℝ) * B ^ (m + 2)) := min_le_right _ _
    calc |∏ j : Fin (m + 2), F j - ∏ j : Fin (m + 2), G j| / D_cat
        ≤ (((m + 2 : ℕ) : ℝ) * B ^ (m + 2) * η) / (D_lim / 2) :=
          (div_le_div_of_nonneg_right hprod_diff hD_cat_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lo.le)
      _ ≤ (((m + 2 : ℕ) : ℝ) * B ^ (m + 2) *
            (ε * D_lim / (4 * ((m + 2 : ℕ) : ℝ) * B ^ (m + 2)))) / (D_lim / 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hη_le (by positivity)) (by positivity)
      _ = ε / 2 := by
          field_simp [hD_pos.ne', (show ((m + 2 : ℕ) : ℝ) ≠ 0 by positivity),
            (show B ^ (m + 2) ≠ 0 by positivity)]
          ring
  have hterm2 : |(∏ j : Fin (m + 2), G j) * (D_lim - D_cat) / (D_cat * D_lim)| ≤ ε / 2 := by
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hD_cat_pos hD_pos)]
    have hdist2 := lt_of_lt_of_le hD_dist (min_le_right _ _)
    have hden_ge : D_lim ^ 2 / 2 ≤ D_cat * D_lim := by nlinarith only [hD_lo, hD_pos]
    calc |∏ j : Fin (m + 2), G j| * |D_cat - D_lim| / (D_cat * D_lim)
        ≤ (B ^ (m + 2) * (ε * D_lim ^ 2 / (4 * B ^ (m + 2)))) / (D_lim ^ 2 / 2) :=
          (div_le_div_of_nonneg_right
            (mul_le_mul hprodG_bd hdist2.le (abs_nonneg _) (by positivity))
            (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = ε / 2 := by
          field_simp [hD_pos.ne', (show B ^ (m + 2) ≠ 0 by positivity)]
          ring
  linarith only [hterm1, hterm2]

end PaperLib.BrownianExcursion

end
