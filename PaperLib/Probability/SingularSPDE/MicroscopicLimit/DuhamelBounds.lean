module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.KernelMoment

/-!
# Uniform-in-`N` Rescaled Discrete Heat Kernel Moments and Difference Bounds

Formalizes higher even spatial moments for the rescaled discrete heat kernel, exponentially
weighted $\ell^1(\mathbb{Z})$ and $\ell^2(\mathbb{Z})$ bounds, spatial and temporal kernel
difference estimates, weighted discrete and integral Hölder inequalities, and elementary
time-integral bounds supporting Duhamel estimates.

## Main results

- `tsum_discreteHeatKernel_pow_rescaled_le`: uniform-in-`N` even spatial moment bound.
- `tsum_discreteHeatKernel_pow_rescaled_small_le`: small-time (`N² r ≤ 1`) even spatial moment
  bound.
- `tsum_discreteHeatKernel_pow_eight_mul_exp_le`: exponentially weighted 8th spatial moment bound.
- `tsum_weighted_exp_of_sup_and_higher_exp`: weighted $\ell^1$ bound via finite-box splitting.
- `finset_sum_pow_le_of_weighted`, `integral_sum_pow_le_of_weighted`: weighted Hölder inequalities.
- `tsum_sq_discreteHeatKernel_sub_space_rescaled_le`,
  `tsum_sq_discreteHeatKernel_sub_time_rescaled_le`, `tsum_sq_discreteHeatKernel_rescaled_le`:
  rescaled supremum and exponentially weighted $\ell^2$ kernel and difference bounds.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section RescaledKernelMomentsAndDiffs

/-- Elementary even-power hyperbolic bound `u ^ (2 * k) / (2 * k)! ≤ cosh u - 1` for `k ≥ 1`. -/
lemma pow_two_mul_div_factorial_le_cosh_sub_one {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤ Real.cosh u - 1 := by
  have h1 : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have h2 : HasSum (fun n : ℕ ↦ (-u) ^ n / (n.factorial : ℝ)) (Real.exp (-u)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-u)
  have hsum : HasSum (fun n : ℕ ↦ (u ^ n + (-u) ^ n) / ((n.factorial : ℕ) : ℝ))
      (Real.exp u + Real.exp (-u)) := by
    convert h1.add h2 using 1
    ext n; ring
  have hnn : ∀ n : ℕ, 0 ≤ (u ^ n + (-u) ^ n) / ((n.factorial : ℕ) : ℝ) := fun n ↦ by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hu : (-u) ^ (m + m) = u ^ (m + m) := by
        rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
      have hsq : u ^ (m + m) = (u ^ m) ^ 2 := by rw [← two_mul, pow_mul']
      rw [hu, hsq]; positivity
    · have hu : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
        rw [pow_succ, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [hu, add_neg_cancel]
  have hne : (0 : ℕ) ≠ 2 * k := by omega
  have hpair := hsum.summable.sum_le_tsum ({0, 2 * k} : Finset ℕ) (fun n _ ↦ hnn n)
  rw [hsum.tsum_eq, Finset.sum_pair hne] at hpair
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hpair
  have hneg2k : (-u) ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [hneg2k, show (u ^ (2 * k) + u ^ (2 * k)) / ((Nat.factorial (2 * k) : ℕ) : ℝ) =
    2 * (u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) by ring] at hpair
  rw [Real.cosh_eq]
  linarith

/-- Uniform-in-`N` even spatial moment bound for the rescaled discrete heat kernel:
for `k ≥ 1`, `r ≥ 0`, `N ≥ 1`,
`∑' w, p_{N^2 r}(w) * (|w| / N)^(2 k) ≤ 2 * (2 k)! * exp(α cosh(1) / 2) * (r + N⁻²) ^ k`. -/
lemma tsum_discreteHeatKernel_pow_rescaled_le {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        (|(w : ℝ)| / (N : ℝ)) ^ (2 * k)) ∧
      (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          (|(w : ℝ)| / (N : ℝ)) ^ (2 * k)) ≤
        2 * ((Nat.factorial (2 * k) : ℕ) : ℝ) *
          Real.exp (α * Real.cosh 1 / 2) * (r + ((N : ℝ) ^ 2)⁻¹) ^ k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ : 0 ≤ (N : ℝ) ^ 2 * r := mul_nonneg (sq_nonneg _) hr
  let D : ℝ := r + ((N : ℝ) ^ 2)⁻¹
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let θ : ℝ := ((N : ℝ) * √D)⁻¹
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hND_ge1 : 1 ≤ (N : ℝ) * √D := by
    have h1 : ((N : ℝ) ^ 2)⁻¹ ≤ D := le_add_of_nonneg_left hr
    have h2 : (N : ℝ)⁻¹ ≤ √D := by
      calc (N : ℝ)⁻¹ = √(((N : ℝ) ^ 2)⁻¹) := by
            rw [Real.sqrt_inv, Real.sqrt_sq hN_pos.le]
        _ ≤ √D := Real.sqrt_le_sqrt h1
    calc (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
      _ ≤ (N : ℝ) * √D := mul_le_mul_of_nonneg_left h2 hN_pos.le
  have hθ_le1 : θ ≤ 1 := inv_le_one_of_one_le₀ hND_ge1
  have hpt : ∀ w : ℤ,
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * (|(w : ℝ)| / (N : ℝ)) ^ (2 * k) ≤
        ((Nat.factorial (2 * k) : ℕ) : ℝ) * D ^ k *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (θ * (w : ℝ)) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
              Real.exp (-θ * (w : ℝ))) := fun w ↦ by
    have hpow := pow_two_mul_div_factorial_le_cosh_sub_one hk (θ * (w : ℝ))
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * k)
    have hw_cosh : (θ * (w : ℝ)) ^ (2 * k) ≤
        ((Nat.factorial (2 * k) : ℕ) : ℝ) * Real.cosh (θ * (w : ℝ)) := by
      have h1 : (θ * (w : ℝ)) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
          Real.cosh (θ * (w : ℝ)) := by linarith
      exact (div_le_iff₀ hfac_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hD_pow : (|(w : ℝ)| / (N : ℝ)) ^ (2 * k) =
        D ^ k * (θ * (w : ℝ)) ^ (2 * k) := by
      rw [div_pow, mul_pow]
      have hpow_abs : |(w : ℝ)| ^ (2 * k) = (w : ℝ) ^ (2 * k) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      rw [hpow_abs]
      dsimp only [θ]
      rw [inv_pow, mul_pow, pow_mul (√D) 2 k, Real.sq_sqrt hD_pos.le]
      field_simp [hN_pos.ne', hD_pos.ne']
    rw [hD_pow]
    have hcosh_exp : Real.cosh (θ * (w : ℝ)) ≤
        Real.exp (θ * (w : ℝ)) + Real.exp (-θ * (w : ℝ)) := by
      rw [Real.cosh_eq, show -(θ * (w : ℝ)) = -θ * (w : ℝ) by ring]
      linarith [Real.exp_pos (θ * (w : ℝ)), Real.exp_pos (-θ * (w : ℝ))]
    have hp_nn := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) w
    have hle1 : (θ * (w : ℝ)) ^ (2 * k) ≤ ((Nat.factorial (2 * k) : ℕ) : ℝ) *
        (Real.exp (θ * (w : ℝ)) + Real.exp (-θ * (w : ℝ))) :=
      hw_cosh.trans (mul_le_mul_of_nonneg_left hcosh_exp hfac_pos.le)
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          (D ^ k * (θ * (w : ℝ)) ^ (2 * k))
        ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
            (D ^ k * (((Nat.factorial (2 * k) : ℕ) : ℝ) *
              (Real.exp (θ * (w : ℝ)) + Real.exp (-θ * (w : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hD_pos.le k)) hp_nn
      _ = ((Nat.factorial (2 * k) : ℕ) : ℝ) * D ^ k *
            (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (θ * (w : ℝ)) +
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
                Real.exp (-θ * (w : ℝ))) := by ring
  have hs1 := DiscreteHeat.summable_discreteHeatKernel_mul_exp α ((N : ℝ) ^ 2 * r) θ
  have hs2 := DiscreteHeat.summable_discreteHeatKernel_mul_exp α ((N : ℝ) ^ 2 * r) (-θ)
  have hsum_rhs : Summable (fun w : ℤ ↦ ((Nat.factorial (2 * k) : ℕ) : ℝ) * D ^ k *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (θ * (w : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (-θ * (w : ℝ)))) := (hs1.add hs2).mul_left _
  have hsum_lhs : Summable (fun w : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        (|(w : ℝ)| / (N : ℝ)) ^ (2 * k)) :=
    Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      (pow_nonneg (div_nonneg (abs_nonneg _) hN_pos.le) _)) hpt hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  have htsum := hsum_lhs.tsum_le_tsum hpt hsum_rhs
  rw [tsum_mul_left, hs1.tsum_add hs2,
    DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ θ,
    DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ (-θ), Real.cosh_neg] at htsum
  have hcosh_le : Real.cosh θ - 1 ≤ θ ^ 2 / 2 * Real.cosh 1 := by
    have h1 := cosh_sub_one_le θ
    have h2 : Real.cosh θ ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos hθ_pos, abs_of_pos one_pos]; exact hθ_le1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hexp_le : Real.exp (α * (Real.cosh θ - 1) * ((N : ℝ) ^ 2 * r)) ≤
      Real.exp (α * Real.cosh 1 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hθ2_eq : θ ^ 2 * (N : ℝ) ^ 2 = D⁻¹ := by
      dsimp only [θ]; rw [inv_pow, mul_pow, Real.sq_sqrt hD_pos.le]
      field_simp [hN_pos.ne', hD_pos.ne']
    have hrD : r * D⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hD_pos).mpr (le_add_of_nonneg_right (by positivity))
    calc α * (Real.cosh θ - 1) * ((N : ℝ) ^ 2 * r)
        ≤ α * (θ ^ 2 / 2 * Real.cosh 1) * ((N : ℝ) ^ 2 * r) := by gcongr
      _ = (α * Real.cosh 1 / 2) * (θ ^ 2 * (N : ℝ) ^ 2 * r) := by ring
      _ = (α * Real.cosh 1 / 2) * (r * D⁻¹) := by rw [hθ2_eq]; ring
      _ ≤ (α * Real.cosh 1 / 2) * 1 := mul_le_mul_of_nonneg_left hrD (by positivity)
      _ = α * Real.cosh 1 / 2 := mul_one _
  refine htsum.trans ?_
  have hrew : ((Nat.factorial (2 * k) : ℕ) : ℝ) * D ^ k *
      (Real.exp (α * (Real.cosh θ - 1) * ((N : ℝ) ^ 2 * r)) +
        Real.exp (α * (Real.cosh θ - 1) * ((N : ℝ) ^ 2 * r))) =
      2 * ((Nat.factorial (2 * k) : ℕ) : ℝ) * D ^ k *
        Real.exp (α * (Real.cosh θ - 1) * ((N : ℝ) ^ 2 * r)) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)

/-- Small-time (`N² r ≤ 1`) even spatial moment bound for the rescaled discrete heat kernel:
`∑' w, p_{N² r}(w) (|w|/N)^(2k) ≤ (2k)! * α * cosh(1) * exp(α cosh(1)) * r * N^(-(2k-2))`. -/
lemma tsum_discreteHeatKernel_pow_rescaled_small_le {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    {N : ℕ} (hN : 1 ≤ N) (hτ_le : (N : ℝ) ^ 2 * r ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        (|(w : ℝ)| / (N : ℝ)) ^ (2 * k)) ≤
      ((Nat.factorial (2 * k) : ℕ) : ℝ) * α * Real.cosh 1 *
        Real.exp (α * Real.cosh 1) * r * ((N : ℝ) ^ (2 * k - 2))⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ : 0 ≤ (N : ℝ) ^ 2 * r := mul_nonneg (sq_nonneg _) hr
  have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * k)
  have hpt : ∀ w : ℤ,
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * (|(w : ℝ)| / (N : ℝ)) ^ (2 * k) ≤
        ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
          ((DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (w : ℝ) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (-(w : ℝ))) / 2 -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w) := fun w ↦ by
    have hpow := pow_two_mul_div_factorial_le_cosh_sub_one hk (w : ℝ)
    have hpow_abs : |(w : ℝ)| ^ (2 * k) = (w : ℝ) ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    have hcosh : (|(w : ℝ)| / (N : ℝ)) ^ (2 * k) ≤
        ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
          ((Real.exp (w : ℝ) + Real.exp (-(w : ℝ))) / 2 - 1) := by
      rw [div_pow, hpow_abs, ← Real.cosh_eq]
      have h1 : (w : ℝ) ^ (2 * k) ≤ ((Nat.factorial (2 * k) : ℕ) : ℝ) * (Real.cosh w - 1) := by
        exact (div_le_iff₀ hfac_pos).mp hpow |>.trans_eq (mul_comm _ _)
      calc (w : ℝ) ^ (2 * k) / (N : ℝ) ^ (2 * k)
          = ((N : ℝ) ^ (2 * k))⁻¹ * (w : ℝ) ^ (2 * k) := by rw [div_eq_inv_mul]
        _ ≤ ((N : ℝ) ^ (2 * k))⁻¹ *
              (((Nat.factorial (2 * k) : ℕ) : ℝ) * (Real.cosh w - 1)) := by gcongr
        _ = _ := by ring
    have hp_nn := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) w
    refine (mul_le_mul_of_nonneg_left hcosh hp_nn).trans_eq ?_
    ring
  have hs1 := DiscreteHeat.summable_discreteHeatKernel_mul_exp α ((N : ℝ) ^ 2 * r) 1
  have hs2 := DiscreteHeat.summable_discreteHeatKernel_mul_exp α ((N : ℝ) ^ 2 * r) (-1)
  have hs0 := DiscreteHeat.summable_discreteHeatKernel α ((N : ℝ) ^ 2 * r)
  have hs1' : Summable (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (w : ℝ)) := hs1.congr fun w ↦ by rw [one_mul]
  have hs2' : Summable (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (-(w : ℝ))) := hs2.congr fun w ↦ by rw [neg_one_mul]
  have hsum_rhs : Summable (fun w : ℤ ↦
      ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
        ((DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (w : ℝ) +
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (-(w : ℝ))) / 2 -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w)) :=
    (((hs1'.add hs2').div_const 2).sub hs0).mul_left _
  have hsum_lhs := (tsum_discreteHeatKernel_pow_rescaled_le hα hr hN hk).1
  have htsum := hsum_lhs.tsum_le_tsum hpt hsum_rhs
  have hts1 : (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (w : ℝ)) = Real.exp (α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r)) := by
    have heq : (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (w : ℝ)) = fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp ((1 : ℝ) * (w : ℝ)) := by ext w; rw [one_mul]
    rw [heq]; exact DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ 1
  have hts2 : (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (-(w : ℝ))) = Real.exp (α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r)) := by
    have heq : (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (-(w : ℝ))) = fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp ((-1 : ℝ) * (w : ℝ)) := by ext w; rw [neg_one_mul]
    rw [heq, DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ (-1), Real.cosh_neg]
  have hts0 := DiscreteHeat.tsum_discreteHeatKernel hα hτ
  have hrhs_eq : (∑' w : ℤ, ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
      ((DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (w : ℝ) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w * Real.exp (-(w : ℝ))) / 2 -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w)) =
      ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
        (Real.exp (α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r)) - 1) := by
    rw [tsum_mul_left, ((hs1'.add hs2').div_const 2).tsum_sub hs0, tsum_div_const,
      hs1'.tsum_add hs2', hts1, hts2, hts0]
    ring
  rw [hrhs_eq] at htsum
  have hexp_diff : Real.exp (α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r)) - 1 ≤
      Real.exp (α * Real.cosh 1) * (α * Real.cosh 1 * ((N : ℝ) ^ 2 * r)) := by
    let u : ℝ := α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r)
    have hu_nn : 0 ≤ u :=
      mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr (Real.one_le_cosh 1))) hτ
    have hu_le : u ≤ α * Real.cosh 1 := by
      calc u = α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r) := rfl
        _ ≤ α * Real.cosh 1 * 1 := by gcongr; linarith [Real.one_le_cosh 1]
        _ = α * Real.cosh 1 := mul_one _
    have hsub1 : Real.exp u - 1 ≤ Real.exp u * u := by
      have hle := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hle
      linarith
    calc Real.exp u - 1 ≤ Real.exp u * u := hsub1
      _ ≤ Real.exp (α * Real.cosh 1) * (α * Real.cosh 1 * ((N : ℝ) ^ 2 * r)) :=
          mul_le_mul (Real.exp_le_exp.mpr hu_le)
            (by dsimp only [u]; gcongr; linarith [Real.one_le_cosh 1])
            hu_nn (Real.exp_pos _).le
  refine htsum.trans ?_
  calc ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
        (Real.exp (α * (Real.cosh 1 - 1) * ((N : ℝ) ^ 2 * r)) - 1)
      ≤ ((Nat.factorial (2 * k) : ℕ) : ℝ) * ((N : ℝ) ^ (2 * k))⁻¹ *
          (Real.exp (α * Real.cosh 1) * (α * Real.cosh 1 * ((N : ℝ) ^ 2 * r))) := by gcongr
    _ = ((Nat.factorial (2 * k) : ℕ) : ℝ) * α * Real.cosh 1 * Real.exp (α * Real.cosh 1) * r *
          ((N : ℝ) ^ 2 * ((N : ℝ) ^ (2 * k))⁻¹) := by ring
    _ = ((Nat.factorial (2 * k) : ℕ) : ℝ) * α * Real.cosh 1 * Real.exp (α * Real.cosh 1) * r *
          ((N : ℝ) ^ (2 * k - 2))⁻¹ := by
        congr 1
        have hpow_eq : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * k - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_eq, mul_inv]
        field_simp [hN_pos.ne']

/-- Cauchy-Schwarz inequality for nonnegative `tsum`s on `ℤ`. -/
lemma summable_and_tsum_mul_le_sqrt_mul_sqrt {f g : ℤ → ℝ} (hf_nn : ∀ w, 0 ≤ f w)
    (hg_nn : ∀ w, 0 ≤ g w) (hf2 : Summable fun w : ℤ ↦ f w ^ 2)
    (hg2 : Summable fun w : ℤ ↦ g w ^ 2) :
    Summable (fun w : ℤ ↦ f w * g w) ∧
      (∑' w : ℤ, f w * g w) ≤ √(∑' w : ℤ, f w ^ 2) * √(∑' w : ℤ, g w ^ 2) := by
  let M : ℝ := √(∑' w : ℤ, f w ^ 2) * √(∑' w : ℤ, g w ^ 2)
  have hS : ∀ s : Finset ℤ, ∑ w ∈ s, f w * g w ≤ M := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
    have hf_le : ∑ w ∈ s, f w ^ 2 ≤ ∑' w : ℤ, f w ^ 2 :=
      hf2.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hg_le : ∑ w ∈ s, g w ^ 2 ≤ ∑' w : ℤ, g w ^ 2 :=
      hg2.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hmul_le : (∑ w ∈ s, f w * g w) ^ 2 ≤ (∑' w : ℤ, f w ^ 2) * ∑' w : ℤ, g w ^ 2 :=
      hcs.trans (mul_le_mul hf_le hg_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _))
    have hM2 : M ^ 2 = (∑' w : ℤ, f w ^ 2) * ∑' w : ℤ, g w ^ 2 := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    rw [← hM2] at hmul_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hmul_le
  have hsum : Summable (fun w : ℤ ↦ f w * g w) :=
    summable_of_sum_le (fun w ↦ mul_nonneg (hf_nn w) (hg_nn w)) hS
  exact ⟨hsum, hsum.tsum_le_of_sum_le hS⟩

/-- Combined Cauchy-Schwarz weighted 8th spatial moment of the rescaled discrete heat kernel
under `r ≥ c * N⁻³`: `∑' w, p_{N² r}(w) (|w|/N)^8 exp(b |w|/N) ≤ C * r^(17/6)`. -/
lemma tsum_discreteHeatKernel_pow_eight_mul_exp_le {α T b c r : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hc : 0 < c) (hr0 : 0 ≤ r) (hrT : r ≤ T) {N : ℕ} (hN : 1 ≤ N)
    (hrc : c * (N : ℝ) ^ (-(3 : ℝ)) ≤ r) :
    let C16 : ℝ := 2 * ((Nat.factorial 16 : ℕ) : ℝ) * Real.exp (α * Real.cosh 1 / 2)
    let C16s : ℝ := ((Nat.factorial 16 : ℕ) : ℝ) * α * Real.cosh 1 * Real.exp (α * Real.cosh 1)
    let Cexp : ℝ := 2 * Real.exp (α * (2 * b) ^ 2 * Real.cosh (2 * b) * T / 2)
    let Ctot : ℝ := √(max (C16 * 16 ^ 8 * (max T 1) ^ (7 / 3 : ℝ))
        (C16s * c ^ (-(14 / 3 : ℝ)))) * √Cexp
    Summable (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        (|(w : ℝ)| / (N : ℝ)) ^ 8 * Real.exp (b * |(w : ℝ)| / (N : ℝ))) ∧
      (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          (|(w : ℝ)| / (N : ℝ)) ^ 8 * Real.exp (b * |(w : ℝ)| / (N : ℝ))) ≤
        Ctot * r ^ (17 / 6 : ℝ) := by
  intro C16 C16s Cexp Ctot
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ : 0 ≤ (N : ℝ) ^ 2 * r := mul_nonneg (sq_nonneg _) hr0
  let p : ℤ → ℝ := fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w
  let f : ℤ → ℝ := fun w ↦ √(p w) * (|(w : ℝ)| / (N : ℝ)) ^ 8
  let g : ℤ → ℝ := fun w ↦ √(p w) * Real.exp (b * |(w : ℝ)| / (N : ℝ))
  have hp_nn : ∀ w, 0 ≤ p w := fun w ↦ DiscreteHeat.discreteHeatKernel_nonneg _ _ _
  have hf2_eq : (fun w ↦ f w ^ 2) = fun w ↦ p w * (|(w : ℝ)| / (N : ℝ)) ^ (2 * 8) := by
    ext w; dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hp_nn w), ← pow_mul, mul_comm 8 2]
  have hg2_eq : (fun w ↦ g w ^ 2) = fun w ↦ p w * Real.exp (2 * b * |(w : ℝ)| / (N : ℝ)) := by
    ext w; dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hp_nn w), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hf2_base := tsum_discreteHeatKernel_pow_rescaled_le hα hr0 hN (k := 8) (by norm_num)
  have hf2_sum : Summable (fun w ↦ f w ^ 2) := by rw [hf2_eq]; exact hf2_base.1
  have hg2_sum : Summable (fun w ↦ g w ^ 2) := by
    rw [hg2_eq]
    refine (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r)
      (2 * b / (N : ℝ))).congr fun w ↦ ?_
    congr 2; ring
  have hcs := summable_and_tsum_mul_le_sqrt_mul_sqrt
    (fun w ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) 8))
    (fun w ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hf2_sum hg2_sum
  have hrew : (fun w : ℤ ↦ p w * (|(w : ℝ)| / (N : ℝ)) ^ 8 * Real.exp (b * |(w : ℝ)| / (N : ℝ))) =
      fun w ↦ f w * g w := by
    ext w; dsimp only [f, g]
    calc p w * (|(w : ℝ)| / (N : ℝ)) ^ 8 * Real.exp (b * |(w : ℝ)| / (N : ℝ))
        = (√(p w) * √(p w)) * (|(w : ℝ)| / (N : ℝ)) ^ 8 * Real.exp (b * |(w : ℝ)| / (N : ℝ)) := by
          rw [Real.mul_self_sqrt (hp_nn w)]
      _ = _ := by ring
  rw [hrew]
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have hg_bd : ∑' w : ℤ, g w ^ 2 ≤ Cexp := by
    rw [hg2_eq]
    have h0 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr0
      (by positivity : 0 ≤ 2 * b) hN 0
    have h0' : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - y) *
        Real.exp (2 * b * |(y : ℝ)| / (N : ℝ))) =
        ∑' w : ℤ, p w * Real.exp (2 * b * |(w : ℝ)| / (N : ℝ)) := by
      have hrew0 : (fun y : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - y) *
            Real.exp (2 * b * |(y : ℝ)| / (N : ℝ))) =
          fun y ↦ p (-y) * Real.exp (2 * b * |((-y : ℤ) : ℝ)| / (N : ℝ)) := by
        ext y; simp [p, zero_sub, abs_neg]
      rw [hrew0]
      exact (Equiv.neg ℤ).tsum_eq fun w ↦ p w * Real.exp (2 * b * |(w : ℝ)| / (N : ℝ))
    rw [h0', show ((0 : ℤ) : ℝ) = 0 by simp, abs_zero, mul_zero, zero_div, Real.exp_zero,
      mul_one] at h0
    exact h0.trans (by
      dsimp only [Cexp]; gcongr)
  have hf_bd : ∑' w : ℤ, f w ^ 2 ≤
      max (C16 * 16 ^ 8 * (max T 1) ^ (7 / 3 : ℝ)) (C16s * c ^ (-(14 / 3 : ℝ))) *
        r ^ (17 / 3 : ℝ) := by
    rw [hf2_eq]
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hrc
    rcases le_or_gt ((N : ℝ) ^ 2 * r) 1 with hsmall | hlarge
    · have hs := tsum_discreteHeatKernel_pow_rescaled_small_le hα hr0 hN hsmall (k := 8)
        (by norm_num)
      have hN_inv_le : ((N : ℝ) ^ 14)⁻¹ ≤ c ^ (-(14 / 3 : ℝ)) * r ^ (14 / 3 : ℝ) := by
        have h1 : (N : ℝ) ^ (-(3 : ℝ)) ≤ r / c := (le_div_iff₀ hc).mpr (by linarith)
        have h2 : ((N : ℝ) ^ 14)⁻¹ = ((N : ℝ) ^ (-(3 : ℝ))) ^ (14 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (N : ℝ) 14, ← Real.rpow_neg hN_pos.le,
            ← Real.rpow_mul hN_pos.le]
          norm_num
        rw [h2]
        calc ((N : ℝ) ^ (-(3 : ℝ))) ^ (14 / 3 : ℝ)
            ≤ (r / c) ^ (14 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
          _ = c ^ (-(14 / 3 : ℝ)) * r ^ (14 / 3 : ℝ) := by
              rw [div_eq_mul_inv, Real.mul_rpow hr0 (inv_nonneg.mpr hc.le),
                ← Real.rpow_neg_one, ← Real.rpow_mul hc.le]
              ring_nf
      calc ∑' w : ℤ, p w * (|(w : ℝ)| / (N : ℝ)) ^ (2 * 8)
          ≤ C16s * r * ((N : ℝ) ^ 14)⁻¹ := by simpa [C16s, p] using hs
        _ ≤ C16s * r * (c ^ (-(14 / 3 : ℝ)) * r ^ (14 / 3 : ℝ)) := by gcongr
        _ = (C16s * c ^ (-(14 / 3 : ℝ))) * (r ^ (1 : ℝ) * r ^ (14 / 3 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (C16s * c ^ (-(14 / 3 : ℝ))) * r ^ (17 / 3 : ℝ) := by
            rw [← Real.rpow_add hr_pos]; norm_num
        _ ≤ max _ _ * r ^ (17 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hN2_inv : ((N : ℝ) ^ 2)⁻¹ ≤ r := by
        rw [inv_le_comm₀ (sq_pos_of_pos hN_pos) hr_pos]
        rw [inv_le_iff_one_le_mul₀' hr_pos]
        exact hlarge.le.trans_eq (mul_comm _ _)
      have hD_le : (r + ((N : ℝ) ^ 2)⁻¹) ^ 8 ≤ (2 * r) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 8
      have hr_pow : r ^ (8 : ℝ) ≤ (max T 1) ^ (7 / 3 : ℝ) * r ^ (17 / 3 : ℝ) := by
        have h1 : (8 : ℝ) = 7 / 3 + 17 / 3 := by norm_num
        rw [h1, Real.rpow_add hr_pos]
        gcongr
        exact hrT.trans (le_max_left T 1)
      have hr8_eq : r ^ (8 : ℕ) = r ^ (8 : ℝ) := (Real.rpow_natCast r 8).symm
      calc ∑' w : ℤ, p w * (|(w : ℝ)| / (N : ℝ)) ^ (2 * 8)
          ≤ C16 * (r + ((N : ℝ) ^ 2)⁻¹) ^ 8 := by simpa [C16, p] using hf2_base.2
        _ ≤ C16 * (2 * r) ^ 8 := by gcongr
        _ = C16 * 2 ^ 8 * r ^ (8 : ℝ) := by rw [mul_pow, hr8_eq]; ring
        _ ≤ C16 * 16 ^ 8 * ((max T 1) ^ (7 / 3 : ℝ) * r ^ (17 / 3 : ℝ)) := by
            have h216 : (2 : ℝ) ^ 8 ≤ 16 ^ 8 := by norm_num
            calc C16 * 2 ^ 8 * r ^ (8 : ℝ) ≤ C16 * 16 ^ 8 * r ^ (8 : ℝ) := by gcongr
              _ ≤ C16 * 16 ^ 8 * ((max T 1) ^ (7 / 3 : ℝ) * r ^ (17 / 3 : ℝ)) := by gcongr
        _ = (C16 * 16 ^ 8 * (max T 1) ^ (7 / 3 : ℝ)) * r ^ (17 / 3 : ℝ) := by ring
        _ ≤ max _ _ * r ^ (17 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc √(∑' w : ℤ, f w ^ 2) * √(∑' w : ℤ, g w ^ 2)
      ≤ √(max (C16 * 16 ^ 8 * (max T 1) ^ (7 / 3 : ℝ)) (C16s * c ^ (-(14 / 3 : ℝ))) *
          r ^ (17 / 3 : ℝ)) * √Cexp :=
        mul_le_mul (Real.sqrt_le_sqrt hf_bd) (Real.sqrt_le_sqrt hg_bd)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Ctot * √(r ^ (17 / 3 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity)]
        dsimp only [Ctot]; ring
    _ = Ctot * r ^ (17 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0]
        norm_num

/-- Weighted `ℓ¹` sum bound via finite-box splitting at radius `R = (4κ+2)⁻¹ (-log η)`:
if `0 ≤ f w`, `f w ≤ η * N⁻¹`, and `∑' w, f w exp((5κ+2)|w|/N) ≤ C_tail`, then
`∑' w, f w exp(κ |w|/N) ≤ C * η ^ (5 / 8)` (when `η ≤ 1`, and trivially bounded otherwise). -/
lemma tsum_weighted_exp_of_sup_and_higher_exp {N : ℕ} (hN : 1 ≤ N) {κ η C_tail : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hC : 0 ≤ C_tail) {f : ℤ → ℝ} (hf_nn : ∀ w, 0 ≤ f w)
    (hf_sup : ∀ w, f w ≤ η * (N : ℝ)⁻¹)
    (hsum : Summable fun w : ℤ ↦ f w * Real.exp ((5 * κ + 2) * |(w : ℝ)| / (N : ℝ)))
    (htsum : (∑' w : ℤ, f w * Real.exp ((5 * κ + 2) * |(w : ℝ)| / (N : ℝ))) ≤ C_tail) :
    Summable (fun w : ℤ ↦ f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))) ∧
      (∑' w : ℤ, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))) ≤
        (17 + 2 + C_tail) * η ^ (5 / 8 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_κ : Summable (fun w : ℤ ↦ f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (hf_nn w) (Real.exp_pos _).le)
      (fun w ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hf_nn w)) hsum
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      hN_pos.le
  refine ⟨hsum_κ, ?_⟩
  rcases le_or_gt 1 η with hη1 | hη1
  · have h1_pow : 1 ≤ η ^ (5 / 8 : ℝ) := Real.one_le_rpow hη1 (by norm_num)
    have hle_tail : (∑' w : ℤ, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))) ≤ C_tail := by
      calc ∑' w : ℤ, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))
          ≤ ∑' w : ℤ, f w * Real.exp ((5 * κ + 2) * |(w : ℝ)| / (N : ℝ)) :=
            hsum_κ.tsum_le_tsum (fun w ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
                (abs_nonneg _)) hN_pos.le)) (hf_nn w)) hsum
        _ ≤ C_tail := htsum
    calc ∑' w : ℤ, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))
        ≤ C_tail * 1 := by linarith
      _ ≤ (17 + 2 + C_tail) * η ^ (5 / 8 : ℝ) :=
          mul_le_mul (by linarith) h1_pow zero_le_one (by positivity)
  · rcases eq_or_lt_of_le hη with rfl | hη_pos
    · have hf0 : ∀ w, f w = 0 := fun w ↦ le_antisymm (by simpa using hf_sup w) (hf_nn w)
      simp [hf0]
    · let R : ℝ := (4 * κ + 2)⁻¹ * (-Real.log η)
      have hlog_neg : Real.log η < 0 := Real.log_neg hη_pos hη1
      have hR_nn : 0 ≤ R := mul_nonneg (by positivity) (by linarith)
      let L : ℕ := Nat.floor (R * (N : ℝ))
      let S : Finset ℤ := DiscreteHeat.latticeBox L
      have hS_split : (∑' w : ℤ, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))) =
          (∑ w ∈ S, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))) +
            ∑' w : {w : ℤ // w ∉ S}, f w.1 * Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ)) := by
        symm
        exact hsum_κ.sum_add_tsum_compl
      have h_int_bd : ∑ w ∈ S, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ)) ≤
          (17 + 2) * η ^ (5 / 8 : ℝ) := by
        have hterm : ∀ w ∈ S, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ)) ≤
            η * (N : ℝ)⁻¹ * Real.exp (κ * R) := fun w hw ↦ by
          have hwL : |w| ≤ (L : ℤ) := by
            dsimp only [S] at hw
            rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hw
            exact abs_le.mpr hw
          have hwR : |(w : ℝ)| / (N : ℝ) ≤ R := by
            rw [div_le_iff₀ hN_pos]
            calc |(w : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hwL
              _ ≤ R * (N : ℝ) := Nat.floor_le (mul_nonneg hR_nn hN_pos.le)
          refine mul_le_mul (hf_sup w) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (mul_nonneg hη (inv_nonneg.mpr hN_pos.le))
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hwR hκ
        have hcard : (S.card : ℝ) ≤ 2 * R * (N : ℝ) + 1 := by
          have hc : S.card = 2 * L + 1 := by
            dsimp only [S]
            rw [DiscreteHeat.latticeBox_def, Int.card_Icc]; omega
          rw [hc]; push_cast
          have hLN : (L : ℝ) ≤ R * (N : ℝ) := Nat.floor_le (mul_nonneg hR_nn hN_pos.le)
          linarith
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hcard_mul : (S.card : ℝ) * (N : ℝ)⁻¹ ≤ 2 * R + 1 := by
          calc (S.card : ℝ) * (N : ℝ)⁻¹
              ≤ (2 * R * (N : ℝ) + 1) * (N : ℝ)⁻¹ := by gcongr
            _ = 2 * R + (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
            _ ≤ 2 * R + 1 := by gcongr; exact inv_le_one_of_one_le₀ hN_ge1
        have hexp_κR : Real.exp (κ * R) ≤ η ^ (-(1 / 4 : ℝ)) := by
          have hκ_le : κ / (4 * κ + 2) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) zero_lt_four]; linarith
          have heq : κ * R = (κ / (4 * κ + 2)) * (-Real.log η) := by dsimp only [R]; ring
          have hle1 : κ * R ≤ (1 / 4 : ℝ) * (-Real.log η) := by
            rw [heq]; exact mul_le_mul_of_nonneg_right hκ_le (by linarith)
          calc Real.exp (κ * R) ≤ Real.exp (-(1 / 4 : ℝ) * Real.log η) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = η ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_def_of_pos hη_pos, mul_comm]
        have hR_le : R ≤ 8 * η ^ (-(1 / 8 : ℝ)) := by
          have hη_inv : (1 : ℝ) < η⁻¹ := one_lt_inv_iff₀.mpr ⟨hη_pos, hη1⟩
          have h1 : Real.log ((η⁻¹) ^ (1 / 8 : ℝ)) ≤ (η⁻¹) ^ (1 / 8 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hη_pos) _)
          rw [Real.log_rpow (inv_pos.mpr hη_pos), Real.log_inv] at h1
          have hlog_bd : -Real.log η ≤ 8 * η ^ (-(1 / 8 : ℝ)) := by
            have heq : (η⁻¹) ^ (1 / 8 : ℝ) = η ^ (-(1 / 8 : ℝ)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_mul hη_pos.le]; norm_num
            linarith
          have h4κ : 1 ≤ 4 * κ + 2 := by linarith
          calc R = (4 * κ + 2)⁻¹ * (-Real.log η) := rfl
            _ ≤ 1 * (-Real.log η) :=
                mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h4κ) (by linarith)
            _ ≤ 8 * η ^ (-(1 / 8 : ℝ)) := by linarith
        have hη_ge : 1 ≤ η ^ (-(1 / 8 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη_pos hη1.le (by norm_num)
        calc ∑ w ∈ S, f w * Real.exp (κ * |(w : ℝ)| / (N : ℝ))
            ≤ ∑ _w ∈ S, (η * (N : ℝ)⁻¹ * Real.exp (κ * R)) := Finset.sum_le_sum hterm
          _ = (S.card : ℝ) * (N : ℝ)⁻¹ * (η * Real.exp (κ * R)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * R + 1) * (η * η ^ (-(1 / 4 : ℝ))) := by gcongr
          _ ≤ (16 * η ^ (-(1 / 8 : ℝ)) + 2 * η ^ (-(1 / 8 : ℝ))) *
                (η * η ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul (by linarith) le_rfl (by positivity) (by positivity)
          _ = 18 * (η ^ (1 : ℝ) * η ^ (-(1 / 4 : ℝ)) * η ^ (-(1 / 8 : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = 18 * η ^ (5 / 8 : ℝ) := by
              rw [← Real.rpow_add hη_pos, ← Real.rpow_add hη_pos]; congr 2; norm_num
          _ ≤ (17 + 2) * η ^ (5 / 8 : ℝ) := by gcongr; norm_num
      have h_tail_bd : ∑' w : {w : ℤ // w ∉ S}, f w.1 * Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ)) ≤
          C_tail * η ^ (5 / 8 : ℝ) := by
        have hpt : ∀ w : {w : ℤ // w ∉ S},
            f w.1 * Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ)) ≤
              η * (f w.1 * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ))) := fun w ↦ by
          have hwL : (L : ℤ) + 1 ≤ |w.1| := by
            let y : ℤ := w.1
            have hy2 : y ∉ DiscreteHeat.latticeBox L := w.2
            rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc, ← abs_le] at hy2
            exact by change (L : ℤ) + 1 ≤ |y|; omega
          have hR_lt : R < |(w.1 : ℝ)| / (N : ℝ) := by
            rw [lt_div_iff₀ hN_pos]
            have h1 : R * (N : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one (R * (N : ℝ))
            have h2 : ((L : ℝ) + 1) ≤ |(w.1 : ℝ)| := by exact_mod_cast hwL
            linarith
          have hexp_tail : Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ)) ≤
              η * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ)) := by
            have hη_eq : η = Real.exp (-(4 * κ + 2) * R) := by
              dsimp only [R]
              have hne : 4 * κ + 2 ≠ 0 := by linarith
              rw [show -(4 * κ + 2) * ((4 * κ + 2)⁻¹ * (-Real.log η)) = Real.log η by
                field_simp [hne], Real.exp_log hη_pos]
            rw [hη_eq, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hdiff : 0 ≤ (4 * κ + 2) * (|(w.1 : ℝ)| / (N : ℝ) - R) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr hR_lt.le)
            linarith [show (5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ) =
              κ * |(w.1 : ℝ)| / (N : ℝ) + (4 * κ + 2) * (|(w.1 : ℝ)| / (N : ℝ)) by ring,
              show -(4 * κ + 2) * R + (κ * |(w.1 : ℝ)| / (N : ℝ) +
                (4 * κ + 2) * (|(w.1 : ℝ)| / (N : ℝ))) =
                κ * |(w.1 : ℝ)| / (N : ℝ) + (4 * κ + 2) * (|(w.1 : ℝ)| / (N : ℝ) - R) by ring]
          calc f w.1 * Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ))
              ≤ f w.1 * (η * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_tail (hf_nn w.1)
            _ = _ := by ring
        have hsum_sub1 : Summable fun w : {w : ℤ // w ∉ S} ↦
            f w.1 * Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ)) :=
          hsum_κ.comp_injective Subtype.coe_injective
        have hsum_sub2 : Summable fun w : {w : ℤ // w ∉ S} ↦
            η * (f w.1 * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ))) :=
          (hsum.comp_injective Subtype.coe_injective).mul_left η
        have hts1 := hsum_sub1.tsum_le_tsum hpt hsum_sub2
        rw [tsum_mul_left] at hts1
        have hts_sub : ∑' w : {w : ℤ // w ∉ S},
              f w.1 * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ)) ≤ C_tail := by
          have hsplit := hsum.sum_add_tsum_compl (s := S)
          have hsum_nn : 0 ≤ ∑ w ∈ S, f w * Real.exp ((5 * κ + 2) * |(w : ℝ)| / (N : ℝ)) :=
            Finset.sum_nonneg fun w _ ↦ mul_nonneg (hf_nn w) (Real.exp_pos _).le
          have hts_eq : (∑' w : {w : ℤ // w ∉ S},
              f w.1 * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ))) =
              ∑' x : ↑((S : Set ℤ)ᶜ),
                f x.1 * Real.exp ((5 * κ + 2) * |(x.1 : ℝ)| / (N : ℝ)) := rfl
          linarith
        have hη_pow : η ≤ η ^ (5 / 8 : ℝ) := by
          rw [← Real.rpow_one η]
          conv_lhs => rw [Real.rpow_one]
          have h := Real.rpow_le_rpow_of_exponent_ge hη_pos hη1.le (by norm_num : (5 / 8 : ℝ) ≤ 1)
          simpa using h
        calc ∑' w : {w : ℤ // w ∉ S}, f w.1 * Real.exp (κ * |(w.1 : ℝ)| / (N : ℝ))
            ≤ η * ∑' w : {w : ℤ // w ∉ S},
                f w.1 * Real.exp ((5 * κ + 2) * |(w.1 : ℝ)| / (N : ℝ)) := hts1
          _ ≤ η * C_tail := mul_le_mul_of_nonneg_left hts_sub hη_pos.le
          _ ≤ η ^ (5 / 8 : ℝ) * C_tail := mul_le_mul_of_nonneg_right hη_pow hC
          _ = C_tail * η ^ (5 / 8 : ℝ) := mul_comm _ _
      rw [hS_split]
      linarith

end RescaledKernelMomentsAndDiffs

section WeightedHolderAndKernelDiffs

/-- Discrete weighted power mean (Jensen/Hölder) inequality on a `Finset ℤ`:
`(∑ y ∈ S, w y * g y) ^ q ≤ (∑ y ∈ S, w y) ^ (q - 1) * ∑ y ∈ S, w y * g y ^ q`. -/
lemma finset_sum_pow_le_of_weighted (S : Finset ℤ) {w g : ℤ → ℝ}
    (hw : ∀ y ∈ S, 0 ≤ w y) (hg : ∀ y ∈ S, 0 ≤ g y) {q : ℕ} (hq : 1 ≤ q) :
    (∑ y ∈ S, w y * g y) ^ q ≤
      (∑ y ∈ S, w y) ^ (q - 1) * ∑ y ∈ S, w y * g y ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  · let W : ℝ := ∑ y ∈ S, w y
    let I : ℝ := ∑ y ∈ S, w y * g y
    let J : ℝ := ∑ y ∈ S, w y * g y ^ q
    have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
    have hI_nn : 0 ≤ I := Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw y hy) (hg y hy)
    have hJ_nn : 0 ≤ J :=
      Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw y hy) (pow_nonneg (hg y hy) q)
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · change I ^ q ≤ W ^ (q - 1) * J
      rw [← hI0, zero_pow (by omega : q ≠ 0)]
      exact mul_nonneg (pow_nonneg hW_nn _) hJ_nn
    · have hW_pos : 0 < W := by
        refine lt_of_le_of_ne hW_nn ?_
        intro hW0
        have hwy0 : ∀ y ∈ S, w y = 0 := fun y hy ↦
          (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm y hy
        have hI0' : I = 0 := Finset.sum_eq_zero fun y hy ↦ by simp [hwy0 y hy]
        linarith
      let t : ℝ := I / W
      have ht_pos : 0 < t := div_pos hI_pos hW_pos
      have ht_nn : 0 ≤ t := ht_pos.le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      let p1 : ℝ := ((q : ℝ) - 1) / (q : ℝ)
      let p2 : ℝ := 1 / (q : ℝ)
      have hp1_nn : 0 ≤ p1 := by
        dsimp only [p1]
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ q))) hq_pos.le
      have hp2_nn : 0 ≤ p2 := by dsimp only [p2]; positivity
      have hp2_pos : 0 < p2 := by dsimp only [p2]; positivity
      have hp_sum : p1 + p2 = 1 := by dsimp only [p1, p2]; field_simp [hq_pos.ne']; ring
      have hpt : ∀ y ∈ S, w y * (t ^ (q - 1) * g y) ≤
          w y * (p1 * t ^ q + p2 * g y ^ q) := fun y hy ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hw y hy)
        have hgm := Real.geom_mean_le_arith_mean2_weighted hp1_nn hp2_nn
          (pow_nonneg ht_nn q) (pow_nonneg (hg y hy) q) hp_sum
        have ht_pow : (t ^ q) ^ p1 = t ^ (q - 1) := by
          rw [← Real.rpow_natCast t q, ← Real.rpow_mul ht_nn]
          have heq : (q : ℝ) * p1 = ((q - 1 : ℕ) : ℝ) := by
            dsimp only [p1]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            field_simp [hq_pos.ne']
          rw [heq, Real.rpow_natCast]
        have hg_pow : (g y ^ q) ^ p2 = g y := by
          rw [← Real.rpow_natCast (g y) q, ← Real.rpow_mul (hg y hy)]
          have heq : (q : ℝ) * p2 = 1 := by dsimp only [p2]; field_simp [hq_pos.ne']
          rw [heq, Real.rpow_one]
        simpa [ht_pow, hg_pow] using hgm
      have hsum_le := Finset.sum_le_sum hpt
      have hrew_l : ∑ y ∈ S, w y * (t ^ (q - 1) * g y) = t ^ (q - 1) * I := by
        simp_rw [← mul_assoc, mul_comm _ (t ^ (q - 1)), mul_assoc, ← Finset.mul_sum]; rfl
      have hWtq : W * t ^ q = t ^ (q - 1) * I := by
        have hq_eq : t ^ q = t ^ (q - 1) * t := by
          conv_lhs => rw [show q = q - 1 + 1 by omega, pow_succ]
        rw [hq_eq]; dsimp only [t]; field_simp [hW_pos.ne']
      rw [hrew_l] at hsum_le
      have hsum_r : ∑ y ∈ S, w y * (p1 * t ^ q + p2 * g y ^ q) =
          p1 * (t ^ (q - 1) * I) + p2 * J := by
        calc ∑ y ∈ S, w y * (p1 * t ^ q + p2 * g y ^ q)
            = ∑ y ∈ S, (p1 * (t ^ q * w y) + p2 * (w y * g y ^ q)) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ y ∈ S, p1 * (t ^ q * w y)) + ∑ y ∈ S, p2 * (w y * g y ^ q) :=
                Finset.sum_add_distrib
          _ = p1 * t ^ q * W + p2 * J := by
                simp_rw [← Finset.mul_sum]; dsimp only [W, J]; ring
          _ = p1 * (W * t ^ q) + p2 * J := by ring
          _ = p1 * (t ^ (q - 1) * I) + p2 * J := by rw [hWtq]
      rw [hsum_r] at hsum_le
      have hp2_le : p2 * (t ^ (q - 1) * I) ≤ p2 * J := by
        have h1p1 : 1 - p1 = p2 := by linarith [hp_sum]
        calc p2 * (t ^ (q - 1) * I)
            = (1 - p1) * (t ^ (q - 1) * I) := by rw [h1p1]
          _ = t ^ (q - 1) * I - p1 * (t ^ (q - 1) * I) := by ring
          _ ≤ p2 * J := by linarith
      have h_ti_le : t ^ (q - 1) * I ≤ J := le_of_mul_le_mul_left hp2_le hp2_pos
      have h1 : t ^ (q - 1) * I = I ^ q / W ^ (q - 1) := by
        dsimp only [t]
        rw [div_pow]
        calc (I ^ (q - 1) / W ^ (q - 1)) * I
            = (I ^ (q - 1) * I) / W ^ (q - 1) := by ring
          _ = I ^ (q - 1 + 1) / W ^ (q - 1) := by rw [← pow_succ]
          _ = I ^ q / W ^ (q - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      rw [h1] at h_ti_le
      exact (div_le_iff₀ (pow_pos hW_pos (q - 1))).mp h_ti_le |>.trans_eq (mul_comm _ _)

/-- Weighted integral Hölder inequality on `[a, b]` with finite sum over `S : Finset ℤ`. -/
lemma integral_sum_pow_le_of_weighted {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ)
    {w g : ℝ → ℤ → ℝ} (hw : ∀ u ∈ Icc a b, ∀ y ∈ S, 0 ≤ w u y)
    (hg : ∀ u ∈ Icc a b, ∀ y ∈ S, 0 ≤ g u y) {q : ℕ} (hq : 1 ≤ q)
    (hw_int : ∀ y ∈ S, IntervalIntegrable (fun u ↦ w u y) volume a b)
    (hwg_int : ∀ y ∈ S, IntervalIntegrable (fun u ↦ w u y * g u y) volume a b)
    (hwgq_int : ∀ y ∈ S, IntervalIntegrable (fun u ↦ w u y * g u y ^ q) volume a b) :
    (∫ u in a..b, ∑ y ∈ S, w u y * g u y) ^ q ≤
      (∫ u in a..b, ∑ y ∈ S, w u y) ^ (q - 1) *
        (∫ u in a..b, ∑ y ∈ S, w u y * g u y ^ q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  · let W : ℝ := ∫ u in a..b, ∑ y ∈ S, w u y
    let I : ℝ := ∫ u in a..b, ∑ y ∈ S, w u y * g u y
    let J : ℝ := ∫ u in a..b, ∑ y ∈ S, w u y * g u y ^ q
    have hW_int : IntervalIntegrable (fun u ↦ ∑ y ∈ S, w u y) volume a b := by
      have heq : (fun u ↦ ∑ y ∈ S, w u y) = ∑ y ∈ S, fun u ↦ w u y := by
        ext u; simp only [Finset.sum_apply]
      rw [heq]; exact IntervalIntegrable.sum S hw_int
    have hI_int : IntervalIntegrable (fun u ↦ ∑ y ∈ S, w u y * g u y) volume a b := by
      have heq : (fun u ↦ ∑ y ∈ S, w u y * g u y) = ∑ y ∈ S, fun u ↦ w u y * g u y := by
        ext u; simp only [Finset.sum_apply]
      rw [heq]; exact IntervalIntegrable.sum S hwg_int
    have hJ_int : IntervalIntegrable (fun u ↦ ∑ y ∈ S, w u y * g u y ^ q) volume a b := by
      have heq : (fun u ↦ ∑ y ∈ S, w u y * g u y ^ q) = ∑ y ∈ S, fun u ↦ w u y * g u y ^ q := by
        ext u; simp only [Finset.sum_apply]
      rw [heq]; exact IntervalIntegrable.sum S hwgq_int
    have hW_nn : 0 ≤ W :=
      intervalIntegral.integral_nonneg hab fun u hu ↦ Finset.sum_nonneg (hw u hu)
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hab fun u hu ↦
      Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw u hu y hy) (hg u hu y hy)
    have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hab fun u hu ↦
      Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw u hu y hy) (pow_nonneg (hg u hu y hy) q)
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · change I ^ q ≤ W ^ (q - 1) * J
      rw [← hI0, zero_pow (by omega : q ≠ 0)]
      exact mul_nonneg (pow_nonneg hW_nn _) hJ_nn
    · have hW_pos : 0 < W := by
        refine lt_of_le_of_ne hW_nn ?_
        intro hW0
        have hW_vol : ∫ u in Ioc a b, ∑ y ∈ S, w u y = 0 := by
          dsimp only [W] at hW0
          rw [intervalIntegral.integral_of_le hab] at hW0
          exact hW0.symm
        have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc a b)]
            fun u ↦ ∑ y ∈ S, w u y := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact Finset.sum_nonneg (hw u (Ioc_subset_Icc_self hu))
        have hae0 : (fun u ↦ ∑ y ∈ S, w u y) =ᵐ[volume.restrict (Ioc a b)] 0 :=
          (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nn
            (hW_int.1)).mp hW_vol
        have hI_vol : ∫ u in Ioc a b, ∑ y ∈ S, w u y * g u y = 0 := by
          have haeI0 : (fun u ↦ ∑ y ∈ S, w u y * g u y) =ᵐ[volume.restrict (Ioc a b)]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hae0] with u hu hsum0
            have hw_u0 : ∀ y ∈ S, w u y = 0 := fun y hy ↦
              (Finset.sum_eq_zero_iff_of_nonneg (hw u (Ioc_subset_Icc_self hu))).mp hsum0 y hy
            exact Finset.sum_eq_zero fun y hy ↦ by simp [hw_u0 y hy]
          rw [MeasureTheory.integral_congr_ae haeI0, MeasureTheory.integral_const,
            smul_eq_mul, mul_zero]
        have hI0' : I = 0 := by
          dsimp only [I]
          rw [intervalIntegral.integral_of_le hab, hI_vol]
        linarith
      let t : ℝ := I / W
      have ht_pos : 0 < t := div_pos hI_pos hW_pos
      have ht_nn : 0 ≤ t := ht_pos.le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      let p1 : ℝ := ((q : ℝ) - 1) / (q : ℝ)
      let p2 : ℝ := 1 / (q : ℝ)
      have hp1_nn : 0 ≤ p1 := by
        dsimp only [p1]
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ q))) hq_pos.le
      have hp2_nn : 0 ≤ p2 := by dsimp only [p2]; positivity
      have hp2_pos : 0 < p2 := by dsimp only [p2]; positivity
      have hp_sum : p1 + p2 = 1 := by dsimp only [p1, p2]; field_simp [hq_pos.ne']; ring
      have hpt : ∀ u ∈ Icc a b, t ^ (q - 1) * ∑ y ∈ S, w u y * g u y ≤
          (p1 * t ^ q) * (∑ y ∈ S, w u y) +
            p2 * (∑ y ∈ S, w u y * g u y ^ q) := fun u hu ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hgm := Real.geom_mean_le_arith_mean2_weighted hp1_nn hp2_nn
          (pow_nonneg ht_nn q) (pow_nonneg (hg u hu y hy) q) hp_sum
        have ht_pow : (t ^ q) ^ p1 = t ^ (q - 1) := by
          rw [← Real.rpow_natCast t q, ← Real.rpow_mul ht_nn]
          have heq : (q : ℝ) * p1 = ((q - 1 : ℕ) : ℝ) := by
            dsimp only [p1]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            field_simp [hq_pos.ne']
          rw [heq, Real.rpow_natCast]
        have hg_pow : (g u y ^ q) ^ p2 = g u y := by
          rw [← Real.rpow_natCast (g u y) q, ← Real.rpow_mul (hg u hu y hy)]
          have heq : (q : ℝ) * p2 = 1 := by dsimp only [p2]; field_simp [hq_pos.ne']
          rw [heq, Real.rpow_one]
        have hgm' : t ^ (q - 1) * g u y ≤ p1 * t ^ q + p2 * g u y ^ q := by
          simpa [ht_pow, hg_pow] using hgm
        have hmul := mul_le_mul_of_nonneg_left hgm' (hw u hu y hy)
        linarith
      have hint_mono := intervalIntegral.integral_mono_on hab
        (hI_int.const_mul (t ^ (q - 1)))
        ((hW_int.const_mul (p1 * t ^ q)).add (hJ_int.const_mul p2)) hpt
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hW_int.const_mul _) (hJ_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
      have hWtq : W * t ^ q = t ^ (q - 1) * I := by
        have hq_eq : t ^ q = t ^ (q - 1) * t := by
          conv_lhs => rw [show q = q - 1 + 1 by omega, pow_succ]
        rw [hq_eq]; dsimp only [t]; field_simp [hW_pos.ne']
      change t ^ (q - 1) * I ≤ p1 * t ^ q * W + p2 * J at hint_mono
      rw [show p1 * t ^ q * W = p1 * (W * t ^ q) by ring, hWtq] at hint_mono
      have hp2_le : p2 * (t ^ (q - 1) * I) ≤ p2 * J := by
        have h1p1 : 1 - p1 = p2 := by linarith [hp_sum]
        calc p2 * (t ^ (q - 1) * I)
            = (1 - p1) * (t ^ (q - 1) * I) := by rw [h1p1]
          _ = t ^ (q - 1) * I - p1 * (t ^ (q - 1) * I) := by ring
          _ ≤ p2 * J := by linarith
      have h_ti_le : t ^ (q - 1) * I ≤ J := le_of_mul_le_mul_left hp2_le hp2_pos
      have h1 : t ^ (q - 1) * I = I ^ q / W ^ (q - 1) := by
        dsimp only [t]
        rw [div_pow]
        calc (I ^ (q - 1) / W ^ (q - 1)) * I
            = (I ^ (q - 1) * I) / W ^ (q - 1) := by ring
          _ = I ^ (q - 1 + 1) / W ^ (q - 1) := by rw [← pow_succ]
          _ = I ^ q / W ^ (q - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      rw [h1] at h_ti_le
      exact (div_le_iff₀ (pow_pos hW_pos (q - 1))).mp h_ti_le |>.trans_eq (mul_comm _ _)

/-- Rescaled discrete heat kernel pointwise exponential decay: for `0 ≤ r ≤ T` and `b ≥ 0`,
`p_{N² r}(w) ≤ 2 exp(α b² cosh(b) T / 2) exp(-b |w| / N)`. -/
lemma discreteHeatKernel_rescaled_le_exp {α T b r : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hr0 : 0 ≤ r) (hrT : r ≤ T) {N : ℕ} (hN : 1 ≤ N) (w : ℤ) :
    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w ≤
      2 * Real.exp (α * b ^ 2 * Real.cosh b * T / 2) *
        Real.exp (-b * |(w : ℝ)| / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum : Summable fun z : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) z *
        Real.exp (b * |(z : ℝ)| / (N : ℝ)) := by
    refine (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r)
      (b / (N : ℝ))).congr fun z ↦ ?_
    congr 2; ring
  have hle_tsum : DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (b * |(w : ℝ)| / (N : ℝ)) ≤
      ∑' z : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) z *
        Real.exp (b * |(z : ℝ)| / (N : ℝ)) :=
    hsum.le_tsum w fun z _ ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      (Real.exp_pos _).le
  have h0 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr0 hb hN 0
  have h0_eq : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - y) *
      Real.exp (b * |(y : ℝ)| / (N : ℝ))) =
      ∑' z : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) z *
        Real.exp (b * |(z : ℝ)| / (N : ℝ)) := by
    have hrew : (fun y : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) =
        fun y ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (-y) *
          Real.exp (b * |((-y : ℤ) : ℝ)| / (N : ℝ)) := by
      ext y; simp [zero_sub, abs_neg]
    rw [hrew]
    exact (Equiv.neg ℤ).tsum_eq fun z ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) z *
        Real.exp (b * |(z : ℝ)| / (N : ℝ))
  rw [h0_eq, show ((0 : ℤ) : ℝ) = 0 by simp, abs_zero, mul_zero, zero_div,
    Real.exp_zero, mul_one] at h0
  have hprod : DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (b * |(w : ℝ)| / (N : ℝ)) ≤
      2 * Real.exp (α * b ^ 2 * Real.cosh b * T / 2) := by
    refine hle_tsum.trans (h0.trans ?_)
    gcongr
  have hexp_pos : 0 < Real.exp (b * |(w : ℝ)| / (N : ℝ)) := Real.exp_pos _
  calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w
      = (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (b * |(w : ℝ)| / (N : ℝ))) * Real.exp (-b * |(w : ℝ)| / (N : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, show b * |(w : ℝ)| / (N : ℝ) +
            (-b * |(w : ℝ)| / (N : ℝ)) = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

/-- Elementary power comparison `(1 + α N² s)^(-p) ≤ (min 1 α)^(-p) N^(-2p) (s + N⁻²)^(-p)`. -/
lemma one_add_mul_sq_rpow_neg_le {α s p : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hp : 0 ≤ p)
    {N : ℕ} (hN : 1 ≤ N) :
    (1 + α * ((N : ℝ) ^ 2 * s)) ^ (-p) ≤
      (min 1 α) ^ (-p) * (N : ℝ) ^ (-(2 * p)) * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-p) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hc_pos : 0 < min 1 α := lt_min one_pos hα
  have hbase : min 1 α * (N : ℝ) ^ 2 * (s + ((N : ℝ) ^ 2)⁻¹) ≤ 1 + α * ((N : ℝ) ^ 2 * s) := by
    calc min 1 α * (N : ℝ) ^ 2 * (s + ((N : ℝ) ^ 2)⁻¹)
        = min 1 α * ((N : ℝ) ^ 2 * s) +
            min 1 α * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) := by ring
      _ = min 1 α * ((N : ℝ) ^ 2 * s) + min 1 α * 1 := by
          rw [mul_inv_cancel₀ (sq_pos_of_pos hN_pos).ne']
      _ ≤ α * ((N : ℝ) ^ 2 * s) + 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
            ((mul_one _).trans_le (min_le_left _ _))
      _ = 1 + α * ((N : ℝ) ^ 2 * s) := add_comm _ _
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr hp)
  have hmul1 : (min 1 α * (N : ℝ) ^ 2 * (s + ((N : ℝ) ^ 2)⁻¹)) ^ (-p) =
      (min 1 α) ^ (-p) * ((N : ℝ) ^ 2) ^ (-p) * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-p) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hc_pos.le (sq_nonneg _)]
  have hNpow : ((N : ℝ) ^ 2) ^ (-p) = (N : ℝ) ^ (-(2 * p)) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]; ring_nf
  rw [hmul1, hNpow] at hrpow
  exact hrpow

/-- Rescaled spatial difference supremum and weighted `ℓ²` bound: for `0 ≤ s ≤ T`,
`N * |p_{N² s}(x' - y) - p_{N² s}(x - y)| ≤ C_sp * (|x' - x|/N)^(1/2) * (s + N⁻²)^(-(3/4))`
and `N * ∑' y, (Δp)^2 exp(b |y|/N) ≤ ...`. -/
lemma tsum_sq_discreteHeatKernel_sub_space_rescaled_le {α T b s : ℝ} (hα : 0 < α)
    (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hsT : s ≤ T) {N : ℕ} (hN : 1 ≤ N) (x x' : ℤ) :
    let Csp : ℝ := 4 * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp : ℝ := 2 * Real.exp (α * b ^ 2 * Real.cosh b * T / 2)
    (∀ y : ℤ, (N : ℝ) *
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)| ≤
        Csp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (1 / 2 : ℝ) *
          (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))) ∧
      (∑' y : ℤ, (N : ℝ) *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
        Csp * Cexp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (1 / 2 : ℝ) *
          (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) *
          (Real.exp (b * |(x' : ℝ)| / (N : ℝ)) + Real.exp (b * |(x : ℝ)| / (N : ℝ))) := by
  intro Csp Cexp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ : 0 ≤ (N : ℝ) ^ 2 * s := mul_nonneg (sq_nonneg _) hs0
  have hsup : ∀ y : ℤ, (N : ℝ) *
      |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)| ≤
      Csp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (1 / 2 : ℝ) *
        (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) := fun y ↦ by
    have hsp := DiscreteHeat.abs_discreteHeatKernel_sub_space_le hα hτ
      (u := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (x' - y) (x - y)
    have hdiff_eq : |((x' - y : ℤ) : ℝ) - ((x - y : ℤ) : ℝ)| =
        |(x' : ℝ) - (x : ℝ)| := by push_cast; ring_nf
    have hneg_eq : -((1 : ℝ) + 1 / 2) / 2 = -(3 / 4 : ℝ) := by norm_num
    rw [hdiff_eq, hneg_eq] at hsp
    have hpow_le := one_add_mul_sq_rpow_neg_le hα hs0 (p := (3 / 4 : ℝ)) (by norm_num) hN
    have hmul : (N : ℝ) * (4 * |(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) *
        ((min 1 α) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))) *
          (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)))) =
        Csp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (1 / 2 : ℝ) *
          (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [Csp]
      rw [Real.div_rpow (abs_nonneg _) hN_pos.le]
      have hN_pow : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))) =
          (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc (N : ℝ) * (4 * |(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) *
            ((min 1 α) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))) *
              (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))))
          = 4 * (min 1 α) ^ (-(3 / 4 : ℝ)) * |(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) *
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ)))) *
              (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = 4 * (min 1 α) ^ (-(3 / 4 : ℝ)) * |(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (-(1 / 2 : ℝ)) * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) := by
              rw [hN_pow]
        _ = 4 * (min 1 α) ^ (-(3 / 4 : ℝ)) *
              (|(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)) *
              (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) := by
              rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv]; ring
    calc (N : ℝ) * |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)|
        ≤ (N : ℝ) * (4 * |(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) *
            (1 + α * ((N : ℝ) ^ 2 * s)) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsp hN_pos.le
      _ ≤ (N : ℝ) * (4 * |(x' : ℝ) - (x : ℝ)| ^ (1 / 2 : ℝ) *
            ((min 1 α) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))) *
              (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)))) := by gcongr
      _ = _ := hmul
  refine ⟨hsup, ?_⟩
  let supB : ℝ := Csp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (1 / 2 : ℝ) *
    (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))
  have hs1 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hs0 hb hN x'
  have hs2 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hs0 hb hN x
  have hsum_shift : ∀ z : ℤ, Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ)) := fun z ↦ by
    have hbase := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * s)
      (b / (N : ℝ))).comp_injective (show Function.Injective (fun y : ℤ ↦ z - y) from
        fun y₁ y₂ h ↦ by dsimp only at h; omega)
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      (fun y ↦ ?_) (hbase.mul_left (Real.exp (b * |(z : ℝ)| / (N : ℝ))))
    have htri : |(y : ℝ)| ≤ |((z - y : ℤ) : ℝ)| + |(z : ℝ)| := by
      have h1 : (y : ℝ) = (z : ℝ) - ((z - y : ℤ) : ℝ) := by push_cast; ring
      calc |(y : ℝ)| = |(z : ℝ) - ((z - y : ℤ) : ℝ)| := by rw [h1]
        _ ≤ |(z : ℝ)| + |((z - y : ℤ) : ℝ)| := abs_sub _ _
        _ = |((z - y : ℤ) : ℝ)| + |(z : ℝ)| := add_comm _ _
    have hexp_le : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (b * |(z : ℝ)| / (N : ℝ)) *
          Real.exp ((b / (N : ℝ)) * |((z - y : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul : b * |(y : ℝ)| / (N : ℝ) ≤
          b * |(z : ℝ)| / (N : ℝ) + (b / (N : ℝ)) * |((z - y : ℤ) : ℝ)| := by
        have h1 : (b / (N : ℝ)) * |(y : ℝ)| ≤
            (b / (N : ℝ)) * (|((z - y : ℤ) : ℝ)| + |(z : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri (div_nonneg hb hN_pos.le)
        linarith [show b * |(y : ℝ)| / (N : ℝ) = (b / (N : ℝ)) * |(y : ℝ)| by ring,
          show b * |(z : ℝ)| / (N : ℝ) + (b / (N : ℝ)) * |((z - y : ℤ) : ℝ)| =
            (b / (N : ℝ)) * (|((z - y : ℤ) : ℝ)| + |(z : ℝ)|) by ring]
      exact hmul
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) *
            (Real.exp (b * |(z : ℝ)| / (N : ℝ)) *
              Real.exp ((b / (N : ℝ)) * |((z - y : ℤ) : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hexp_le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by dsimp only [Function.comp_def]; ring
  have hsum_add : Summable fun y : ℤ ↦
      supB * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) :=
    ((hsum_shift x').add (hsum_shift x)).mul_left supB
  have hpt : ∀ y : ℤ, (N : ℝ) *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
      Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
      supB * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) := fun y ↦ by
    have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * s) (x' - y)
    have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * s) (x - y)
    have habs_le : |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)| ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) +
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) := by
      rw [abs_le]; constructor <;> linarith
    have hsq : (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 =
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)| *
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)| := by
      rw [← sq, sq_abs]
    calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        = ((N : ℝ) * |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)|) *
          |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)| *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by rw [hsq]; ring
      _ ≤ (supB * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y))) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hsup y) habs_le (abs_nonneg _) (by dsimp only [supB, Csp]; positivity))
            (Real.exp_pos _).le
      _ = _ := by ring
  have hsum_lhs : Summable fun y : ℤ ↦ (N : ℝ) *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
      Real.exp (b * |(y : ℝ)| / (N : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (mul_nonneg hN_pos.le (sq_nonneg _)) (Real.exp_pos _).le)
      hpt hsum_add
  have hts := hsum_lhs.tsum_le_tsum hpt hsum_add
  rw [tsum_mul_left, (hsum_shift x').tsum_add (hsum_shift x)] at hts
  have hCexp : 2 * Real.exp (α * b ^ 2 * Real.cosh b * s / 2) ≤ Cexp := by
    dsimp only [Cexp]; gcongr
  have hsum12 : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) +
      (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
      Cexp * (Real.exp (b * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp (b * |(x : ℝ)| / (N : ℝ))) := by
    calc _ ≤ 2 * Real.exp (α * b ^ 2 * Real.cosh b * s / 2) *
              Real.exp (b * |(x' : ℝ)| / (N : ℝ)) +
            2 * Real.exp (α * b ^ 2 * Real.cosh b * s / 2) *
              Real.exp (b * |(x : ℝ)| / (N : ℝ)) := add_le_add hs1 hs2
      _ ≤ Cexp * Real.exp (b * |(x' : ℝ)| / (N : ℝ)) +
            Cexp * Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by gcongr
      _ = _ := by ring
  refine hts.trans ?_
  calc supB * ((∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x' - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) +
        ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)))
      ≤ supB * (Cexp * (Real.exp (b * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (b * |(x : ℝ)| / (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum12 (by dsimp only [supB, Csp]; positivity)
    _ = _ := by dsimp only [supB]; ring

/-- Rescaled temporal difference supremum and weighted `ℓ²` bound: for `0 ≤ s₁ ≤ s₂ ≤ T`,
`N * |p_{N² s₂}(x - y) - p_{N² s₁}(x - y)| ≤ C_tm * (s₂ - s₁)^(1/4) * (s₁ + N⁻²)^(-(3/4))`
and `N * ∑' y, (Δp)^2 exp(b |y|/N) ≤ ...`. -/
lemma tsum_sq_discreteHeatKernel_sub_time_rescaled_le {α T b s₁ s₂ : ℝ} (hα : 0 < α)
    (hb : 0 ≤ b) (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2T : s₂ ≤ T) {N : ℕ} (hN : 1 ≤ N)
    (x : ℤ) :
    let Ctm : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp : ℝ := 2 * Real.exp (α * b ^ 2 * Real.cosh b * T / 2)
    (∀ y : ℤ, (N : ℝ) *
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)| ≤
        Ctm * (s₂ - s₁) ^ (1 / 4 : ℝ) * (s₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))) ∧
      (∑' y : ℤ, (N : ℝ) *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
        2 * Ctm * Cexp * (s₂ - s₁) ^ (1 / 4 : ℝ) * (s₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) *
          Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
  intro Ctm Cexp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ1 : 0 ≤ (N : ℝ) ^ 2 * s₁ := mul_nonneg (sq_nonneg _) hs1
  have hτ12 : (N : ℝ) ^ 2 * s₁ ≤ (N : ℝ) ^ 2 * s₂ :=
    mul_le_mul_of_nonneg_left hs12 (sq_nonneg _)
  have hsup : ∀ y : ℤ, (N : ℝ) *
      |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)| ≤
      Ctm * (s₂ - s₁) ^ (1 / 4 : ℝ) * (s₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) := fun y ↦ by
    have htm := DiscreteHeat.abs_discreteHeatKernel_sub_time_le hα hτ1 hτ12
      (u := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (x - y)
    have hu1 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    have hu2 : -((1 : ℝ) + 1 / 2) / 2 = -(3 / 4 : ℝ) := by norm_num
    rw [hu1, hu2] at htm
    have hdiff_rpow : ((N : ℝ) ^ 2 * s₂ - (N : ℝ) ^ 2 * s₁) ^ (1 / 4 : ℝ) =
        (N : ℝ) ^ (1 / 2 : ℝ) * (s₂ - s₁) ^ (1 / 4 : ℝ) := by
      rw [← mul_sub, Real.mul_rpow (sq_nonneg _) (sub_nonneg.mpr hs12),
        ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [hdiff_rpow] at htm
    have hpow_le := one_add_mul_sq_rpow_neg_le hα hs1 (p := (3 / 4 : ℝ)) (by norm_num) hN
    have hN_pow : (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ)))) = 1 := by
      calc (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))))
          = (N : ℝ) ^ (1 : ℝ) *
              ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ)))) := by
              rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (1 / 2 : ℝ) + -(2 * (3 / 4 : ℝ))) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, add_assoc]
        _ = (N : ℝ) ^ (0 : ℝ) := by norm_num
        _ = 1 := Real.rpow_zero _
    calc (N : ℝ) * |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)|
        ≤ (N : ℝ) * ((8 * α ^ (1 / 4 : ℝ)) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (s₂ - s₁) ^ (1 / 4 : ℝ)) *
            (1 + α * ((N : ℝ) ^ 2 * s₁)) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left htm hN_pos.le
      _ ≤ (N : ℝ) * ((8 * α ^ (1 / 4 : ℝ)) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (s₂ - s₁) ^ (1 / 4 : ℝ)) *
            ((min 1 α) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))) *
              (s₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)))) := by gcongr
      _ = ((N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 * (3 / 4 : ℝ))))) *
            (Ctm * (s₂ - s₁) ^ (1 / 4 : ℝ) *
              (s₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))) := by
            dsimp only [Ctm]; ring
      _ = _ := by rw [hN_pow, one_mul]
  refine ⟨hsup, ?_⟩
  let supB : ℝ := Ctm * (s₂ - s₁) ^ (1 / 4 : ℝ) * (s₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))
  have hs1_bd := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hs1 hb hN x
  have hs2_bd := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα (hs1.trans hs12) hb hN x
  have hsum_t : ∀ s : ℝ, 0 ≤ s → Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ)) := fun s hs ↦ by
    have hbase := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * s)
      (b / (N : ℝ))).comp_injective (show Function.Injective (fun y : ℤ ↦ x - y) from
        fun y₁ y₂ h ↦ by dsimp only at h; omega)
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      (fun y ↦ ?_) (hbase.mul_left (Real.exp (b * |(x : ℝ)| / (N : ℝ))))
    have htri : |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := by
      have h1 : (y : ℝ) = (x : ℝ) - ((x - y : ℤ) : ℝ) := by push_cast; ring
      calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by rw [h1]
        _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        _ = |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := add_comm _ _
    have hexp_le : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
          Real.exp ((b / (N : ℝ)) * |((x - y : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul : (b / (N : ℝ)) * |(y : ℝ)| ≤
          (b / (N : ℝ)) * (|((x - y : ℤ) : ℝ)| + |(x : ℝ)|) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg hb hN_pos.le)
      linarith [show b * |(y : ℝ)| / (N : ℝ) = (b / (N : ℝ)) * |(y : ℝ)| by ring,
        show b * |(x : ℝ)| / (N : ℝ) + (b / (N : ℝ)) * |((x - y : ℤ) : ℝ)| =
          (b / (N : ℝ)) * (|((x - y : ℤ) : ℝ)| + |(x : ℝ)|) by ring]
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
            (Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
              Real.exp ((b / (N : ℝ)) * |((x - y : ℤ) : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hexp_le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by dsimp only [Function.comp_def]; ring
  have hs_k2 := hsum_t s₂ (hs1.trans hs12)
  have hs_k1 := hsum_t s₁ hs1
  have hsum_add := (hs_k2.add hs_k1).mul_left supB
  have hpt : ∀ y : ℤ, (N : ℝ) *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)) ^ 2 *
      Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
      supB * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) := fun y ↦ by
    have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * s₂) (x - y)
    have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * s₁) (x - y)
    have habs_le : |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)| ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) +
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y) := by
      rw [abs_le]; constructor <;> linarith
    have hsq : (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)) ^ 2 =
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)| *
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)| := by
      rw [← sq, sq_abs]
    calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        = ((N : ℝ) * |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)|) *
          |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)| *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by rw [hsq]; ring
      _ ≤ (supB * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y))) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hsup y) habs_le (abs_nonneg _) (by dsimp only [supB, Ctm]; positivity))
            (Real.exp_pos _).le
      _ = _ := by ring
  have hsum_lhs : Summable fun y : ℤ ↦ (N : ℝ) *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) -
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y)) ^ 2 *
      Real.exp (b * |(y : ℝ)| / (N : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (mul_nonneg hN_pos.le (sq_nonneg _)) (Real.exp_pos _).le)
      hpt hsum_add
  have hts := hsum_lhs.tsum_le_tsum hpt hsum_add
  rw [tsum_mul_left, hs_k2.tsum_add hs_k1] at hts
  have hsum12 : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) +
      (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
      2 * Cexp * Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
    have h1 : 2 * Real.exp (α * b ^ 2 * Real.cosh b * s₁ / 2) ≤ Cexp := by
      dsimp only [Cexp]; gcongr; exact hs12.trans hs2T
    have h2 : 2 * Real.exp (α * b ^ 2 * Real.cosh b * s₂ / 2) ≤ Cexp := by
      dsimp only [Cexp]; gcongr
    calc _ ≤ 2 * Real.exp (α * b ^ 2 * Real.cosh b * s₂ / 2) *
              Real.exp (b * |(x : ℝ)| / (N : ℝ)) +
            2 * Real.exp (α * b ^ 2 * Real.cosh b * s₁ / 2) *
              Real.exp (b * |(x : ℝ)| / (N : ℝ)) := add_le_add hs2_bd hs1_bd
      _ ≤ Cexp * Real.exp (b * |(x : ℝ)| / (N : ℝ)) +
            Cexp * Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by gcongr
      _ = _ := by ring
  refine hts.trans ?_
  calc supB * ((∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) +
        ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)))
      ≤ supB * (2 * Cexp * Real.exp (b * |(x : ℝ)| / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum12 (by dsimp only [supB, Ctm]; positivity)
    _ = _ := by dsimp only [supB]; ring

/-- Rescaled single-kernel Nash supremum and weighted `ℓ²` bound: for `0 ≤ s ≤ T`,
`N * p_{N² s}(x - y) ≤ 2 (min 1 α)^(-(1/2)) (s + N⁻²)^(-(1/2))` and
`N * ∑' y, p_{N² s}(x - y)^2 exp(b |y|/N) ≤ ...`. -/
lemma tsum_sq_discreteHeatKernel_rescaled_le {α T b s : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) {N : ℕ} (hN : 1 ≤ N) (x : ℤ) :
    let Cn : ℝ := 2 * (min 1 α) ^ (-(1 / 2 : ℝ))
    let Cexp : ℝ := 2 * Real.exp (α * b ^ 2 * Real.cosh b * T / 2)
    (∀ y : ℤ, (N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) ≤
        Cn * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))) ∧
      (∑' y : ℤ, (N : ℝ) *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
        Cn * Cexp * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) *
          Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
  intro Cn Cexp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ : 0 ≤ (N : ℝ) ^ 2 * s := mul_nonneg (sq_nonneg _) hs0
  have hsup : ∀ y : ℤ, (N : ℝ) *
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) ≤
      Cn * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) := fun y ↦ by
    have hn := DiscreteHeat.discreteHeatKernel_le_nash hα hτ (x - y)
    have hpow := one_add_mul_sq_rpow_neg_le hα hs0 (p := (1 / 2 : ℝ)) (by norm_num) hN
    have hN_eq : (N : ℝ) * (N : ℝ) ^ (-(2 * (1 / 2 : ℝ))) = 1 := by
      rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      exact mul_inv_cancel₀ hN_pos.ne'
    calc (N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)
        ≤ (N : ℝ) * (2 * (1 + α * ((N : ℝ) ^ 2 * s)) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hn hN_pos.le
      _ ≤ (N : ℝ) * (2 * ((min 1 α) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(2 * (1 / 2 : ℝ))) *
            (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)))) := by gcongr
      _ = ((N : ℝ) * (N : ℝ) ^ (-(2 * (1 / 2 : ℝ)))) *
            (Cn * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))) := by
            dsimp only [Cn]; ring
      _ = _ := by rw [hN_eq, one_mul]
  refine ⟨hsup, ?_⟩
  let supB : ℝ := Cn * (s + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))
  have hs_bd := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hs0 hb hN x
  have hsum_k : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by
    have hbase := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * s)
      (b / (N : ℝ))).comp_injective (show Function.Injective (fun y : ℤ ↦ x - y) from
        fun y₁ y₂ h ↦ by dsimp only at h; omega)
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      (fun y ↦ ?_) (hbase.mul_left (Real.exp (b * |(x : ℝ)| / (N : ℝ))))
    have htri : |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := by
      have h1 : (y : ℝ) = (x : ℝ) - ((x - y : ℤ) : ℝ) := by push_cast; ring
      calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by rw [h1]
        _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        _ = |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := add_comm _ _
    have hexp_le : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
          Real.exp ((b / (N : ℝ)) * |((x - y : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul : (b / (N : ℝ)) * |(y : ℝ)| ≤
          (b / (N : ℝ)) * (|((x - y : ℤ) : ℝ)| + |(x : ℝ)|) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg hb hN_pos.le)
      linarith [show b * |(y : ℝ)| / (N : ℝ) = (b / (N : ℝ)) * |(y : ℝ)| by ring,
        show b * |(x : ℝ)| / (N : ℝ) + (b / (N : ℝ)) * |((x - y : ℤ) : ℝ)| =
          (b / (N : ℝ)) * (|((x - y : ℤ) : ℝ)| + |(x : ℝ)|) by ring]
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
            (Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
              Real.exp ((b / (N : ℝ)) * |((x - y : ℤ) : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hexp_le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by dsimp only [Function.comp_def]; ring
  have hsum_rhs := hsum_k.mul_left supB
  have hpt : ∀ y : ℤ, (N : ℝ) *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
      Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
      supB * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) := fun y ↦ by
    have hp := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * s) (x - y)
    calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        = ((N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
            Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by ring
      _ ≤ supB * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
            Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by gcongr; exact hsup y
      _ = _ := by ring
  have hsum_lhs : Summable fun y : ℤ ↦ (N : ℝ) *
      (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y)) ^ 2 *
      Real.exp (b * |(y : ℝ)| / (N : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (mul_nonneg hN_pos.le (sq_nonneg _)) (Real.exp_pos _).le)
      hpt hsum_rhs
  have hts := hsum_lhs.tsum_le_tsum hpt hsum_rhs
  rw [tsum_mul_left] at hts
  have hCexp : 2 * Real.exp (α * b ^ 2 * Real.cosh b * s / 2) ≤ Cexp := by
    dsimp only [Cexp]; gcongr
  refine hts.trans ?_
  calc supB * ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
      ≤ supB * (2 * Real.exp (α * b ^ 2 * Real.cosh b * s / 2) *
          Real.exp (b * |(x : ℝ)| / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hs_bd (by dsimp only [supB, Cn]; positivity)
    _ ≤ supB * (Cexp * Real.exp (b * |(x : ℝ)| / (N : ℝ))) := by gcongr
    _ = _ := by dsimp only [supB]; ring

/-- FTC integral bound for `r ↦ (τ - r + δ)^(-(3/4))` on `[a, τ]` (`δ > 0`):
`∫ r in a..τ, (τ - r + δ)^(-(3/4)) ≤ 4 * (τ - a)^(1/4)`. -/
lemma integral_sub_add_rpow_neg_three_fourths_le {a τ δ : ℝ} (haτ : a ≤ τ) (hδ : 0 < δ) :
    ∫ r in a..τ, (τ - r + δ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (τ - a) ^ (1 / 4 : ℝ) := by
  let F : ℝ → ℝ := fun r ↦ -4 * (τ - r + δ) ^ (1 / 4 : ℝ)
  have hderiv : ∀ r ∈ uIcc a τ,
      HasDerivAt F ((τ - r + δ) ^ (-(3 / 4 : ℝ))) r := fun r hr ↦ by
    have hr_le : r ≤ τ := by
      rw [uIcc_of_le haτ] at hr; exact hr.2
    have hpos : 0 < τ - r + δ := by linarith
    have hlin : HasDerivAt (fun x ↦ τ - x + δ) (-1) r := by
      simpa using ((hasDerivAt_const r τ).sub (hasDerivAt_id r)).add_const δ
    have hrp := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ))
      (Or.inl hpos.ne')).comp r hlin
    refine (hrp.const_mul (-4)).congr_deriv ?_
    have hexp : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
    rw [hexp]; ring
  have hint : IntervalIntegrable (fun r ↦ (τ - r + δ) ^ (-(3 / 4 : ℝ))) volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haτ]
    exact ContinuousOn.rpow_const
      (by fun_prop) fun r hr ↦ Or.inl (by linarith [hr.2])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  dsimp only [F]
  rw [sub_self, zero_add]
  have hsub_add : (τ - a + δ) ^ (1 / 4 : ℝ) - δ ^ (1 / 4 : ℝ) ≤ (τ - a) ^ (1 / 4 : ℝ) := by
    have hx_nn : 0 ≤ τ - a := sub_nonneg.mpr haτ
    have h1 : τ - a + δ ≤ ((τ - a) ^ (1 / 4 : ℝ) + δ ^ (1 / 4 : ℝ)) ^ 4 := by
      have hA : ((τ - a) ^ (1 / 4 : ℝ)) ^ 4 = τ - a := by
        rw [← Real.rpow_natCast ((τ - a) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_nn]
        norm_num
      have hB : (δ ^ (1 / 4 : ℝ)) ^ 4 = δ := by
        rw [← Real.rpow_natCast (δ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hδ.le]
        norm_num
      have h0 : 0 ≤ (τ - a) ^ (1 / 4 : ℝ) := by positivity
      have h1 : 0 ≤ δ ^ (1 / 4 : ℝ) := by positivity
      calc τ - a + δ = ((τ - a) ^ (1 / 4 : ℝ)) ^ 4 + (δ ^ (1 / 4 : ℝ)) ^ 4 := by rw [hA, hB]
        _ ≤ ((τ - a) ^ (1 / 4 : ℝ) + δ ^ (1 / 4 : ℝ)) ^ 4 := by
            nlinarith [sq_nonneg ((τ - a) ^ (1 / 4 : ℝ)), sq_nonneg (δ ^ (1 / 4 : ℝ)),
              mul_nonneg h0 h1]
    have hrp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hpow4 : (((τ - a) ^ (1 / 4 : ℝ) + δ ^ (1 / 4 : ℝ)) ^ 4) ^ (1 / 4 : ℝ) =
        (τ - a) ^ (1 / 4 : ℝ) + δ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  linarith

/-- FTC integral bound for `r ↦ (τ - r + δ)^(-(1/2))` on `[a, τ]` (`δ > 0`):
`∫ r in a..τ, (τ - r + δ)^(-(1/2)) ≤ 2 * (τ - a)^(1/2)`. -/
lemma integral_sub_add_rpow_neg_half_le {a τ δ : ℝ} (haτ : a ≤ τ) (hδ : 0 < δ) :
    ∫ r in a..τ, (τ - r + δ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (τ - a) ^ (1 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun r ↦ -2 * (τ - r + δ) ^ (1 / 2 : ℝ)
  have hderiv : ∀ r ∈ uIcc a τ,
      HasDerivAt F ((τ - r + δ) ^ (-(1 / 2 : ℝ))) r := fun r hr ↦ by
    have hr_le : r ≤ τ := by
      rw [uIcc_of_le haτ] at hr; exact hr.2
    have hpos : 0 < τ - r + δ := by linarith
    have hlin : HasDerivAt (fun x ↦ τ - x + δ) (-1) r := by
      simpa using ((hasDerivAt_const r τ).sub (hasDerivAt_id r)).add_const δ
    have hrp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl hpos.ne')).comp r hlin
    refine (hrp.const_mul (-2)).congr_deriv ?_
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hint : IntervalIntegrable (fun r ↦ (τ - r + δ) ^ (-(1 / 2 : ℝ))) volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haτ]
    exact ContinuousOn.rpow_const
      (by fun_prop) fun r hr ↦ Or.inl (by linarith [hr.2])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  dsimp only [F]
  rw [sub_self, zero_add]
  have hx_nn : 0 ≤ τ - a := sub_nonneg.mpr haτ
  have h1 : τ - a + δ ≤ ((τ - a) ^ (1 / 2 : ℝ) + δ ^ (1 / 2 : ℝ)) ^ 2 := by
    have hA : ((τ - a) ^ (1 / 2 : ℝ)) ^ 2 = τ - a := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_nn]; norm_num
    have hB : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ.le]; norm_num
    have h0 : 0 ≤ (τ - a) ^ (1 / 2 : ℝ) := by positivity
    have h1 : 0 ≤ δ ^ (1 / 2 : ℝ) := by positivity
    calc τ - a + δ = ((τ - a) ^ (1 / 2 : ℝ)) ^ 2 + (δ ^ (1 / 2 : ℝ)) ^ 2 := by rw [hA, hB]
      _ ≤ ((τ - a) ^ (1 / 2 : ℝ) + δ ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith
  have hrp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hpow2 : (((τ - a) ^ (1 / 2 : ℝ) + δ ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) =
      (τ - a) ^ (1 / 2 : ℝ) + δ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  linarith

end WeightedHolderAndKernelDiffs

/-- `microscopicCovErrorPairing` reverses sign under negation of the error kernel. -/
@[simp] lemma microscopicCovErrorPairing_neg_err (N : ℕ) (φ : ℝ → ℝ) (e : ℤ → ℤ → ℝ) :
    microscopicCovErrorPairing N φ (-e) = -microscopicCovErrorPairing N φ e := by
  simp only [microscopicCovErrorPairing_def]
  split_ifs <;> simp [Pi.neg_apply, mul_neg, tsum_neg]

end ProbabilityTheory.MicroscopicLimit
