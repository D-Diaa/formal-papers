module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Dixon–McKee Weakly Singular Discrete Volterra–Grönwall Inequalities

This module develops the theory of Dixon–McKee (1986) weakly singular discrete Volterra–Grönwall
inequalities on uniform time grids $\tau > 0$ for arbitrary singular exponent $\beta \in [0, 1)$,
together with their parabolic $\beta = 1/2$ specializations and shifted-index semigroup variants.

## Main declarations

- `sum_Icc_step_rpow_neg_le`, `sum_Icc_step_rpow_neg_mul_exp_le`: uniform-grid singular
  step-Riemann-sum bounds for $\tau (r \tau)^{-\beta}$ and its exponentially damped Laplace–Gamma
  bound $\Gamma(1 - \beta) \alpha^{\beta - 1}$.
- `weakly_singular_discrete_gronwall`, `weakly_singular_discrete_gronwall_mono`: general
  Dixon–McKee weakly singular discrete Grönwall inequalities for constant and non-decreasing
  forcing sequences.
- `weakly_singular_discrete_gronwall_shifted`: shifted-index parabolic semigroup variant with
  explicit last-step $C_0 \tau^{1 - \beta} u_{n-1}$ term.
- `weakly_singular_discrete_gronwall_half`, `weakly_singular_discrete_gronwall_shifted_half`:
  parabolic $\beta = 1/2$ specializations using $\Gamma(1/2) = \sqrt{\pi}$.
- `weakly_singular_discrete_gronwall_active_witness`, `sum_Icc_step_rpow_neg_sharp_at_one`,
  `weakly_singular_discrete_gronwall_sharp_abs_neg`,
  `weakly_singular_discrete_gronwall_sharp_A_neg`: concrete example and sharpness results.
-/

public section

section SingularKernelBounds

open MeasureTheory

private lemma sum_Icc_step_antitone_le_integral {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hf_anti : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f y ≤ f x) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, τ * f ((r : ℝ) * τ) ≤ ∫ u in (0 : ℝ)..((k : ℝ) * τ), f u := by
  have hterm : ∀ r ∈ Finset.Icc 1 k,
      τ * f ((r : ℝ) * τ) ≤ ∫ u in (((r - 1 : ℕ) : ℝ) * τ)..((r : ℝ) * τ), f u := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have ha_le_b : ((r - 1 : ℕ) : ℝ) * τ ≤ (r : ℝ) * τ := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      nlinarith
    have hdiff : (r : ℝ) * τ - ((r - 1 : ℕ) : ℝ) * τ = τ := by
      rw [Nat.cast_sub hr1, Nat.cast_one]
      ring
    have hconst : τ * f ((r : ℝ) * τ) =
        ∫ _u in (((r - 1 : ℕ) : ℝ) * τ)..((r : ℝ) * τ), f ((r : ℝ) * τ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
    rw [hconst, intervalIntegral.integral_of_le ha_le_b, intervalIntegral.integral_of_le ha_le_b]
    refine setIntegral_mono_on continuous_const.integrableOn_Ioc
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le_b).mp (hf_int _ _))
      measurableSet_Ioc fun u hu ↦ ?_
    have hnn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * τ := by positivity
    exact hf_anti (lt_of_le_of_lt hnn hu.1) hu.2
  have hsum_int : ∀ m : ℕ,
      ∑ r ∈ Finset.Icc 1 m, ∫ u in (((r - 1 : ℕ) : ℝ) * τ)..((r : ℝ) * τ), f u =
        ∫ u in (0 : ℝ)..((m : ℝ) * τ), f u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, add_comm]
      simpa [Nat.add_sub_cancel] using intervalIntegral.integral_add_adjacent_intervals
        (hf_int 0 ((m : ℝ) * τ)) (hf_int ((m : ℝ) * τ) (((m + 1 : ℕ) : ℝ) * τ))
  exact (Finset.sum_le_sum hterm).trans_eq (hsum_int k)

/-- On a uniform grid of step $\tau > 0$ with exponent $\beta \in [0, 1)$, the right-endpoint
Riemann sum of $u^{-\beta}$ satisfies
$\sum_{r=1}^k \tau (r \tau)^{-\beta} \le \frac{(k \tau)^{1 - \beta}}{1 - \beta}$. -/
theorem sum_Icc_step_rpow_neg_le {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, τ * ((r : ℝ) * τ) ^ (-β) ≤ ((k : ℝ) * τ) ^ (1 - β) / (1 - β) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume a b := fun a b ↦
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hanti : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → y ^ (-β) ≤ x ^ (-β) := fun x y hx hxy ↦ by
    rw [Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx β) (Real.rpow_le_rpow hx.le hxy hβ0)
  calc
    ∑ r ∈ Finset.Icc 1 k, τ * ((r : ℝ) * τ) ^ (-β)
        ≤ ∫ u in (0 : ℝ)..((k : ℝ) * τ), u ^ (-β) :=
      sum_Icc_step_antitone_le_integral hτ hint hanti k
    _ = ((k : ℝ) * τ) ^ (1 - β) / (1 - β) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
        show -β + 1 = 1 - β by ring]

/-- On a uniform grid of step $\tau > 0$ with exponent $\beta \in [0, 1)$ and damping
$\alpha > 0$, the exponentially weighted singular Riemann sum satisfies
$\sum_{r=1}^k \tau (r \tau)^{-\beta} e^{-\alpha r \tau} \le
\Gamma(1 - \beta)\,\alpha^{\beta - 1}$. -/
theorem sum_Icc_step_rpow_neg_mul_exp_le {τ β α : ℝ} (hτ : 0 < τ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα : 0 < α) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, τ * ((r : ℝ) * τ) ^ (-β) * Real.exp (-α * ((r : ℝ) * τ)) ≤
      Real.Gamma (1 - β) * α ^ (β - 1) := by
  let f : ℝ → ℝ := fun u ↦ u ^ (-β) * Real.exp (-α * u)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-α * u)).continuousOn
  have hf_anti : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f y ≤ f x := fun x y hx hxy ↦ by
    have h1 : y ^ (-β) ≤ x ^ (-β) := by
      rw [Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx β) (Real.rpow_le_rpow hx.le hxy hβ0)
    have h2 : Real.exp (-α * y) ≤ Real.exp (-α * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  have hf_Ioi : IntegrableOn f (Set.Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := 1 - β) (by linarith)
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 - β) - 1)) 0 hα).mpr (by simpa using hg)
    have heq : Set.EqOn (fun u : ℝ ↦ α ^ β * (Real.exp (-(α * u)) * (α * u) ^ ((1 - β) - 1)))
        f (Set.Ioi 0) := by
      intro u hu
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hpow : α ^ β * α ^ (-β) = 1 := by
        rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]
      dsimp only
      rw [show (1 - β) - 1 = -β by ring, Real.mul_rpow hα.le hu_pos.le,
        show -(α * u) = -α * u by ring]
      calc
        α ^ β * (Real.exp (-α * u) * (α ^ (-β) * u ^ (-β)))
            = Real.exp (-α * u) * ((α ^ β * α ^ (-β)) * u ^ (-β)) := by ring
        _ = f u := by rw [hpow, one_mul, mul_comm]
    exact IntegrableOn.congr_fun (hcomp.const_mul (α ^ β)) heq measurableSet_Ioi
  have hIoc_le : ∫ u in (0 : ℝ)..((k : ℝ) * τ), f u ≤ ∫ u in Set.Ioi (0 : ℝ), f u := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_mono_set hf_Ioi ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
  have hIoi_eq : ∫ u in Set.Ioi (0 : ℝ), f u = Real.Gamma (1 - β) * α ^ (β - 1) := by
    have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - β) (r := α) (by linarith) hα
    have hcongr : ∫ u in Set.Ioi (0 : ℝ), f u =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 - β) - 1) * Real.exp (-(α * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [f, show (1 - β) - 1 = -β by ring, neg_mul]
    rw [hcongr, hgamma, one_div, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le,
      show -(1 - β) = β - 1 by ring, mul_comm]
  calc
    ∑ r ∈ Finset.Icc 1 k, τ * ((r : ℝ) * τ) ^ (-β) * Real.exp (-α * ((r : ℝ) * τ))
        = ∑ r ∈ Finset.Icc 1 k, τ * f ((r : ℝ) * τ) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [f]; ring
    _ ≤ ∫ u in (0 : ℝ)..((k : ℝ) * τ), f u :=
      sum_Icc_step_antitone_le_integral hτ hf_int hf_anti k
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), f u := hIoc_le
    _ = Real.Gamma (1 - β) * α ^ (β - 1) := hIoi_eq

end SingularKernelBounds

section WeaklySingularGronwall

private lemma weakly_singular_discrete_gronwall_nonneg {u : ℕ → ℝ} {A B τ β : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hu_nn : ∀ n ≤ N, 0 ≤ u n)
    (hu : ∀ n ≤ N,
      u n ≤ A + B * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * A * Real.exp ((2 * B * Real.Gamma (1 - β)) ^ (1 / (1 - β)) * ((n : ℝ) * τ)) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · intro n hn
    have h1 := hu n hn
    have h1m : 1 / (1 - β) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hβ1.ne')
    rw [zero_mul, add_zero] at h1
    rw [mul_zero, zero_mul, Real.zero_rpow h1m, zero_mul, Real.exp_zero, mul_one]
    linarith
  have h1m_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hGamma_pos : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1m_pos
  let α : ℝ := (2 * B * Real.Gamma (1 - β)) ^ (1 / (1 - β))
  have hα : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  let w : ℕ → ℝ := fun j ↦ Real.exp (-α * ((j : ℝ) * τ)) * u j
  let M : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one w
  have hw_le_M : ∀ j ≤ N, w j ≤ M := fun j hj ↦
    Finset.le_sup' w (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hM_nn : 0 ≤ M :=
    (mul_nonneg (Real.exp_pos _).le (hu_nn 0 (Nat.zero_le N))).trans (hw_le_M 0 (Nat.zero_le N))
  have hB_half : B * (Real.Gamma (1 - β) * α ^ (β - 1)) = 1 / 2 := by
    have hα_pow : α ^ (β - 1) = (2 * B * Real.Gamma (1 - β))⁻¹ := by
      dsimp only [α]
      rw [← Real.rpow_mul (by positivity),
        show (1 / (1 - β)) * (β - 1) = -1 by field_simp [h1m_pos.ne']; ring,
        Real.rpow_neg_one]
    rw [hα_pow]
    field_simp [hBpos.ne', hGamma_pos.ne']
  have hstep : ∀ k ≤ N, w k ≤ A + (1 / 2) * M := by
    intro k hk
    have hk_le := hu k hk
    have hkd_nn : 0 ≤ (k : ℝ) * τ := by positivity
    have hexp_le1 : Real.exp (-α * ((k : ℝ) * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hmul : w k ≤ Real.exp (-α * ((k : ℝ) * τ)) * A +
        B * ∑ j ∈ Finset.range k,
          τ * (((k - j : ℕ) : ℝ) * τ) ^ (-β) *
            (Real.exp (-α * (((k - j : ℕ) : ℝ) * τ)) * w j) := by
      have h1 := mul_le_mul_of_nonneg_left hk_le (Real.exp_pos (-α * ((k : ℝ) * τ))).le
      refine h1.trans_eq ?_
      rw [mul_add]
      congr 1
      rw [← mul_assoc, mul_comm (Real.exp (-α * ((k : ℝ) * τ))) B, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_range.mp hj).le
      have hsub_cast : ((k - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hjk
      have hexp_split : Real.exp (-α * ((k : ℝ) * τ)) =
          Real.exp (-α * (((k - j : ℕ) : ℝ) * τ)) * Real.exp (-α * ((j : ℝ) * τ)) := by
        rw [← Real.exp_add]
        congr 1
        rw [← hsub_cast]
        ring
      simp only [w]
      rw [hexp_split]
      ring
    have hsum_le : ∑ j ∈ Finset.range k,
        τ * (((k - j : ℕ) : ℝ) * τ) ^ (-β) *
          (Real.exp (-α * (((k - j : ℕ) : ℝ) * τ)) * w j) ≤
        M * ∑ r ∈ Finset.Icc 1 k,
          τ * ((r : ℝ) * τ) ^ (-β) * Real.exp (-α * ((r : ℝ) * τ)) := by
      have hle1 : ∑ j ∈ Finset.range k,
          τ * (((k - j : ℕ) : ℝ) * τ) ^ (-β) *
            (Real.exp (-α * (((k - j : ℕ) : ℝ) * τ)) * w j) ≤
          ∑ j ∈ Finset.range k,
            τ * (((k - j : ℕ) : ℝ) * τ) ^ (-β) *
              (Real.exp (-α * (((k - j : ℕ) : ℝ) * τ)) * M) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjN : j ≤ N := (Finset.mem_range.mp hj).le.trans hk
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw_le_M j hjN) (Real.exp_pos _).le) (by positivity)
      refine hle1.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; ring
    have hsum_bd := hsum_le.trans
      (mul_le_mul_of_nonneg_left (sum_Icc_step_rpow_neg_mul_exp_le hτ hβ0 hβ1 hα k) hM_nn)
    have hBsum : B * (M * (Real.Gamma (1 - β) * α ^ (β - 1))) = (1 / 2) * M := by
      calc
        B * (M * (Real.Gamma (1 - β) * α ^ (β - 1)))
            = (B * (Real.Gamma (1 - β) * α ^ (β - 1))) * M := by ring
        _ = (1 / 2) * M := by rw [hB_half]
    calc
      w k ≤ Real.exp (-α * ((k : ℝ) * τ)) * A +
            B * ∑ j ∈ Finset.range k,
              τ * (((k - j : ℕ) : ℝ) * τ) ^ (-β) *
                (Real.exp (-α * (((k - j : ℕ) : ℝ) * τ)) * w j) := hmul
      _ ≤ 1 * A + B * (M * (Real.Gamma (1 - β) * α ^ (β - 1))) := by gcongr
      _ = A + (1 / 2) * M := by rw [one_mul, hBsum]
  have hM_le : M ≤ 2 * A := by
    have h1 : M ≤ A + (1 / 2) * M := by
      dsimp only [M]
      rw [Finset.sup'_le_iff]
      intro k hk
      exact hstep k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    linarith
  intro n hn
  have hwn : Real.exp (-α * ((n : ℝ) * τ)) * u n ≤ 2 * A := (hw_le_M n hn).trans hM_le
  have h2 := mul_le_mul_of_nonneg_left hwn (Real.exp_pos (α * ((n : ℝ) * τ))).le
  rw [← mul_assoc, ← Real.exp_add, show α * ((n : ℝ) * τ) + -α * ((n : ℝ) * τ) = 0 by ring,
    Real.exp_zero, one_mul, mul_comm (Real.exp _)] at h2
  exact h2

/-- **Dixon–McKee weakly singular discrete Volterra–Grönwall inequality**: if $A \ge 0$, $B \ge 0$,
$\tau > 0$, $\beta \in [0, 1)$, and $u : \mathbb{N} \to \mathbb{R}$ satisfies
$u_n \le A + B \sum_{j=0}^{n-1} \tau ((n - j)\tau)^{-\beta} u_j$ for all $n \le N$, then
$u_n \le 2 A \exp\bigl((2 B \Gamma(1 - \beta))^{\frac{1}{1 - \beta}} n \tau\bigr)$ for all
$n \le N$. -/
theorem weakly_singular_discrete_gronwall {u : ℕ → ℝ} {A B τ β : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hu : ∀ n ≤ N,
      u n ≤ A + B * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * A * Real.exp ((2 * B * Real.Gamma (1 - β)) ^ (1 / (1 - β)) * ((n : ℝ) * τ)) := by
  let v : ℕ → ℝ := fun n ↦ max (u n) 0
  have hv_nn : ∀ n ≤ N, 0 ≤ v n := fun n _ ↦ le_max_right _ _
  have hv : ∀ n ≤ N,
      v n ≤ A + B * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j := by
    intro n hn
    have hsum_nn : 0 ≤ B * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j :=
      mul_nonneg hB (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (le_max_right _ _))
    refine max_le ?_ (by linarith)
    refine (hu n hn).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hB) A)
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  intro n hn
  exact (le_max_left (u n) 0).trans
    (weakly_singular_discrete_gronwall_nonneg hA hB hτ hβ0 hβ1 hv_nn hv n hn)

/-- **Dixon–McKee weakly singular discrete Grönwall inequality with non-decreasing forcing**: if
$a_0 \ge 0$ and $a$ is non-decreasing on $\{0, \dots, N\}$, $B \ge 0$, $\tau > 0$,
$\beta \in [0, 1)$, and $u_n \le a_n + B \sum_{j=0}^{n-1} \tau ((n - j)\tau)^{-\beta} u_j$ for
all $n \le N$, then
$u_n \le 2 a_n \exp\bigl((2 B \Gamma(1 - \beta))^{\frac{1}{1 - \beta}} n \tau\bigr)$ for all
$n \le N$. -/
theorem weakly_singular_discrete_gronwall_mono {u a : ℕ → ℝ} {B τ β : ℝ} {N : ℕ}
    (ha0 : 0 ≤ a 0) (ha_mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j)
    (hB : 0 ≤ B) (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hu : ∀ n ≤ N,
      u n ≤ a n + B * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * a n * Real.exp ((2 * B * Real.Gamma (1 - β)) ^ (1 / (1 - β)) * ((n : ℝ) * τ)) := by
  intro m hm
  have ham : 0 ≤ a m := ha0.trans (ha_mono 0 m (Nat.zero_le m) hm)
  refine weakly_singular_discrete_gronwall ham hB hτ hβ0 hβ1 (N := m) (fun n hn ↦ ?_) m le_rfl
  exact (hu n (hn.trans hm)).trans (add_le_add_left (ha_mono n m hn hm) _)

/-- **Shifted-index parabolic semigroup weakly singular discrete Grönwall inequality**: if
$A, C_0, B \ge 0$, $\tau > 0$, $\beta \in [0, 1)$, $u_0 \le A$, and for all $1 \le n \le N$,
$u_n \le A + C_0 \tau^{1 - \beta} u_{n-1} +
B \sum_{j=0}^{n-2} \tau ((n - 1 - j)\tau)^{-\beta} u_j$, then for all $n \le N$,
$u_n \le 2 A \exp\bigl((2 \max(C_0, 2^\beta B) \Gamma(1 - \beta))^{\frac{1}{1 - \beta}}
n \tau\bigr)$. -/
theorem weakly_singular_discrete_gronwall_shifted {u : ℕ → ℝ} {A C₀ B τ β : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hu0 : u 0 ≤ A)
    (hu : ∀ n, 1 ≤ n → n ≤ N →
      u n ≤ A + C₀ * τ ^ (1 - β) * u (n - 1) +
        B * ∑ j ∈ Finset.range (n - 1), τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * A *
        Real.exp ((2 * max C₀ ((2 : ℝ) ^ β * B) * Real.Gamma (1 - β)) ^ (1 / (1 - β)) *
          ((n : ℝ) * τ)) := by
  let v : ℕ → ℝ := fun n ↦ max (u n) 0
  let B' : ℝ := max C₀ ((2 : ℝ) ^ β * B)
  have hB' : 0 ≤ B' := le_max_of_le_left hC₀
  have hv_le : ∀ n ≤ N,
      v n ≤ A + B' * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j := by
    intro n hn
    have hsum_nn : 0 ≤ B' * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j :=
      mul_nonneg hB' (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (le_max_right _ _))
    refine max_le ?_ (by linarith)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact hu0
    have hsplit : ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j =
        (∑ j ∈ Finset.range (n - 1), τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j) +
          τ ^ (1 - β) * v (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hsub1 : m.succ - m = 1 := by omega
      rw [Finset.sum_range_succ, Nat.succ_sub_one, hsub1, Nat.cast_one, one_mul,
        show τ * τ ^ (-β) * v m = (τ ^ (1 : ℝ) * τ ^ (-β)) * v m by rw [Real.rpow_one],
        ← Real.rpow_add hτ, show (1 : ℝ) + -β = 1 - β by ring]
    have hlast : C₀ * τ ^ (1 - β) * u (n - 1) ≤ B' * (τ ^ (1 - β) * v (n - 1)) := by
      have h1 : C₀ * τ ^ (1 - β) * u (n - 1) ≤ C₀ * (τ ^ (1 - β) * v (n - 1)) := by
        rw [mul_assoc C₀]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hτ.le _)) hC₀
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Real.rpow_nonneg hτ.le _) (le_max_right _ _)))
    have hsum_terms : B * ∑ j ∈ Finset.range (n - 1),
          τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) * u j ≤
        B' * ∑ j ∈ Finset.range (n - 1), τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < n - 1 := Finset.mem_range.mp hj
      have hpos1 : (0 : ℝ) < ((n - 1 - j : ℕ) : ℝ) * τ := by
        have : 0 < n - 1 - j := by omega
        positivity
      have hpos2 : (0 : ℝ) < ((n - j : ℕ) : ℝ) * τ := by
        have : 0 < n - j := by omega
        positivity
      have hle_two : ((n - j : ℕ) : ℝ) * τ ≤ 2 * (((n - 1 - j : ℕ) : ℝ) * τ) := by
        have hnat : n - j ≤ 2 * (n - 1 - j) := by omega
        have hreal : ((n - j : ℕ) : ℝ) ≤ 2 * ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast hnat
        nlinarith
      have hrpow_le : (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) ≤
          (2 : ℝ) ^ β * (((n - j : ℕ) : ℝ) * τ) ^ (-β) := by
        have hbase : (((n - j : ℕ) : ℝ) * τ) ^ β ≤ 2 ^ β * (((n - 1 - j : ℕ) : ℝ) * τ) ^ β := by
          calc
            (((n - j : ℕ) : ℝ) * τ) ^ β ≤ (2 * (((n - 1 - j : ℕ) : ℝ) * τ)) ^ β :=
              Real.rpow_le_rpow hpos2.le hle_two hβ0
            _ = 2 ^ β * (((n - 1 - j : ℕ) : ℝ) * τ) ^ β :=
              Real.mul_rpow (by norm_num) hpos1.le
        rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le]
        have hpos_p1 : 0 < (((n - 1 - j : ℕ) : ℝ) * τ) ^ β := Real.rpow_pos_of_pos hpos1 β
        have hpos_p2 : 0 < (((n - j : ℕ) : ℝ) * τ) ^ β := Real.rpow_pos_of_pos hpos2 β
        rw [inv_le_iff_one_le_mul₀ hpos_p1]
        have hmul := mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hpos_p2.le)
        rw [inv_mul_cancel₀ hpos_p2.ne'] at hmul
        refine hmul.trans_eq (by ring)
      have hvj : 0 ≤ v j := le_max_right (u j) 0
      have hstep1 : B * (τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) * u j) ≤
          B * (τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) * v j) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hB
      have hstep2 : B * (τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) * v j) ≤
          ((2 : ℝ) ^ β * B) * (τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hB hτ.le)) hvj
        refine (le_of_eq ?_).trans (this.trans_eq ?_) <;> ring
      have hstep3 : ((2 : ℝ) ^ β * B) * (τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j) ≤
          B' * (τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hvj)
      exact hstep1.trans (hstep2.trans hstep3)
    calc
      u n ≤ A + C₀ * τ ^ (1 - β) * u (n - 1) +
            B * ∑ j ∈ Finset.range (n - 1), τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-β) * u j :=
        hu n hn_pos hn
      _ ≤ A + B' * (τ ^ (1 - β) * v (n - 1)) +
            B' * ∑ j ∈ Finset.range (n - 1), τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j := by
        linarith
      _ = A + B' * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * v j := by
        rw [hsplit]
        ring
  intro n hn
  exact (le_max_left (u n) 0).trans
    (weakly_singular_discrete_gronwall hA hB' hτ hβ0 hβ1 hv_le n hn)

private lemma half_exponent_simplify (B : ℝ) :
    (2 * B * Real.Gamma (1 - (1 / 2 : ℝ))) ^ (1 / (1 - (1 / 2 : ℝ))) = 4 * Real.pi * B ^ 2 := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two]
  ring_nf
  rw [Real.sq_sqrt Real.pi_nonneg]

/-- **Parabolic ($\beta = 1/2$) weakly singular discrete Volterra–Grönwall inequality**: if
$A, B \ge 0$, $\tau > 0$, and $u_n \le A + B \sum_{j=0}^{n-1} \tau ((n - j)\tau)^{-1/2} u_j$
for all $n \le N$, then $u_n \le 2 A \exp(4 \pi B^2 n \tau)$ for all $n \le N$. -/
theorem weakly_singular_discrete_gronwall_half {u : ℕ → ℝ} {A B τ : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hu : ∀ n ≤ N,
      u n ≤ A + B * ∑ j ∈ Finset.range n, τ * (((n - j : ℕ) : ℝ) * τ) ^ (-(1 / 2 : ℝ)) * u j) :
    ∀ n ≤ N, u n ≤ 2 * A * Real.exp (4 * Real.pi * B ^ 2 * ((n : ℝ) * τ)) := by
  have h := weakly_singular_discrete_gronwall (β := 1 / 2) hA hB hτ (by norm_num) (by norm_num) hu
  simpa only [half_exponent_simplify B] using h

/-- **Shifted-index parabolic ($\beta = 1/2$) weakly singular discrete Grönwall inequality**: if
$A, C_0, B \ge 0$, $\tau > 0$, $u_0 \le A$, and for all $1 \le n \le N$,
$u_n \le A + C_0 \sqrt{\tau}\,u_{n-1} +
B \sum_{j=0}^{n-2} \tau ((n - 1 - j)\tau)^{-1/2} u_j$, then for all $n \le N$,
$u_n \le 2 A \exp\bigl(4 \pi \max(C_0, \sqrt{2}\,B)^2 n \tau\bigr)$. -/
theorem weakly_singular_discrete_gronwall_shifted_half {u : ℕ → ℝ} {A C₀ B τ : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hτ : 0 < τ) (hu0 : u 0 ≤ A)
    (hu : ∀ n, 1 ≤ n → n ≤ N →
      u n ≤ A + C₀ * √τ * u (n - 1) +
        B * ∑ j ∈ Finset.range (n - 1),
          τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-(1 / 2 : ℝ)) * u j) :
    ∀ n ≤ N, u n ≤ 2 * A * Real.exp (4 * Real.pi * (max C₀ (√2 * B)) ^ 2 * ((n : ℝ) * τ)) := by
  have hsqrt : τ ^ (1 - (1 / 2 : ℝ)) = √τ := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hu' : ∀ n, 1 ≤ n → n ≤ N →
      u n ≤ A + C₀ * τ ^ (1 - (1 / 2 : ℝ)) * u (n - 1) +
        B * ∑ j ∈ Finset.range (n - 1),
          τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-(1 / 2 : ℝ)) * u j := by
    intro n hn1 hnN
    simpa only [hsqrt] using hu n hn1 hnN
  have h := weakly_singular_discrete_gronwall_shifted (β := 1 / 2)
    hA hC₀ hB hτ (by norm_num) (by norm_num) hu0 hu'
  have htwo : (2 : ℝ) ^ (1 / 2 : ℝ) = √2 := by rw [Real.sqrt_eq_rpow]
  simpa only [htwo, half_exponent_simplify (max C₀ (√2 * B))] using h

end WeaklySingularGronwall

section WitnessesAndSharpness

/-- Concrete example for $N = 2$, $\beta = 1/2$, $\tau = 1$, $A = 1$, and $B = 1$: the strictly
positive sequence $u_n = n + 1$ satisfies the hypotheses and conclusion of
`weakly_singular_discrete_gronwall`. -/
theorem weakly_singular_discrete_gronwall_active_witness :
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    (∀ n ≤ 2, 0 < u n) ∧
      (∀ n ≤ 2,
        u n ≤ 1 + 1 * ∑ j ∈ Finset.range n,
          (1 : ℝ) * (((n - j : ℕ) : ℝ) * 1) ^ (-(1 / 2 : ℝ)) * u j) ∧
      (∀ n ≤ 2, u n ≤ 2 * 1 * Real.exp (4 * Real.pi * (1 : ℝ) ^ 2 * ((n : ℝ) * 1))) := by
  intro u
  have hpos : ∀ n ≤ 2, 0 < u n := fun n _ ↦ by dsimp [u]; positivity
  have hrec : ∀ n ≤ 2,
      u n ≤ 1 + 1 * ∑ j ∈ Finset.range n,
        (1 : ℝ) * (((n - j : ℕ) : ℝ) * 1) ^ (-(1 / 2 : ℝ)) * u j := by
    intro n hn
    interval_cases n
    · norm_num [u]
    · norm_num [u]
    · simp only [u, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.cast_ofNat, mul_one, one_mul]
      norm_num
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
  exact ⟨hpos, hrec,
    weakly_singular_discrete_gronwall_half zero_le_one zero_le_one zero_lt_one hrec⟩

/-- **Sharpness at $\beta = 1$**: on unit horizon $k \tau = 1$ ($\tau = 1 / k$), the discrete
singular Riemann sum $\sum_{r=1}^k \tau (r \tau)^{-1} = \sum_{r=1}^k \frac{1}{r}$ diverges as
$k \to \infty$, so no uniform-in-$\tau$ bound holds at $\beta = 1$. -/
theorem sum_Icc_step_rpow_neg_sharp_at_one (C : ℝ) :
    ∃ k : ℕ, 0 < k ∧
      C < ∑ r ∈ Finset.Icc 1 k, (1 / (k : ℝ)) * ((r : ℝ) * (1 / (k : ℝ))) ^ (-1 : ℝ) := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (C + 1))
  let k : ℕ := m + 1
  have hk_pos : 0 < k := Nat.succ_pos m
  have hk_cast : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  refine ⟨k, hk_pos, ?_⟩
  have hsum : ∑ r ∈ Finset.Icc 1 k, (1 / (k : ℝ)) * ((r : ℝ) * (1 / (k : ℝ))) ^ (-1 : ℝ) =
      ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1) := by
    have hbij : ∑ r ∈ Finset.Icc 1 k, (1 / (k : ℝ)) * ((r : ℝ) * (1 / (k : ℝ))) ^ (-1 : ℝ) =
        ∑ i ∈ Finset.range k,
          (1 / (k : ℝ)) * (((i + 1 : ℕ) : ℝ) * (1 / (k : ℝ))) ^ (-1 : ℝ) := by
      refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, hi⟩, by omega⟩
      · intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        simp only [Nat.sub_add_cancel hr1]
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
    rw [Real.rpow_neg_one]
    push_cast
    field_simp [hk_cast, hi_ne]
  rw [hsum]
  have hm_le := hm k (Nat.le_succ m)
  linarith

/-- **Sharpness of $u_n \ge 0$ for the two-sided bound**: although the one-sided upper bound in
`weakly_singular_discrete_gronwall` holds without assuming $u_n \ge 0$, the two-sided bound
$|u_n| \le 2 A \exp(\dots)$ fails if $u_n \ge 0$ is dropped (witnessed by $A = B = \tau = 1$,
$\beta = 1/2$, $N = 0$, $u_0 = -3$). -/
theorem weakly_singular_discrete_gronwall_sharp_abs_neg :
    let u : ℕ → ℝ := fun _ ↦ -3
    (∀ n ≤ 0,
      u n ≤ 1 + 1 * ∑ j ∈ Finset.range n,
        (1 : ℝ) * (((n - j : ℕ) : ℝ) * 1) ^ (-(1 / 2 : ℝ)) * u j) ∧
      ¬ (∀ n ≤ 0, |u n| ≤ 2 * 1 * Real.exp (4 * Real.pi * (1 : ℝ) ^ 2 * ((n : ℝ) * 1))) := by
  intro u
  refine ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : n = 0 := Nat.le_zero.mp hn
    norm_num [u]
  · have h0 := h 0 le_rfl
    norm_num [u] at h0

/-- **Sharpness of $A \ge 0$**: if $A \ge 0$ is dropped in `weakly_singular_discrete_gronwall`
(even when $u_0 \le A$ and $B = 0$), the conclusion fails (witnessed by $A = -1$, $B = 0$,
$N = 0$, $u_0 = -1$). -/
theorem weakly_singular_discrete_gronwall_sharp_A_neg :
    let u : ℕ → ℝ := fun _ ↦ -1
    (∀ n ≤ 0,
      u n ≤ -1 + 0 * ∑ j ∈ Finset.range n,
        (1 : ℝ) * (((n - j : ℕ) : ℝ) * 1) ^ (-(1 / 2 : ℝ)) * u j) ∧
      ¬ (∀ n ≤ 0,
        u n ≤ 2 * (-1) * Real.exp
          ((2 * 0 * Real.Gamma (1 - (1 / 2 : ℝ))) ^ (1 / (1 - (1 / 2 : ℝ))) * ((n : ℝ) * 1))) := by
  intro u
  refine ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : n = 0 := Nat.le_zero.mp hn
    norm_num [u]
  · have h0 := h 0 le_rfl
    norm_num [u] at h0

end WitnessesAndSharpness
