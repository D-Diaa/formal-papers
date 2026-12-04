module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.MainardiWrightTransform
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Complex Zeros of One-Parameter Mittag-Leffler Functions

Establishes the existence of complex zeros of the one-parameter entire Mittag-Leffler function
$E_\alpha(z) = E_{\alpha, 1}(z)$ for every order $\alpha \in (0, 1)$, together with the
polynomial-exponent entire growth bound, real-axis positivity and monotonicity bounds, and algebraic
lower decay along $(-\infty, -1]$:

1. **Entire growth bound**: for $\alpha > 0$ and $m = \lceil \alpha^{-1} \rceil + 1$, there
   exists $C > 0$ such that $\|E_\alpha(z)\| \le C \exp(2 \|z\|^m)$ for all $z \in \mathbb{C}$.
2. **Real-axis bounds**: for $0 < \alpha < 1$, $E_\alpha(x) \ge 1$ for $x \ge 0$ (strictly greater
   than $1$ for $x > 0$), $0 < E_\alpha(x)$ for all $x \in \mathbb{R}$, $E_\alpha(-x) \le 1$ for
   $x \ge 0$, and $c / x \le E_\alpha(-x)$ for $x \ge 1$ for some constant $c > 0$.
3. **Existence of non-real complex zeros**: assuming $E_\alpha$ were nowhere vanishing on
   $\mathbb{C}$ produces a holomorphic logarithm $g$ of order at most $m + 1$, forcing $g$ to be a
   polynomial with real values along $\mathbb{R}$, which contradicts the growth and negative-axis
   lower decay of $E_\alpha$. Hence $E_\alpha(z_0) = 0$ for some $z_0 \in \mathbb{C}$ (necessarily
   with $\mathrm{Im}(z_0) \neq 0$). At $\alpha = 1$, $E_1(z) = e^z$ is zero-free.

All results are proved under standard Lean axioms.

## Main declarations

* `Complex.norm_mittagLefflerOne_le_exp_pow`: entire growth bound
  $\|E_\alpha(z)\| \le C \exp(2 \|z\|^{\lceil \alpha^{-1} \rceil + 1})$ for $\alpha > 0$.
* `Real.one_le_mittagLefflerOne_of_nonneg`, `Real.one_lt_mittagLefflerOne_of_pos`,
  `Real.mittagLefflerOne_neg_le_one`, `Real.mittagLefflerOne_neg_lower_bound`,
  `Real.mittagLefflerOne_pos_of_lt_one`: real-axis upper, lower, and positivity estimates.
* `Complex.exists_mittagLefflerOne_eq_zero_of_pos_lt_one`,
  `Complex.exists_mittagLefflerOne_eq_zero_im_ne_zero`:
  existence of non-real complex zeros of $E_\alpha$ for every $0 < \alpha < 1$.
* `Complex.mittagLefflerOne_one_ne_zero`: boundary nonvanishing witness at $\alpha = 1$.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Polynomial-Exponent Entire Growth Bound -/

private lemma factorial_mul_Gamma_le_Gamma_add (u : ℝ) (hu : 1 ≤ u) (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma u ≤ Real.Gamma (u + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have huk : 0 < u + (k : ℝ) := by positivity
    rw [show u + ((k + 1 : ℕ) : ℝ) = (u + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one huk.ne', Nat.factorial_succ, Nat.cast_mul]
    calc (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * Real.Gamma u
        = ((k : ℝ) + 1) * ((k.factorial : ℝ) * Real.Gamma u) := by push_cast; ring
      _ ≤ (u + (k : ℝ)) * Real.Gamma (u + (k : ℝ)) :=
          mul_le_mul (by linarith) ih (by positivity) (by positivity)

private lemma exists_pos_Gamma_factorial_le :
    ∃ c₀ > 0, ∀ (q : ℕ) (x : ℝ), (q : ℝ) + 1 ≤ x → (q.factorial : ℝ) * c₀ ≤ Real.Gamma x := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := fun u hu ↦
    (Real.differentiableAt_Gamma fun k hk ↦ by
      linarith [hu.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num⟩ hcont
  have hc₀ : 0 < Real.Gamma u₀ := Real.Gamma_pos_of_pos (by linarith [hu₀_mem.1])
  refine ⟨Real.Gamma u₀, hc₀, fun q x hqx ↦ ?_⟩
  let k : ℕ := ⌊x - 1⌋₊
  have hx1 : 0 ≤ x - 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hqk : q ≤ k := Nat.le_floor (by linarith)
  have hk_le : (k : ℝ) ≤ x - 1 := Nat.floor_le hx1
  have hlt_k : x - 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x - 1)
  let u : ℝ := x - (k : ℝ)
  have hu_mem : u ∈ Icc (1 : ℝ) 2 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hq_fac : (q.factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hqk
  calc (q.factorial : ℝ) * Real.Gamma u₀
      ≤ (k.factorial : ℝ) * Real.Gamma u₀ := mul_le_mul_of_nonneg_right hq_fac hc₀.le
    _ ≤ (k.factorial : ℝ) * Real.Gamma u :=
        mul_le_mul_of_nonneg_left (hu₀_min hu_mem) (Nat.cast_nonneg _)
    _ ≤ Real.Gamma (u + (k : ℝ)) := factorial_mul_Gamma_le_Gamma_add u hu_mem.1 k
    _ = Real.Gamma x := by dsimp [u]; ring_nf

/-- Polynomial-exponent entire growth bound for the one-parameter Mittag-Leffler function: for
$\alpha > 0$ and $m = \lceil \alpha^{-1} \rceil + 1$, there exists $C > 0$ such that
$\|E_\alpha(z)\| \le C \exp(2 \|z\|^m)$ for every $z \in \mathbb{C}$. -/
theorem norm_mittagLefflerOne_le_exp_pow {α : ℝ} (hα0 : 0 < α) :
    ∃ C > 0, ∀ z : ℂ,
      ‖mittagLefflerOne (α : ℂ) z‖ ≤ C * Real.exp (2 * ‖z‖ ^ (⌈α⁻¹⌉₊ + 1)) := by
  obtain ⟨c₀, hc₀, hGamma_lb⟩ := exists_pos_Gamma_factorial_le
  let m : ℕ := ⌈α⁻¹⌉₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : 1 ≤ α * (m : ℝ) := by
    have hceil : α⁻¹ ≤ (⌈α⁻¹⌉₊ : ℝ) := Nat.le_ceil α⁻¹
    have hle : α⁻¹ ≤ (m : ℝ) := hceil.trans (by exact_mod_cast Nat.le_succ _)
    calc (1 : ℝ) = α * α⁻¹ := (mul_inv_cancel₀ hα0.ne').symm
      _ ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_left hle hα0.le
  refine ⟨(m : ℝ) / c₀ * Real.exp 1, by positivity, fun z ↦ ?_⟩
  let R : ℝ := max 1 ‖z‖
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRz : ‖z‖ ≤ R := le_max_right _ _
  have hterm : ∀ n : ℕ, ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ ≤
      (R ^ m / c₀) * ((R ^ m) ^ (n / m) / ((n / m).factorial : ℝ)) := fun n ↦ by
    have hαn_pos : 0 < α * (n : ℝ) + 1 := by positivity
    have hG_real : Complex.Gamma ((α : ℂ) * n + 1) = (Real.Gamma (α * (n : ℝ) + 1) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hG_norm : ‖Complex.Gamma ((α : ℂ) * n + 1)‖ = Real.Gamma (α * (n : ℝ) + 1) := by
      rw [hG_real, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hαn_pos).le]
    have hG_q : (((n / m).factorial : ℝ) * c₀) ≤ Real.Gamma (α * (n : ℝ) + 1) := by
      refine hGamma_lb (n / m) (α * (n : ℝ) + 1) ?_
      have hmul_div : ((m * (n / m) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n m
      calc ((n / m : ℕ) : ℝ) + 1 ≤ (α * (m : ℝ)) * (n / m : ℕ) + 1 := by
            linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (n / m)) hm_ge]
        _ = α * ((m * (n / m) : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ α * (n : ℝ) + 1 := by gcongr
    have hn_le : n ≤ m * (n / m + 1) :=
      calc n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
        _ ≤ m * (n / m) + m := Nat.add_le_add_left (Nat.mod_lt n hm_pos).le _
        _ = m * (n / m + 1) := by ring
    have hpow_le : ‖z‖ ^ n ≤ R ^ m * (R ^ m) ^ (n / m) := by
      calc ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hRz n
        _ ≤ R ^ (m * (n / m + 1)) := pow_le_pow_right₀ hR1 hn_le
        _ = (R ^ m) ^ (n / m + 1) := pow_mul R m (n / m + 1)
        _ = R ^ m * (R ^ m) ^ (n / m) := by rw [pow_succ']
    rw [norm_div, norm_pow, hG_norm]
    calc ‖z‖ ^ n / Real.Gamma (α * (n : ℝ) + 1)
        ≤ (R ^ m * (R ^ m) ^ (n / m)) / (((n / m).factorial : ℝ) * c₀) :=
          div_le_div₀ (by positivity) hpow_le (by positivity) hG_q
      _ = (R ^ m / c₀) * ((R ^ m) ^ (n / m) / ((n / m).factorial : ℝ)) := by ring
  have hsum_block : ∀ N : ℕ,
      ∑ n ∈ Finset.range (m * N), ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ ≤
        (m : ℝ) * (R ^ m / c₀) * ∑ q ∈ Finset.range N, (R ^ m) ^ q / (q.factorial : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add,
        Finset.sum_range_succ (fun q ↦ (R ^ m) ^ q / (q.factorial : ℝ)) N]
      have htail : ∑ r ∈ Finset.range m,
            ‖z ^ (m * N + r) / Complex.Gamma ((α : ℂ) * ↑(m * N + r) + 1)‖ ≤
          (m : ℝ) * (R ^ m / c₀) * ((R ^ m) ^ N / (N.factorial : ℝ)) := by
        calc ∑ r ∈ Finset.range m,
              ‖z ^ (m * N + r) / Complex.Gamma ((α : ℂ) * ↑(m * N + r) + 1)‖
            ≤ ∑ _r ∈ Finset.range m,
                (R ^ m / c₀) * ((R ^ m) ^ N / (N.factorial : ℝ)) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hdiv : (m * N + r) / m = N := by
                rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
              simpa only [hdiv] using hterm (m * N + r)
          _ = (m : ℝ) * ((R ^ m / c₀) * ((R ^ m) ^ N / (N.factorial : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (m : ℝ) * (R ^ m / c₀) * ((R ^ m) ^ N / (N.factorial : ℝ)) := by ring
      calc (∑ n ∈ Finset.range (m * N), ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖) +
            ∑ r ∈ Finset.range m,
              ‖z ^ (m * N + r) / Complex.Gamma ((α : ℂ) * ↑(m * N + r) + 1)‖
          ≤ (m : ℝ) * (R ^ m / c₀) * (∑ q ∈ Finset.range N, (R ^ m) ^ q / (q.factorial : ℝ)) +
              (m : ℝ) * (R ^ m / c₀) * ((R ^ m) ^ N / (N.factorial : ℝ)) :=
            add_le_add ih htail
        _ = (m : ℝ) * (R ^ m / c₀) *
              ((∑ q ∈ Finset.range N, (R ^ m) ^ q / (q.factorial : ℝ)) +
                (R ^ m) ^ N / (N.factorial : ℝ)) := by ring
  have hsum_range : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ ≤
        (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) := by
    intro N
    have hN : N ≤ m * N := Nat.le_mul_of_pos_left N hm_pos
    have hsub : ∑ n ∈ Finset.range N, ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ ≤
        ∑ n ∈ Finset.range (m * N), ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ ↦ norm_nonneg _
    have hexp_sum : ∑ q ∈ Finset.range N, (R ^ m) ^ q / (q.factorial : ℝ) ≤ Real.exp (R ^ m) := by
      have hhas := Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (R ^ m)
      simpa only [← hhas.tsum_eq] using
        hhas.summable.sum_le_tsum (Finset.range N) fun q _ ↦ by positivity
    calc ∑ n ∈ Finset.range N, ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖
        ≤ (m : ℝ) * (R ^ m / c₀) * ∑ q ∈ Finset.range N, (R ^ m) ^ q / (q.factorial : ℝ) :=
          hsub.trans (hsum_block N)
      _ ≤ (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) :=
          mul_le_mul_of_nonneg_left hexp_sum (by positivity)
  have hnorm_sum := summable_norm_mittagLeffler_term (α := (α : ℂ)) (by simpa using hα0) 1 z
  have hml_le : ‖mittagLefflerOne (α : ℂ) z‖ ≤ (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) := by
    have htsum_le : (∑' n : ℕ, ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖) ≤
        (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) :=
      le_of_tendsto hnorm_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hsum_range)
    calc ‖mittagLefflerOne (α : ℂ) z‖
        = ‖∑' n : ℕ, z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ := by
          rw [mittagLefflerOne_def, mittagLeffler_def]
      _ ≤ ∑' n : ℕ, ‖z ^ n / Complex.Gamma ((α : ℂ) * n + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) := htsum_le
  rcases le_total ‖z‖ 1 with hz1 | hz1
  · have hR_eq : R = 1 := max_eq_left hz1
    have hexp_ge : 1 ≤ Real.exp (2 * ‖z‖ ^ m) := Real.one_le_exp (by positivity)
    calc ‖mittagLefflerOne (α : ℂ) z‖
        ≤ (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) := hml_le
      _ = ((m : ℝ) / c₀ * Real.exp 1) * 1 := by rw [hR_eq, one_pow, mul_one]; ring
      _ ≤ ((m : ℝ) / c₀ * Real.exp 1) * Real.exp (2 * ‖z‖ ^ m) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  · have hR_eq : R = ‖z‖ := max_eq_right hz1
    have hpow_le_exp : ‖z‖ ^ m ≤ Real.exp (‖z‖ ^ m) := by linarith [Real.add_one_le_exp (‖z‖ ^ m)]
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc ‖mittagLefflerOne (α : ℂ) z‖
        ≤ (m : ℝ) * (R ^ m / c₀) * Real.exp (R ^ m) := hml_le
      _ = ((m : ℝ) / c₀) * (‖z‖ ^ m * Real.exp (‖z‖ ^ m)) := by rw [hR_eq]; ring
      _ ≤ ((m : ℝ) / c₀) * (Real.exp (‖z‖ ^ m) * Real.exp (‖z‖ ^ m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le_exp (Real.exp_pos _).le) (by positivity)
      _ = ((m : ℝ) / c₀) * Real.exp (2 * ‖z‖ ^ m) := by rw [← Real.exp_add, two_mul]
      _ ≤ ((m : ℝ) / c₀ * Real.exp 1) * Real.exp (2 * ‖z‖ ^ m) := by
          have h1 : (m : ℝ) / c₀ ≤ (m : ℝ) / c₀ * Real.exp 1 :=
            le_mul_of_one_le_right (by positivity) hexp1
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end Complex

namespace Real

/-! ### Real-Axis Lower, Upper, and Positivity Bounds (`0 < α < 1`) -/

/-- Lower bound $1 \le E_\alpha(x)$ for $\alpha > 0$ and $x \ge 0$. -/
theorem one_le_mittagLefflerOne_of_nonneg {α x : ℝ} (hα0 : 0 < α) (hx : 0 ≤ x) :
    1 ≤ mittagLefflerOne α x := by
  have hsum := hasSum_mittagLeffler hα0 1 x
  rw [mittagLefflerOne_def, ← hsum.tsum_eq]
  calc (1 : ℝ) = ∑ n ∈ ({0} : Finset ℕ), x ^ n / Real.Gamma (α * (n : ℝ) + 1) := by simp
    _ ≤ ∑' n : ℕ, x ^ n / Real.Gamma (α * (n : ℝ) + 1) :=
        hsum.summable.sum_le_tsum {0} fun n _ ↦
          div_nonneg (pow_nonneg hx n) (Real.Gamma_pos_of_pos (by positivity)).le

/-- Strict lower bound $1 < E_\alpha(x)$ for $\alpha > 0$ and $x > 0$. -/
theorem one_lt_mittagLefflerOne_of_pos {α x : ℝ} (hα0 : 0 < α) (hx : 0 < x) :
    1 < mittagLefflerOne α x := by
  have hsum := hasSum_mittagLeffler hα0 1 x
  rw [mittagLefflerOne_def, ← hsum.tsum_eq]
  have hsub : 1 + x / Real.Gamma (α + 1) =
      ∑ n ∈ ({0, 1} : Finset ℕ), x ^ n / Real.Gamma (α * (n : ℝ) + 1) := by
    simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hle : ∑ n ∈ ({0, 1} : Finset ℕ), x ^ n / Real.Gamma (α * (n : ℝ) + 1) ≤
      ∑' n : ℕ, x ^ n / Real.Gamma (α * (n : ℝ) + 1) :=
    hsum.summable.sum_le_tsum {0, 1} fun n _ ↦
      div_nonneg (pow_nonneg hx.le n) (Real.Gamma_pos_of_pos (by positivity)).le
  have hterm : 0 < x / Real.Gamma (α + 1) :=
    div_pos hx (Real.Gamma_pos_of_pos (by positivity))
  linarith [hsub ▸ hle]

/-- Upper bound $E_\alpha(-x) \le 1$ for $0 < \alpha < 1$ and $x \ge 0$. -/
theorem mittagLefflerOne_neg_le_one {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    mittagLefflerOne α (-x) ≤ 1 := by
  rw [← integral_exp_mul_mWright_Ioi_eq_mittagLefflerOne hα0 hα1 (-x),
    ← integral_mWright_Ioi hα0 hα1]
  refine setIntegral_mono_on (integrableOn_exp_mul_mWright_Ioi hα0 hα1 (-x))
    (integrableOn_mWright_Ioi hα0 hα1) measurableSet_Ioi fun u hu ↦ ?_
  have hexp : Real.exp (-x * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hu])
  exact mul_le_of_le_one_left (mWright_nonneg hα0 hα1 (mem_Ioi.mp hu).le) hexp

/-- Algebraic lower decay along the negative real axis: for $0 < \alpha < 1$, there exists $c > 0$
such that $c / x \le E_\alpha(-x)$ for all $x \ge 1$. -/
theorem mittagLefflerOne_neg_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c > 0, ∀ x : ℝ, 1 ≤ x → c / x ≤ mittagLefflerOne α (-x) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  let a : ℝ := (2 * Real.Gamma (1 - α))⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have hM0 : mWright α 0 = 2 * a := by
    rw [mWright_zero_eq_inv_gamma hα0 hα1]; dsimp [a]; field_simp [hG.ne']
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.mp
    ((continuous_mWright hα0 hα1).continuousAt (x := 0)) a ha
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hM_lb : ∀ u ∈ Ioc (0 : ℝ) δ, a ≤ mWright α u := fun u hu ↦ by
    have hdist : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      dsimp only [δ] at hu
      linarith [hu.2]
    have hlt := hcont hdist
    rw [Real.dist_eq, hM0] at hlt
    linarith [(abs_lt.mp hlt).1]
  refine ⟨a * (1 - Real.exp (-δ)), mul_pos ha (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))),
    fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-x * u) * mWright α u) (Ioi 0) :=
    integrableOn_exp_mul_mWright_Ioi hα0 hα1 (-x)
  have hsub : (∫ u in Ioc (0 : ℝ) δ, Real.exp (-x * u) * mWright α u) ≤
      mittagLefflerOne α (-x) := by
    rw [← integral_exp_mul_mWright_Ioi_eq_mittagLefflerOne hα0 hα1 (-x)]
    refine setIntegral_mono_set hint_exp ?_ Ioc_subset_Ioi_self.eventuallySubset
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (mWright_nonneg hα0 hα1 (mem_Ioi.mp hu).le)
  have hmono : (∫ u in Ioc (0 : ℝ) δ, a * Real.exp (-x * u)) ≤
      ∫ u in Ioc (0 : ℝ) δ, Real.exp (-x * u) * mWright α u := by
    refine setIntegral_mono_on
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul a)
        |>.integrableOn_Ioc)
      (hint_exp.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hM_lb u hu) (Real.exp_pos _).le
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-x * s) / x) (Real.exp (-x * u)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ -x * s) (-x) u := by
      simpa using (hasDerivAt_id u).const_mul (-x)
    refine (((Real.hasDerivAt_exp _).comp u hd).neg.div_const x).congr_deriv ?_
    field_simp [hx0.ne']
  have heval : ∫ u in Ioc (0 : ℝ) δ, a * Real.exp (-x * u) =
      a * (1 - Real.exp (-x * δ)) / x := by
    rw [← intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 δ)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hexp_le : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-x * δ) := by
    have : Real.exp (-x * δ) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hbound : a * (1 - Real.exp (-δ)) / x ≤ a * (1 - Real.exp (-x * δ)) / x := by
    have : a * (1 - Real.exp (-δ)) ≤ a * (1 - Real.exp (-x * δ)) :=
      mul_le_mul_of_nonneg_left hexp_le ha.le
    exact div_le_div_of_nonneg_right this hx0.le
  exact hbound.trans ((heval ▸ hmono).trans hsub)

/-- Strict positivity $E_\alpha(x) > 0$ on the entire real line $\mathbb{R}$ for
$0 < \alpha < 1$. -/
theorem mittagLefflerOne_pos_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < mittagLefflerOne α x := by
  rcases le_or_gt 0 x with hx | hx
  · exact mittagLefflerOne_pos hα0 hx
  · rw [show x = -(-x) by ring, ← integral_exp_mul_mWright_Ioi_eq_mittagLefflerOne hα0 hα1 (-(-x))]
    rw [setIntegral_pos_iff_support_of_nonneg_ae _
      (integrableOn_exp_mul_mWright_Ioi hα0 hα1 (-(-x)))]
    · rw [show (Function.support fun u ↦ Real.exp (-(-x) * u) * mWright α u) ∩ Ioi 0 =
          Ioi 0 from Set.inter_eq_right.mpr fun u hu ↦
          (mul_pos (Real.exp_pos _) (mWright_pos hα0 hα1 (mem_Ioi.mp hu))).ne']
      simp [Real.volume_Ioi]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (mWright_nonneg hα0 hα1 (mem_Ioi.mp hu).le)

end Real

namespace Complex

/-! ### Existence of Non-Real Complex Zeros (`0 < α < 1`) and Boundary Witness -/

private lemma sin_eq_zero_continuous_im_eq_zero {h : ℝ → ℝ} (hc : Continuous h) (h0 : h 0 = 0)
    (hsin : ∀ x : ℝ, Real.sin (h x) = 0) (x : ℝ) : h x = 0 := by
  have hpi_lt : h x < π := by
    by_contra! hge
    have hmem : π / 2 ∈ uIcc (h 0) (h x) :=
      Set.Icc_subset_uIcc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_uIcc hc.continuousOn hmem
    have hs := hsin y
    rw [hy, Real.sin_pi_div_two] at hs
    norm_num at hs
  have hneg_pi_lt : -π < h x := by
    by_contra! hle
    have hmem : -π / 2 ∈ uIcc (h 0) (h x) :=
      Set.Icc_subset_uIcc' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_uIcc hc.continuousOn hmem
    have hs := hsin y
    rw [hy, show -π / 2 = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at hs
    norm_num at hs
  rcases lt_trichotomy (h x) 0 with hneg | hzero | hpos
  · have hs : 0 < Real.sin (-h x) := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith)
    rw [Real.sin_neg, hsin x, neg_zero] at hs
    exact absurd hs (lt_irrefl 0)
  · exact hzero
  · have hs : 0 < Real.sin (h x) := Real.sin_pos_of_pos_of_lt_pi hpos hpi_lt
    rw [hsin x] at hs
    exact absurd hs (lt_irrefl 0)

/-- Existence of complex zeros for one-parameter Mittag-Leffler functions of order
$0 < \alpha < 1$: there exists $z_0 \in \mathbb{C}$ with $E_\alpha(z_0) = 0$. -/
theorem exists_mittagLefflerOne_eq_zero_of_pos_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z₀ : ℂ, mittagLefflerOne (α : ℂ) z₀ = 0 := by
  by_contra! hnonzero
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hdiffE : Differentiable ℂ (mittagLefflerOne (α : ℂ)) :=
    differentiable_mittagLefflerOne (by simpa using hα0)
  obtain ⟨g₀, hg₀_diff, hg₀_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_univ
    hdiffE.differentiableOn (by rintro ⟨z, -, hz⟩; exact hnonzero z hz)
  let g : ℂ → ℂ := fun z ↦ g₀ z - g₀ 0
  have hg_diff : Differentiable ℂ g := (differentiableOn_univ.mp hg₀_diff).sub_const _
  have hg0 : g 0 = 0 := sub_self _
  have hg_exp : ∀ z : ℂ, Complex.exp (g z) = mittagLefflerOne (α : ℂ) z := fun z ↦ by
    have hz := hg₀_eq (mem_univ z)
    have h0 := hg₀_eq (mem_univ (0 : ℂ))
    simp only [Function.comp_apply, mittagLefflerOne_zero] at hz h0
    rw [Complex.exp_sub, hz, h0, div_one]
  let m : ℕ := ⌈α⁻¹⌉₊ + 1
  obtain ⟨C, hC, hml_bound⟩ := norm_mittagLefflerOne_le_exp_pow hα0
  have hcexp_bigO : (fun z : ℂ ↦ Complex.exp (g z)) =O[Bornology.cobounded ℂ]
      fun z : ℂ ↦ Real.exp (‖z‖ ^ ((m + 1 : ℕ) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with z hz2
    have hle : 2 * ‖z‖ ^ m ≤ ‖z‖ ^ (m + 1) :=
      calc 2 * ‖z‖ ^ m ≤ ‖z‖ * ‖z‖ ^ m :=
            mul_le_mul_of_nonneg_right hz2 (pow_nonneg (norm_nonneg z) m)
        _ = ‖z‖ ^ (m + 1) := (pow_succ' ‖z‖ m).symm
    have hexp_le : Real.exp (2 * ‖z‖ ^ m) ≤ Real.exp (‖z‖ ^ ((m + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      exact Real.exp_le_exp.mpr hle
    rw [hg_exp z, Real.norm_eq_abs, Real.abs_exp]
    exact (hml_bound z).trans (mul_le_mul_of_nonneg_left hexp_le hC.le)
  have hg_bigO : g =O[Bornology.cobounded ℂ] (· ^ (m + 1)) := by
    obtain ⟨K, hK⟩ := (hg_diff.isBigO_of_cexp_isBigO (by positivity) hcexp_bigO).bound
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hK] with z hz
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, norm_pow, abs_pow, abs_norm] using hz
  obtain ⟨p, _, hp_eq⟩ := hg_diff.exists_eq_polynomial_eval_of_isBigO_pow hg_bigO
  have him_zero : ∀ x : ℝ, (g (x : ℂ)).im = 0 := by
    have hcont : Continuous (fun x : ℝ ↦ (g (x : ℂ)).im) :=
      Complex.continuous_im.comp (hg_diff.continuous.comp Complex.continuous_ofReal)
    have h0 : (g ((0 : ℝ) : ℂ)).im = 0 := by simp [hg0]
    refine sin_eq_zero_continuous_im_eq_zero hcont h0 fun x ↦ ?_
    have hexp_im : (Complex.exp (g (x : ℂ))).im = 0 := by
      rw [hg_exp (x : ℂ), ← Complex.ofReal_mittagLefflerOne, Complex.ofReal_im]
    rw [Complex.exp_im, mul_eq_zero] at hexp_im
    exact hexp_im.resolve_left (Real.exp_pos _).ne'
  let q : Polynomial ℝ :=
    ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).re * Polynomial.X ^ k
  have hq_re : ∀ x : ℝ, q.eval x = (g (x : ℂ)).re := fun x ↦ by
    have hgx : g (x : ℂ) = p.eval (x : ℂ) := congrFun hp_eq (x : ℂ)
    have hq_sum : q.eval x = ∑ k ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (p.coeff k).re * Polynomial.X ^ k).eval x := by
      dsimp only [q]
      exact map_sum (Polynomial.evalRingHom x) _ _
    rw [hq_sum, hgx, Polynomial.eval_eq_sum_range, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxk : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hxk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hreal_exp : ∀ x : ℝ, Real.mittagLefflerOne α x = Real.exp (q.eval x) := fun x ↦ by
    have hgx : g (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, hq_re x]
      · rw [Complex.ofReal_im, him_zero x]
    have hce : (Real.mittagLefflerOne α x : ℂ) = (Real.exp (q.eval x) : ℂ) := by
      rw [Complex.ofReal_mittagLefflerOne, ← hg_exp (x : ℂ), hgx, Complex.ofReal_exp]
    exact Complex.ofReal_injective hce
  have hq0 : q.eval 0 = 0 := by
    have h := hreal_exp 0
    rw [Real.mittagLefflerOne_zero, eq_comm, Real.exp_eq_one_iff] at h
    exact h
  have hq_deg : 0 < q.degree := by
    by_contra! hdeg
    have hconst : ∀ x : ℝ, q.eval x = q.eval 0 := fun x ↦ by
      rw [Polynomial.eq_C_of_degree_le_zero hdeg]
      simp
    have h1 := hreal_exp 1
    rw [hconst 1, hq0, Real.exp_zero] at h1
    exact absurd h1 (Real.one_lt_mittagLefflerOne_of_pos hα0 zero_lt_one).ne'
  have hq_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ q.eval x := fun x hx ↦ by
    have h := Real.one_le_mittagLefflerOne_of_nonneg hα0 hx
    rw [hreal_exp x, Real.one_le_exp_iff] at h
    exact h
  have hq_nonpos_neg : ∀ x : ℝ, 0 ≤ x → q.eval (-x) ≤ 0 := fun x hx ↦ by
    have h := Real.mittagLefflerOne_neg_le_one hα0 hα1 hx
    rw [hreal_exp (-x), Real.exp_le_one_iff] at h
    exact h
  have ha_pos : 0 < q.leadingCoeff := by
    by_contra! ha_le
    have htend := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hq_deg ha_le
    obtain ⟨x, hx⟩ := (htend.eventually_le_atBot (-1)).and (eventually_ge_atTop (0 : ℝ)) |>.exists
    linarith [hq_nonneg x hx.2, hx.1]
  have hq_natDeg : 1 ≤ q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hq_deg
  let p' : Polynomial ℝ := q.comp (-Polynomial.X)
  have hp'_eval : ∀ x : ℝ, p'.eval x = q.eval (-x) := fun x ↦ by simp [p']
  have hp'_natDeg : p'.natDegree = q.natDegree := by
    have hdegX : (-Polynomial.X : Polynomial ℝ).natDegree = 1 := by simp
    dsimp only [p']
    simp [Polynomial.natDegree_comp, hdegX]
  have hp'_ne : p' ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp'_natDeg
    omega
  have hp'_deg : 0 < p'.degree := by
    rw [Polynomial.degree_eq_natDegree hp'_ne, hp'_natDeg]
    exact_mod_cast hq_natDeg
  have hp'_lead : p'.leadingCoeff = q.leadingCoeff * (-1 : ℝ) ^ q.natDegree := by
    have hdegX : (-Polynomial.X : Polynomial ℝ).natDegree = 1 := by simp
    have hleadX : (-Polynomial.X : Polynomial ℝ).leadingCoeff = -1 := by simp
    dsimp only [p']
    rw [Polynomial.leadingCoeff_comp (by simp [hdegX]), hleadX]
  rcases Nat.even_or_odd q.natDegree with heven | hodd
  · have hlead_pos : 0 ≤ p'.leadingCoeff := by
      rw [hp'_lead, heven.neg_one_pow, mul_one]
      exact ha_pos.le
    have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hp'_deg hlead_pos
    obtain ⟨x, hx⟩ := (htend.eventually_ge_atTop 1).and (eventually_ge_atTop (0 : ℝ)) |>.exists
    rw [hp'_eval] at hx
    linarith [hq_nonpos_neg x hx.2, hx.1]
  · have hp'_lead_neg : p'.leadingCoeff = -q.leadingCoeff := by
      rw [hp'_lead, hodd.neg_one_pow, mul_neg_one]
    let a : ℝ := q.leadingCoeff / 2
    have ha : 0 < a := half_pos ha_pos
    have hq_linear_tail : ∀ᶠ x in atTop, q.eval (-x) ≤ -(a * x) := by
      by_cases h1 : p'.natDegree = 1
      · have hp'_lin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
        have hc1 : p'.coeff 1 = -q.leadingCoeff := by
          rw [← h1, ← Polynomial.leadingCoeff, hp'_lead_neg]
        filter_upwards [eventually_ge_atTop ((p'.coeff 0) / a)] with x hx
        have hpeval : q.eval (-x) = -q.leadingCoeff * x + p'.coeff 0 := by
          rw [← hp'_eval]
          conv_lhs => rw [hp'_lin, hc1]
          simp
        have hax : p'.coeff 0 ≤ x * a := (div_le_iff₀ ha).mp hx
        dsimp only [a] at hax ⊢
        linarith
      · have hp'_gt : (1 : ℕ) < p'.natDegree := by omega
        have hlt : (Polynomial.C a * Polynomial.X).degree < p'.degree := by
          calc (Polynomial.C a * Polynomial.X).degree ≤ 1 := Polynomial.degree_C_mul_X_le a
            _ < (p'.natDegree : WithBot ℕ) := by exact_mod_cast hp'_gt
            _ = p'.degree := (Polynomial.degree_eq_natDegree hp'_ne).symm
        let r : Polynomial ℝ := p' + Polynomial.C a * Polynomial.X
        have hr_deg : 0 < r.degree := by
          dsimp only [r]
          rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]
          exact hp'_deg
        have hr_lead : r.leadingCoeff ≤ 0 := by
          dsimp only [r]
          rw [add_comm p' _, Polynomial.leadingCoeff_add_of_degree_lt hlt, hp'_lead_neg]
          linarith
        have htend_r := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hr_deg hr_lead
        filter_upwards [htend_r.eventually_le_atBot 0] with x hx
        have hr_eval : r.eval x = q.eval (-x) + a * x := by
          simp [r, hp'_eval]
        linarith
    obtain ⟨c, hc, hml_lb⟩ := Real.mittagLefflerOne_neg_lower_bound hα0 hα1
    have htend_exp : Tendsto (fun x : ℝ ↦ (a⁻¹) * ((a * x) * Real.exp (-(a * x))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := h1.comp (tendsto_id.const_mul_atTop ha)
      simpa [mul_zero] using h2.const_mul a⁻¹
    obtain ⟨x, hq_ub, hx1, hxe⟩ :=
      (hq_linear_tail.and
        ((eventually_ge_atTop (1 : ℝ)).and (htend_exp.eventually_lt_const hc))).exists
    have hcx : c / x ≤ Real.exp (-(a * x)) :=
      (hml_lb x hx1).trans (by rw [hreal_exp (-x)]; exact Real.exp_le_exp.mpr hq_ub)
    have hcx' : c ≤ (a⁻¹) * ((a * x) * Real.exp (-(a * x))) := by
      have hx0 : 0 < x := by linarith
      have hc1 : c ≤ Real.exp (-(a * x)) * x := (div_le_iff₀ hx0).mp hcx
      calc c ≤ Real.exp (-(a * x)) * x := hc1
        _ = (a⁻¹) * ((a * x) * Real.exp (-(a * x))) := by field_simp [ha.ne']
    linarith

/-- Non-reality of zeros for $0 < \alpha < 1$: there exists $z_0 \in \mathbb{C}$ with
$E_\alpha(z_0) = 0$ and $\mathrm{Im}(z_0) \neq 0$. -/
theorem exists_mittagLefflerOne_eq_zero_im_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z₀ : ℂ, mittagLefflerOne (α : ℂ) z₀ = 0 ∧ z₀.im ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := exists_mittagLefflerOne_eq_zero_of_pos_lt_one hα0 hα1
  refine ⟨z₀, hz₀, fun him ↦ ?_⟩
  have hz_real : z₀ = (z₀.re : ℂ) := Complex.ext rfl him
  rw [hz_real, ← Complex.ofReal_mittagLefflerOne, Complex.ofReal_eq_zero] at hz₀
  exact (Real.mittagLefflerOne_pos_of_lt_one hα0 hα1 z₀.re).ne' hz₀

/-- Boundary witness at $\alpha = 1$: $E_1(z) = \mathrm{e}^z$ has no zeros in $\mathbb{C}$. -/
theorem mittagLefflerOne_one_ne_zero (z : ℂ) : mittagLefflerOne 1 z ≠ 0 := by
  simp [Complex.exp_ne_zero]

end Complex
