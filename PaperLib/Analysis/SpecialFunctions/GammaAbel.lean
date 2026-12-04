module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Abel-Regularized Beta-Integral Representation for $\Gamma(a + z) \Gamma(a - z)$

Stirling tail estimates, Abel-damped summability, and the Beta-integral representation of the
Abel-regularized partial fraction expansion of $\Gamma(a + z) \Gamma(a - z)$ in the half-plane
$\mathrm{Re}(a), \mathrm{Re}(a \pm z) > 0$.

## Main declarations

- `Complex.gammaPfdTerm`: the $k$-th partial fraction summand
  $$t_k(a, z) = \frac{(-1)^{k+1} \Gamma(2a + k)}{(a + k) k!} \frac{2 z^2}{z^2 - (a + k)^2}.$$
- `Complex.gammaPfdTerm_def`: definitional unfolding of `Complex.gammaPfdTerm`.
- `Complex.summable_rpow_mul_gammaPfdTerm`: absolute convergence of
  $\sum_{k=0}^\infty r^k t_k(a, z)$ for $r \in [0, 1)$ whenever
  $\mathrm{Re}(a), \mathrm{Re}(a \pm z) > 0$.
- `Complex.tendsto_abel_gammaPfdTerm`: Abel-regularized limit
  $$\lim_{r \to 1^-} \left(\Gamma(a)^2 + \sum_{k=0}^\infty r^k t_k(a, z)\right) =
    \Gamma(a + z) \Gamma(a - z)$$
  for all $a, z \in \mathbb{C}$ with $\mathrm{Re}(a), \mathrm{Re}(a \pm z) > 0$.

## Implementation notes

Each summand $t_k(a, z)$ decomposes into three shifted binomial-series terms with denominators
$a - z + k$, $a + z + k$, and $a + k$. Uniform Stirling bounds establish absolute convergence for
$r \in [0, 1)$, and term-by-term integration against $(1 + r t)^{-2a}$ on $(0, 1]$ together with
dominated convergence as $r \to 1^-$ and the substitution $t = u / (1 - u)$ identifies the limit
with Beta integrals. All results hold under standard Lean axioms.
-/

namespace Complex

open Complex Filter Finset MeasureTheory Set Topology
open scoped BigOperators Real

public section

/-- The $k$-th summand in the partial fraction expansion of $\Gamma(a + z)\Gamma(a - z)$:
$$t_k(a, z) = \frac{(-1)^{k+1} \Gamma(2a + k)}{(a + k) k!} \frac{2 z^2}{z^2 - (a + k)^2}.$$ -/
noncomputable def gammaPfdTerm (a z : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) * Complex.Gamma (2 * a + (k : ℂ)) / ((a + (k : ℂ)) * (k.factorial : ℂ)) *
    (2 * z ^ 2 / (z ^ 2 - (a + (k : ℂ)) ^ 2))

/-- Definitional unfolding of `Complex.gammaPfdTerm`. -/
theorem gammaPfdTerm_def (a z : ℂ) (k : ℕ) :
    gammaPfdTerm a z k =
      (-1 : ℂ) ^ (k + 1) * Complex.Gamma (2 * a + (k : ℂ)) /
        ((a + (k : ℂ)) * (k.factorial : ℂ)) *
        (2 * z ^ 2 / (z ^ 2 - (a + (k : ℂ)) ^ 2)) := by
  rfl

private lemma Gamma_mul_ringChoose {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) (k : ℕ) :
    Complex.Gamma s * Ring.choose (s + (k : ℂ) - 1) k =
      Complex.Gamma (s + (k : ℂ)) / (k.factorial : ℂ) := by
  have hfac : ∀ n : ℕ, ((n.factorial : ℕ) : ℂ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch : ∀ n : ℕ,
      (descPochhammer ℤ n).smeval (s + (n : ℂ) - 1) * Complex.Gamma s =
        Complex.Gamma (s + (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsn : s + (n : ℂ) ≠ 0 := fun h ↦ hs n (eq_neg_of_add_eq_zero_left h)
      have hdesc : (descPochhammer ℤ (n + 1)).smeval (s + ((n + 1 : ℕ) : ℂ) - 1) =
          (s + (n : ℂ)) * (descPochhammer ℤ n).smeval (s + (n : ℂ) - 1) := by
        rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
          Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_one]
        push_cast
        have h1 : s + ((n : ℂ) + 1) - 1 = s + (n : ℂ) := by ring
        simp [h1]
      rw [hdesc, mul_assoc, ih, Nat.cast_add, Nat.cast_one,
        show s + ((n : ℂ) + 1) = (s + (n : ℂ)) + 1 by ring, Complex.Gamma_add_one _ hsn]
  have hchoose := Ring.descPochhammer_eq_factorial_smul_choose (R := ℂ) (s + (k : ℂ) - 1) k
  rw [nsmul_eq_mul] at hchoose
  have hmul : (k.factorial : ℂ) * (Complex.Gamma s * Ring.choose (s + (k : ℂ) - 1) k) =
      Complex.Gamma (s + (k : ℂ)) := by
    calc
      (k.factorial : ℂ) * (Complex.Gamma s * Ring.choose (s + (k : ℂ) - 1) k)
          = ((k.factorial : ℂ) * Ring.choose (s + (k : ℂ) - 1) k) * Complex.Gamma s := by ring
      _ = (descPochhammer ℤ k).smeval (s + (k : ℂ) - 1) * Complex.Gamma s := by rw [← hchoose]
      _ = Complex.Gamma (s + (k : ℂ)) := hpoch k
  exact eq_div_of_mul_eq (hfac k) (by linear_combination hmul)

private noncomputable def cutoffN (R : ℝ) : ℕ :=
  max 12 ⌈4 * R + 2⌉₊

private noncomputable def gammaConst (R : ℝ) : ℝ :=
  Real.exp (10 * R + 3)

private lemma norm_Gamma_add_div_factorial_le {R σ : ℝ} (hR : 0 ≤ R) {a : ℂ}
    (ha : ‖a‖ ≤ R) (hre : a.re ≤ σ) {k : ℕ} (hk : cutoffN R ≤ k) :
    ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ ≤
      gammaConst R * (k : ℝ) ^ (2 * σ - 1) := by
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
  have hk_ge : 4 * R + 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set s₁ : ℂ := 2 * a + (k : ℂ)
  set s₂ : ℂ := ((k + 1 : ℕ) : ℂ)
  have h2a_re : |2 * a.re| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [Complex.abs_re_le_norm a]
  have h2a_im : |2 * a.im| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [Complex.abs_im_le_norm a]
  have hs₁_re : (k : ℝ) / 2 ≤ s₁.re := by
    simp only [s₁, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re]
    linarith [(abs_le.mp h2a_re).1]
  have hs₁_pos : 0 < s₁.re := by linarith
  have hs₁_ne : s₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at hs₁_pos; exact lt_irrefl 0 hs₁_pos
  have hs₁_norm_lo : (k : ℝ) / 2 ≤ ‖s₁‖ := hs₁_re.trans (Complex.re_le_norm s₁)
  have hs₁_norm_hi : ‖s₁‖ ≤ (k : ℝ) + 2 * R := by
    calc ‖s₁‖ ≤ ‖2 * a‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖a‖ + (k : ℝ) := by rw [norm_mul, Complex.norm_two, Complex.norm_natCast]
      _ ≤ (k : ℝ) + 2 * R := by linarith
  have hs₁_norm_pos : 0 < ‖s₁‖ := by linarith
  have hs₁_arg : |s₁.arg| ≤ Real.pi - Real.pi / 2 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs₁_pos); linarith
  have hs₂_arg : |s₂.arg| ≤ Real.pi - Real.pi / 2 := by
    have hs₂_re_pos : 0 < s₂.re := by
      simp only [s₂, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]; linarith
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs₂_re_pos)
    linarith
  have hs₂_ne : s₂ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hst1 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s₁) (δ := Real.pi / 2)
    (by positivity) (half_lt_self Real.pi_pos) hs₁_arg hs₁_ne
  have hst2 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s₂) (δ := Real.pi / 2)
    (by positivity) (half_lt_self Real.pi_pos) hs₂_arg hs₂_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst1 hst2
  have hs₂_norm : ‖s₂‖ = (k : ℝ) + 1 := by
    rw [show s₂ = ((k + 1 : ℕ) : ℂ) from rfl, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hs₂_re : s₂.re = (k : ℝ) + 1 := by simp [s₂]
  have hs₂_im : s₂.im = 0 := by simp [s₂]
  have hs₁_re_eq : s₁.re = 2 * a.re + (k : ℝ) := by simp [s₁]
  have hs₁_im_eq : s₁.im = 2 * a.im := by simp [s₁]
  have hlog1 : Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ 2 * R / (k : ℝ) := by
    calc Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ ‖s₁‖ / ((k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hs₁_norm_pos hk1_pos)
      _ = (‖s₁‖ - ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by field_simp [hk1_pos.ne']
      _ ≤ (2 * R) / ((k : ℝ) + 1) := by gcongr; linarith
      _ ≤ (2 * R) / (k : ℝ) := by gcongr; linarith
  have hlog2 : |Real.log (‖s₁‖ / (k : ℝ))| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hs₁_norm_pos)
      rw [Real.log_div hk_pos.ne' hs₁_norm_pos.ne'] at h
      rw [Real.log_div hs₁_norm_pos.ne' hk_pos.ne']
      have hdiv : (k : ℝ) / ‖s₁‖ ≤ 2 := (div_le_iff₀ hs₁_norm_pos).mpr (by linarith)
      linarith
    · have h := Real.log_le_sub_one_of_pos (div_pos hs₁_norm_pos hk_pos)
      have hdiv : ‖s₁‖ / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
      linarith
  have hlog3 : 0 ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
    Real.log_nonneg ((one_le_div hk_pos).mpr (by linarith))
  have hlog_split : (s₁.re - 1 / 2) * Real.log ‖s₁‖ - (s₂.re - 1 / 2) * Real.log ‖s₂‖ =
      (2 * a.re - 1) * Real.log (k : ℝ) + (k : ℝ) * Real.log (‖s₁‖ / ((k : ℝ) + 1)) +
        (2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ)) -
        (1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
    rw [hs₁_re_eq, hs₂_re, hs₂_norm, Real.log_div hs₁_norm_pos.ne' hk1_pos.ne',
      Real.log_div hs₁_norm_pos.ne' hk_pos.ne', Real.log_div hk1_pos.ne' hk_pos.ne']
    ring
  have hterm_k : (k : ℝ) * Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ 2 * R := by
    calc (k : ℝ) * Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ (k : ℝ) * (2 * R / (k : ℝ)) := by gcongr
      _ = 2 * R := mul_div_cancel₀ _ hk_pos.ne'
  have hterm_a : (2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ)) ≤ 2 * R + 1 := by
    calc (2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ))
        ≤ |(2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ))| := le_abs_self _
      _ = |2 * a.re - 1 / 2| * |Real.log (‖s₁‖ / (k : ℝ))| := abs_mul _ _
      _ ≤ (2 * R + 1) * 1 := by
        refine mul_le_mul ?_ hlog2 (abs_nonneg _) (by linarith)
        calc |2 * a.re - 1 / 2| ≤ |2 * a.re| + |1 / 2| := abs_sub _ _
          _ ≤ 2 * R + 1 := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
      _ = 2 * R + 1 := mul_one _
  have hterm_im : -(s₁.im * s₁.arg) ≤ 4 * R := by
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    calc -(s₁.im * s₁.arg) ≤ |-(s₁.im * s₁.arg)| := le_abs_self _
      _ = |s₁.im| * |s₁.arg| := by rw [abs_neg, abs_mul]
      _ ≤ (2 * R) * (Real.pi / 2) := by
        rw [hs₁_im_eq]; exact mul_le_mul h2a_im (by linarith) (abs_nonneg _) (by linarith)
      _ ≤ 4 * R := by nlinarith
  have herr : 2 / ‖s₁‖ + 2 / ‖s₂‖ ≤ 1 := by
    have h1 : 2 / ‖s₁‖ ≤ 4 / (k : ℝ) := by
      rw [div_le_div_iff₀ hs₁_norm_pos hk_pos]; linarith
    have h2 : 2 / ‖s₂‖ ≤ 2 / (k : ℝ) := by
      rw [hs₂_norm, div_le_div_iff₀ hk1_pos hk_pos]; linarith
    have h3 : 6 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    have h4 : (4 : ℝ) / (k : ℝ) + 2 / (k : ℝ) = 6 / (k : ℝ) := by ring
    linarith
  have hlog_tot : Real.log ‖Complex.Gamma s₁‖ - Real.log ‖Complex.Gamma s₂‖ ≤
      (2 * σ - 1) * Real.log (k : ℝ) + (10 * R + 3) := by
    have hre_le : (2 * a.re - 1) * Real.log (k : ℝ) ≤ (2 * σ - 1) * Real.log (k : ℝ) := by
      have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
      gcongr
    have h1 := (abs_le.mp hst1).2
    have h2 := (abs_le.mp hst2).1
    rw [hs₂_im, zero_mul, sub_zero] at h2
    linarith [hlog_split, (abs_le.mp h2a_re).1]
  have hGs₁ : 0 < ‖Complex.Gamma s₁‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs₁_pos)
  have hGs₂_eq : Complex.Gamma s₂ = (k.factorial : ℂ) := by
    simp only [s₂, Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial]
  have hGs₂ : 0 < ‖Complex.Gamma s₂‖ := by
    rw [hGs₂_eq]; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hexp := Real.exp_le_exp.mpr hlog_tot
  rw [← Real.log_div hGs₁.ne' hGs₂.ne', Real.exp_log (div_pos hGs₁ hGs₂),
    Real.exp_add, mul_comm (Real.exp _), mul_comm (2 * σ - 1) (Real.log (k : ℝ)),
    ← Real.rpow_def_of_pos hk_pos] at hexp
  simpa only [norm_div, hGs₂_eq, gammaConst] using hexp

private lemma summable_rpow_mul_Gamma_div_factorial (a : ℂ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖) := by
  let m : ℕ := ⌈max 0 (2 * a.re - 1)⌉₊
  have hm : 2 * a.re - 1 ≤ (m : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr.2
  have hgeom : Summable (fun k : ℕ ↦ gammaConst ‖a‖ * ((k : ℝ) ^ m * r ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one m hr_norm).mul_left _
  refine hgeom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (cutoffN ‖a‖)] with k hk
  have hr0 : 0 ≤ r := hr.1
  rw [Real.norm_of_nonneg (by positivity)]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
    linarith
  have hG := norm_Gamma_add_div_factorial_le (norm_nonneg a) le_rfl le_rfl hk
  have hpow : (k : ℝ) ^ (2 * a.re - 1) ≤ (k : ℝ) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 hm
  rw [Real.rpow_natCast] at hpow
  have hgc : 0 ≤ gammaConst ‖a‖ := (Real.exp_pos _).le
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  calc r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖
      ≤ r ^ k * (gammaConst ‖a‖ * (k : ℝ) ^ (2 * a.re - 1)) :=
        mul_le_mul_of_nonneg_left hG hrk
    _ ≤ r ^ k * (gammaConst ‖a‖ * (k : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hgc) hrk
    _ = gammaConst ‖a‖ * ((k : ℝ) ^ m * r ^ k) := by ring

private lemma summable_rpow_mul_shift {a u : ℂ} {r : ℝ} (hu : 0 < u.re)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ (r : ℂ) ^ k * ((-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) /
      ((u + (k : ℂ)) * (k.factorial : ℂ)))) := by
  have hdom := (summable_rpow_mul_Gamma_div_factorial a hr).mul_left (u.re)⁻¹
  refine hdom.of_norm_bounded fun k ↦ ?_
  have hr0 : 0 ≤ r := hr.1
  have hre : u.re ≤ ‖u + (k : ℂ)‖ := by
    have h := Complex.re_le_norm (u + (k : ℂ))
    simp only [add_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq : (r : ℂ) ^ k * ((-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) /
      ((u + (k : ℂ)) * (k.factorial : ℂ))) =
      (r : ℂ) ^ k * (-1 : ℂ) ^ k * (Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)) *
        (u + (k : ℂ))⁻¹ := by
    rw [mul_comm (u + (k : ℂ)), ← div_div, div_eq_mul_inv]
    ring
  rw [heq, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr0, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_inv]
  have hinv : ‖u + (k : ℂ)‖⁻¹ ≤ (u.re)⁻¹ := inv_anti₀ hu hre
  have hnonneg : 0 ≤ r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ := by positivity
  calc r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ * ‖u + (k : ℂ)‖⁻¹
      ≤ r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ * (u.re)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hnonneg
    _ = (u.re)⁻¹ * (r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖) := by ring

private lemma gammaPfdTerm_eq_three_shifts {a z : ℂ}
    (ha : 0 < a.re) (haz_add : 0 < (a + z).re) (haz_sub : 0 < (a - z).re) (k : ℕ) :
    gammaPfdTerm a z k =
      (-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) / ((a - z + (k : ℂ)) * (k.factorial : ℂ)) +
      (-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) / ((a + z + (k : ℂ)) * (k.factorial : ℂ)) -
      2 * ((-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) /
        ((a + (k : ℂ)) * (k.factorial : ℂ))) := by
  rw [gammaPfdTerm_def]
  have hne : ∀ u : ℂ, 0 < u.re → u + (k : ℂ) ≠ 0 := fun u hu h0 ↦ by
    have h := congrArg Complex.re h0; simp only [add_re, natCast_re, zero_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_ne := hne a ha
  have haz1 := hne (a - z) haz_sub
  have haz2 := hne (a + z) haz_add
  have hsq_ne : z ^ 2 - (a + (k : ℂ)) ^ 2 ≠ 0 := by
    rw [show z ^ 2 - (a + (k : ℂ)) ^ 2 = -((a + z + (k : ℂ)) * (a - z + (k : ℂ))) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero haz2 haz1)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [ha_ne, haz1, haz2, hsq_ne, hkf]
  ring

/-- Absolute convergence of the Abel-damped Gamma partial fraction series
$\sum_{k=0}^\infty r^k t_k(a, z)$ for $r \in [0, 1)$ when
$\mathrm{Re}(a), \mathrm{Re}(a + z), \mathrm{Re}(a - z) > 0$. -/
theorem summable_rpow_mul_gammaPfdTerm {a z : ℂ} {r : ℝ}
    (ha : 0 < a.re) (haz_add : 0 < (a + z).re) (haz_sub : 0 < (a - z).re)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ (r : ℂ) ^ k * gammaPfdTerm a z k) := by
  have h := ((summable_rpow_mul_shift (a := a) haz_sub hr).add
    (summable_rpow_mul_shift (a := a) haz_add hr)).sub
    ((summable_rpow_mul_shift (a := a) ha hr).mul_left (2 : ℂ))
  refine h.congr fun k ↦ ?_
  rw [gammaPfdTerm_eq_three_shifts ha haz_add haz_sub k]; ring

private lemma integral_Ioc_cpow_mul_one_add_cpow_eq_tsum {a u : ℂ} {r : ℝ}
    (ha : 0 < a.re) (hu : 0 < u.re) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.Gamma (2 * a) *
        ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (u - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a)) =
      ∑' k : ℕ, (r : ℂ) ^ k *
        ((-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) / ((u + (k : ℂ)) * (k.factorial : ℂ))) := by
  have h2a_ne : ∀ k : ℕ, 2 * a ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let F : ℕ → ℝ → ℂ := fun k t ↦
    (r : ℂ) ^ k * ((-1 : ℂ) ^ k * (Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ))) *
      (t : ℂ) ^ (u + (k : ℂ) - 1)
  have hpow_int : ∀ k : ℕ,
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u + (k : ℂ) - 1)) (Set.Ioc 0 1) := by
    intro k
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ?_
    exact intervalIntegral.intervalIntegrable_cpow'
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun k ↦ (hpow_int k).const_mul _
  have hF_val : ∀ k : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, F k t =
        (r : ℂ) ^ k * ((-1 : ℂ) ^ k * Complex.Gamma (2 * a + (k : ℂ)) /
          ((u + (k : ℂ)) * (k.factorial : ℂ))) := by
    intro k
    have hre : -1 < (u + (k : ℂ) - 1).re := by
      simp only [sub_re, add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl hre)]
    have huk_ne : u + (k : ℂ) ≠ 0 := fun h0 ↦ by
      have hre0 := congrArg Complex.re h0
      simp only [add_re, natCast_re, zero_re] at hre0
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hadd : u + (k : ℂ) - 1 + 1 = u + (k : ℂ) := by ring
    rw [hadd, Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
      Complex.zero_cpow huk_ne, sub_zero]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F k t‖) := by
    have hdom : Summable (fun k : ℕ ↦
        (u.re)⁻¹ * (r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖)) :=
      (summable_rpow_mul_Gamma_div_factorial a hr).mul_left (u.re)⁻¹
    refine hdom.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hr0 : 0 ≤ r := hr.1
    have hnorm_eq : ∫ t in Set.Ioc (0 : ℝ) 1, ‖F k t‖ =
        r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ *
          ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (u.re + (k : ℝ) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
        norm_neg, norm_one, one_pow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp [add_re, sub_re, natCast_re]
    have hrpow_eval : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (u.re + (k : ℝ) - 1) = (u.re + (k : ℝ))⁻¹ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
      have hne : u.re + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show u.re + (k : ℝ) - 1 + 1 = u.re + (k : ℝ) by ring, Real.one_rpow,
        Real.zero_rpow hne, sub_zero, one_div]
    rw [hnorm_eq, hrpow_eval]
    have hinv : (u.re + (k : ℝ))⁻¹ ≤ (u.re)⁻¹ :=
      inv_anti₀ hu (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hnonneg : 0 ≤ r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ := by
      positivity
    calc
      r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ * (u.re + (k : ℝ))⁻¹
          ≤ r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ * (u.re)⁻¹ := by gcongr
      _ = (u.re)⁻¹ * (r ^ k * ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖) := by ring
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  simp_rw [hF_val] at htsum_eq
  rw [htsum_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have hr0 : 0 ≤ r := hr.1
  have hrt_lt : ‖-((r * t : ℝ) : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0 ht.1.le)]
    calc r * t ≤ r * 1 := by gcongr; exact ht.2
      _ = r := mul_one r
      _ < 1 := hr.2
  have hps := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (2 * a)).hasSum
    (show -((r * t : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) 1 by
      rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hrt_lt)
  have hps' : HasSum (fun k : ℕ ↦
      Ring.choose (2 * a + (k : ℂ) - 1) k * (-((r * t : ℝ) : ℂ)) ^ k)
      ((1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a))) := by
    have h1 : (1 : ℂ) / (1 - -((r * t : ℝ) : ℂ)) ^ (2 * a) =
        (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a)) := by
      rw [sub_neg_eq_add, Complex.cpow_neg, one_div]
    rw [← h1]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm] using hps
  have hmul_sum := hps'.mul_left (Complex.Gamma (2 * a) * (t : ℂ) ^ (u - 1))
  rw [← mul_assoc, ← hmul_sum.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  have htp : (t : ℂ) ^ (u - 1) * (t : ℂ) ^ k = (t : ℂ) ^ (u + (k : ℂ) - 1) := by
    rw [← Complex.cpow_natCast (t : ℂ) k, ← Complex.cpow_add _ _ ht_ne]
    congr 1; ring
  have hrt : (-((r * t : ℝ) : ℂ)) ^ k = (-1 : ℂ) ^ k * (r : ℂ) ^ k * (t : ℂ) ^ k := by
    rw [ofReal_mul, show -((r : ℂ) * (t : ℂ)) = (-1 : ℂ) * (r : ℂ) * (t : ℂ) by ring,
      mul_pow, mul_pow]
  calc
    Complex.Gamma (2 * a) * (t : ℂ) ^ (u - 1) *
        (Ring.choose (2 * a + (k : ℂ) - 1) k * (-((r * t : ℝ) : ℂ)) ^ k)
        = (Complex.Gamma (2 * a) * Ring.choose (2 * a + (k : ℂ) - 1) k) *
            ((-1 : ℂ) ^ k * (r : ℂ) ^ k) * ((t : ℂ) ^ (u - 1) * (t : ℂ) ^ k) := by
      rw [hrt]; ring
    _ = F k t := by
      rw [Gamma_mul_ringChoose h2a_ne k, htp]
      dsimp only [F]; ring

private lemma integrableOn_cpow_mul_one_add_cpow {a u : ℂ} {r : ℝ}
    (ha : 0 < a.re) (hu : 0 < u.re) (hr0 : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a)))
      (Set.Ioc 0 1) := by
  have hbound : IntegrableOn (fun t : ℝ ↦ t ^ (u.re - 1)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    have h1 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ (u - 1)) t :=
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht.1)).comp
        Complex.continuous_ofReal.continuousAt
    have h2 : ContinuousAt (fun s : ℝ ↦ (1 + ((r * s : ℝ) : ℂ)) ^ (-(2 * a))) t := by
      have hpos : 0 < 1 + r * t := by nlinarith [ht.1]
      have hmem : 1 + ((r * t : ℝ) : ℂ) ∈ Complex.slitPlane := by
        rw [show (1 : ℂ) + ((r * t : ℝ) : ℂ) = ((1 + r * t : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_mem_slitPlane.mpr hpos
      have hout : ContinuousAt (fun w : ℂ ↦ w ^ (-(2 * a))) (1 + ((r * t : ℝ) : ℂ)) :=
        continuousAt_cpow_const hmem
      have hin : ContinuousAt (fun s : ℝ ↦ (1 : ℂ) + ((r * s : ℝ) : ℂ)) t := by fun_prop
      exact hout.comp_of_eq hin rfl
    exact h1.mul h2
  refine hbound.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h1rt : 1 ≤ 1 + r * t := by nlinarith [ht.1.le]
  have hpos : 0 < 1 + r * t := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re,
    show (1 : ℂ) + ((r * t : ℝ) : ℂ) = ((1 + r * t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hle1 : (1 + r * t) ^ (-(2 * a)).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1rt (by simp; linarith)
  nlinarith [Real.rpow_nonneg ht.1.le (u.re - 1)]

private lemma tsum_rpow_mul_gammaPfdTerm_eq_integral {a z : ℂ} {r : ℝ}
    (ha : 0 < a.re) (haz_add : 0 < (a + z).re) (haz_sub : 0 < (a - z).re)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∑' k : ℕ, (r : ℂ) ^ k * gammaPfdTerm a z k =
      Complex.Gamma (2 * a) *
        ((∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (a - z - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a))) +
         (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (a + z - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
           (t : ℂ) ^ (a - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a)))) := by
  have h1 := integral_Ioc_cpow_mul_one_add_cpow_eq_tsum ha haz_sub hr
  have h2 := integral_Ioc_cpow_mul_one_add_cpow_eq_tsum ha haz_add hr
  have h3 := integral_Ioc_cpow_mul_one_add_cpow_eq_tsum ha ha hr
  have hs1 := summable_rpow_mul_shift (a := a) haz_sub hr
  have hs2 := summable_rpow_mul_shift (a := a) haz_add hr
  have hs3 := (summable_rpow_mul_shift (a := a) ha hr).mul_left (2 : ℂ)
  rw [mul_sub, mul_add, mul_left_comm (Complex.Gamma (2 * a)) 2, h1, h2, h3,
    ← tsum_mul_left, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
  refine tsum_congr fun k ↦ ?_
  rw [gammaPfdTerm_eq_three_shifts ha haz_add haz_sub k]
  ring

private lemma tendsto_integral_Ioc_one_add_cpow {a u : ℂ} (ha : 0 < a.re) (hu : 0 < u.re) :
    Tendsto
      (fun r : ℝ ↦
        ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (u - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(2 * a)))) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ r :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds zero_lt_one)
  have hbound : Integrable (fun t : ℝ ↦ t ^ (u.re - 1)) (volume.restrict (Set.Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ t ^ (u.re - 1)) ?_ ?_ hbound ?_
  · filter_upwards [hev] with r hr
    exact (integrableOn_cpow_mul_one_add_cpow ha hu hr).aestronglyMeasurable
  · filter_upwards [hev] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1rt : 1 ≤ 1 + r * t := by nlinarith [ht.1.le]
    have hpos : 0 < 1 + r * t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re,
      show (1 : ℂ) + ((r * t : ℝ) : ℂ) = ((1 + r * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hle1 : (1 + r * t) ^ (-(2 * a)).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1rt (by simp; linarith)
    nlinarith [Real.rpow_nonneg ht.1.le (u.re - 1)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpos : 0 < 1 + (1 : ℝ) * t := by linarith [ht.1]
    have hmem : 1 + (((1 : ℝ) * t : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [show (1 : ℂ) + (((1 : ℝ) * t : ℝ) : ℂ) = ((1 + 1 * t : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_mem_slitPlane.mpr hpos
    have hcont : ContinuousAt
        (fun r : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 + ((r * t : ℝ) : ℂ)) ^ (-(2 * a))) 1 := by
      have hout : ContinuousAt (fun w : ℂ ↦ w ^ (-(2 * a))) (1 + (((1 : ℝ) * t : ℝ) : ℂ)) :=
        continuousAt_cpow_const hmem
      have hin : ContinuousAt (fun r : ℝ ↦ (1 : ℂ) + ((r * t : ℝ) : ℂ)) 1 := by fun_prop
      exact continuousAt_const.mul (hout.comp_of_eq hin rfl)
    simpa [one_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma integral_Ioc_one_add_eq_half_beta {p q : ℂ} :
    ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (p - 1) * (1 + (t : ℂ)) ^ (-(p + q)) =
      ∫ u in Set.Ioc (0 : ℝ) (1 / 2), (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1) := by
  let φ : ℝ → ℝ := fun u ↦ u / (1 - u)
  have himg : φ '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo 0 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨div_pos hu0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨t / (1 + t),
        ⟨div_pos ht0 (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - t / (1 + t) = 1 / (1 + t) := by
        field_simp [show (1 : ℝ) + t ≠ 0 by linarith]; ring
      rw [h1]; field_simp [show (1 : ℝ) + t ≠ 0 by linarith]
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (1 / (1 - u) ^ 2) (Set.Ioo 0 (1 / 2)) u := by
    intro u hu
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd : HasDerivAt φ ((1 * (1 - u) - u * (0 - 1)) / (1 - u) ^ 2) u :=
      (hasDerivAt_id u).div ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)) h1
    have hval : (1 * (1 - u) - u * (0 - 1)) / (1 - u) ^ 2 = 1 / (1 - u) ^ 2 := by ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 1 - u₁ ≠ 0 := by linarith [hu₁.2]
    have h2 : 1 - u₂ ≠ 0 := by linarith [hu₂.2]
    have h := (div_eq_div_iff h1 h2).mp heq
    linarith
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  have h1u_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1u.ne'
  have hpow_div : ∀ w : ℂ, ((u / (1 - u) : ℝ) : ℂ) ^ w =
      (u : ℂ) ^ w * ((1 - u : ℝ) : ℂ) ^ (-w) := by
    intro w
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hu0 h1u).ne'),
      Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero h1u_ne,
      ← Complex.ofReal_log (div_pos hu0 h1u).le, Real.log_div hu0.ne' h1u.ne',
      ofReal_sub, Complex.ofReal_log hu0.le, Complex.ofReal_log h1u.le,
      ← Complex.exp_add]
    congr 1; ring
  have h1phi : 1 + ((u / (1 - u) : ℝ) : ℂ) = (((1 - u)⁻¹ : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + ((u / (1 - u) : ℝ) : ℂ) = ((1 + u / (1 - u) : ℝ) : ℂ) by push_cast; ring]
    congr 1; field_simp [h1u.ne']; ring
  have hpow_inv : (((1 - u)⁻¹ : ℝ) : ℂ) ^ (-(p + q)) = ((1 - u : ℝ) : ℂ) ^ (p + q) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr h1u).ne'),
      Complex.cpow_def_of_ne_zero h1u_ne, ← Complex.ofReal_log (inv_pos.mpr h1u).le,
      Real.log_inv, ofReal_neg, Complex.ofReal_log h1u.le]
    congr 1; ring
  have hjac : ((1 / (1 - u) ^ 2 : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) := by
    rw [ofReal_div, ofReal_one, ofReal_pow, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_neg, Complex.cpow_natCast, one_div]
  rw [abs_of_pos (by positivity : 0 < 1 / (1 - u) ^ 2), Complex.real_smul, hjac]
  dsimp only [φ]
  rw [hpow_div (p - 1), h1phi, hpow_inv]
  have hcomb : ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) * ((1 - u : ℝ) : ℂ) ^ (-(p - 1)) *
      ((1 - u : ℝ) : ℂ) ^ (p + q) = ((1 - u : ℝ) : ℂ) ^ (q - 1) := by
    rw [← Complex.cpow_add _ _ h1u_ne, ← Complex.cpow_add _ _ h1u_ne]
    congr 1; ring
  calc
    ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) *
        ((u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (-(p - 1)) * ((1 - u : ℝ) : ℂ) ^ (p + q))
        = (u : ℂ) ^ (p - 1) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) * ((1 - u : ℝ) : ℂ) ^ (-(p - 1)) *
            ((1 - u : ℝ) : ℂ) ^ (p + q)) := by ring
    _ = (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1) := by rw [hcomb]

private lemma integral_Ioc_one_add_symm_eq_beta {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (p - 1) * (1 + (t : ℂ)) ^ (-(p + q))) +
    (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (q - 1) * (1 + (t : ℂ)) ^ (-(p + q))) =
      Complex.Gamma p * Complex.Gamma q / Complex.Gamma (p + q) := by
  rw [integral_Ioc_one_add_eq_half_beta (p := p) (q := q),
    show p + q = q + p by ring, integral_Ioc_one_add_eq_half_beta (p := q) (q := p),
    show q + p = p + q by ring]
  have hflip : ∫ u in Set.Ioc (0 : ℝ) (1 / 2), (u : ℂ) ^ (q - 1) * ((1 - u : ℝ) : ℂ) ^ (p - 1) =
      ∫ u in Set.Ioc (1 / 2 : ℝ) 1, (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1) := by
    let ψ : ℝ → ℝ := fun u ↦ 1 - u
    have himg : ψ '' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo 0 (1 / 2) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioo, ψ]
      exact ⟨by rintro ⟨u, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith,
        fun ⟨h1, h2⟩ ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hderiv : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivWithinAt ψ (-1) (Set.Ioo (1 / 2) 1) u := by
      intro u _
      have hd : HasDerivAt ψ (0 - 1) u := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      rw [zero_sub] at hd
      exact hd.hasDerivWithinAt
    have hinj : InjOn ψ (Set.Ioo (1 / 2 : ℝ) 1) := fun _ _ _ _ h ↦ by dsimp [ψ] at h; linarith
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [abs_neg, abs_one, one_smul, ψ, sub_sub_cancel, mul_comm]
  rw [hflip]
  have hint0 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (p - 1) * (1 - (u : ℂ)) ^ (q - 1))
      (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hp hq)
  have hint : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1))
      (Set.Ioc 0 1) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using hint0
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2) 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hunion : Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2) 1 = Set.Ioc 0 1 :=
    Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
    (hint.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))), hunion]
  have hbeta : ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1) =
      Complex.betaIntegral p q := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    simp [Complex.ofReal_sub, Complex.ofReal_one]
  rw [hbeta, Complex.betaIntegral_eq_Gamma_mul_div p q hp hq]

/-- Abel-regularized partial fraction identity for the Gamma function: for all $a, z \in \mathbb{C}$
with $\mathrm{Re}(a), \mathrm{Re}(a + z), \mathrm{Re}(a - z) > 0$,
$$\lim_{r \to 1^-} \left(\Gamma(a)^2 + \sum_{k=0}^\infty r^k t_k(a, z)\right) =
  \Gamma(a + z) \Gamma(a - z).$$ -/
theorem tendsto_abel_gammaPfdTerm {a z : ℂ}
    (ha : 0 < a.re) (haz_add : 0 < (a + z).re) (haz_sub : 0 < (a - z).re) :
    Filter.Tendsto
      (fun r : ℝ ↦ Complex.Gamma a ^ 2 + ∑' k : ℕ, (r : ℂ) ^ k * gammaPfdTerm a z k)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Complex.Gamma (a + z) * Complex.Gamma (a - z))) := by
  have h1 := tendsto_integral_Ioc_one_add_cpow ha haz_sub
  have h2 := tendsto_integral_Ioc_one_add_cpow ha haz_add
  have h3 := tendsto_integral_Ioc_one_add_cpow ha ha
  have hcomb := (((h1.add h2).sub (h3.const_mul 2)).const_mul (Complex.Gamma (2 * a))).const_add
    (Complex.Gamma a ^ 2)
  have heval : Complex.Gamma a ^ 2 + Complex.Gamma (2 * a) *
      ((∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (a - z - 1) * (1 + (t : ℂ)) ^ (-(2 * a))) +
       (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (a + z - 1) * (1 + (t : ℂ)) ^ (-(2 * a))) -
       2 * (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (-(2 * a)))) =
      Complex.Gamma (a + z) * Complex.Gamma (a - z) := by
    have hb1 := integral_Ioc_one_add_symm_eq_beta haz_sub haz_add
    have hb2 := integral_Ioc_one_add_symm_eq_beta ha ha
    have h2a_eq1 : (a - z) + (a + z) = 2 * a := by ring
    have h2a_eq2 : a + a = 2 * a := by ring
    rw [h2a_eq1] at hb1
    rw [h2a_eq2, ← two_mul] at hb2
    have hG2a : Complex.Gamma (2 * a) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [hb1, hb2]
    field_simp [hG2a]
    ring
  rw [heval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds zero_lt_one),
    self_mem_nhdsWithin] with r hr0 hr1
  rw [tsum_rpow_mul_gammaPfdTerm_eq_integral ha haz_add haz_sub ⟨hr0, hr1⟩]

end

end Complex
