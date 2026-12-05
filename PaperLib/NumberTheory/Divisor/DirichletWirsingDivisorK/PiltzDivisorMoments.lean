module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import PaperLib.NumberTheory.ArithmeticFunction.PiltzDivisor
public import PaperLib.NumberTheory.ArithmeticFunction.DirichletDivisorProblem
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
public import PaperLib.NumberTheory.ColossallyAbundant.Basic

import PaperLib.NumberTheory.ArithmeticFunction.DirichletHyperbola
import PaperLib.NumberTheory.ArithmeticFunction.WigertDivisor
import PaperLib.NumberTheory.ArithmeticFunction.TotientHyperbola
import PaperLib.NumberTheory.SelbergDelange.DivisorAsymptotics
import PaperLib.NumberTheory.SelbergDelange.ConvolutionTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Piltz Divisor Hyperbola Asymptotics, Ramanujan's Fourth Moment, Wigert Order, and SHC/CA Numbers

Develops four multiplicative number theory results under standard Lean axioms:
1. **Dirichlet's hyperbola asymptotic**: explicit $O(\sqrt{x})$ bound, `IsBigO` form, and the link
   between `ArithmeticFunction.divisorError` and `Nat.sum_Icc_card_divisors_hyperbola`.
2. **Inductive Piltz $k$-fold divisor asymptotic**: for $k \ge 1$, a degree-$(k-1)$ polynomial
   $P \in \mathbb{R}[X]$ with leading coefficient $1/(k-1)!$ such that
   $\sum_{n \le x} d_k(n) = x P(\log x) + O_k(x^{1-1/k}(\log x)^{k-2})$, proved by induction via
   asymmetric hyperbola splitting at $a = x^{k/(k+1)}$, $b = x^{1/(k+1)}$.
3. **Ramanujan's divisor-square fourth moment**: $\sigma_0^2 = \tau_4 * \mu_{\square}$,
   $\sum d(n)^2 n^{-s} = \zeta(s)^4 / \zeta(2s)$ on $\mathrm{Re}(s) > 1$, and
   $\sum_{n \le x} d(n)^2 = \pi^{-2} x (\log x)^3 + O(x (\log x)^2)$.
4. **Wigert maximal order, SHC, and CA API**: two-sided Wigert order along highly composite
   numbers, prime-power characterization and monotonicity for `IsSuperiorHighlyCompositeAt`,
   `IsSuperiorHighlyComposite`, and `Nat.IsColossallyAbundant`, plus concrete witnesses.
-/

public section

namespace PaperLib.NumberTheory.LargeSieveSelbergPiltz

open _root_.Filter _root_.Finset _root_.Polynomial
open _root_.Real hiding sqrt
open _root_.ArithmeticFunction hiding log
open PaperLib.ArithmeticFunction
open scoped _root_.ArithmeticFunction ArithmeticFunction.sigma ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta LSeries.notation Topology

/-! ### Section 1: Dirichlet's Hyperbola Asymptotic -/
private lemma sum_Icc_card_divisors_eq_summatory (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) = ((summatory (σ 0) x : ℕ) : ℝ) := by
  rw [summatory_apply, Nat.cast_sum]
  exact sum_congr rfl fun n _ ↦ by simp [sigma_zero_apply]

/-- Explicit Dirichlet hyperbola remainder bound: for $x \ge 1$,
$\left|\sum_{1 \le n \le x} d(n) - (x \log x + (2\gamma - 1) x)\right| \le 6\sqrt{x}$. -/
theorem dirichletHyperbola_divisorError_sqrtBound : ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤ 6 * Real.sqrt x :=
  fun x hx ↦ by
    rw [sum_Icc_card_divisors_eq_summatory, ← divisorError_of_pos (by linarith)]
    exact abs_divisorError_le_sqrt hx

/-- Asymptotic $O(\sqrt{x})$ form of Dirichlet's hyperbola divisor-sum estimate. -/
theorem dirichletHyperbola_divisorError_isBigO_sqrt :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) -
      (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)) =O[atTop] Real.sqrt :=
  isBigO_divisorError_sqrt.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [divisorError_of_pos hx, sum_Icc_card_divisors_eq_summatory]) EventuallyEq.rfl

/-- Explicit hyperbola identity linking `Nat.sum_Icc_card_divisors_hyperbola` and
`ArithmeticFunction.divisorError` for all $x > 0$. -/
theorem dirichletHyperbola_divisorSum_explicit {x : ℝ} (hx : 0 < x) :
    2 * (∑ d ∈ Finset.Icc 1 (Nat.sqrt ⌊x⌋₊), ((⌊x⌋₊ / d : ℕ) : ℝ)) - ((Nat.sqrt ⌊x⌋₊ : ℝ) ^ 2) =
      x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x +
        ArithmeticFunction.divisorError x := by
  have hcast : (∑ n ∈ Icc 1 ⌊x⌋₊, (sigma 0 n : ℝ)) + (Nat.sqrt ⌊x⌋₊ : ℝ) ^ 2 =
      2 * ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), ((⌊x⌋₊ / d : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_Icc_card_divisors_hyperbola ⌊x⌋₊
  have hsum : (∑ n ∈ Icc 1 ⌊x⌋₊, (sigma 0 n : ℝ)) = ((summatory (σ 0) x : ℕ) : ℝ) := by
    rw [summatory_apply, Nat.cast_sum]
  rw [← summatory_sigma_zero_eq_main_add_divisorError hx, ← hsum]; linarith

/-! ### Section 2: Inductive Piltz $k$-Fold Divisor Asymptotic -/
private noncomputable def piltzSum (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, (piltzDivisor k n : ℝ)

private noncomputable def logDivSum (r : ℕ) (b : ℝ) : ℝ := ∑ m ∈ Icc 1 ⌊b⌋₊, (log m) ^ r / (m : ℝ)

private noncomputable def stieltjesErr (γ : ℕ → ℝ) (r : ℕ) (b : ℝ) : ℝ :=
  logDivSum r b - (log b) ^ (r + 1) / ((r : ℝ) + 1) - γ r

private noncomputable def rTailSum (k : ℕ) (P : Polynomial ℝ) (a : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊a⌋₊, (piltzSum k d * ((d : ℝ)⁻¹ - ((d : ℝ) + 1)⁻¹) - P.eval (log d) / d)

private noncomputable def bSumErr (k : ℕ) (P : Polynomial ℝ) (x b : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊b⌋₊, (piltzSum k (x / m) - (x / m) * P.eval (log (x / m)))

private noncomputable def fracErr (k : ℕ) (x a : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊a⌋₊, (piltzDivisor k d : ℝ) * (x / (d : ℝ) - (⌊x / (d : ℝ)⌋₊ : ℝ))

private noncomputable def dblStieltjes (k : ℕ) (P : Polynomial ℝ) (γ : ℕ → ℝ) (x b : ℝ) : ℝ :=
  ∑ j ∈ range k, ∑ r ∈ range (j + 1),
    P.coeff j * (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r * (log x) ^ (j - r) * stieltjesErr γ r b

private lemma Icc_one_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext k; simp only [mem_Icc, mem_insert]; omega

private lemma one_add_log_le_two_mul {a b : ℝ} (ha : 1 ≤ a) (hb0 : 0 < b) (hba : b ≤ 2 * a) :
    1 + log b ≤ 2 * (1 + log a) := by
  have h1 := (log_le_log hb0 hba).trans_eq (log_mul (by norm_num) (by linarith))
  linarith [log_two_lt_d9, log_nonneg ha]

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical induction s using Finset.induction_on <;> simp_all

private lemma discrete_abel_sum_div (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, f d / (d : ℝ) = (∑ j ∈ Icc 1 N, f j) / ((N : ℝ) + 1) +
      ∑ d ∈ Icc 1 N, (∑ j ∈ Icc 1 d, f j) * (((d : ℝ))⁻¹ - ((d : ℝ) + 1)⁻¹) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Icc_one_succ, sum_insert (show n + 1 ∉ Icc 1 n by simp)]; rw [ih]
    push_cast; have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring

private lemma sum_Icc_rpow_neg_one_sub_inv_le {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 - (k : ℝ)⁻¹)) ≤ (k : ℝ) * (M : ℝ) ^ (k : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le hk with rfl | _hk2; · simp [rpow_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hstep : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (-(1 - (k : ℝ)⁻¹)) ≤
      (k : ℝ) * (m : ℝ) ^ (k : ℝ)⁻¹ - (k : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (k : ℝ)⁻¹ := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp only [Nat.cast_one, one_rpow, Nat.sub_self, Nat.cast_zero,
        zero_rpow (inv_pos.mpr hk_pos).ne', mul_zero, sub_zero, mul_one]; exact_mod_cast hk
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hd : ∀ t ∈ Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ),
        HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x ^ (k : ℝ)⁻¹) (t ^ (-(1 - (k : ℝ)⁻¹))) t :=
      fun t ht ↦ by
        convert (hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm1 ht.1).ne')
          (p := (k : ℝ)⁻¹)).const_mul (k : ℝ) using 1
        rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]; congr 1; ring
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope _ _
      (by exact_mod_cast (show m - 1 < m by omega) : ((m - 1 : ℕ) : ℝ) < (m : ℝ))
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (Set.Ioo_subset_Icc_self ht))
    rw [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hm]; ring, div_one] at hsl
    have hc_pos : 0 < c := lt_of_lt_of_le hm1 hc.1.le
    rw [← hsl, rpow_neg (by positivity), rpow_neg hc_pos.le]
    exact inv_anti₀ (rpow_pos_of_pos hc_pos _) (rpow_le_rpow hc_pos.le hc.2.le
      (by linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ k by exact_mod_cast hk)]))
  induction M with
  | zero => simp [zero_rpow (inv_pos.mpr hk_pos).ne']
  | succ n ih =>
    rw [Icc_one_succ, sum_insert (by simp)]
    have h1 := hstep (n + 1) (by omega); simp only [Nat.add_sub_cancel] at h1; linarith

private lemma log_pow_div_rpow_step_le (s : ℝ) (hs : 0 < s) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let A : ℝ := 1 + 2 * (m : ℝ) / s
    let G : ℝ → ℝ := fun t ↦ -(t ^ (-s) * (A + log t) ^ m)
    (1 + log ((n + 1 : ℕ) : ℝ)) ^ m / ((n + 1 : ℕ) : ℝ) ^ (1 + s) ≤
      (2 ^ (m + 1) / s) * (G (n + 1 : ℕ) - G n) := by
  intro A G
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [show 0 ≤ 2 * (m : ℝ) / s by positivity]
  let G' : ℝ → ℝ := fun t ↦ (s * (A + log t) ^ m - (m : ℝ) * (A + log t) ^ (m - 1)) / t ^ (1 + s)
  have hd_G : ∀ t : ℝ, 0 < t → HasDerivAt G (G' t) t := fun t ht ↦ by
    convert ((hasDerivAt_rpow_const (Or.inl ht.ne') (p := -s)).mul
      (((hasDerivAt_log ht.ne').const_add A).pow m)).neg using 1
    dsimp only [G']; rw [Pi.pow_apply, div_eq_mul_inv,
      show t ^ (-s - 1) = (t ^ (1 + s))⁻¹ by rw [← rpow_neg ht.le]; congr 1; ring,
      show t ^ (-s) * ((m : ℝ) * (A + log t) ^ (m - 1) * t⁻¹) =
        (t ^ (-s) * t⁻¹) * ((m : ℝ) * (A + log t) ^ (m - 1)) by ring,
      show t ^ (-s) * t⁻¹ = (t ^ (1 + s))⁻¹ by
        rw [← rpow_neg_one, ← rpow_add ht, ← rpow_neg ht.le]; congr 1; ring]; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope G G'
    (by exact_mod_cast Nat.lt_succ_self n : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
    (fun t ht ↦ (hd_G t (lt_of_lt_of_le hn_pos ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd_G t (lt_of_lt_of_le hn_pos ht.1.le))
  rw [show ((n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, div_one] at hsl
  have hc_pos : 0 < c := lt_of_lt_of_le hn_pos hc.1.le
  have hlogc : 0 ≤ log c := log_nonneg (hn1.trans hc.1.le)
  have hG'_ge : (s / 2) * (A + log c) ^ m / c ^ (1 + s) ≤ G' c := by
    refine div_le_div_of_nonneg_right ?_ (rpow_nonneg hc_pos.le _)
    cases m with
    | zero => simp; linarith
    | succ k =>
      rw [pow_succ, Nat.add_sub_cancel]
      have hlin : s / 2 * (A + log c) ≤ s * (A + log c) - ((k + 1 : ℕ) : ℝ) := by
        have : s * A = s + 2 * ((k + 1 : ℕ) : ℝ) := by dsimp only [A]; field_simp
        nlinarith
      linarith [mul_le_mul_of_nonneg_left hlin (pow_nonneg (by linarith : 0 ≤ A + log c) k)]
  have hlog_n1 : 1 + log ((n + 1 : ℕ) : ℝ) ≤ 2 * (A + log c) := by
    linarith [log_two_lt_d9, (log_le_log (by positivity)
      (by push_cast; linarith [hc.1] : ((n + 1 : ℕ) : ℝ) ≤ 2 * c)).trans_eq
      (log_mul (by norm_num) hc_pos.ne')]
  have hpow : (1 + log ((n + 1 : ℕ) : ℝ)) ^ m ≤ 2 ^ m * (A + log c) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀
      (by linarith [log_nonneg (show (1 : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.succ_pos n)])
      hlog_n1 m
  rw [← hsl]; exact ((div_le_div₀ (by positivity) hpow (by positivity)
    (rpow_le_rpow hc_pos.le hc.2.le (by linarith))).trans_eq
    (show 2 ^ m * (A + log c) ^ m / c ^ (1 + s) = (2 ^ (m + 1) / s) *
      ((s / 2) * (A + log c) ^ m / c ^ (1 + s)) by rw [pow_succ]; field_simp)).trans
    (mul_le_mul_of_nonneg_left hG'_ge (by positivity))

private lemma abs_tsum_tail_le_of_bound {f : ℕ → ℝ} {s K : ℝ} {m : ℕ} (hs : 0 < s) (hK : 0 ≤ K)
    (hf : ∀ d : ℕ, 1 ≤ d → |f d| ≤ K * ((1 + log d) ^ m / (d : ℝ) ^ (1 + s))) :
    Summable f ∧ ∃ C > 0, ∀ a : ℝ, 1 ≤ a →
      |(∑ d ∈ Icc 1 ⌊a⌋₊, f d) - ∑' d : ℕ, (if d = 0 then 0 else f d)| ≤
        C * a ^ (-s) * (1 + log a) ^ m := by
  let g : ℕ → ℝ := fun d ↦ if d = 0 then 0 else f d
  let A : ℝ := 1 + 2 * (m : ℝ) / s
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [show 0 ≤ 2 * (m : ℝ) / s by positivity]
  let G : ℝ → ℝ := fun t ↦ -(t ^ (-s) * (A + log t) ^ m)
  let C₀ : ℝ := 1 + 2 ^ (m + 1) / s * A ^ m
  have hpart_le : ∀ {N : ℕ}, 1 ≤ N → ∀ J : ℕ,
      ∑ d ∈ range J, ‖g (d + N)‖ ≤ K * C₀ * (N : ℝ) ^ (-s) * (1 + log N) ^ m :=
    fun {N} hN J ↦ by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hlogN : 0 ≤ log N := log_nonneg hN1
      cases J with
      | zero => simp only [range_zero, sum_empty]; positivity
      | succ J =>
        rw [sum_range_succ', zero_add]
        have hgN : ‖g N‖ ≤ K * ((N : ℝ) ^ (-s) * (1 + log N) ^ m) := by
          simp only [g, show N ≠ 0 by omega, ↓reduceIte, Real.norm_eq_abs]
          refine (hf N hN).trans (mul_le_mul_of_nonneg_left ?_ hK)
          rw [div_eq_mul_inv, mul_comm _ (((N : ℝ) ^ (1 + s))⁻¹), ← rpow_neg (by linarith)]
          exact mul_le_mul_of_nonneg_right
            (rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
        have htel : ∑ d ∈ range J, (G ((d + 1 + N : ℕ) : ℝ) - G ((d + N : ℕ) : ℝ)) =
            G ((J + N : ℕ) : ℝ) - G (N : ℝ) := by
          simpa [Nat.add_assoc, Nat.add_comm] using sum_range_sub (fun j ↦ G ((j + N : ℕ) : ℝ)) J
        have h1 : ∑ d ∈ range J, ‖g (d + 1 + N)‖ ≤
            K * (2 ^ (m + 1) / s) * (G ((J + N : ℕ) : ℝ) - G (N : ℝ)) := by
          rw [← htel, mul_sum]; refine sum_le_sum fun d _ ↦ ?_
          simp only [g, show d + 1 + N ≠ 0 by omega, ↓reduceIte, Real.norm_eq_abs]; rw [mul_assoc]
          exact (hf (d + 1 + N) (by omega)).trans (mul_le_mul_of_nonneg_left
            (by simpa [G, A, Nat.add_right_comm, sub_neg_eq_add] using
              log_pow_div_rpow_step_le s hs m (n := d + N) (by omega)) hK)
        have hGJN : G ((J + N : ℕ) : ℝ) ≤ 0 := by
          have := log_nonneg (show (1 : ℝ) ≤ (J + N : ℕ) by exact_mod_cast (by omega : 1 ≤ J + N))
          dsimp only [G]; linarith [show 0 ≤ ((J + N : ℕ) : ℝ) ^ (-s) *
            (A + log ((J + N : ℕ) : ℝ)) ^ m by positivity]
        have hGN : -G (N : ℝ) ≤ A ^ m * (N : ℝ) ^ (-s) * (1 + log N) ^ m := by
          dsimp only [G]; rw [neg_neg]
          have : (A + log N) ^ m ≤ A ^ m * (1 + log N) ^ m := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) m
          nlinarith [rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (-s)]
        have htail : ∑ d ∈ range J, ‖g (d + 1 + N)‖ ≤
            K * (2 ^ (m + 1) / s * A ^ m) * (N : ℝ) ^ (-s) * (1 + log N) ^ m :=
          (h1.trans (mul_le_mul_of_nonneg_left
            (show G ((J + N : ℕ) : ℝ) - G (N : ℝ) ≤ A ^ m * (N : ℝ) ^ (-s) * (1 + log N) ^ m
              by linarith) (by positivity))).trans_eq (by ring)
        dsimp only [C₀]; linarith
  have hg_norm : Summable (fun d : ℕ ↦ ‖g d‖) :=
    (summable_nat_add_iff 1).mp (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (hpart_le le_rfl))
  refine ⟨(summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hg_norm.of_norm).congr
    fun _ ↦ by simp [g]), K * C₀ * 2 ^ m + 1, by positivity, fun a ha ↦ ?_⟩
  have hpart : ∑ d ∈ Icc 1 ⌊a⌋₊, f d = ∑ d ∈ range (⌊a⌋₊ + 1), g d := by
    rw [show range (⌊a⌋₊ + 1) = insert 0 (Icc 1 ⌊a⌋₊) by ext; simp; omega,
      sum_insert (by simp), show g 0 = 0 by simp [g], zero_add]
    exact sum_congr rfl fun d hd ↦ by have := (mem_Icc.mp hd).1; simp [g, show d ≠ 0 by omega]
  rw [hpart, show (∑ d ∈ range (⌊a⌋₊ + 1), g d) - ∑' d : ℕ, g d =
    -(∑' d : ℕ, g (d + (⌊a⌋₊ + 1))) by linarith [hg_norm.of_norm.sum_add_tsum_nat_add (⌊a⌋₊ + 1)],
    abs_neg]
  have hN_ge : a ≤ ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one a).le
  have hrpow : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ^ (-s) ≤ a ^ (-s) := by
    rw [rpow_neg (by linarith), rpow_neg (by linarith)]
    exact inv_anti₀ (rpow_pos_of_pos (by linarith) _) (rpow_le_rpow (by linarith) hN_ge hs.le)
  have hlog : (1 + log ((⌊a⌋₊ + 1 : ℕ) : ℝ)) ^ m ≤ 2 ^ m * (1 + log a) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by have := log_nonneg (ha.trans hN_ge); linarith)
      (one_add_log_le_two_mul ha (by linarith)
        (by have := Nat.floor_le (by linarith : 0 ≤ a); push_cast; linarith)) m
  have htsum : |∑' d : ℕ, g (d + (⌊a⌋₊ + 1))| ≤
      K * C₀ * ((⌊a⌋₊ + 1 : ℕ) : ℝ) ^ (-s) * (1 + log ((⌊a⌋₊ + 1 : ℕ) : ℝ)) ^ m :=
    ((Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm
      (show Summable (fun d : ℕ ↦ ‖g (d + (⌊a⌋₊ + 1))‖) from
        (summable_nat_add_iff (⌊a⌋₊ + 1)).mpr hg_norm)).trans
      (tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) (hpart_le (by omega)))
  have hnn : 0 ≤ a ^ (-s) * (1 + log a) ^ m := by have := log_nonneg ha; positivity
  have : 0 ≤ ((⌊a⌋₊ + 1 : ℕ) : ℝ) ^ (-s) := rpow_nonneg (by linarith) _
  have : 0 ≤ log ((⌊a⌋₊ + 1 : ℕ) : ℝ) := log_nonneg (ha.trans hN_ge)
  exact htsum.trans ((show K * C₀ * ((⌊a⌋₊ + 1 : ℕ) : ℝ) ^ (-s) *
    (1 + log ((⌊a⌋₊ + 1 : ℕ) : ℝ)) ^ m ≤ K * C₀ * a ^ (-s) * (2 ^ m * (1 + log a) ^ m)
    by gcongr).trans (by nlinarith))

private lemma exists_stieltjes_sum_log_pow_div (r : ℕ) : ∃ γ : ℝ, ∃ C > 0, ∀ b : ℝ, 1 ≤ b →
      |logDivSum r b - (log b) ^ (r + 1) / ((r : ℝ) + 1) - γ| ≤ C * (1 + log b) ^ r / b := by
  let f : ℝ → ℝ := fun t ↦ (log t) ^ r / t
  let F : ℝ → ℝ := fun t ↦ (log t) ^ (r + 1) / ((r : ℝ) + 1)
  have hd_F : ∀ t : ℝ, 0 < t → HasDerivAt F (f t) t := fun t ht ↦ by
    convert ((hasDerivAt_log ht.ne').pow (r + 1)).div_const ((r : ℝ) + 1) using 1
    dsimp only [f]; push_cast; field_simp [ht.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]
  have hMVT_F : ∀ {u v : ℝ}, 0 < u → u < v → ∃ c ∈ Set.Ioo u v, F v - F u = f c * (v - u) :=
    fun {u v} hu huv ↦ by
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F f huv
        (fun t ht ↦ (hd_F t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd_F t (lt_of_lt_of_le hu ht.1.le))
      exact ⟨c, hc, by rw [hsl]; field_simp [sub_ne_zero.mpr huv.ne']⟩
  have hd_f : ∀ t : ℝ, 0 < t → HasDerivAt f
      (((r : ℝ) * (log t) ^ (r - 1) * t⁻¹ * t - (log t) ^ r * 1) / t ^ 2) t :=
    fun t ht ↦ ((hasDerivAt_log ht.ne').pow r).div (hasDerivAt_id t) ht.ne'
  let dTerm : ℕ → ℝ := fun n ↦ f n - (F (n + 1 : ℕ) - F n)
  have hd_bnd : ∀ n : ℕ, 1 ≤ n →
      |dTerm n| ≤ ((r + 1 : ℝ) * 2 ^ r) * ((1 + log n) ^ r / (n : ℝ) ^ (1 + (1 : ℝ))) :=
    fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      obtain ⟨c, hc, hsc⟩ := hMVT_F hn_pos
        (by exact_mod_cast Nat.lt_succ_self n : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
      rw [show ((n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, mul_one] at hsc
      obtain ⟨ξ, hξ, hsξ⟩ := exists_hasDerivAt_eq_slope f _ hc.1
        (fun t ht ↦ (hd_f t (lt_of_lt_of_le hn_pos ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd_f t (lt_of_lt_of_le hn_pos ht.1.le))
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hn_pos hξ.1.le
      have hlogξ_nn : 0 ≤ log ξ := log_nonneg (hn1.trans hξ.1.le)
      have hnum_le : |(r : ℝ) * (log ξ) ^ (r - 1) * ξ⁻¹ * ξ - (log ξ) ^ r * 1| ≤
          (r + 1 : ℝ) * (1 + log ξ) ^ r := by
        rw [mul_assoc, inv_mul_cancel₀ hξ_pos.ne', mul_one, mul_one]
        have h1 : (log ξ) ^ (r - 1) ≤ (1 + log ξ) ^ r :=
          (pow_le_pow_left₀ hlogξ_nn (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (Nat.sub_le r 1))
        have h2 := pow_le_pow_left₀ hlogξ_nn (by linarith : log ξ ≤ 1 + log ξ) r
        have h3 := (abs_sub ((r : ℝ) * (log ξ) ^ (r - 1)) ((log ξ) ^ r)).trans_eq
          (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
        nlinarith
      rw [show dTerm n = -(f c - f n) by dsimp only [dTerm]; linarith [hsc], abs_neg,
        show f c - f n = (((r : ℝ) * (log ξ) ^ (r - 1) * ξ⁻¹ * ξ - (log ξ) ^ r * 1) /
          ξ ^ 2) * (c - n) by rw [hsξ]; field_simp [(sub_pos.mpr hc.1).ne'],
        abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hξ_pos), abs_of_pos (sub_pos.mpr hc.1),
        show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
      have hpow2 : (1 + log ξ) ^ r ≤ 2 ^ r * (1 + log n) ^ r := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (one_add_log_le_two_mul hn1 hξ_pos
          (hξ.2.le.trans (hc.2.le.trans (by push_cast; linarith)))) r
      have hcn : c - (n : ℝ) ≤ 1 := by
        linarith [hc.2, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      refine (mul_le_mul (div_le_div_of_nonneg_right hnum_le (sq_nonneg ξ)) hcn
        (by linarith [hc.1]) (by positivity)).trans ?_; rw [mul_one]
      exact (div_le_div₀ (by have := log_nonneg hn1; positivity)
        (mul_le_mul_of_nonneg_left hpow2 (by positivity)) (by positivity)
        (by nlinarith [hξ.1.le] : (n : ℝ) ^ 2 ≤ ξ ^ 2)).trans_eq (by ring)
  obtain ⟨_, C₁, hC₁, htail⟩ := abs_tsum_tail_le_of_bound (s := 1) (m := r)
    zero_lt_one (by positivity) hd_bnd
  let γ : ℝ := ∑' d : ℕ, if d = 0 then 0 else dTerm d
  have hpart : ∀ N : ℕ, (∑ m ∈ Icc 1 N, (log m) ^ r / (m : ℝ)) - F (N + 1 : ℕ) =
      ∑ m ∈ Icc 1 N, dTerm m := fun N ↦ by
    induction N with
    | zero => simp [F]
    | succ n ih =>
      rw [Icc_one_succ, sum_insert (by simp), sum_insert (by simp), ← ih]
      simp only [dTerm, f]; push_cast; ring
  have hF_gap : ∀ b : ℝ, 1 ≤ b →
      |F ((⌊b⌋₊ + 1 : ℕ) : ℝ) - F b| ≤ 2 ^ r * (1 + log b) ^ r / b := fun b hb ↦ by
    have hb_lt : b < ((⌊b⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one b
    obtain ⟨c, hc, hsl⟩ := hMVT_F (by linarith) hb_lt
    have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) hc.1.le
    have hlen : ((⌊b⌋₊ + 1 : ℕ) : ℝ) - b ≤ 1 := by
      have := Nat.floor_le (by linarith : 0 ≤ b); push_cast; linarith
    have hfc_nn : 0 ≤ f c := by
      have := log_nonneg (hb.trans hc.1.le); dsimp only [f]; positivity
    rw [hsl, abs_of_nonneg (mul_nonneg hfc_nn (sub_nonneg.mpr hb_lt.le))]
    have hpow : (log c) ^ r ≤ 2 ^ r * (1 + log b) ^ r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (log_nonneg (hb.trans hc.1.le))
        (by linarith [one_add_log_le_two_mul hb hc_pos (by linarith [hc.2, hlen])]) r
    exact (mul_le_of_le_one_right hfc_nn hlen).trans
      (div_le_div₀ (by have := log_nonneg hb; positivity) hpow (by linarith) hc.1.le)
  refine ⟨γ, 2 ^ r + C₁, by positivity, fun b hb ↦ ?_⟩
  rw [show logDivSum r b - (log b) ^ (r + 1) / ((r : ℝ) + 1) - γ =
    (F ((⌊b⌋₊ + 1 : ℕ) : ℝ) - F b) + ((∑ m ∈ Icc 1 ⌊b⌋₊, dTerm m) - γ) by
      have := hpart ⌊b⌋₊; dsimp only [logDivSum, F] at this ⊢; linarith]
  have h2 := htail b hb; rw [rpow_neg_one] at h2
  exact ((abs_add_le _ _).trans (add_le_add (hF_gap b hb) h2)).trans_eq (by ring)

private lemma piltz_leadingCoeff_binomial_identity {k : ℕ} (hk : 1 ≤ k) :
    ((k.factorial : ℝ)⁻¹) * ((k : ℝ) / ((k : ℝ) + 1)) ^ k + (((k - 1).factorial : ℝ)⁻¹) *
      ∑ r ∈ range k, ((Nat.choose (k - 1) r : ℝ) * (-1 : ℝ) ^ r) *
        (((r : ℝ) + 1) * ((k : ℝ) + 1) ^ (r + 1))⁻¹ = (k.factorial : ℝ)⁻¹ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hterm : ∀ r ∈ range k, ((Nat.choose (k - 1) r : ℝ) * (-1 : ℝ) ^ r) *
      (((r : ℝ) + 1) * ((k : ℝ) + 1) ^ (r + 1))⁻¹ =
      -(k : ℝ)⁻¹ * ((Nat.choose k (r + 1) : ℝ) * (-(1 / ((k : ℝ) + 1))) ^ (r + 1)) := fun r _ ↦ by
    have hnat := Nat.add_one_mul_choose_eq (k - 1) r; rw [show k - 1 + 1 = k by omega] at hnat
    have hcast : ((k : ℝ) * (Nat.choose (k - 1) r : ℝ)) =
        ((Nat.choose k (r + 1) : ℝ) * ((r : ℝ) + 1)) := by exact_mod_cast hnat
    have hc : (Nat.choose (k - 1) r : ℝ) / ((r : ℝ) + 1) = (Nat.choose k (r + 1) : ℝ) / (k : ℝ) :=
      (div_eq_div_iff (by positivity) hk_ne).mpr (by linarith)
    rw [show -(1 / ((k : ℝ) + 1)) = (-1 : ℝ) * (((k : ℝ) + 1)⁻¹) by ring, mul_pow,
      pow_succ (-1 : ℝ) r, mul_inv, inv_pow,
      show ((Nat.choose (k - 1) r : ℝ) * (-1 : ℝ) ^ r) *
        (((r : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) ^ (r + 1))⁻¹) =
        ((Nat.choose (k - 1) r : ℝ) / ((r : ℝ) + 1)) *
          ((-1 : ℝ) ^ r * (((k : ℝ) + 1) ^ (r + 1))⁻¹) by ring, hc]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have hbinom : ((k : ℝ) / ((k : ℝ) + 1)) ^ k =
      1 + ∑ r ∈ range k, (Nat.choose k (r + 1) : ℝ) * (-(1 / ((k : ℝ) + 1))) ^ (r + 1) := by
    rw [show (k : ℝ) / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) + 1 by field_simp; ring,
      add_pow, sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one]; ring
  rw [show ∑ r ∈ range k, (Nat.choose k (r + 1) : ℝ) * (-(1 / ((k : ℝ) + 1))) ^ (r + 1) =
    ((k : ℝ) / ((k : ℝ) + 1)) ^ k - 1 by linarith, hfac, mul_inv]; ring

private lemma piltz_step_poly_spec {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ)
    (hdeg : P.natDegree = k - 1) (hlc : P.leadingCoeff = ((k - 1).factorial : ℝ)⁻¹)
    (γ : ℕ → ℝ) (c_tail : ℝ) :
    ∃ P' : Polynomial ℝ, P'.natDegree = k ∧ P'.leadingCoeff = (k.factorial : ℝ)⁻¹ ∧
      ∀ u : ℝ, P'.eval u = (∑ j ∈ range k, P.coeff j *
          (((k : ℝ) / ((k : ℝ) + 1) * u) ^ (j + 1) / ((j : ℝ) + 1) + γ j)) + c_tail +
        ∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r *
            (u ^ (j - r) * ((((k : ℝ) + 1)⁻¹ * u) ^ (r + 1) / ((r : ℝ) + 1) + γ r)) := by
  let α : ℝ := (k : ℝ) / ((k : ℝ) + 1); let c₀ : ℝ := (∑ j ∈ range k, P.coeff j * γ j) + c_tail
  let T : ℕ → Polynomial ℝ := fun j ↦
    C (P.coeff j * (α ^ (j + 1) / ((j : ℝ) + 1) + ∑ r ∈ range (j + 1),
      (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r * (((r : ℝ) + 1) * ((k : ℝ) + 1) ^ (r + 1))⁻¹)) *
      X ^ (j + 1) +
    ∑ r ∈ range (j + 1), C (P.coeff j * (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r * γ r) * X ^ (j - r)
  let P' : Polynomial ℝ := C c₀ + ∑ j ∈ range k, T j
  have hT_zero : ∀ {j m : ℕ}, j < k → m ≠ j + 1 → k ≤ m → (T j).coeff m = 0 := fun hj hm hmk ↦ by
    dsimp only [T]; rw [coeff_add, coeff_C_mul_X_pow, poly_finset_sum_coeff,
      ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_add]
    exact sum_eq_zero fun _ _ ↦ by
      rw [coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun _ ↦ by omega
  have hP'_gt : ∀ m : ℕ, k < m → P'.coeff m = 0 := fun m hm ↦ by
    simp only [P', coeff_add, coeff_C, show m ≠ 0 by omega, ↓reduceIte, zero_add]
    rw [poly_finset_sum_coeff]; exact sum_eq_zero fun j hj ↦ hT_zero (mem_range.mp hj)
      (by have := mem_range.mp hj; omega) hm.le
  have hP'_k : P'.coeff k = (k.factorial : ℝ)⁻¹ := by
    have hk1 : P.coeff (k - 1) = ((k - 1).factorial : ℝ)⁻¹ := by
      simpa [leadingCoeff, hdeg] using hlc
    simp only [P', coeff_add, coeff_C, show k ≠ 0 by omega, ↓reduceIte, zero_add]
    rw [poly_finset_sum_coeff, sum_eq_single (k - 1)]
    · dsimp only [T]; rw [coeff_add, coeff_C_mul_X_pow, poly_finset_sum_coeff,
        show k - 1 + 1 = k by omega, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hzero : ∑ r ∈ range k, (C (P.coeff (k - 1) * (Nat.choose (k - 1) r : ℝ) *
          (-1 : ℝ) ^ r * γ r) * X ^ (k - 1 - r)).coeff k = 0 := sum_eq_zero fun _ _ ↦ by
        rw [coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun _ ↦ by omega
      rw [hzero, add_zero, hk1, Nat.cast_sub hk, Nat.cast_one,
        show (k : ℝ) - 1 + 1 = (k : ℝ) by ring, mul_add,
        show (((k - 1).factorial : ℝ)⁻¹) * (α ^ k / (k : ℝ)) = (k.factorial : ℝ)⁻¹ * α ^ k by
          rw [show (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) by
            exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm, mul_inv]; ring]
      exact piltz_leadingCoeff_binomial_identity hk
    · exact fun j hj hne ↦ hT_zero (mem_range.mp hj) (by have := mem_range.mp hj; omega) le_rfl
    · exact fun hm' ↦ absurd (mem_range.mpr (by omega)) hm'
  have hdeg' : P'.natDegree = k := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr hP'_gt) (by rw [hP'_k]; positivity)
  refine ⟨P', hdeg', by rw [leadingCoeff, hdeg', hP'_k], fun u ↦ ?_⟩
  simp only [P', eval_add, eval_C, eval_finsetSum, T, eval_mul, eval_X, eval_pow, c₀]
  have hT : ∀ j ∈ range k, P.coeff j * (α ^ (j + 1) / ((j : ℝ) + 1) + ∑ r ∈ range (j + 1),
        (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r * (((r : ℝ) + 1) * ((k : ℝ) + 1) ^ (r + 1))⁻¹) *
        u ^ (j + 1) +
      ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r * γ r * u ^ (j - r) =
      P.coeff j * ((α * u) ^ (j + 1) / ((j : ℝ) + 1)) +
      ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) * (-1 : ℝ) ^ r *
        (u ^ (j - r) * ((((k : ℝ) + 1)⁻¹ * u) ^ (r + 1) / ((r : ℝ) + 1) + γ r)) := fun j _ ↦ by
    rw [mul_add, add_mul, mul_sum, sum_mul, add_assoc]; congr 1
    · rw [mul_pow]; ring
    · rw [← sum_add_distrib]; refine sum_congr rfl fun r hr ↦ ?_
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [show u ^ (j + 1) = u ^ (j - r) * u ^ (r + 1) by
        rw [← pow_add, show j - r + (r + 1) = j + 1 by omega], mul_pow, div_eq_mul_inv,
        mul_inv, inv_pow]; ring
  rw [sum_congr rfl hT, sum_add_distrib]
  have h1 : (∑ j ∈ range k, P.coeff j * γ j) +
      (∑ j ∈ range k, P.coeff j * ((α * u) ^ (j + 1) / ((j : ℝ) + 1))) =
      ∑ j ∈ range k, P.coeff j * ((α * u) ^ (j + 1) / ((j : ℝ) + 1) + γ j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma piltz_step_hyperbola_decomp {k : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree < k)
    (γ : ℕ → ℝ) (cR : ℝ) {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : b = x / a) (P'_eval : ℝ)
    (hP' : P'_eval = (∑ j ∈ range k, P.coeff j * ((log a) ^ (j + 1) / ((j : ℝ) + 1) + γ j)) + cR +
      ∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) *
        (-1 : ℝ) ^ r * ((log x) ^ (j - r) * ((log b) ^ (r + 1) / ((r : ℝ) + 1) + γ r))) :
    piltzSum (k + 1) x - x * P'_eval =
      piltzSum k a * (x / ((⌊a⌋₊ : ℝ) + 1) - (⌊b⌋₊ : ℝ)) + (-fracErr k x a) +
      x * (∑ j ∈ range k, P.coeff j * stieltjesErr γ j a) +
      x * (rTailSum k P a - cR) + bSumErr k P x b + x * dblStieltjes k P γ x b := by
  have hdk1 : (piltzDivisor (k + 1) : ArithmeticFunction ℝ) =
      (piltzDivisor k : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) := by
    rw [piltzDivisor_def, piltzDivisor_def, pow_succ]; simp [natCoe_mul]
  have hzeta_sum : ∀ y : ℝ, ∑ m ∈ Icc 1 ⌊y⌋₊, (ζ : ArithmeticFunction ℝ) m = (⌊y⌋₊ : ℝ) :=
    fun y ↦ by
      trans ∑ _m ∈ Icc 1 ⌊y⌋₊, (1 : ℝ)
      · exact sum_congr rfl fun m hm ↦ by
          have := (mem_Icc.mp hm).1; simp [zeta_apply, show m ≠ 0 by omega]
      · simp
  have hLHS : piltzSum (k + 1) x =
      (∑ d ∈ Icc 1 ⌊a⌋₊, (piltzDivisor k d : ℝ) * (⌊x / (d : ℝ)⌋₊ : ℝ)) +
        (∑ m ∈ Icc 1 ⌊b⌋₊, piltzSum k (x / (m : ℝ))) - piltzSum k a * (⌊b⌋₊ : ℝ) := by
    rw [show piltzSum (k + 1) x = ∑ n ∈ Icc 1 ⌊x⌋₊,
      ((piltzDivisor k : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n by
        dsimp only [piltzSum]; rw [← hdk1]; rfl,
      sum_Icc_mul_eq_dirichletHyperbola_real _ _ x a b ha hb]
    congr 1
    · congr 1
      · exact sum_congr rfl fun _ _ ↦ by rw [← mul_sum, hzeta_sum]; rfl
      · exact sum_congr rfl fun m hm ↦ sum_congr rfl fun _ _ ↦ by
          have := (mem_Icc.mp hm).1; simp [zeta_apply, show m ≠ 0 by omega]
    · dsimp only [piltzSum]; rw [sum_mul]
      exact sum_congr rfl fun _ _ ↦ by rw [← mul_sum, hzeta_sum]; rfl
  have hS1_frac : (∑ d ∈ Icc 1 ⌊a⌋₊, (piltzDivisor k d : ℝ) * (⌊x / (d : ℝ)⌋₊ : ℝ)) =
      x * (∑ d ∈ Icc 1 ⌊a⌋₊, (piltzDivisor k d : ℝ) / (d : ℝ)) - fracErr k x a := by
    dsimp only [fracErr]; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hAbel_split : ∑ d ∈ Icc 1 ⌊a⌋₊, (∑ j ∈ Icc 1 d, (piltzDivisor k j : ℝ)) *
        (((d : ℝ))⁻¹ - ((d : ℝ) + 1)⁻¹) =
      (∑ j ∈ range k, P.coeff j * logDivSum j a) + rTailSum k P a := by
    have hP_sum : ∑ d ∈ Icc 1 ⌊a⌋₊, P.eval (log d) / (d : ℝ) =
        ∑ j ∈ range k, P.coeff j * logDivSum j a := by
      trans ∑ d ∈ Icc 1 ⌊a⌋₊, ∑ j ∈ range k, P.coeff j * ((log d) ^ j / (d : ℝ))
      · exact sum_congr rfl fun d _ ↦ by
          rw [eval_eq_sum_range' hdeg, Finset.sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
      · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
    dsimp only [rTailSum]; rw [← hP_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ ↦ by dsimp only [piltzSum]; rw [Nat.floor_natCast]; ring
  have hS2_split : ∑ m ∈ Icc 1 ⌊b⌋₊, piltzSum k (x / (m : ℝ)) =
      x * (∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) *
        (-1 : ℝ) ^ r * (log x) ^ (j - r) * logDivSum r b) + bSumErr k P x b := by
    have h1 : ∀ m ∈ Icc 1 ⌊b⌋₊, piltzSum k (x / (m : ℝ)) = x * (P.eval (log x - log m) / (m : ℝ)) +
        (piltzSum k (x / m) - (x / m) * P.eval (log (x / m))) := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (mem_Icc.mp hm).1; omega)
      rw [log_div hx.ne' hm_pos.ne']; ring
    dsimp only [bSumErr]; rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum]; congr 2
    trans ∑ m ∈ Icc 1 ⌊b⌋₊, ∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) *
        (-1 : ℝ) ^ r * (log x) ^ (j - r) * ((log m) ^ r / (m : ℝ))
    · refine sum_congr rfl fun m _ ↦ ?_
      rw [eval_eq_sum_range' hdeg, Finset.sum_div]; refine sum_congr rfl fun j _ ↦ ?_
      rw [sub_eq_add_neg, add_comm (log x), add_pow, mul_sum, Finset.sum_div]
      exact sum_congr rfl fun _ _ ↦ by rw [neg_pow]; ring
    · rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
  rw [hLHS, hS1_frac, discrete_abel_sum_div, hAbel_split, hS2_split, hP']
  have h1 : ∑ j ∈ range k, P.coeff j * stieltjesErr γ j a =
      (∑ j ∈ range k, P.coeff j * logDivSum j a) -
        ∑ j ∈ range k, P.coeff j * ((log a) ^ (j + 1) / ((j : ℝ) + 1) + γ j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp only [stieltjesErr]; ring
  have h2 : dblStieltjes k P γ x b =
      (∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) *
        (-1 : ℝ) ^ r * (log x) ^ (j - r) * logDivSum r b) -
      ∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) *
        (-1 : ℝ) ^ r * ((log x) ^ (j - r) * ((log b) ^ (r + 1) / ((r : ℝ) + 1) + γ r)) := by
    dsimp only [dblStieltjes]; rw [← sum_sub_distrib]
    refine sum_congr rfl fun _ _ ↦ ?_; rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by dsimp only [stieltjesErr]; ring
  rw [h1, h2, show ∑ j ∈ Icc 1 ⌊a⌋₊, (piltzDivisor k j : ℝ) = piltzSum k a from rfl]; ring

private lemma piltz_step_branch1_bound {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (γ Cst : ℕ → ℝ)
    (hCst : ∀ r, 0 < Cst r)
    (hst : ∀ (r : ℕ) (b : ℝ), 1 ≤ b → |stieltjesErr γ r b| ≤ Cst r * (1 + log b) ^ r / b)
    {CR cR : ℝ} (hCR : 0 < CR) (hR_tail : ∀ a, 1 ≤ a →
      |rTailSum k P a - cR| ≤ CR * a ^ (-(k : ℝ)⁻¹) * (1 + log a) ^ (k - 1))
    {x a b : ℝ} (hx : 1 ≤ x) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hba : b ≤ a) (hab : a * b = x)
    (hxa : x * a ^ (-(k : ℝ)⁻¹) = a) :
    |piltzSum k a * (x / ((⌊a⌋₊ : ℝ) + 1) - (⌊b⌋₊ : ℝ))| + |-fracErr k x a| +
    |x * (∑ j ∈ range k, P.coeff j * stieltjesErr γ j a)| + |x * (rTailSum k P a - cR)| ≤
      (4 * (3 : ℝ) ^ (k - 1) + (∑ j ∈ range k, |P.coeff j| * Cst j) + CR) *
        a * (1 + log x) ^ (k - 1) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx; have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hb_div : b = x / a := eq_div_of_mul_eq ha_pos.ne' (by linarith)
  have hlogx_nn : 0 ≤ log x := log_nonneg hx; have hloga_nn : 0 ≤ log a := log_nonneg ha1
  have hloga_le : 1 + log a ≤ 1 + log x := by linarith [log_le_log ha_pos (show a ≤ x by nlinarith)]
  have hDa_le : piltzSum k a ≤ (3 : ℝ) ^ (k - 1) * a * (1 + log x) ^ (k - 1) := by
    refine (sum_Icc_piltzDivisor_le hk ha1).trans ?_
    have : log (2 * a) ≤ 1 + log x := by
      rw [log_mul (by norm_num) ha_pos.ne']; linarith [log_two_lt_d9]
    gcongr; exact log_nonneg (by linarith)
  have h1 : |piltzSum k a * (x / ((⌊a⌋₊ : ℝ) + 1) - (⌊b⌋₊ : ℝ))| ≤
      3 * (3 : ℝ) ^ (k - 1) * a * (1 + log x) ^ (k - 1) := by
    rw [abs_mul, abs_of_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    have hfl_a : a ≤ (⌊a⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one a).le
    have hx_le_b : x / ((⌊a⌋₊ : ℝ) + 1) ≤ b :=
      hb_div ▸ div_le_div_of_nonneg_left hx_pos.le ha_pos hfl_a
    have hgap : b - x / ((⌊a⌋₊ : ℝ) + 1) ≤ b / ((⌊a⌋₊ : ℝ) + 1) := by
      rw [show b - x / ((⌊a⌋₊ : ℝ) + 1) = b * ((⌊a⌋₊ : ℝ) + 1 - a) / ((⌊a⌋₊ : ℝ) + 1) by
        rw [hb_div]; field_simp [ha_pos.ne', (by positivity : (⌊a⌋₊ : ℝ) + 1 ≠ 0)]]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hb_pos.le (by linarith [Nat.floor_le ha_pos.le])) (by positivity)
    have hdiv : b / ((⌊a⌋₊ : ℝ) + 1) ≤ 1 :=
      (div_le_div_of_nonneg_left hb_pos.le ha_pos hfl_a).trans ((div_le_one ha_pos).mpr hba)
    have hdiff : |x / ((⌊a⌋₊ : ℝ) + 1) - (⌊b⌋₊ : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Nat.floor_le hb_pos.le, Nat.lt_floor_add_one b]
    have hpos_r : 0 ≤ (3 : ℝ) ^ (k - 1) * a * (1 + log x) ^ (k - 1) := by positivity
    nlinarith [mul_le_mul hDa_le hdiff (abs_nonneg _) hpos_r]
  have h2 : |-fracErr k x a| ≤ (3 : ℝ) ^ (k - 1) * a * (1 + log x) ^ (k - 1) := by
    dsimp only [fracErr]; rw [abs_neg, abs_of_nonneg (sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.floor_le (by positivity))))]
    exact (sum_le_sum fun d _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [Nat.lt_floor_add_one (x / (d : ℝ))])).trans hDa_le
  have h3 : |x * (∑ j ∈ range k, P.coeff j * stieltjesErr γ j a)| ≤
      (∑ j ∈ range k, |P.coeff j| * Cst j) * a * (1 + log x) ^ (k - 1) := by
    rw [abs_mul, abs_of_pos hx_pos]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hx_pos.le).trans ?_
    rw [mul_sum, sum_mul, sum_mul]; refine sum_le_sum fun j hj ↦ ?_; rw [abs_mul]
    have hpow : (1 + log a) ^ j ≤ (1 + log x) ^ (k - 1) :=
      (pow_le_pow_left₀ (by linarith) hloga_le j).trans
        (pow_le_pow_right₀ (by linarith) (by have := mem_range.mp hj; omega))
    exact (show x * (|P.coeff j| * |stieltjesErr γ j a|) ≤
      x * (|P.coeff j| * (Cst j * (1 + log a) ^ j / a)) by gcongr; exact hst j a ha1).trans
      ((le_of_eq (by rw [hb_div]; ring)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hba (mul_nonneg (abs_nonneg _) (hCst j).le)) hpow (by positivity)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (hCst j).le) ha_pos.le)))
  have h4 : |x * (rTailSum k P a - cR)| ≤ CR * a * (1 + log x) ^ (k - 1) := by
    rw [abs_mul, abs_of_pos hx_pos]; have := pow_le_pow_left₀ (by linarith) hloga_le (k - 1)
    exact ((mul_le_mul_of_nonneg_left (hR_tail a ha1) hx_pos.le).trans_eq
      (by rw [show x * (CR * a ^ (-(k : ℝ)⁻¹) * (1 + log a) ^ (k - 1)) =
        CR * (x * a ^ (-(k : ℝ)⁻¹)) * (1 + log a) ^ (k - 1) by ring, hxa])).trans (by gcongr)
  linarith

private lemma piltz_step_branch2_bound {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (γ Cst : ℕ → ℝ)
    (hCst : ∀ r, 0 < Cst r)
    (hst : ∀ (r : ℕ) (b : ℝ), 1 ≤ b → |stieltjesErr γ r b| ≤ Cst r * (1 + log b) ^ r / b)
    {Ck : ℝ} (hCk : 0 < Ck) (hIH : ∀ y, 1 ≤ y → |piltzSum k y - y * P.eval (log y)| ≤
      Ck * y ^ (1 - (k : ℝ)⁻¹) * (1 + log y) ^ (k - 2))
    {x a b : ℝ} (hx : 1 ≤ x) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hba : b ≤ a) (hab : a * b = x)
    (hxb : x ^ (1 - (k : ℝ)⁻¹) * b ^ (k : ℝ)⁻¹ = a) :
    |bSumErr k P x b| + |x * dblStieltjes k P γ x b| ≤
      (Ck * (k : ℝ) + ∑ j ∈ range k, ∑ r ∈ range (j + 1),
        |P.coeff j| * (Nat.choose j r : ℝ) * Cst r) * a * (1 + log x) ^ (k - 1) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx; have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha_div : a = x / b := eq_div_of_mul_eq hb_pos.ne' hab; have ha_le_x : a ≤ x := by nlinarith
  have hlogx_nn : 0 ≤ log x := log_nonneg hx; have hlogb_nn : 0 ≤ log b := log_nonneg hb1
  have hlogb_le : 1 + log b ≤ 1 + log x := by linarith [log_le_log hb_pos (hba.trans ha_le_x)]
  have h6 : |bSumErr k P x b| ≤ Ck * (k : ℝ) * a * (1 + log x) ^ (k - 1) := by
    dsimp only [bSumErr]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ Icc 1 ⌊b⌋₊, |piltzSum k (x / m) - (x / m) * P.eval (log (x / m))| ≤
        Ck * x ^ (1 - (k : ℝ)⁻¹) * (1 + log x) ^ (k - 2) *
          (m : ℝ) ^ (-(1 - (k : ℝ)⁻¹)) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hxm_ge1 : 1 ≤ x / (m : ℝ) := (one_le_div hm_pos).mpr
        (((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le hb_pos.le)).trans
          (hba.trans ha_le_x))
      have hlog_xm : 1 + log (x / (m : ℝ)) ≤ 1 + log x := by
        rw [log_div hx_pos.ne' hm_pos.ne']
        linarith [log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
      have hle : Ck * (x / (m : ℝ)) ^ (1 - (k : ℝ)⁻¹) * (1 + log (x / (m : ℝ))) ^ (k - 2) ≤
          Ck * (x / (m : ℝ)) ^ (1 - (k : ℝ)⁻¹) * (1 + log x) ^ (k - 2) := by
        gcongr; have := log_nonneg hxm_ge1; linarith
      exact ((hIH _ hxm_ge1).trans hle).trans_eq
        (by rw [div_rpow hx_pos.le hm_pos.le, rpow_neg hm_pos.le, div_eq_mul_inv]; ring)
    refine (sum_le_sum hterm).trans ?_; rw [← mul_sum]
    have hpow : (1 + log x) ^ (k - 2) ≤ (1 + log x) ^ (k - 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hsum_m := (sum_Icc_rpow_neg_one_sub_inv_le hk ⌊b⌋₊).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hb_pos.le) (by positivity)) hk_pos.le)
    exact ((mul_le_mul_of_nonneg_left hsum_m (by positivity)).trans_eq
      (by rw [show Ck * x ^ (1 - (k : ℝ)⁻¹) * (1 + log x) ^ (k - 2) *
        ((k : ℝ) * b ^ (k : ℝ)⁻¹) = Ck * (k : ℝ) * (x ^ (1 - (k : ℝ)⁻¹) * b ^ (k : ℝ)⁻¹) *
          (1 + log x) ^ (k - 2) by ring, hxb])).trans (by gcongr)
  have h7 : |x * dblStieltjes k P γ x b| ≤ (∑ j ∈ range k, ∑ r ∈ range (j + 1),
        |P.coeff j| * (Nat.choose j r : ℝ) * Cst r) * a * (1 + log x) ^ (k - 1) := by
    dsimp only [dblStieltjes]; rw [abs_mul, abs_of_pos hx_pos]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hx_pos.le).trans ?_
    rw [mul_sum, sum_mul, sum_mul]; refine sum_le_sum fun j hj ↦ ?_
    have hj' : j ≤ k - 1 := by have := mem_range.mp hj; omega
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hx_pos.le).trans ?_
    rw [mul_sum, sum_mul, sum_mul]; refine sum_le_sum fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast,
      abs_of_nonneg (pow_nonneg hlogx_nn _)]
    have hlog_prod : (log x) ^ (j - r) * (1 + log b) ^ r ≤ (1 + log x) ^ (k - 1) :=
      (mul_le_mul (pow_le_pow_left₀ hlogx_nn (by linarith : log x ≤ 1 + log x) _)
        (pow_le_pow_left₀ (by linarith) hlogb_le _) (by positivity) (by positivity)).trans
        (by rw [← pow_add, Nat.sub_add_cancel hrj]; exact pow_le_pow_right₀ (by linarith) hj')
    have := (hCst r).le
    have hst_step : x * (|P.coeff j| * (Nat.choose j r : ℝ) * (log x) ^ (j - r) *
        |stieltjesErr γ r b|) ≤ x * (|P.coeff j| * (Nat.choose j r : ℝ) * (log x) ^ (j - r) *
        (Cst r * (1 + log b) ^ r / b)) := by gcongr; exact hst r b hb1
    exact (hst_step.trans_eq (show _ = |P.coeff j| * (Nat.choose j r : ℝ) * Cst r * a *
      ((log x) ^ (j - r) * (1 + log b) ^ r) by rw [ha_div]; ring)).trans (by gcongr)
  linarith

private lemma piltzKFoldDivisor_polyLogAsymptotic_all_ge_one (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧ P.leadingCoeff = ((k - 1).factorial : ℝ)⁻¹ ∧
      ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |piltzSum k x - x * P.eval (log x)| ≤ C * x ^ (1 - (k : ℝ)⁻¹) * (1 + log x) ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨C 1, by simp, by simp, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have hsum : piltzSum 1 x = (⌊x⌋₊ : ℝ) := by
      trans ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ)
      · exact sum_congr rfl fun n hn ↦ by
          rw [piltzDivisor_one_left,
            ite_eq_right_iff.mpr (by have := (mem_Icc.mp hn).1; omega)]; simp
      · simp
    rw [hsum, eval_C, mul_one, show (1 : ℝ) - ((1 : ℕ) : ℝ)⁻¹ = 0 by norm_num, rpow_zero,
      show (1 : ℕ) - 2 = 0 by decide, pow_zero, mul_one, mul_one, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one x]
  | succ k hk ih =>
    obtain ⟨P, hdeg, hlc, Ck, hCk, hIH⟩ := ih
    choose γ Cst hCst hst using exists_stieltjes_sum_log_pow_div
    let rTerm : ℕ → ℝ := fun d ↦ piltzSum k d * ((d : ℝ)⁻¹ - ((d : ℝ) + 1)⁻¹) - P.eval (log d) / d
    let Pnorm : ℝ := ∑ j ∈ range k, |P.coeff j|
    have hPnorm_nn : 0 ≤ Pnorm := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hr_bnd : ∀ d : ℕ, 1 ≤ d →
        |rTerm d| ≤ (Ck + Pnorm) * ((1 + log d) ^ (k - 1) / (d : ℝ) ^ (1 + (k : ℝ)⁻¹)) :=
      fun d hd ↦ by
        have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; have hd_pos := zero_lt_one.trans_le hd1
        have hlogd : 0 ≤ log d := log_nonneg hd1
        have hP_eval : |P.eval (log d)| ≤ Pnorm * (1 + log d) ^ (k - 1) := by
          rw [eval_eq_sum_range' (by omega : P.natDegree < k)]
          refine (abs_sum_le_sum_abs _ _).trans ?_; rw [sum_mul]; refine sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_pow, abs_of_nonneg hlogd]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hlogd (by linarith) j).trans
            (pow_le_pow_right₀ (by linarith) (by have := mem_range.mp hj; omega))) (abs_nonneg _)
        rw [show rTerm d = ((piltzSum k d - d * P.eval (log d)) - P.eval (log d)) *
            ((d : ℝ) * ((d : ℝ) + 1))⁻¹ by dsimp only [rTerm]; field_simp; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) * ((d : ℝ) + 1))⁻¹)]
        have hnum : |(piltzSum k d - d * P.eval (log d)) - P.eval (log d)| ≤
            (Ck + Pnorm) * (d : ℝ) ^ (1 - (k : ℝ)⁻¹) * (1 + log d) ^ (k - 1) := by
          have h1 : (1 + log d) ^ (k - 2) ≤ (1 + log d) ^ (k - 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h2 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - (k : ℝ)⁻¹) := one_le_rpow hd1 (by
            linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ k by exact_mod_cast hk)])
          have h3 := (hIH d hd1).trans (show Ck * (d : ℝ) ^ (1 - (k : ℝ)⁻¹) *
            (1 + log d) ^ (k - 2) ≤ Ck * (d : ℝ) ^ (1 - (k : ℝ)⁻¹) *
              (1 + log d) ^ (k - 1) by gcongr)
          have h4 := hP_eval.trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hPnorm_nn h2) (by positivity))
          linarith [abs_sub (piltzSum k d - d * P.eval (log d)) (P.eval (log d))]
        have hpow : (d : ℝ) ^ (1 - (k : ℝ)⁻¹) * ((d : ℝ) ^ 2)⁻¹ =
            ((d : ℝ) ^ (1 + (k : ℝ)⁻¹))⁻¹ := by
          rw [← rpow_natCast (d : ℝ) 2, ← rpow_neg hd_pos.le, ← rpow_add hd_pos,
            ← rpow_neg hd_pos.le]; congr 1; push_cast; ring
        exact (mul_le_mul hnum (inv_anti₀ (by positivity) (by nlinarith : (d : ℝ) ^ 2 ≤
          (d : ℝ) * ((d : ℝ) + 1))) (by positivity) (by positivity)).trans_eq
          (by rw [div_eq_mul_inv, ← hpow]; ring)
    obtain ⟨_, CR, hCR, hR_tail⟩ := abs_tsum_tail_le_of_bound (s := (k : ℝ)⁻¹) (m := k - 1)
      (by positivity) (by positivity) hr_bnd
    let cR : ℝ := ∑' d : ℕ, if d = 0 then 0 else rTerm d
    obtain ⟨P', hdeg', hlc', hP'_eval⟩ := piltz_step_poly_spec hk P hdeg hlc γ cR
    let C₁ : ℝ := 4 * (3 : ℝ) ^ (k - 1) + (∑ j ∈ range k, |P.coeff j| * Cst j) + CR
    let C₂ : ℝ := Ck * (k : ℝ) + ∑ j ∈ range k, ∑ r ∈ range (j + 1),
      |P.coeff j| * (Nat.choose j r : ℝ) * Cst r
    have hC1 : 0 < C₁ := add_pos (add_pos_of_pos_of_nonneg (by positivity)
      (sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hCst j).le)) hCR
    have hC2 : 0 ≤ C₂ := add_nonneg (by positivity) (sum_nonneg fun j _ ↦
      sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (hCst r).le)
    refine ⟨P', by simpa using hdeg', by simpa using hlc', C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    let α : ℝ := (k : ℝ) / ((k : ℝ) + 1); let β : ℝ := ((k : ℝ) + 1)⁻¹
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp
    have hα_eq : α = 1 - (((k + 1 : ℕ) : ℝ))⁻¹ := by dsimp only [α]; push_cast; field_simp; ring
    let a : ℝ := x ^ α; let b : ℝ := x ^ β
    have ha1 : 1 ≤ a := one_le_rpow hx (by positivity); have hb1 : 1 ≤ b :=
      one_le_rpow hx (by positivity)
    have hba : b ≤ a := rpow_le_rpow_of_exponent_le hx (by
      dsimp only [α, β]; rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))
    have hab : a * b = x := by dsimp only [a, b]; rw [← rpow_add hx_pos, hαβ, rpow_one]
    have hxa : x * a ^ (-(k : ℝ)⁻¹) = a := by
      have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < k + 1))
      dsimp only [a]; rw [← rpow_mul hx_pos.le,
        show α * -(k : ℝ)⁻¹ = -β by dsimp only [α, β]; field_simp,
        ← rpow_one_add' hx_pos.le (by linarith)]; congr 1; linarith [hαβ]
    have hxb : x ^ (1 - (k : ℝ)⁻¹) * b ^ (k : ℝ)⁻¹ = a := by
      dsimp only [a, b]; rw [← rpow_mul hx_pos.le, ← rpow_add hx_pos]
      congr 1; dsimp only [α, β]; field_simp; ring
    have hP'_at : P'.eval (log x) =
        (∑ j ∈ range k, P.coeff j * ((log a) ^ (j + 1) / ((j : ℝ) + 1) + γ j)) + cR +
        ∑ j ∈ range k, ∑ r ∈ range (j + 1), P.coeff j * (Nat.choose j r : ℝ) *
          (-1 : ℝ) ^ r * ((log x) ^ (j - r) * ((log b) ^ (r + 1) / ((r : ℝ) + 1) + γ r)) := by
      rw [hP'_eval (log x), ← log_rpow hx_pos α, ← log_rpow hx_pos β]
    rw [piltz_step_hyperbola_decomp P (by omega) γ cR hx_pos (by linarith)
      (eq_div_of_mul_eq (by linarith) (by linarith)) (P'.eval (log x)) hP'_at]
    have hb1_bnd := piltz_step_branch1_bound hk P γ Cst hCst hst hCR hR_tail hx ha1 hb1 hba hab hxa
    have hb2_bnd := piltz_step_branch2_bound hk P γ Cst hCst hst hCk hIH hx ha1 hb1 hba hab hxb
    rw [show k + 1 - 2 = k - 1 by omega, ← hα_eq]
    have htri : ∀ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ, |t₁ + t₂ + t₃ + t₄ + t₅ + t₆| ≤
        (|t₁| + |t₂| + |t₃| + |t₄|) + (|t₅| + |t₆|) := fun t₁ t₂ t₃ t₄ t₅ t₆ ↦ by
      linarith [abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅) t₆, abs_add_le (t₁ + t₂ + t₃ + t₄) t₅,
        abs_add_le (t₁ + t₂ + t₃) t₄, abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
    exact (htri ..).trans (by dsimp only [C₁, C₂, a] at hb1_bnd hb2_bnd ⊢; linarith)

/-- **Inductive Piltz $k$-fold divisor asymptotic with power-saving remainder**: for every
$k \ge 1$, there exists $P \in \mathbb{R}[X]$ of degree $k - 1$ with leading coefficient
$1/(k-1)!$ and $C > 0$ such that for all $x \ge 2$,
$\left|\sum_{1 \le n \le x} d_k(n) - x P(\log x)\right| \le C x^{1-1/k}(\log x)^{\max(k-2, 0)}$. -/
theorem piltzKFoldDivisor_polyLogAsymptotic_induction {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧ P.leadingCoeff = ((k - 1).factorial : ℝ)⁻¹ ∧
      ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.piltzDivisor k n : ℝ)) -
          x * P.eval (Real.log x)| ≤
          C * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ max ((k : ℝ) - 2) 0 := by
  obtain ⟨P, hdeg, hlc, C, hC, hbound⟩ := piltzKFoldDivisor_polyLogAsymptotic_all_ge_one k hk
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨P, hdeg, hlc, C * (1 / log 2 + 1) ^ (k - 2), by positivity, fun x hx ↦ ?_⟩
  have h1log : 1 + log x ≤ (1 / log 2 + 1) * log x := by
    have : 1 ≤ (1 / log 2) * log x := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact log_le_log (by norm_num) hx
    linarith
  have hpow : (1 + log x) ^ (k - 2) ≤ (1 / log 2 + 1) ^ (k - 2) * (log x) ^ (k - 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [log_nonneg (by linarith : (1 : ℝ) ≤
      x)]) h1log _
  have hmax : max ((k : ℝ) - 2) 0 = ((k - 2 : ℕ) : ℝ) := by
    rcases le_or_gt 2 k with hk2 | hk1
    · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast hk2)), Nat.cast_sub hk2]; norm_num
    · have : k = 1 := by omega
      subst this; norm_num
  rw [hmax, rpow_natCast]
  exact ((hbound x (by linarith)).trans (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hC.le (rpow_nonneg (by linarith) _)))).trans_eq (by ring)

/-- Real-exponent specialization of the inductive Piltz $k$-fold divisor asymptotic for $k \ge 2$,
with $(\log x)^{(k : \mathbb{R}) - 2}$. -/
theorem piltzKFoldDivisor_polyLogAsymptotic_ge_two {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧ P.leadingCoeff = ((k - 1).factorial : ℝ)⁻¹ ∧
      ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.piltzDivisor k n : ℝ)) -
          x * P.eval (Real.log x)| ≤ C * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ ((k : ℝ) - 2) := by
  obtain ⟨P, hdeg, hlc, C, hC, hbound⟩ :=
    piltzKFoldDivisor_polyLogAsymptotic_induction (by omega : 1 ≤ k)
  have hmax : max ((k : ℝ) - 2) 0 = (k : ℝ) - 2 :=
    max_eq_left (sub_nonneg.mpr (by exact_mod_cast hk))
  exact ⟨P, hdeg, hlc, C, hC, fun x hx ↦ by simpa only [hmax] using hbound x hx⟩

/-! ### Section 3: Ramanujan's Divisor-Square Fourth Moment -/
/-- The square-stretched complex Möbius function: $\mu(\sqrt{n})$ if $n$ is a square, else $0$. -/
def sqStretchMoebius : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if IsSquare n then (μ n.sqrt : ℂ) else 0, by simp⟩

/-- Definitional unfolding of `sqStretchMoebius`. -/
theorem sqStretchMoebius_def :
    sqStretchMoebius = ⟨fun n ↦ if IsSquare n then (μ n.sqrt : ℂ) else 0, by simp⟩ := by rfl

/-- Pointwise evaluation of `sqStretchMoebius`. -/
theorem sqStretchMoebius_apply (n : ℕ) :
    sqStretchMoebius n = if IsSquare n then (μ n.sqrt : ℂ) else 0 := by rfl

/-- Evaluation of `sqStretchMoebius` on squares: $\mu_{\square}(m^2) = \mu(m)$. -/
@[simp] theorem sqStretchMoebius_apply_sq (m : ℕ) : sqStretchMoebius (m ^ 2) = (μ m : ℂ) := by
  rw [sqStretchMoebius_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, sq m⟩ h), sq, Nat.sqrt_eq]

/-- Vanishing of `sqStretchMoebius` off squares. -/
theorem sqStretchMoebius_apply_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) :
    sqStretchMoebius n = 0 := by
  rw [sqStretchMoebius_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- Positive and negative evaluation witnesses for `sqStretchMoebius`. -/
private theorem sqStretchMoebius_witnesses : sqStretchMoebius 1 = 1 ∧ sqStretchMoebius 4 = -1 ∧
      sqStretchMoebius 2 = 0 ∧ sqStretchMoebius 36 = 1 := by
  refine ⟨by rw [show (1 : ℕ) = 1 ^ 2 by norm_num, sqStretchMoebius_apply_sq]; simp,
    by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, sqStretchMoebius_apply_sq,
      moebius_apply_prime Nat.prime_two]; norm_num,
    sqStretchMoebius_apply_of_not_isSquare fun ⟨k, hk⟩ ↦ by
      have : k ≤ 2 := by nlinarith
      interval_cases k <;> omega, ?_⟩
  have hm := isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 3)
  rw [show (2 * 3 : ℕ) = 6 by norm_num, moebius_apply_prime Nat.prime_two,
    moebius_apply_prime Nat.prime_three] at hm
  rw [show (36 : ℕ) = 6 ^ 2 by norm_num, sqStretchMoebius_apply_sq]
  norm_num at hm; exact_mod_cast hm

private lemma isSquare_of_coprime_mul_eq_sq {m n c : ℕ} (hcop : Nat.Coprime m n)
    (h : m * n = c * c) : IsSquare m := by
  rcases eq_or_ne m 0 with rfl | hm; · exact ⟨0, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.coprime_zero_right] at hcop; subst hcop; exact ⟨1, rfl⟩
  have hc : c ≠ 0 := fun hc0 ↦ mul_ne_zero hm hn (by simpa [hc0] using h)
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  have hfac := congrArg Nat.factorization h
  rw [Nat.factorization_mul hm hn, Nat.factorization_mul hc hc] at hfac
  rw [← prod_mul_distrib, prod_congr rfl fun p hp ↦ ?_]
  · exact (by simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hm : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m).symm
  · have hnp : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hfac
    simp only [Finsupp.add_apply, hnp, add_zero] at this
    rw [← pow_add, show m.factorization p / 2 + m.factorization p / 2 = m.factorization p by omega]

/-- `sqStretchMoebius` is multiplicative. -/
theorem isMultiplicative_sqStretchMoebius : sqStretchMoebius.IsMultiplicative := by
  refine ⟨by rw [show (1 : ℕ) = 1 ^ 2 by norm_num, sqStretchMoebius_apply_sq]; simp,
    fun {m n} hmn ↦ ?_⟩
  have hiff : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n :=
    ⟨fun ⟨c, hc⟩ ↦ ⟨isSquare_of_coprime_mul_eq_sq hmn hc,
        isSquare_of_coprime_mul_eq_sq hmn.symm (by linarith)⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a * b, by rw [ha, hb]; ring⟩⟩
  by_cases h : IsSquare (m * n)
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hiff.mp h
    rw [show a * a * (b * b) = (a * b) ^ 2 by ring, sqStretchMoebius_apply_sq, ← sq a, ← sq b,
      sqStretchMoebius_apply_sq, sqStretchMoebius_apply_sq]
    exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime
      (hmn.coprime_mul_right_right.coprime_mul_left)
  · rw [sqStretchMoebius_apply_of_not_isSquare h]; by_cases hm : IsSquare m
    · rw [sqStretchMoebius_apply_of_not_isSquare fun hn ↦ h (hiff.mpr ⟨hm, hn⟩), mul_zero]
    · rw [sqStretchMoebius_apply_of_not_isSquare hm, zero_mul]

private lemma sqStretchMoebius_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    sqStretchMoebius (p ^ i) = if i = 0 then 1 else if i = 2 then -1 else 0 := by
  match i with
  | 0 => simp [sqStretchMoebius_apply]
  | 1 =>
    simp only [one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat, pow_one]
    refine sqStretchMoebius_apply_of_not_isSquare fun ⟨a, ha⟩ ↦ ?_
    have ha_ne : a ≠ 0 := by rintro rfl; simp [hp.ne_zero] at ha
    have hfac := congrArg (fun n ↦ n.factorization p) ha
    rw [hp.factorization_self, Nat.factorization_mul ha_ne ha_ne, Finsupp.add_apply] at hfac; omega
  | 2 => rw [sqStretchMoebius_apply_sq, moebius_apply_prime hp]; simp
  | k + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff]
    by_cases hsq : IsSquare (p ^ (k + 3))
    · obtain ⟨a, ha⟩ := hsq
      rw [sqStretchMoebius_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨a, ha⟩ h), ha, Nat.sqrt_eq]
      have ha_ne : a ≠ 0 := by rintro rfl; rw [mul_zero] at ha; exact pow_ne_zero _ hp.ne_zero ha
      have hfac := congrArg (fun n ↦ n.factorization p) ha
      rw [hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_mul ha_ne ha_ne, Finsupp.add_apply] at hfac
      have h2 : p * p ∣ a := by
        simpa [sq] using (hp.pow_dvd_iff_le_factorization ha_ne).mpr
          (show 2 ≤ a.factorization p by omega)
      simp [moebius_eq_zero_of_not_squarefree fun hsf ↦ Nat.isUnit_iff.not.mpr hp.ne_one (hsf p h2)]
    · exact sqStretchMoebius_apply_of_not_isSquare hsq

/-- Exact Ramanujan Dirichlet convolution identity:
$\sigma_0^2 = \tau_4 * \mu_{\square}$ in `ArithmeticFunction ℂ`. -/
theorem divisorSquare_eq_piltzFour_mul_sqStretchMoebius :
    ArithmeticFunction.pmul (σ 0 : ArithmeticFunction ℂ) (σ 0 : ArithmeticFunction ℂ) =
      ArithmeticFunction.divisorPow (4 : ℂ) * sqStretchMoebius := by
  have hL : (pmul (σ 0 : ArithmeticFunction ℂ) (σ 0 : ArithmeticFunction ℂ)).IsMultiplicative :=
    isMultiplicative_sigma.natCast.pmul isMultiplicative_sigma.natCast
  have hR := (isMultiplicative_divisorPow (4 : ℂ)).mul isMultiplicative_sqStretchMoebius
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ hL _ hR]; intro p a hp
  rw [show pmul (σ 0 : ArithmeticFunction ℂ) (σ 0 : ArithmeticFunction ℂ) (p ^ a) =
      ((a + 1 : ℂ) ^ 2) by simp [pmul_apply, sigma_zero_apply_prime_pow hp, sq],
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun x y ↦
      divisorPow (4 : ℂ) x * sqStretchMoebius y), Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_congr rfl fun i hi ↦ by
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos, sqStretchMoebius_prime_pow hp],
    sum_range_succ']; simp only [tsub_zero, ↓reduceIte, mul_one]
  have hdp : ∀ m : ℕ, divisorPow (4 : ℂ) (p ^ m) =
      ((m : ℂ) + 3) * ((m : ℂ) + 2) * ((m : ℂ) + 1) / 6 := fun m ↦ by
    have h4 : divisorPow (4 : ℂ) (p ^ m) = (Nat.choose (m + 3) 3 : ℂ) := by
      have hzeta : ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = ζ := by
        ext n; simp [zeta_apply]
      have hpow4 : (ζ : ArithmeticFunction ℂ) ^ 4 =
          ((piltzDivisor 4 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
        rw [piltzDivisor_def, ← hzeta]; simp only [pow_succ, pow_zero, natCoe_mul, natCoe_one]
      rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, divisorPow_natCast, hpow4,
        natCoe_apply, piltzDivisor_succ_prime_pow 3 hp m]
    have hnat : Nat.choose (m + 3) 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
      rw [Nat.choose_eq_descFactorial_div_factorial, show Nat.factorial 3 = 6 by decide,
        Nat.div_mul_cancel (by simpa [show Nat.factorial 3 = 6 by decide] using
          Nat.factorial_dvd_descFactorial (m + 3) 3)]
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    have hcast : (Nat.choose (m + 3) 3 : ℂ) * 6 =
        ((m : ℂ) + 3) * ((m : ℂ) + 2) * ((m : ℂ) + 1) := by exact_mod_cast hnat
    rw [h4]; linear_combination hcast / 6
  match a with
  | 0 => simp
  | 1 => simp [range_one, divisorPow_prime (4 : ℂ) hp]; norm_num
  | b + 2 =>
    have hsum : ∑ i ∈ range (b + 2), divisorPow (4 : ℂ) (p ^ (b + 2 - (i + 1))) *
        (if i + 1 = 0 then (1 : ℂ) else if i + 1 = 2 then -1 else 0) =
        -divisorPow (4 : ℂ) (p ^ b) := by
      rw [sum_eq_single 1]
      · simp
      · exact fun i _ hi ↦ by simp [show i + 1 ≠ 2 by omega]
      · exact fun hm ↦ absurd (mem_range.mpr (by omega)) hm
    rw [hsum, hdp (b + 2), hdp b]; push_cast; ring

private lemma sq_nat_injective : Function.Injective (fun m : ℕ ↦ m ^ 2) := fun _ _ h ↦ by
  simpa [sq, Nat.sqrt_eq] using congrArg Nat.sqrt h

private lemma LSeriesSummable_sqStretchMoebius {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    LSeriesSummable ↗sqStretchMoebius s := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine (sq_nat_injective.summable_iff fun n hn ↦ ?_).mp
    ((summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * s.re)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  · have hnsq : ¬ IsSquare n := fun ⟨a, ha⟩ ↦ hn ⟨a, by dsimp only; rw [sq]; exact ha.symm⟩
    rw [LSeries.norm_term_eq]; split_ifs <;> simp [sqStretchMoebius_apply_of_not_isSquare hnsq]
  · dsimp only [Function.comp_apply]; rw [LSeries.norm_term_eq]; split_ifs with hm
    · positivity
    · rw [sqStretchMoebius_apply_sq, Nat.cast_pow, ← rpow_natCast,
        ← rpow_mul (Nat.cast_nonneg m), div_eq_mul_inv]
      refine mul_le_of_le_one_left (by positivity) ?_
      by_cases hsf : Squarefree m
      · rw [moebius_apply_of_squarefree hsf]; simp
      · rw [moebius_eq_zero_of_not_squarefree hsf]; simp

private lemma LSeries_sqStretchMoebius_eq {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    LSeries ↗sqStretchMoebius s = (riemannZeta (2 * s))⁻¹ := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  have hL : LSeries ↗sqStretchMoebius s = LSeries (divisorPow (-1 : ℂ) ·) (2 * s) := by
    rw [LSeries, LSeries, (Function.Injective.tsum_eq sq_nat_injective fun n hn ↦ by
      by_contra hnr
      have hnsq : ¬ IsSquare n := fun ⟨a, ha⟩ ↦ hnr ⟨a, by dsimp only; rw [sq]; exact ha.symm⟩
      apply hn; rw [LSeries.term_def]; split_ifs <;>
        simp [sqStretchMoebius_apply_of_not_isSquare hnsq]).symm]
    congr 1 with m; rcases eq_or_ne m 0 with rfl | hm; · simp
    rw [LSeries.term_of_ne_zero (pow_ne_zero 2 hm), LSeries.term_of_ne_zero hm,
      sqStretchMoebius_apply_sq, divisorPow_neg_one_left]; simp only [intCoe_apply]; congr 1
    rw [sq, Nat.cast_mul, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)), two_mul]
  rw [hL, LSeries_divisorPow_eq_riemannZetaPow (-1 : ℂ) h2s,
    Complex.riemannZetaPow_neg, Complex.riemannZetaPow_one_left h2s]

/-- **Ramanujan's Dirichlet series identity**: for $\mathrm{Re}(s) > 1$,
$\sum_{n=1}^{\infty} d(n)^2 n^{-s} = \zeta(s)^4 / \zeta(2s)$. -/
theorem divisorSquare_LSeries_eq_zetaPowFour_div_zetaTwo {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(ArithmeticFunction.pmul (σ 0 : ArithmeticFunction ℂ)
        (σ 0 : ArithmeticFunction ℂ)) s = riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  rw [divisorSquare_eq_piltzFour_mul_sqStretchMoebius,
    LSeries_mul' (LSeriesSummable_divisorPow 4 hs)
      (LSeriesSummable_sqStretchMoebius (by linarith)), LSeries_divisorPow_eq_riemannZetaPow 4 hs,
    LSeries_sqStretchMoebius_eq (by linarith), div_eq_mul_inv]
  congr 1; rw [show (4 : ℂ) = 1 + (1 + (1 + 1)) by norm_num, Complex.riemannZetaPow_add,
    Complex.riemannZetaPow_add, Complex.riemannZetaPow_add,
    Complex.riemannZetaPow_one_left hs]; ring

/-- **Ramanujan's fourth-moment divisor sum asymptotic**: there exists $C > 0$ such that for all
$x \ge 2$, $\left|\sum_{1 \le n \le x} d(n)^2 - \pi^{-2} x (\log x)^3\right| \le C x (\log x)^2$. -/
theorem ramanujanDivisorSquareSum_logCubedOverPiSq : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) -
        Real.pi ^ (-2 : ℝ) * x * Real.log x ^ 3| ≤ C * x * Real.log x ^ 2 := by
  obtain ⟨K, _, ha⟩ := exists_norm_sum_Icc_divisorPow_natCast_complex_sub_le (k := 4) (by decide)
  obtain ⟨C, hC, hconv⟩ := exists_norm_sum_Icc_mul_sub_le
    (a := divisorPow (4 : ℂ)) (g := sqStretchMoebius) (z := (4 : ℂ))
    (c := (((4 - 1 : ℕ).factorial : ℂ)⁻¹)) (σ₀ := 3 / 4) (K := K)
    (by norm_num) (LSeriesSummable_sqStretchMoebius (by norm_num)) (by simpa using ha)
  have hL1 : LSeries ↗sqStretchMoebius 1 * (((4 - 1 : ℕ).factorial : ℂ)⁻¹) =
      ((Real.pi ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [LSeries_sqStretchMoebius_eq (by norm_num), mul_one, riemannZeta_two,
      show ((4 - 1 : ℕ).factorial : ℂ) = 6 by norm_num, inv_div,
      show Real.pi ^ (-2 : ℝ) = (Real.pi ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg pi_pos.le, rpow_natCast]]
    push_cast; have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'; field_simp
  refine ⟨C, hC, fun x hx ↦ ?_⟩; have h := hconv x hx
  have hsum_eq : ∑ n ∈ Icc 1 ⌊x⌋₊, (sqStretchMoebius * divisorPow (4 : ℂ)) n =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, ← divisorSquare_eq_piltzFour_mul_sqStretchMoebius, Complex.ofReal_sum]
    exact sum_congr rfl fun n _ ↦ by simp [pmul_apply, sigma_zero_apply, sq]
  rw [hsum_eq, hL1, show ((log x : ℂ) ^ ((4 : ℂ) - 1)) = ((log x ^ 3 : ℝ) : ℂ) by
      rw [show (4 : ℂ) - 1 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl,
    show log x ^ ((4 : ℂ).re - 2) = log x ^ 2 by
      rw [show (4 : ℂ).re - 2 = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast],
    show ((∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2 : ℝ) : ℂ) -
      ((Real.pi ^ (-2 : ℝ) : ℝ) : ℂ) * (x : ℂ) * ((log x ^ 3 : ℝ) : ℂ) =
      (((∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) -
        Real.pi ^ (-2 : ℝ) * x * log x ^ 3 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h; exact h

/-- Limit form of Ramanujan's divisor-square fourth moment:
$(x (\log x)^3)^{-1} \sum_{1 \le n \le x} d(n)^2 \to \pi^{-2}$ as $x \to \infty$. -/
theorem ramanujanDivisorSquareSum_tendsto : Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) / (x * Real.log x ^ 3))
      atTop (𝓝 (Real.pi ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := ramanujanDivisorSquareSum_logCubedOverPiSq
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim : Tendsto (fun x : ℝ ↦ C / log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul C
  filter_upwards [eventually_ge_atTop (2 : ℝ), (Metric.tendsto_nhds.mp hlim) ε hε] with x hx hεx
  have hlog_pos : 0 < log x := log_pos (by linarith)
  have hden_pos : 0 < x * log x ^ 3 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hC hlog_pos)] at hεx
  rw [Real.dist_eq, show (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) / (x * log x ^ 3) -
      Real.pi ^ (-2 : ℝ) = ((∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) -
        Real.pi ^ (-2 : ℝ) * x * log x ^ 3) / (x * log x ^ 3) by field_simp,
    abs_div, abs_of_pos hden_pos]
  exact ((div_le_div_of_nonneg_right (hbound x hx) hden_pos.le).trans_eq
    (by field_simp)).trans_lt hεx

/-! ### Section 4: Wigert Maximal Order, Superior Highly Composite, and Colossally Abundant API -/
/-- **Two-sided Wigert maximal order for $\log d(n)$**: for every $\varepsilon > 0$,
$\log d(n) \le (\log 2 + \varepsilon) \log n / \log \log n$ eventually, and
$\log d(h) \ge (\log 2 - \varepsilon) \log h / \log \log h$ for infinitely many highly composite
numbers $h$. -/
theorem wigertDivisor_log_maximalOrder : ∀ ε : ℝ, 0 < ε →
      (∀ᶠ n : ℕ in atTop, Real.log (n.divisors.card : ℝ) ≤
          (Real.log 2 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ∧
      (∃ᶠ h : ℕ in atTop, h.IsHighlyComposite ∧
          (Real.log 2 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) ≤
            Real.log (h.divisors.card : ℝ)) := fun ε hε ↦ by
  refine ⟨?_, ?_⟩
  · filter_upwards [@Nat.eventually_card_divisors_le_wigertWeight (log 2 + ε) (by linarith),
      eventually_ge_atTop 1] with n hn hn1
    simpa [wigertWeight_def, log_exp] using log_le_log
      (Nat.cast_pos.mpr (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)) hn
  · have hlog2 : 0 < log 2 := log_pos (by norm_num)
    refine (Nat.frequently_isHighlyComposite_two_rpow_le_card_divisors
      (div_pos hε hlog2)).mono fun h ⟨hHC, hle⟩ ↦ ⟨hHC, ?_⟩
    have hlog := log_le_log (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hle
    rw [log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    rwa [show (1 - ε / log 2) * log (h : ℝ) / log (log (h : ℝ)) * log 2 =
      (log 2 - ε) * log (h : ℝ) / log (log (h : ℝ)) by
      field_simp [hlog2.ne']] at hlog

/-- A positive integer $n$ is **superior highly composite at parameter $\varepsilon$** if $n$
maximizes $d(m) / m^{\varepsilon}$ over all positive integers $m$. -/
def IsSuperiorHighlyCompositeAt (ε : ℝ) (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 0 < m →
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

/-- Definitional unfolding of `IsSuperiorHighlyCompositeAt`. -/
theorem isSuperiorHighlyCompositeAt_def (ε : ℝ) (n : ℕ) :
    IsSuperiorHighlyCompositeAt ε n = (0 < n ∧ ∀ m : ℕ, 0 < m →
      (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by rfl

/-- Characterization equivalence for `IsSuperiorHighlyCompositeAt`. -/
theorem isSuperiorHighlyCompositeAt_iff {ε : ℝ} {n : ℕ} :
    IsSuperiorHighlyCompositeAt ε n ↔ 0 < n ∧ ∀ m : ℕ, 0 < m →
      (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by rfl

/-- Positivity of `IsSuperiorHighlyCompositeAt`. -/
theorem IsSuperiorHighlyCompositeAt.pos {ε : ℝ} {n : ℕ} (h : IsSuperiorHighlyCompositeAt ε n) :
    0 < n := (isSuperiorHighlyCompositeAt_iff.mp h).1

/-- Nonzeroness of `IsSuperiorHighlyCompositeAt`. -/
theorem IsSuperiorHighlyCompositeAt.ne_zero {ε : ℝ} {n : ℕ} (h : IsSuperiorHighlyCompositeAt ε n) :
    n ≠ 0 := h.pos.ne'

/-- Extremal inequality for `IsSuperiorHighlyCompositeAt`. -/
theorem IsSuperiorHighlyCompositeAt.le_div_rpow {ε : ℝ} {n m : ℕ}
    (h : IsSuperiorHighlyCompositeAt ε n) (hm : 0 < m) :
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε :=
  (isSuperiorHighlyCompositeAt_iff.mp h).2 m hm

/-- Zero is never superior highly composite at any parameter. -/
@[simp] theorem not_isSuperiorHighlyCompositeAt_zero (ε : ℝ) : ¬ IsSuperiorHighlyCompositeAt ε 0 :=
  fun h ↦ lt_irrefl 0 h.pos

/-- A positive integer $n$ is **superior highly composite** if there exists $\varepsilon > 0$ such
that $n$ maximizes $d(m) / m^{\varepsilon}$ over all $m > 0$. -/
def IsSuperiorHighlyComposite (n : ℕ) : Prop := ∃ ε : ℝ, 0 < ε ∧ IsSuperiorHighlyCompositeAt ε n

/-- Definitional unfolding of `IsSuperiorHighlyComposite`. -/
theorem isSuperiorHighlyComposite_def (n : ℕ) :
    IsSuperiorHighlyComposite n = ∃ ε : ℝ, 0 < ε ∧ IsSuperiorHighlyCompositeAt ε n := by rfl

/-- Characterization equivalence for `IsSuperiorHighlyComposite`. -/
theorem isSuperiorHighlyComposite_iff {n : ℕ} :
    IsSuperiorHighlyComposite n ↔ ∃ ε : ℝ, 0 < ε ∧ IsSuperiorHighlyCompositeAt ε n := by rfl

/-- Positivity of `IsSuperiorHighlyComposite`. -/
theorem IsSuperiorHighlyComposite.pos {n : ℕ} (h : IsSuperiorHighlyComposite n) : 0 < n :=
  let ⟨_, _, hn⟩ := isSuperiorHighlyComposite_iff.mp h; hn.pos

/-- Nonzeroness of `IsSuperiorHighlyComposite`. -/
theorem IsSuperiorHighlyComposite.ne_zero {n : ℕ} (h : IsSuperiorHighlyComposite n) : n ≠ 0 :=
  h.pos.ne'

/-- Zero is not superior highly composite. -/
@[simp] theorem not_isSuperiorHighlyComposite_zero : ¬ IsSuperiorHighlyComposite 0 :=
  fun h ↦ lt_irrefl 0 h.pos

/-- Every superior highly composite number at $\varepsilon > 0$ is highly composite. -/
theorem IsSuperiorHighlyCompositeAt.isHighlyComposite {ε : ℝ} {n : ℕ} (hε : 0 < ε)
    (h : IsSuperiorHighlyCompositeAt ε n) : n.IsHighlyComposite := by
  rw [Nat.isHighlyComposite_iff]; refine ⟨h.pos, fun m hm hmn ↦ ?_⟩
  have hdm : (0 : ℝ) < (m.divisors.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩)
  exact_mod_cast (div_lt_div_iff_of_pos_right (rpow_pos_of_pos (Nat.cast_pos.mpr h.pos) ε)).mp
    (lt_of_lt_of_le (div_lt_div_of_pos_left hdm (rpow_pos_of_pos (Nat.cast_pos.mpr hm) ε)
      (Real.rpow_lt_rpow (Nat.cast_nonneg m) (Nat.cast_lt.mpr hmn) hε)) (h.le_div_rpow hm))

/-- Every superior highly composite number is highly composite. -/
theorem IsSuperiorHighlyComposite.isHighlyComposite {n : ℕ} (h : IsSuperiorHighlyComposite n) :
    n.IsHighlyComposite :=
  let ⟨_, hε, hSHC⟩ := isSuperiorHighlyComposite_iff.mp h; hSHC.isHighlyComposite hε

private noncomputable def shcScore (ε : ℝ) (n : ℕ) : ℝ := (n.divisors.card : ℝ) / (n : ℝ) ^ ε

private noncomputable def shcCrit (p a : ℕ) : ℝ := log (((a : ℝ) + 1) / (a : ℝ)) / log (p : ℝ)

private lemma shcCrit_strictAnti_right {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a < b) :
    shcCrit p b < shcCrit p a := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  refine div_lt_div_of_pos_right (log_lt_log (by positivity) ((div_lt_div_iff₀ hb_pos ha_pos).mpr
      (by nlinarith [show (a : ℝ) < b from Nat.cast_lt.mpr hab])))
    (log_pos (by exact_mod_cast hp.one_lt))

private lemma shcCrit_strictAnti_left {p q a : ℕ} (hp : p.Prime) (hpq : p < q) (ha : 1 ≤ a) :
    shcCrit q a < shcCrit p a :=
  div_lt_div_of_pos_left (log_pos ((one_lt_div (Nat.cast_pos.mpr (by omega))).mpr
    (by linarith))) (log_pos (by exact_mod_cast hp.one_lt))
    (log_lt_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_lt.mpr hpq))

private lemma shcScore_prime_pow_le_iff {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    (shcScore ε (p ^ k) ≤ shcScore ε (p ^ (k + 1)) ↔ ε ≤ shcCrit p (k + 1)) ∧
    (shcScore ε (p ^ (k + 1)) ≤ shcScore ε (p ^ k) ↔ shcCrit p (k + 1) ≤ ε) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlogp : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hcard : ∀ j : ℕ, ((p ^ j).divisors.card : ℝ) = j + 1 := fun j ↦ by
    rw [Nat.divisors_prime_pow hp, card_map, card_range]; push_cast; rfl
  have hpow : ∀ j : ℕ, ((p ^ j : ℕ) : ℝ) ^ ε = (p : ℝ) ^ (ε * j) := fun j ↦ by
    rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul hp_pos.le, mul_comm]
  have hexp : (p : ℝ) ^ (ε * ((k + 1 : ℕ) : ℝ)) = (p : ℝ) ^ (ε * k) * (p : ℝ) ^ ε := by
    rw [← rpow_add hp_pos]; congr 1; push_cast; ring
  have hp1 := rpow_pos_of_pos hp_pos (ε * k); have hp2 :=
    rpow_pos_of_pos hp_pos (ε * ((k + 1 : ℕ) : ℝ))
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  dsimp only [shcScore]; rw [hcard k, hcard (k + 1), hpow k, hpow (k + 1)]; constructor
  · rw [div_le_div_iff₀ hp1 hp2, hexp, shcCrit, le_div_iff₀ hlogp, ← log_rpow hp_pos,
      log_le_log_iff (rpow_pos_of_pos hp_pos _) (by positivity), le_div_iff₀ hk1]
    constructor <;> intro h <;> nlinarith
  · rw [div_le_div_iff₀ hp2 hp1, hexp, shcCrit, div_le_iff₀ hlogp, ← log_rpow hp_pos,
      log_le_log_iff (by positivity) (rpow_pos_of_pos hp_pos _), div_le_iff₀ hk1]
    constructor <;> intro h <;> nlinarith

private lemma shcScore_eq_prod_primeFactors (ε : ℝ) {n : ℕ} (hn : n ≠ 0) :
    shcScore ε n = ∏ p ∈ n.primeFactors, shcScore ε (p ^ n.factorization p) := by
  dsimp only [shcScore]; rw [prod_div_distrib]; congr 1
  · rw [Nat.card_divisors hn, Nat.cast_prod]
    exact prod_congr rfl fun p hp ↦ by
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), card_map, card_range]
  · conv_lhs => rw [← (by simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)]
    induction n.primeFactors using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [prod_insert ha, prod_insert ha, Nat.cast_mul,
        mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

private lemma shcCrit_anti_right {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a ≤ b) :
    shcCrit p b ≤ shcCrit p a :=
  hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (shcCrit_strictAnti_right hp ha h).le)

/-- **Prime-power characterization of superior highly composite numbers**: a positive integer $n$
is superior highly composite at parameter $\varepsilon$ iff at every prime $p$, $a = v_p(n)$
satisfies $\frac{\log((a+2)/(a+1))}{\log p} \le \varepsilon \le \frac{\log((a+1)/a)}{\log p}$. -/
theorem IsSuperiorHighlyCompositeAt.factorization_iff {ε : ℝ} {n : ℕ} (hn : 0 < n) :
    IsSuperiorHighlyCompositeAt ε n ↔ ∀ p : ℕ, p.Prime → (1 ≤ n.factorization p →
          ε ≤ Real.log (((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ)) /
            Real.log (p : ℝ)) ∧
        Real.log (((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1)) /
            Real.log (p : ℝ) ≤ ε := by
  have hcrit_succ : ∀ p a : ℕ, shcCrit p (a + 1) =
      log (((a : ℝ) + 2) / ((a : ℝ) + 1)) / log (p : ℝ) := fun p a ↦ by
    dsimp only [shcCrit]; push_cast; rw [show (a : ℝ) + 1 + 1 = (a : ℝ) + 2 by ring]
  constructor
  · intro hSHC p hp
    have hmul_cop : ∀ {a b : ℕ}, Nat.Coprime a b →
        shcScore ε (a * b) = shcScore ε a * shcScore ε b := fun hab ↦ by
      dsimp only [shcScore]; rw [hab.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
        mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]
    set a := n.factorization p; set u := n / p ^ a
    have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ a * u := (Nat.mul_div_cancel' hpa_dvd).symm
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hn hpa_dvd) (pow_pos hp.pos a)
    have hcop : ∀ j : ℕ, Nat.Coprime (p ^ j) u := fun j ↦
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn.ne')).pow_left j
    have hu_pos' : 0 < shcScore ε u := div_pos (Nat.cast_pos.mpr (card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, hu_pos.ne'⟩⟩))
      (rpow_pos_of_pos (Nat.cast_pos.mpr hu_pos) ε)
    have hstep : ∀ j : ℕ, shcScore ε (p ^ j) ≤ shcScore ε (p ^ a) := fun j ↦ by
      have ht : shcScore ε (p ^ j * u) ≤ shcScore ε n :=
        hSHC.le_div_rpow (mul_pos (pow_pos hp.pos j) hu_pos)
      rw [hmul_cop (hcop j), hn_eq, hmul_cop (hcop a)] at ht
      exact le_of_mul_le_mul_right ht hu_pos'
    refine ⟨fun ha1 ↦ ?_, by
      rw [← hcrit_succ]; exact (shcScore_prime_pow_le_iff hp ε a).2.mp (hstep (a + 1))⟩
    have ha_eq : a - 1 + 1 = a := by omega
    have hle := hstep (a - 1); rw [← ha_eq] at hle
    simpa [shcCrit, ha_eq] using (shcScore_prime_pow_le_iff hp ε (a - 1)).1.mp hle
  · intro hloc; rw [isSuperiorHighlyCompositeAt_iff]; refine ⟨hn, fun m hm ↦ ?_⟩
    change shcScore ε m ≤ shcScore ε n; let S : Finset ℕ := m.primeFactors ∪ n.primeFactors
    have hscore_S : ∀ {k : ℕ}, k ≠ 0 → k.primeFactors ⊆ S →
        shcScore ε k = ∏ p ∈ S, shcScore ε (p ^ k.factorization p) := fun hk hsub ↦ by
      rw [shcScore_eq_prod_primeFactors ε hk]; refine prod_subset hsub fun p _ hpnot ↦ ?_
      rw [← Nat.support_factorization] at hpnot
      rw [Finsupp.notMem_support_iff.mp hpnot]; simp [shcScore]
    rw [hscore_S hm.ne' subset_union_left, hscore_S hn.ne' subset_union_right]
    refine prod_le_prod₀ (fun p _ ↦ by dsimp only [shcScore]; positivity) fun p hpS ↦ ?_
    have hp : p.Prime :=
      (mem_union.mp hpS).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    obtain ⟨hupper, hlower⟩ := hloc p hp; rw [← hcrit_succ] at hlower
    set a := n.factorization p; set b := m.factorization p
    have hstep_up : ∀ d : ℕ, shcScore ε (p ^ (a + d)) ≤ shcScore ε (p ^ a) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        refine le_trans ?_ ih; rw [show a + (d + 1) = (a + d) + 1 by omega]
        exact (shcScore_prime_pow_le_iff hp ε (a + d)).2.mpr
          ((shcCrit_anti_right hp (by omega) (by omega)).trans hlower)
    have hstep_down : ∀ d : ℕ, d ≤ a → shcScore ε (p ^ (a - d)) ≤ shcScore ε (p ^ a) := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd; refine le_trans ?_ (ih (by omega))
        have h1 : a - (d + 1) + 1 = a - d := by omega
        have hle := (shcScore_prime_pow_le_iff hp ε (a - (d + 1))).1.mpr (by
          rw [h1]
          exact le_trans (show ε ≤ shcCrit p a from hupper (by omega))
            (shcCrit_anti_right hp (by omega) (by omega)))
        rwa [h1] at hle
    rcases le_or_gt a b with hab | hba
    · simpa [Nat.add_sub_cancel' hab] using hstep_up (b - a)
    · simpa [Nat.sub_sub_self hba.le] using hstep_down (a - b) (Nat.sub_le a b)

/-- Prime-exponent monotonicity for superior highly composite numbers at $\varepsilon$. -/
theorem IsSuperiorHighlyCompositeAt.factorization_antitone {ε : ℝ} {n p q : ℕ}
    (h : IsSuperiorHighlyCompositeAt ε n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    n.factorization q ≤ n.factorization p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt; · exact le_rfl
  by_contra hcontra; push Not at hcontra
  have hloc := (IsSuperiorHighlyCompositeAt.factorization_iff h.pos).mp h
  have hq_up : ε ≤ shcCrit q (n.factorization q) := (hloc q hq).1 (by omega)
  have hp_lo : shcCrit p (n.factorization p + 1) ≤ ε := by
    have := (hloc p hp).2; dsimp only [shcCrit]; push_cast
    rwa [show (n.factorization p : ℝ) + 1 + 1 = (n.factorization p : ℝ) + 2 by ring]
  linarith [shcCrit_strictAnti_left hp hlt (a := n.factorization q) (by omega),
    shcCrit_anti_right hp (by omega : 1 ≤ n.factorization p + 1) (by omega : _ ≤ n.factorization q)]

/-- Prime-exponent monotonicity for superior highly composite numbers. -/
theorem IsSuperiorHighlyComposite.factorization_antitone {n p q : ℕ}
    (h : IsSuperiorHighlyComposite n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    n.factorization q ≤ n.factorization p :=
  let ⟨_, _, hSHC⟩ := isSuperiorHighlyComposite_iff.mp h; hSHC.factorization_antitone hp hq hpq

/-- Prime-exponent monotonicity for colossally abundant numbers. -/
theorem colossallyAbundant_factorization_antitone {n p q : ℕ} (hn : n.IsColossallyAbundant)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) : n.factorization q ≤ n.factorization p :=
  let ⟨_, _, hCA⟩ := hn; Nat.factorization_antitone_of_isColossallyAbundantAt hCA hp hq hpq

private lemma rat_shcCrit_iff {p a r s : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hs : 0 < s) :
    ((r : ℝ) / s ≤ shcCrit p a ↔ p ^ r * a ^ s ≤ (a + 1) ^ s) ∧
    (shcCrit p a ≤ (r : ℝ) / s ↔ (a + 1) ^ s ≤ p ^ r * a ^ s) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlogp : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  dsimp only [shcCrit]; constructor
  · rw [le_div_iff₀ hlogp, div_mul_eq_mul_div, div_le_iff₀ hs_pos, mul_comm _ (s : ℝ), ← log_pow,
      ← log_pow, log_le_log_iff (by positivity) (by positivity), div_pow,
        le_div_iff₀ (by positivity)]
    exact_mod_cast Iff.rfl
  · rw [div_le_iff₀ hlogp, div_mul_eq_mul_div, le_div_iff₀ hs_pos, mul_comm _ (s : ℝ), ← log_pow,
      ← log_pow, log_le_log_iff (by positivity) (by positivity), div_pow,
        div_le_iff₀ (by positivity)]
    exact_mod_cast Iff.rfl

private lemma isSHC_of_factor_list {n : ℕ} (fs : List (ℕ × ℕ)) (r s q : ℕ)
    (hdec : 0 < r ∧ 0 < s ∧ q.Prime ∧ (∀ x ∈ fs, x.1.Prime ∧ x.1 < q) ∧
      (fs.map Prod.fst).Nodup ∧ (∀ p < q, p.Prime → p ∈ fs.map Prod.fst))
    (harith : n = (fs.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod ∧ 2 ^ s ≤ q ^ r ∧
      ∀ x ∈ fs, (1 ≤ x.2 → x.1 ^ r * x.2 ^ s ≤ (x.2 + 1) ^ s) ∧
        (x.2 + 2) ^ s ≤ x.1 ^ r * (x.2 + 1) ^ s) : IsSuperiorHighlyComposite n := by
  obtain ⟨hr, hs, hq, hfs_prime, hfs_nodup, hfs_cover⟩ := hdec
  obtain ⟨hn, hq_bound, hfs_check⟩ := harith
  have hprod_pos : ∀ M : List (ℕ × ℕ), (∀ x ∈ M, x.1.Prime) →
      0 < (M.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := fun M h ↦ List.prod_pos fun _ hy ↦
    let ⟨x, hx, hEq⟩ := List.mem_map.mp hy; hEq ▸ pow_pos (h x hx).pos _
  have hdvd_mem : ∀ M : List (ℕ × ℕ), (∀ x ∈ M, x.1.Prime) → ∀ {p : ℕ}, p.Prime →
      p ∣ (M.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod → p ∈ M.map Prod.fst := fun M ↦ by
    induction M with
    | nil => intro _ p hp hd; exact absurd (Nat.dvd_one.mp hd) hp.ne_one
    | cons a t ih =>
      intro h p hp hd; simp only [List.map_cons, List.prod_cons] at hd ⊢
      exact (hp.dvd_mul.mp hd).elim
        (fun h1 ↦ List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (h a (by simp))).mp
          (hp.dvd_of_dvd_pow h1))))
        (fun h2 ↦ List.mem_cons_of_mem _ (ih (fun x hx ↦ h x (by simp [hx])) hp h2))
  have hfac_mem : ∀ M : List (ℕ × ℕ), (∀ x ∈ M, x.1.Prime) → (M.map Prod.fst).Nodup →
      ∀ {p k : ℕ}, (p, k) ∈ M → ((M.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod).factorization p = k := by
    intro M; induction M with
    | nil => intro _ _ _ _ hm; cases hm
    | cons a t ih =>
      intro h hnd p k hm; simp only [List.map_cons, List.prod_cons]
      have ha_pr := h a (by simp); have ht_pr : ∀ x ∈ t, x.1.Prime := fun x hx ↦ h x (by simp [hx])
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [Nat.factorization_mul (pow_ne_zero _ ha_pr.ne_zero) (hprod_pos t ht_pr).ne',
        Finsupp.add_apply, ha_pr.factorization_pow, Finsupp.single_apply]
      rcases List.mem_cons.mp hm with rfl | htail
      · simp [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hnd.1 (hdvd_mem t ht_pr ha_pr hd)]
      · have hne : a.1 ≠ p := fun he ↦ hnd.1 (he ▸ List.mem_map.mpr ⟨(p, k), htail, rfl⟩)
        simp [hne, ih ht_pr hnd.2 htail]
  subst hn; have hfs_pr : ∀ x ∈ fs, x.1.Prime := fun x hx ↦ (hfs_prime x hx).1
  refine isSuperiorHighlyComposite_iff.mpr ⟨(r : ℝ) / s,
    div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs),
    (IsSuperiorHighlyCompositeAt.factorization_iff (hprod_pos fs hfs_pr)).mpr fun p hp ↦ ?_⟩
  by_cases hlt : p < q
  · obtain ⟨⟨p', k⟩, hmem, hp'⟩ := List.mem_map.mp (hfs_cover p hlt hp)
    dsimp only at hp'; subst hp'; rw [hfac_mem fs hfs_pr hfs_nodup hmem]
    obtain ⟨h1, h2⟩ := hfs_check (p', k) hmem
    refine ⟨fun ha1 ↦ (rat_shcCrit_iff hp ha1 hs).1.mpr (h1 ha1), ?_⟩
    have h2' := (rat_shcCrit_iff hp (by omega : 1 ≤ k + 1) hs).2.mpr h2
    dsimp only [shcCrit] at h2'; push_cast at h2'
    rwa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at h2'
  · have hndvd : ¬ p ∣ (fs.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := fun hd ↦
      let ⟨x, hxfs, hxp⟩ := List.mem_map.mp (hdvd_mem fs hfs_pr hp hd)
      hlt (hxp ▸ (hfs_prime x hxfs).2)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; refine ⟨fun ha1 ↦ by omega, ?_⟩
    have hq_le := (rat_shcCrit_iff hq le_rfl hs).2.mpr (by simpa using hq_bound)
    have hp_le : shcCrit p 1 ≤ (r : ℝ) / s := (le_of_not_gt hlt).eq_or_lt.elim (fun h ↦ h ▸ hq_le)
      (fun hqp ↦ (shcCrit_strictAnti_left hq hqp le_rfl).le.trans hq_le)
    dsimp only [shcCrit] at hp_le; norm_num at hp_le ⊢; exact hp_le

private lemma not_isSHC_four : ¬ IsSuperiorHighlyComposite 4 := fun h ↦ by
  obtain ⟨ε, _, hSHC⟩ := isSuperiorHighlyComposite_iff.mp h
  have hloc := (IsSuperiorHighlyCompositeAt.factorization_iff hSHC.pos).mp hSHC
  have h2 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have h3 : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h_ub : ε ≤ shcCrit 2 2 := by
    have := (hloc 2 Nat.prime_two).1 (by omega); dsimp only [shcCrit]; rwa [h2] at this
  have h_lb : shcCrit 3 1 ≤ ε := by
    have := (hloc 3 Nat.prime_three).2; dsimp only [shcCrit]; rw [h3] at this
    norm_num at this ⊢; exact this
  linarith [(rat_shcCrit_iff (p := 2) (a := 2) (r := 59) (s := 100)
      Nat.prime_two (by decide) (by decide)).2.mpr (by norm_num),
    (rat_shcCrit_iff (p := 3) (a := 1) (r := 3) (s := 5)
      Nat.prime_three (by decide) (by decide)).1.mpr (by norm_num)]

/-- Concrete positive and negative witnesses for highly composite, superior highly composite, and
colossally abundant numbers: $2, 6, 12, 60, 120, 360, 2520, 5040$ belong to all three classes;
$4$ is highly composite but neither superior highly composite nor colossally abundant; and
$0, 3$ are not superior highly composite. -/
theorem highlyComposite_superiorColossallyAbundant_wit :
    (∀ n ∈ ({2, 6, 12, 60, 120, 360, 2520, 5040} : Finset ℕ),
      n.IsHighlyComposite ∧ IsSuperiorHighlyComposite n ∧ n.IsColossallyAbundant) ∧
    ((4 : ℕ).IsHighlyComposite ∧ ¬ IsSuperiorHighlyComposite 4 ∧ ¬ (4 : ℕ).IsColossallyAbundant) ∧
    (¬ IsSuperiorHighlyComposite 0 ∧ ¬ IsSuperiorHighlyComposite 3) := by
  let go := @isSHC_of_factor_list
  open Nat in
  have hshc : ∀ n ∈ ({2, 6, 12, 60, 120, 360, 2520, 5040} : Finset ℕ),
      IsSuperiorHighlyComposite n ∧ n.IsColossallyAbundant := fun n hn ↦ by
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨go [(2, 1)] 3 4 3 (by decide) (by norm_num), isColossallyAbundant_two⟩
    · exact ⟨go [(2, 1), (3, 1)] 3 5 5 (by decide) (by norm_num), isColossallyAbundant_six⟩
    · exact ⟨go [(2, 2), (3, 1)] 1 2 5 (by decide) (by norm_num), isColossallyAbundant_twelve⟩
    · exact ⟨go [(2, 2), (3, 1), (5, 1)] 5 12 7 (by decide) (by norm_num), isColossallyAbundant_60⟩
    · exact ⟨go [(2, 3), (3, 1), (5, 1)] 2 5 7 (by decide) (by norm_num), isColossallyAbundant_120⟩
    · exact ⟨go [(2, 3), (3, 2), (5, 1)] 4 11 7 (by decide) (by norm_num), isColossallyAbundant_360⟩
    · exact ⟨go [(2, 3), (3, 2), (5, 1), (7, 1)] 1 3 11 (by decide) (by norm_num),
        isColossallyAbundant_2520⟩
    · exact ⟨go [(2, 4), (3, 2), (5, 1), (7, 1)] 3 10 11 (by decide) (by norm_num),
        isColossallyAbundant_5040⟩
  have hnot3 : ¬ IsSuperiorHighlyComposite 3 := fun hSHC ↦ by
    have := hSHC.factorization_antitone Nat.prime_two Nat.prime_three (by decide)
    have : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have := Nat.prime_three.factorization_self; omega
  exact ⟨fun n hn ↦ let ⟨h1, h2⟩ := hshc n hn; ⟨h1.isHighlyComposite, h1, h2⟩,
    ⟨Nat.isHighlyComposite_four, not_isSHC_four, Nat.not_isColossallyAbundant_four⟩,
    ⟨not_isSuperiorHighlyComposite_zero, hnot3⟩⟩

end PaperLib.NumberTheory.LargeSieveSelbergPiltz
