module

public import PaperLib.Dynamics.IntervalMap.Sharkovskii
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Topology.Order.IntermediateValue

/-!
# Štefan Polynomials and Topological Entropy Lower Constants $\sigma_n$

Definitions and elementary properties of the Štefan polynomials $P_k(X) = X^k - 2 X^{k-2} - 1$ for
odd integers $k \ge 3$, their largest positive real roots $\lambda_k \in (1, 2)$, and the Štefan
entropy constants $\sigma_n$ ($n \ge 1$) defined by $\sigma_{2^s} = 1$ and $\sigma_{2^s k} =
\lambda_k^{2^{-s}}$ for odd $k \ge 3$.

## Main declarations

- `Dynamics.stefanPoly`, `Dynamics.stefanPoly_def`, `Dynamics.eval_stefanPoly`,
  `Dynamics.exists_root_stefanPoly`: the Štefan polynomial $X^k - 2 X^{k-2} - 1$ and root existence
  in $(1, 2)$.
- `Dynamics.stefanRoot`, `Dynamics.stefanRoot_def`, `Dynamics.eval_stefanPoly_stefanRoot`,
  `Dynamics.one_lt_stefanRoot`, `Dynamics.stefanRoot_lt_two`, `Dynamics.one_le_stefanRoot`:
  largest real root $\lambda_k$ of `stefanPoly k` and bounds $1 < \lambda_k < 2$ for $k \ge 3$.
- `Dynamics.stefanConst`, `Dynamics.stefanConst_def`, `Dynamics.stefanConst_two_pow`,
  `Dynamics.stefanConst_one`, `Dynamics.stefanConst_three`, `Dynamics.one_le_stefanConst`,
  `Dynamics.stefanConst_pos`, `Dynamics.one_lt_stefanConst_of_not_two_pow`,
  `Dynamics.zero_le_log_stefanConst`: the Štefan constants $\sigma_n$, evaluation at powers of two
  and at $n = 3$ ($\sigma_3 = (1 + \sqrt{5})/2$), positivity, and strict lower bound $\sigma_n > 1$
  away from powers of two.
-/

@[expose] public section

namespace Dynamics

/-- The Štefan polynomial $P_k(X) = X^k - 2 X^{k-2} - 1 \in \mathbb{R}[X]$ for $k \ge 3$. -/
noncomputable def stefanPoly (k : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ k - Polynomial.C 2 * Polynomial.X ^ (k - 2) - 1

/-- Definitional unfolding of `Dynamics.stefanPoly`. -/
lemma stefanPoly_def (k : ℕ) :
    stefanPoly k = Polynomial.X ^ k - Polynomial.C 2 * Polynomial.X ^ (k - 2) - 1 :=
  rfl

/-- Evaluation of `Dynamics.stefanPoly k` at $x \in \mathbb{R}$. -/
@[simp]
lemma eval_stefanPoly (k : ℕ) (x : ℝ) :
    (stefanPoly k).eval x = x ^ k - 2 * x ^ (k - 2) - 1 := by
  simp [stefanPoly_def]

/-- For every $k \ge 3$, `Dynamics.stefanPoly k` has a real root in $[1, 2]$. -/
lemma exists_root_stefanPoly {k : ℕ} (hk : 3 ≤ k) :
    ∃ x ∈ Set.Icc (1 : ℝ) 2, (stefanPoly k).eval x = 0 := by
  have h1 : (stefanPoly k).eval 1 ≤ 0 := by simp
  have hk2 : 1 ≤ k - 2 := by omega
  have hpow : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
    have : k = 2 + (k - 2) := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have h2 : 0 ≤ (stefanPoly k).eval 2 := by
    simp only [eval_stefanPoly, hpow]
    have hpos : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (k - 2) := pow_le_pow_right₀ (by norm_num) hk2
    linarith
  exact intermediate_value_Icc (by norm_num) (stefanPoly k).continuous.continuousOn ⟨h1, h2⟩

/-- The largest real root $\lambda_k$ of $x^k - 2 x^{k-2} - 1 = 0$ for $k \ge 3$
(defined as $1$ for $k < 3$). -/
noncomputable def stefanRoot (k : ℕ) : ℝ :=
  if 3 ≤ k then sSup {x : ℝ | (stefanPoly k).eval x = 0} else 1

/-- Definitional unfolding of `Dynamics.stefanRoot`. -/
lemma stefanRoot_def (k : ℕ) :
    stefanRoot k = if 3 ≤ k then sSup {x : ℝ | (stefanPoly k).eval x = 0} else 1 :=
  rfl

private lemma eval_stefanPoly_pos_of_two_le {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : 2 ≤ x) :
    0 < (stefanPoly k).eval x := by
  have hk2 : 1 ≤ k - 2 := by omega
  have hpow : x ^ k = x ^ 2 * x ^ (k - 2) := by
    have : k = 2 + (k - 2) := by omega
    conv_lhs => rw [this, pow_add]
  have hx2 : (2 : ℝ) ≤ x ^ (k - 2) := by
    calc (2 : ℝ) ≤ x := hx
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (k - 2) := pow_le_pow_right₀ (by linarith) hk2
  have hsq : (4 : ℝ) ≤ x ^ 2 := by nlinarith
  simp only [eval_stefanPoly, hpow]
  nlinarith

/-- For every $k \ge 3$, every real root of `Dynamics.stefanPoly k` is strictly less than $2$. -/
lemma lt_two_of_eval_stefanPoly_eq_zero {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : (stefanPoly k).eval x = 0) : x < 2 := by
  by_contra h
  push Not at h
  exact (eval_stefanPoly_pos_of_two_le hk h).ne' hx

/-- For every $k \ge 3$, `Dynamics.stefanRoot k` is a root of `Dynamics.stefanPoly k`. -/
lemma eval_stefanPoly_stefanRoot {k : ℕ} (hk : 3 ≤ k) :
    (stefanPoly k).eval (stefanRoot k) = 0 := by
  rw [stefanRoot_def, ite_eq_left_of_eq_true _ _ (eq_true hk)]
  have hne : ({x : ℝ | (stefanPoly k).eval x = 0} : Set ℝ).Nonempty :=
    let ⟨x, _, hx⟩ := exists_root_stefanPoly hk; ⟨x, hx⟩
  have hbdd : BddAbove {x : ℝ | (stefanPoly k).eval x = 0} :=
    ⟨2, fun _ hy ↦ (lt_two_of_eval_stefanPoly_eq_zero hk hy).le⟩
  have hcl : IsClosed {x : ℝ | (stefanPoly k).eval x = 0} :=
    isClosed_eq (stefanPoly k).continuous continuous_const
  exact hcl.csSup_mem hne hbdd

/-- For every $k \ge 3$, $1 < \mathrm{stefanRoot}\ k$. -/
lemma one_lt_stefanRoot {k : ℕ} (hk : 3 ≤ k) : 1 < stefanRoot k := by
  obtain ⟨x, hxIcc, hx⟩ := exists_root_stefanPoly hk
  have hx1 : 1 < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by
    subst h
    simp at hx
  have hbdd : BddAbove {y : ℝ | (stefanPoly k).eval y = 0} :=
    ⟨2, fun _ hy ↦ (lt_two_of_eval_stefanPoly_eq_zero hk hy).le⟩
  rw [stefanRoot_def, ite_eq_left_of_eq_true _ _ (eq_true hk)]
  exact hx1.trans_le (le_csSup hbdd hx)

/-- For every $k \ge 3$, $\mathrm{stefanRoot}\ k < 2$. -/
lemma stefanRoot_lt_two {k : ℕ} (hk : 3 ≤ k) : stefanRoot k < 2 :=
  lt_two_of_eval_stefanPoly_eq_zero hk (eval_stefanPoly_stefanRoot hk)

/-- For all $k \in \mathbb{N}$, $1 \le \mathrm{stefanRoot}\ k$. -/
lemma one_le_stefanRoot (k : ℕ) : 1 ≤ stefanRoot k := by
  by_cases hk : 3 ≤ k
  · exact (one_lt_stefanRoot hk).le
  · simp [stefanRoot_def, hk]

/-- The Štefan constant $\sigma_n$: writing $n = 2^s k$ with $k$ odd ($n \ge 1$), $\sigma_n = 1$
when $k = 1$ (and for $n = 0$) and $\sigma_n = \lambda_k^{2^{-s}}$ when $k \ge 3$. -/
noncomputable def stefanConst (n : ℕ) : ℝ :=
  let k := oddPart n
  let s := dyadicValuation n
  if k ≤ 1 then 1 else (stefanRoot k) ^ ((2 : ℝ) ^ (-(s : ℤ)))

/-- Definitional unfolding of `Dynamics.stefanConst`. -/
lemma stefanConst_def (n : ℕ) :
    stefanConst n =
      if oddPart n ≤ 1 then 1
      else (stefanRoot (oddPart n)) ^ ((2 : ℝ) ^ (-(dyadicValuation n : ℤ))) :=
  rfl

/-- For every power of two $n = 2^s$, $\sigma_{2^s} = 1$. -/
@[simp]
lemma stefanConst_two_pow (s : ℕ) : stefanConst (2 ^ s) = 1 := by
  simp [stefanConst_def, oddPart_two_pow]

/-- $\sigma_1 = 1$. -/
@[simp]
lemma stefanConst_one : stefanConst 1 = 1 := by
  simpa using stefanConst_two_pow 0

/-- At $n = 3$, $\sigma_3 = \frac{1 + \sqrt{5}}{2}$. -/
lemma stefanConst_three : stefanConst 3 = (1 + Real.sqrt 5) / 2 := by
  have hodd : oddPart 3 = 3 := oddPart_two_pow_mul_of_odd 0 (by decide : Odd 3)
  have hval : dyadicValuation 3 = 0 := dyadicValuation_two_pow_mul_of_odd 0 (by decide : Odd 3)
  rw [stefanConst_def, hodd, hval]
  simp only [Nat.reduceLeDiff, ↓reduceIte, CharP.cast_eq_zero, neg_zero, zpow_zero,
    Real.rpow_one, stefanRoot_def, le_refl]
  set φ := (1 + Real.sqrt 5) / 2
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]; linear_combination (1 / 4 : ℝ) * hsqrt5
  have hφ_root : (stefanPoly 3).eval φ = 0 := by
    simp only [eval_stefanPoly]
    norm_num
    calc φ ^ 3 - 2 * φ - 1 = φ * φ ^ 2 - 2 * φ - 1 := by ring
      _ = φ * (φ + 1) - 2 * φ - 1 := by rw [hφ_sq]
      _ = φ ^ 2 - φ - 1 := by ring
      _ = 0 := by linarith
  have hφ_pos : 1 < φ := by
    have : 2 < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [φ]; linarith
  refine le_antisymm (csSup_le ⟨φ, hφ_root⟩ fun x hx ↦ ?_)
    (le_csSup ⟨φ, fun x hx ↦ ?_⟩ hφ_root)
  all_goals
    simp only [Set.mem_ofPred_eq, eval_stefanPoly] at hx
    norm_num at hx
    have hfac : (x + 1) * (x ^ 2 - x - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hfac with hx1 | hx2
    · linarith
    · have hsq : (2 * x - 1) ^ 2 = 5 := by linear_combination 4 * hx2
      have habs : |2 * x - 1| = Real.sqrt 5 := by
        rw [← Real.sqrt_sq_eq_abs, hsq]
      rcases abs_cases (2 * x - 1) with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · dsimp [φ]; linarith
      · have hsqrt_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
        dsimp [φ]; linarith

/-- Every Štefan constant satisfies $\sigma_n \ge 1$. -/
lemma one_le_stefanConst (n : ℕ) : 1 ≤ stefanConst n := by
  rw [stefanConst_def]
  split_ifs with h
  · exact le_rfl
  · exact Real.one_le_rpow (one_le_stefanRoot _) (by positivity)

/-- Every Štefan constant is strictly positive ($\sigma_n > 0$). -/
lemma stefanConst_pos (n : ℕ) : 0 < stefanConst n :=
  zero_lt_one.trans_le (one_le_stefanConst n)

/-- Whenever $n \ge 1$ is not a power of two, $\sigma_n > 1$. -/
lemma one_lt_stefanConst_of_not_two_pow {n : ℕ} (hn : n ≠ 0) (hnot : ∀ s : ℕ, n ≠ 2 ^ s) :
    1 < stefanConst n := by
  rw [stefanConst_def]
  have hodd := odd_oddPart hn
  have hne1 : oddPart n ≠ 1 := fun h1 ↦
    hnot (dyadicValuation n) (oddPart_eq_one_iff.mp h1)
  have hgt1 : 1 < oddPart n :=
    lt_of_le_of_ne (Nat.succ_le_of_lt (oddPart_pos hn)) hne1.symm
  have hge3 : 3 ≤ oddPart n := by
    obtain ⟨m, hm⟩ := hodd
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hgt1))]
  exact Real.one_lt_rpow (one_lt_stefanRoot hge3) (by positivity)

/-- Every Štefan constant satisfies $0 \le \log \sigma_n$. -/
lemma zero_le_log_stefanConst (n : ℕ) : 0 ≤ Real.log (stefanConst n) :=
  Real.log_nonneg (one_le_stefanConst n)

end Dynamics
