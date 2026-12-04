module

public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Level-$m$ Divided Power Structures and Berthelot's $p$-Adic Coefficients

For a prime $p$ and level $m \in \mathbb{N}$, Berthelot's level-$m$ divided power theory equips an
ideal $I \subseteq A$ with a sub-ideal $J \subseteq I$ carrying an ordinary divided power structure
$\gamma$ and containing $I^{(p^m)} + p I$. Every $x \in I$ acquires *partial divided powers*
$x^{\{k\}} := x^{r_k} \gamma_{q_k}(x^{p^m})$ for $k = p^m q_k + r_k$ ($0 \le r_k < p^m$), whose
multiplication and addition laws are governed by Berthelot's $p$-adic coefficients
$\left\{\begin{smallmatrix} k \\ k' \end{smallmatrix}\right\}_m \in \mathbb{N}$ and
$\left\langle\begin{smallmatrix} k \\ k' \end{smallmatrix}\right\rangle_m \in \mathbb{Z}_{(p)}$.

## Main definitions

- `PaperLib.Nat.levelMQuot`, `PaperLib.Nat.levelMRem`, `PaperLib.Nat.berthelotBrace`,
  `PaperLib.Nat.berthelotAngleNum`, `PaperLib.Nat.berthelotAngleDen`,
  `PaperLib.Nat.berthelotAngle`, `PaperLib.Nat.levelMMultiFactorial`,
  `PaperLib.Nat.multiChoose`, `PaperLib.Nat.berthelotMultiBrace`,
  `PaperLib.Nat.berthelotMultiAngle`.
- `PaperLib.Ideal.frobeniusPow`, `PaperLib.DividedPowers.LevelM`,
  `PaperLib.DividedPowers.LevelM.ofDividedPowers`, `PaperLib.DividedPowers.LevelM.pdpow`,
  `PaperLib.DividedPowers.LevelM.IsMorphism`, `PaperLib.DividedPowers.ofFactorialDvd`,
  `PaperLib.DividedPowers.ofUniformizerPow`, `PaperLib.DividedPowers.LevelM.ofUniformizer`,
  `PaperLib.DividedPowers.zLocalizationDividedPowers`,
  `PaperLib.DividedPowers.LevelM.zLocalization`.

## Main results

- `PaperLib.Nat.pow_mul_levelMQuot_add_levelMRem`, `PaperLib.Nat.levelMRem_lt`,
  `PaperLib.Nat.berthelotBrace_mul_factorial`, `PaperLib.Nat.berthelotBrace_mul_cocycle`,
  `PaperLib.Nat.Prime.multiplicity_berthelotBrace_le_choose`,
  `PaperLib.Nat.Prime.multiplicity_berthelotBrace_eq_choose_of_dvd`,
  `PaperLib.Nat.Prime.not_dvd_berthelotAngleDen`,
  `PaperLib.Nat.berthelotBrace_mul_berthelotAngle`, `PaperLib.Nat.berthelotAngle_mul_cocycle`,
  `PaperLib.Nat.berthelotAngle_rat_eq`, `PaperLib.Nat.berthelotMultiBrace_mul_berthelotMultiAngle`,
  `PaperLib.Nat.berthelotMultiBrace_mul_cocycle`, `PaperLib.Nat.berthelotMultiAngle_mul_cocycle`.
- `PaperLib.Ideal.frobeniusPow_le_pow`, `PaperLib.Ideal.frobeniusPow_sup_mul_le_iff`.
- `PaperLib.DividedPowers.LevelM.pdIdeal_eq_of_zero_level`,
  `PaperLib.DividedPowers.LevelM.pdpow_zero`, `PaperLib.DividedPowers.LevelM.pdpow_one`,
  `PaperLib.DividedPowers.LevelM.pdpow_mem`, `PaperLib.DividedPowers.LevelM.pdpow_smul`,
  `PaperLib.DividedPowers.LevelM.pdpow_eq_pow_of_lt`,
  `PaperLib.DividedPowers.LevelM.factorial_mul_pdpow`, `PaperLib.DividedPowers.LevelM.pdpow_mul`,
  `PaperLib.DividedPowers.LevelM.factorial_mul_pdpow_add`,
  `PaperLib.DividedPowers.LevelM.pdpow_add`, `PaperLib.DividedPowers.LevelM.IsMorphism.map_pdpow`.
- `PaperLib.Nat.Prime.sub_one_mul_multiplicity_factorial_le`,
  `PaperLib.Nat.Prime.mul_multiplicity_factorial_le_iff`,
  `PaperLib.DividedPowers.eq_of_isAddTorsionFree`,
  `PaperLib.DividedPowers.factorial_dvd_pow_of_le_mul_sub_one`,
  `PaperLib.DividedPowers.le_mul_sub_one_of_dividedPowers_span_pow`,
  `PaperLib.DividedPowers.nonempty_dividedPowers_span_pow_iff`,
  `PaperLib.DividedPowers.LevelM.exists_pdpow_ne_dpow_zLocalization`,
  `PaperLib.DividedPowers.not_berthelotBrace_dvd_choose_example`,
  `PaperLib.DividedPowers.isEmpty_dividedPowers_top_int`.

## References

* Pierre Berthelot, *D-modules arithmétiques. I. Opérateurs différentiels de niveau fini*,
  Annales scientifiques de l'École Normale Supérieure (1996), DOI `10.24033/asens.1739`.
* Pierre Berthelot and Arthur Ogus, *Notes on Crystalline Cohomology*,
  Princeton University Press, 1978.
-/

public section

open Finset

namespace PaperLib

/-! ### 1. Euclidean Division by `p ^ m` and Berthelot's `p`-Adic Coefficients -/

namespace Nat

open _root_.Nat
open scoped _root_.Nat

section LevelMDivision

/-- The Euclidean quotient `q_k = ⌊k / p ^ m⌋` at base `p` and level `m`. -/
def levelMQuot (p m k : ℕ) : ℕ := k / p ^ m

/-- The Euclidean remainder `r_k = k % p ^ m` at base `p` and level `m`. -/
def levelMRem (p m k : ℕ) : ℕ := k % p ^ m

theorem levelMQuot_def (p m k : ℕ) : levelMQuot p m k = k / p ^ m := by rfl

theorem levelMRem_def (p m k : ℕ) : levelMRem p m k = k % p ^ m := by rfl

@[simp, grind =]
theorem pow_mul_levelMQuot_add_levelMRem (p m k : ℕ) :
    p ^ m * levelMQuot p m k + levelMRem p m k = k := Nat.div_add_mod k (p ^ m)

/-- For `0 < p`, the remainder `levelMRem p m k` is strictly less than `p ^ m`. -/
theorem levelMRem_lt {p : ℕ} (hp : 0 < p) (m k : ℕ) : levelMRem p m k < p ^ m :=
  Nat.mod_lt k (Nat.pow_pos hp)

@[simp, grind =]
theorem levelMQuot_zero (p m : ℕ) : levelMQuot p m 0 = 0 := Nat.zero_div (p ^ m)

@[simp, grind =]
theorem levelMRem_zero (p m : ℕ) : levelMRem p m 0 = 0 := Nat.zero_mod (p ^ m)

@[simp, grind =]
theorem levelMQuot_zero_level (p k : ℕ) : levelMQuot p 0 k = k := by simp [levelMQuot]

@[simp, grind =]
theorem levelMRem_zero_level (p k : ℕ) : levelMRem p 0 k = 0 := by
  rw [levelMRem_def, pow_zero, Nat.mod_one]

theorem levelMQuot_eq_zero_of_lt {p m k : ℕ} (hk : k < p ^ m) : levelMQuot p m k = 0 :=
  Nat.div_eq_of_lt hk

theorem levelMRem_eq_of_lt {p m k : ℕ} (hk : k < p ^ m) : levelMRem p m k = k :=
  Nat.mod_eq_of_lt hk

@[simp, grind =]
theorem levelMQuot_one_of_one_lt {p m : ℕ} (h : 1 < p ^ m) : levelMQuot p m 1 = 0 :=
  levelMQuot_eq_zero_of_lt h

@[simp, grind =]
theorem levelMRem_one_of_one_lt {p m : ℕ} (h : 1 < p ^ m) : levelMRem p m 1 = 1 :=
  levelMRem_eq_of_lt h

theorem levelMQuot_add {p : ℕ} (hp : 0 < p) (m k₁ k₂ : ℕ) :
    levelMQuot p m (k₁ + k₂) =
      levelMQuot p m k₁ + levelMQuot p m k₂ +
        if p ^ m ≤ levelMRem p m k₁ + levelMRem p m k₂ then 1 else 0 :=
  Nat.add_div (Nat.pow_pos hp)

theorem levelMQuot_add_of_lt {p : ℕ} (hp : 0 < p) {m k₁ k₂ : ℕ}
    (h : levelMRem p m k₁ + levelMRem p m k₂ < p ^ m) :
    levelMQuot p m (k₁ + k₂) = levelMQuot p m k₁ + levelMQuot p m k₂ := by
  rw [levelMQuot_add hp, ite_eq_right (not_le_of_gt h), add_zero]

theorem levelMQuot_add_of_le {p : ℕ} (hp : 0 < p) {m k₁ k₂ : ℕ}
    (h : p ^ m ≤ levelMRem p m k₁ + levelMRem p m k₂) :
    levelMQuot p m (k₁ + k₂) = levelMQuot p m k₁ + levelMQuot p m k₂ + 1 := by
  rw [levelMQuot_add hp, ite_eq_left h]

theorem levelMRem_add_of_lt {p : ℕ} (hp : 0 < p) {m k₁ k₂ : ℕ}
    (h : levelMRem p m k₁ + levelMRem p m k₂ < p ^ m) :
    levelMRem p m (k₁ + k₂) = levelMRem p m k₁ + levelMRem p m k₂ := by
  have h1 := pow_mul_levelMQuot_add_levelMRem p m (k₁ + k₂)
  have h2 := pow_mul_levelMQuot_add_levelMRem p m k₁
  have h3 := pow_mul_levelMQuot_add_levelMRem p m k₂
  rw [levelMQuot_add_of_lt hp h, mul_add] at h1; omega

theorem levelMRem_add_of_le {p : ℕ} (hp : 0 < p) {m k₁ k₂ : ℕ}
    (h : p ^ m ≤ levelMRem p m k₁ + levelMRem p m k₂) :
    levelMRem p m k₁ + levelMRem p m k₂ = p ^ m + levelMRem p m (k₁ + k₂) := by
  have h1 := pow_mul_levelMQuot_add_levelMRem p m (k₁ + k₂)
  have h2 := pow_mul_levelMQuot_add_levelMRem p m k₁
  have h3 := pow_mul_levelMQuot_add_levelMRem p m k₂
  rw [levelMQuot_add_of_le hp h, mul_add, mul_add, mul_one] at h1; omega

end LevelMDivision

section BerthelotBrace

private lemma factorial_mul_factorial_dvd_of_add_le {a b c : ℕ} (h : a + b ≤ c) :
    a ! * b ! ∣ c ! :=
  (Nat.factorial_mul_factorial_dvd_factorial_add a b).trans (Nat.factorial_dvd_factorial h)

/-- Exact divisibility `q_{k'}! * q_{k - k'}! ∣ q_k!` for `k' ≤ k`. -/
theorem factorial_levelMQuot_mul_dvd (p m : ℕ) {k' k : ℕ} (h : k' ≤ k) :
    (levelMQuot p m k')! * (levelMQuot p m (k - k'))! ∣ (levelMQuot p m k)! :=
  factorial_mul_factorial_dvd_of_add_le <| by
    simpa [levelMQuot, Nat.add_sub_of_le h] using
      Nat.div_add_div_le_add_div (x := k') (y := k - k')

/-- Berthelot's level-`m` brace coefficient `{k \choose k'}_m := q_k! / (q_{k'}! * q_{k - k'}!)`
for `k' ≤ k`, and `0` for `k < k'`. -/
def berthelotBrace (p m k k' : ℕ) : ℕ :=
  if k' ≤ k then (levelMQuot p m k)! / ((levelMQuot p m k')! * (levelMQuot p m (k - k'))!) else 0

theorem berthelotBrace_def (p m k k' : ℕ) :
    berthelotBrace p m k k' =
      if k' ≤ k then (levelMQuot p m k)! / ((levelMQuot p m k')! * (levelMQuot p m (k - k'))!)
      else 0 := by rfl

theorem berthelotBrace_of_le (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    berthelotBrace p m k k' =
      (levelMQuot p m k)! / ((levelMQuot p m k')! * (levelMQuot p m (k - k'))!) := ite_eq_left h

theorem berthelotBrace_of_lt (p m : ℕ) {k k' : ℕ} (h : k < k') :
    berthelotBrace p m k k' = 0 := ite_eq_right (not_le_of_gt h)

/-- Exact factorial identity `berthelotBrace p m k k' * (q_{k'}! * q_{k - k'}!) = q_k!` for
`k' ≤ k`. -/
theorem berthelotBrace_mul_factorial (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    berthelotBrace p m k k' * ((levelMQuot p m k')! * (levelMQuot p m (k - k'))!) =
      (levelMQuot p m k)! := by
  rw [berthelotBrace_of_le p m h]
  exact Nat.div_mul_cancel (factorial_levelMQuot_mul_dvd p m h)

theorem berthelotBrace_add_mul_factorial (p m k₁ k₂ : ℕ) :
    berthelotBrace p m (k₁ + k₂) k₁ * ((levelMQuot p m k₁)! * (levelMQuot p m k₂)!) =
      (levelMQuot p m (k₁ + k₂))! := by
  simpa using berthelotBrace_mul_factorial p m (Nat.le_add_right k₁ k₂)

theorem berthelotBrace_pos (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) : 0 < berthelotBrace p m k k' :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have hfac := berthelotBrace_mul_factorial p m h
    rw [h0, zero_mul] at hfac; exact Nat.factorial_ne_zero _ hfac.symm

theorem berthelotBrace_ne_zero (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    berthelotBrace p m k k' ≠ 0 := (berthelotBrace_pos p m h).ne'

@[simp, grind =]
theorem berthelotBrace_zero_right (p m k : ℕ) : berthelotBrace p m k 0 = 1 := by
  rw [berthelotBrace_of_le p m (Nat.zero_le k), levelMQuot_zero, Nat.factorial_zero,
    one_mul, Nat.sub_zero, Nat.div_self (Nat.factorial_pos _)]

@[simp, grind =]
theorem berthelotBrace_self (p m k : ℕ) : berthelotBrace p m k k = 1 := by
  rw [berthelotBrace_of_le p m le_rfl, Nat.sub_self, levelMQuot_zero, Nat.factorial_zero,
    mul_one, Nat.div_self (Nat.factorial_pos _)]

theorem berthelotBrace_sub (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    berthelotBrace p m k (k - k') = berthelotBrace p m k k' := by
  rw [berthelotBrace_of_le p m (Nat.sub_le k k'), berthelotBrace_of_le p m h,
    Nat.sub_sub_self h, mul_comm]

theorem berthelotBrace_add_symm (p m k₁ k₂ : ℕ) :
    berthelotBrace p m (k₁ + k₂) k₁ = berthelotBrace p m (k₁ + k₂) k₂ := by
  simpa using (berthelotBrace_sub p m (Nat.le_add_right k₁ k₂)).symm

@[simp, grind =]
theorem berthelotBrace_zero_level (p k k' : ℕ) : berthelotBrace p 0 k k' = k.choose k' := by
  by_cases h : k' ≤ k
  · rw [berthelotBrace_of_le p 0 h, levelMQuot_zero_level, levelMQuot_zero_level,
      levelMQuot_zero_level, Nat.choose_eq_factorial_div_factorial h]
  · rw [berthelotBrace_of_lt p 0 (lt_of_not_ge h), Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

/-- Explicit formula for `berthelotBrace p m (k₁ + k₂) k₁` when `r_{k₁} + r_{k₂} < p ^ m`. -/
theorem berthelotBrace_add_of_lt {p : ℕ} (hp : 0 < p) {m k₁ k₂ : ℕ}
    (h : levelMRem p m k₁ + levelMRem p m k₂ < p ^ m) :
    berthelotBrace p m (k₁ + k₂) k₁ =
      (levelMQuot p m k₁ + levelMQuot p m k₂).choose (levelMQuot p m k₁) := by
  rw [berthelotBrace_of_le p m (Nat.le_add_right k₁ k₂), Nat.add_sub_cancel_left,
    levelMQuot_add_of_lt hp h, Nat.choose_eq_factorial_div_factorial (Nat.le_add_right _ _)]
  simp

/-- Explicit formula for `berthelotBrace p m (k₁ + k₂) k₁` when `p ^ m ≤ r_{k₁} + r_{k₂}`. -/
theorem berthelotBrace_add_of_le {p : ℕ} (hp : 0 < p) {m k₁ k₂ : ℕ}
    (h : p ^ m ≤ levelMRem p m k₁ + levelMRem p m k₂) :
    berthelotBrace p m (k₁ + k₂) k₁ =
      (levelMQuot p m k₁ + levelMQuot p m k₂ + 1) *
        (levelMQuot p m k₁ + levelMQuot p m k₂).choose (levelMQuot p m k₁) := by
  refine Nat.eq_of_mul_eq_mul_right
    (mul_pos (Nat.factorial_pos (levelMQuot p m k₁)) (Nat.factorial_pos (levelMQuot p m k₂))) ?_
  rw [berthelotBrace_add_mul_factorial, levelMQuot_add_of_le hp h, Nat.factorial_succ, mul_assoc]
  congr 1
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial (levelMQuot p m k₁) (levelMQuot p m k₂)
  rw [← Nat.choose_symm_add] at hchoose; linarith [hchoose]

/-- Cocycle (associativity) identity for `berthelotBrace`. -/
theorem berthelotBrace_mul_cocycle (p m k₁ k₂ k₃ : ℕ) :
    berthelotBrace p m (k₁ + k₂ + k₃) (k₁ + k₂) * berthelotBrace p m (k₁ + k₂) k₁ =
      berthelotBrace p m (k₁ + k₂ + k₃) k₁ * berthelotBrace p m (k₂ + k₃) k₂ := by
  refine Nat.eq_of_mul_eq_mul_right
    (mul_pos (mul_pos (Nat.factorial_pos (levelMQuot p m k₁))
      (Nat.factorial_pos (levelMQuot p m k₂))) (Nat.factorial_pos (levelMQuot p m k₃))) ?_
  have h1 := berthelotBrace_add_mul_factorial p m k₁ k₂
  have h2 := berthelotBrace_add_mul_factorial p m (k₁ + k₂) k₃
  have h3 := berthelotBrace_add_mul_factorial p m k₂ k₃
  have h4 := berthelotBrace_add_mul_factorial p m k₁ (k₂ + k₃)
  rw [← add_assoc] at h4
  calc
    _ = berthelotBrace p m (k₁ + k₂ + k₃) (k₁ + k₂) *
          (berthelotBrace p m (k₁ + k₂) k₁ * ((levelMQuot p m k₁)! * (levelMQuot p m k₂)!) *
            (levelMQuot p m k₃)!) := by ring
    _ = (levelMQuot p m (k₁ + k₂ + k₃))! := by rw [h1, h2]
    _ = berthelotBrace p m (k₁ + k₂ + k₃) k₁ *
          ((levelMQuot p m k₁)! * (berthelotBrace p m (k₂ + k₃) k₂ *
            ((levelMQuot p m k₂)! * (levelMQuot p m k₃)!))) := by rw [h3, h4]
    _ = _ := by ring

end BerthelotBrace

section BerthelotAngle

private lemma multiplicity_factorial_eq_add_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    multiplicity p n ! = multiplicity p (n / p)! + n / p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← multiplicity_mul_div_factorial n, multiplicity_factorial_mul]

private lemma multiplicity_factorial_add_le {p : ℕ} (hp : p.Prime) {a b c : ℕ} (h : a + b ≤ c) :
    multiplicity p a ! + multiplicity p b ! ≤ multiplicity p c ! := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := factorial_mul_factorial_dvd_of_add_le h
  have hq0 : q ≠ 0 := fun h0 ↦ Nat.factorial_ne_zero _ (by rw [hq, h0, mul_zero])
  have hval := congrArg (multiplicity p) hq
  rw [Nat.multiplicity_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) hq0,
    Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hval; omega

private lemma multiplicity_factorial_div_step {p : ℕ} (hp : p.Prime) {a b c : ℕ} (h : a + b ≤ c) :
    multiplicity p ((c / p)! / ((a / p)! * (b / p)!)) ≤ multiplicity p (c ! / (a ! * b !)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : a / p + b / p ≤ c / p := Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right h)
  have hle := multiplicity_factorial_add_le hp hdiv
  rw [multiplicity_div_of_dvd (factorial_mul_factorial_dvd_of_add_le h),
    multiplicity_div_of_dvd (factorial_mul_factorial_dvd_of_add_le hdiv),
    Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    multiplicity_factorial_eq_add_div hp a, multiplicity_factorial_eq_add_div hp b,
    multiplicity_factorial_eq_add_div hp c]; omega

/-- Key $p$-adic valuation inequality for Berthelot's brace coefficient: for any prime `p` and
natural numbers `m, k, k'`, `v_p({k \choose k'}_m) ≤ v_p(C(k, k'))`. -/
theorem Prime.multiplicity_berthelotBrace_le_choose {p : ℕ} (hp : p.Prime) (m k k' : ℕ) :
    multiplicity p (berthelotBrace p m k k') ≤ multiplicity p (k.choose k') := by
  have hpow : ∀ m {a b c : ℕ}, a + b ≤ c →
      multiplicity p ((c / p ^ m)! / ((a / p ^ m)! * (b / p ^ m)!)) ≤
        multiplicity p (c ! / (a ! * b !)) := fun m ↦ by
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro a b c h
      have hdiv_m : a / p ^ m + b / p ^ m ≤ c / p ^ m :=
        Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right h)
      have hstep := multiplicity_factorial_div_step hp hdiv_m
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        ← Nat.pow_succ] at hstep
      exact hstep.trans (ih h)
  by_cases h : k' ≤ k
  · rw [berthelotBrace_of_le p m h, Nat.choose_eq_factorial_div_factorial h]
    exact hpow m (Nat.add_sub_of_le h).le
  · rw [berthelotBrace_of_lt p m (lt_of_not_ge h), multiplicity_zero_right]; exact Nat.zero_le _

private lemma div_add_div_eq_add_div_of_dvd {d a b : ℕ} (hd : 0 < d) (ha : d ∣ a) :
    a / d + b / d = (a + b) / d := by
  rcases ha with ⟨q, rfl⟩; rw [Nat.mul_add_div hd, Nat.mul_div_right q hd]

/-- When `k' ≤ k` and `p ^ m ∣ k'`, `v_p({k \choose k'}_m) = v_p(C(k, k'))`. -/
theorem Prime.multiplicity_berthelotBrace_eq_choose_of_dvd {p : ℕ} (hp : p.Prime)
    {m k k' : ℕ} (h : k' ≤ k) (hdvd : p ^ m ∣ k') :
    multiplicity p (berthelotBrace p m k k') = multiplicity p (k.choose k') := by
  have hstep : ∀ {a b : ℕ}, p ∣ a →
      multiplicity p (((a + b) / p)! / ((a / p)! * (b / p)!)) =
        multiplicity p ((a + b)! / (a ! * b !)) := fun {a b} ha ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have hdiv : a / p + b / p = (a + b) / p := div_add_div_eq_add_div_of_dvd hp.pos ha
    have hle := multiplicity_factorial_add_le hp hdiv.le
    rw [multiplicity_div_of_dvd (factorial_mul_factorial_dvd_of_add_le le_rfl),
      multiplicity_div_of_dvd (factorial_mul_factorial_dvd_of_add_le hdiv.le),
      Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      multiplicity_factorial_eq_add_div hp a, multiplicity_factorial_eq_add_div hp b,
      multiplicity_factorial_eq_add_div hp (a + b)]; omega
  have hpow : ∀ m {a b : ℕ}, p ^ m ∣ a →
      multiplicity p (((a + b) / p ^ m)! / ((a / p ^ m)! * (b / p ^ m)!)) =
        multiplicity p ((a + b)! / (a ! * b !)) := fun m ↦ by
    induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro a b ⟨q, hq⟩
      have ha_m : p ^ m ∣ a := ⟨p * q, by rw [hq, Nat.pow_succ, mul_assoc]⟩
      have ha_div : p ∣ a / p ^ m :=
        ⟨q, by rw [hq, Nat.pow_succ, mul_assoc, Nat.mul_div_right _ (Nat.pow_pos hp.pos)]⟩
      have hs := hstep (b := b / p ^ m) ha_div
      rw [div_add_div_eq_add_div_of_dvd (Nat.pow_pos hp.pos) ha_m, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at hs
      exact hs.trans (ih ha_m)
  rw [berthelotBrace_of_le p m h, Nat.choose_eq_factorial_div_factorial h]
  simpa [levelMQuot, Nat.add_sub_of_le h] using hpow m (b := k - k') hdvd

/-- Reduced integer numerator of Berthelot's angle coefficient `⟨k \choose k'⟩_m` obtained by
dividing `k.choose k'` by `p ^ v_p({k \choose k'}_m)`. -/
noncomputable def berthelotAngleNum (p m k k' : ℕ) : ℕ :=
  k.choose k' / p ^ multiplicity p (berthelotBrace p m k k')

/-- Reduced integer denominator of Berthelot's angle coefficient `⟨k \choose k'⟩_m` obtained by
dividing `{k \choose k'}_m` by `p ^ v_p({k \choose k'}_m)` (set to `1` when `k < k'`). -/
def berthelotAngleDen (p m k k' : ℕ) : ℕ :=
  if k' ≤ k then (berthelotBrace p m k k').divMaxPow p else 1

theorem berthelotAngleNum_def (p m k k' : ℕ) :
    berthelotAngleNum p m k k' =
      k.choose k' / p ^ multiplicity p (berthelotBrace p m k k') := by rfl

theorem berthelotAngleDen_def (p m k k' : ℕ) :
    berthelotAngleDen p m k k' =
      if k' ≤ k then (berthelotBrace p m k k').divMaxPow p else 1 := by rfl

theorem Prime.pow_multiplicity_mul_berthelotAngleNum {p : ℕ} (hp : p.Prime) (m k k' : ℕ) :
    p ^ multiplicity p (berthelotBrace p m k k') * berthelotAngleNum p m k k' = k.choose k' := by
  by_cases h : k' ≤ k
  · exact Nat.mul_div_cancel' <|
      (Nat.pow_dvd_pow p (Prime.multiplicity_berthelotBrace_le_choose hp m k k')).trans
        (pow_multiplicity_dvd p _)
  · rw [berthelotAngleNum, Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.zero_div, mul_zero]

theorem pow_multiplicity_mul_berthelotAngleDen (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    p ^ multiplicity p (berthelotBrace p m k k') * berthelotAngleDen p m k k' =
      berthelotBrace p m k k' := by
  rw [berthelotAngleDen, ite_eq_left h]
  exact Nat.pow_multiplicity_mul_divMaxPow p (berthelotBrace p m k k')

/-- Cross-multiplication identity in `ℕ`:
`{k \choose k'}_m * berthelotAngleNum p m k k' = C(k, k') * berthelotAngleDen p m k k'`. -/
theorem Prime.berthelotBrace_mul_berthelotAngleNum {p : ℕ} (hp : p.Prime) (m k k' : ℕ) :
    berthelotBrace p m k k' * berthelotAngleNum p m k k' =
      k.choose k' * berthelotAngleDen p m k k' := by
  by_cases h : k' ≤ k
  · refine Nat.eq_of_mul_eq_mul_left
      (Nat.pow_pos (n := multiplicity p (berthelotBrace p m k k')) hp.pos) ?_
    calc
      p ^ multiplicity p (berthelotBrace p m k k') *
          (berthelotBrace p m k k' * berthelotAngleNum p m k k')
        = berthelotBrace p m k k' *
            (p ^ multiplicity p (berthelotBrace p m k k') * berthelotAngleNum p m k k') := by ring
      _ = (p ^ multiplicity p (berthelotBrace p m k k') * berthelotAngleDen p m k k') *
            k.choose k' := by
          rw [Prime.pow_multiplicity_mul_berthelotAngleNum hp,
            pow_multiplicity_mul_berthelotAngleDen p m h]
      _ = _ := by ring
  · rw [berthelotBrace_of_lt p m (lt_of_not_ge h), Nat.choose_eq_zero_of_lt (lt_of_not_ge h),
      zero_mul, zero_mul]

theorem berthelotAngleDen_pos (p m k k' : ℕ) : 0 < berthelotAngleDen p m k k' := by
  by_cases h : k' ≤ k
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hmul := pow_multiplicity_mul_berthelotAngleDen p m h
    rw [h0, mul_zero] at hmul; exact berthelotBrace_ne_zero p m h hmul.symm
  · simp [berthelotAngleDen, h]

/-- For every prime `p`, `p` does not divide `berthelotAngleDen p m k k'`. -/
theorem Prime.not_dvd_berthelotAngleDen {p : ℕ} (hp : p.Prime) (m k k' : ℕ) :
    ¬ p ∣ berthelotAngleDen p m k k' := by
  by_cases h : k' ≤ k
  · rw [berthelotAngleDen, ite_eq_left h]
    exact Nat.not_dvd_divMaxPow hp.one_lt (berthelotBrace_ne_zero p m h)
  · rw [berthelotAngleDen, ite_eq_right h]; exact hp.not_dvd_one

/-- When `k' ≤ k` and `p ^ m ∣ k'`, `p` does not divide `berthelotAngleNum p m k k'`. -/
theorem Prime.not_dvd_berthelotAngleNum_of_dvd {p : ℕ} (hp : p.Prime) {m k k' : ℕ}
    (h : k' ≤ k) (hdvd : p ^ m ∣ k') : ¬ p ∣ berthelotAngleNum p m k k' := by
  have : Fact p.Prime := ⟨hp⟩
  have hnum0 : berthelotAngleNum p m k k' ≠ 0 := fun h0 ↦ by
    have hmul := Prime.pow_multiplicity_mul_berthelotAngleNum hp m k k'
    rw [h0, mul_zero] at hmul; exact (Nat.choose_pos h).ne' hmul.symm
  rw [dvd_iff_multiplicity_ne_zero hnum0, not_not]
  have hval := congrArg (multiplicity p) (Prime.pow_multiplicity_mul_berthelotAngleNum hp m k k')
  rw [Nat.multiplicity_mul (Nat.pow_pos hp.pos).ne' hnum0, multiplicity_base_pow hp.one_lt,
    Prime.multiplicity_berthelotBrace_eq_choose_of_dvd hp h hdvd] at hval; omega

/-- Berthelot's level-`m` angle coefficient `⟨k \choose k'⟩_m = C(k, k') / {k \choose k'}_m` in any
commutative semiring `R`, exact whenever integers coprime to `p` are units in `R`. -/
noncomputable def berthelotAngle (R : Type*) [CommSemiring R] (p m k k' : ℕ) : R :=
  (berthelotAngleNum p m k k' : R) * Ring.inverse (berthelotAngleDen p m k k' : R)

theorem berthelotAngle_def (R : Type*) [CommSemiring R] (p m k k' : ℕ) :
    berthelotAngle R p m k k' =
      (berthelotAngleNum p m k k' : R) * Ring.inverse (berthelotAngleDen p m k k' : R) := by rfl

@[simp, grind =]
theorem berthelotAngle_zero_right (R : Type*) [CommSemiring R] (p m k : ℕ) :
    berthelotAngle R p m k 0 = 1 := by simp [berthelotAngle, berthelotAngleNum, berthelotAngleDen]

@[simp, grind =]
theorem berthelotAngle_self (R : Type*) [CommSemiring R] (p m k : ℕ) :
    berthelotAngle R p m k k = 1 := by simp [berthelotAngle, berthelotAngleNum, berthelotAngleDen]

theorem berthelotAngle_of_lt (R : Type*) [CommSemiring R] (p m : ℕ) {k k' : ℕ} (h : k < k') :
    berthelotAngle R p m k k' = 0 := by
  simp [berthelotAngle, berthelotAngleNum, Nat.choose_eq_zero_of_lt h]

theorem berthelotAngle_sub (R : Type*) [CommSemiring R] (p m : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    berthelotAngle R p m k (k - k') = berthelotAngle R p m k k' := by
  simp [berthelotAngle, berthelotAngleNum, berthelotAngleDen, h, Nat.sub_le k k',
    Nat.choose_symm h, berthelotBrace_sub p m h]

theorem berthelotAngle_add_symm (R : Type*) [CommSemiring R] (p m k₁ k₂ : ℕ) :
    berthelotAngle R p m (k₁ + k₂) k₁ = berthelotAngle R p m (k₁ + k₂) k₂ := by
  simpa using (berthelotAngle_sub R p m (Nat.le_add_right k₁ k₂)).symm

/-- Ring homomorphisms preserve `berthelotAngle` whenever the reduced denominator is a unit. -/
theorem map_berthelotAngle {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {p m k k' : ℕ} (hu : IsUnit (berthelotAngleDen p m k k' : R)) :
    f (berthelotAngle R p m k k') = berthelotAngle S p m k k' := by
  have hinv : f (Ring.inverse (berthelotAngleDen p m k k' : R)) =
      Ring.inverse (f (berthelotAngleDen p m k k' : R)) := by
    simpa using (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (hu.map f)).mpr
      (by rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one])
  simp [berthelotAngle, hinv]

/-- Exact product identity `{k \choose k'}_m * ⟨k \choose k'⟩_m = C(k, k')` in any commutative
semiring `R` where the reduced denominator is a unit. -/
theorem berthelotBrace_mul_berthelotAngle {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (m k k' : ℕ) (hu : IsUnit (berthelotAngleDen p m k k' : R)) :
    (berthelotBrace p m k k' : R) * berthelotAngle R p m k k' = (k.choose k' : R) := by
  calc
    (berthelotBrace p m k k' : R) * berthelotAngle R p m k k'
      = ((berthelotBrace p m k k' * berthelotAngleNum p m k k' : ℕ) : R) *
          Ring.inverse (berthelotAngleDen p m k k' : R) := by simp [berthelotAngle, mul_assoc]
    _ = (k.choose k' : R) *
          ((berthelotAngleDen p m k k' : R) * Ring.inverse (berthelotAngleDen p m k k' : R)) := by
        rw [Prime.berthelotBrace_mul_berthelotAngleNum hp]; push_cast; ring
    _ = (k.choose k' : R) := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- In `ℚ`, `berthelotAngle ℚ p m k k'` equals `(k.choose k' : ℚ) / (berthelotBrace p m k k' : ℚ)`
for every prime `p`. -/
theorem berthelotAngle_rat_eq {p : ℕ} (hp : p.Prime) (m k k' : ℕ) :
    berthelotAngle ℚ p m k k' = (k.choose k' : ℚ) / (berthelotBrace p m k k' : ℚ) := by
  by_cases h : k' ≤ k
  · have hb : (berthelotBrace p m k k' : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (berthelotBrace_ne_zero p m h)
    have hden : IsUnit (berthelotAngleDen p m k k' : ℚ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (berthelotAngleDen_pos p m k k').ne')
    rw [eq_div_iff hb, mul_comm, berthelotBrace_mul_berthelotAngle hp m k k' hden]
  · rw [berthelotAngle_of_lt ℚ p m (lt_of_not_ge h), Nat.choose_eq_zero_of_lt (lt_of_not_ge h),
      Nat.cast_zero, zero_div]

/-- At level `m = 0`, `berthelotAngle R p 0 k k' = 1` for `k' ≤ k` whenever natural numbers coprime
to `p` are units in `R`. -/
theorem berthelotAngle_zero_level {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : R)) {k k' : ℕ} (h : k' ≤ k) :
    berthelotAngle R p 0 k k' = 1 := by
  have hnum : berthelotAngleNum p 0 k k' = berthelotAngleDen p 0 k k' := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := multiplicity p (k.choose k')) hp.pos) ?_
    have h1 := Prime.pow_multiplicity_mul_berthelotAngleNum hp 0 k k'
    have h2 := pow_multiplicity_mul_berthelotAngleDen p 0 h
    simp only [berthelotBrace_zero_level] at h1 h2; exact h1.trans h2.symm
  rw [berthelotAngle, hnum]
  exact Ring.mul_inverse_cancel _ (hunit _ (Prime.not_dvd_berthelotAngleDen hp 0 k k'))

/-- When `k' ≤ k` and `p ^ m ∣ k'`, `berthelotAngle R p m k k'` is a unit whenever integers coprime
to `p` are units in `R`. -/
theorem isUnit_berthelotAngle_of_dvd {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : R)) {m k k' : ℕ} (h : k' ≤ k) (hdvd : p ^ m ∣ k') :
    IsUnit (berthelotAngle R p m k k') :=
  (hunit _ (Prime.not_dvd_berthelotAngleNum_of_dvd hp h hdvd)).mul
    (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _
      (hunit _ (Prime.not_dvd_berthelotAngleDen hp m k k'))))

/-- Cocycle (associativity) identity for `berthelotAngle` in any commutative semiring `R` where
natural numbers coprime to `p` are units. -/
theorem berthelotAngle_mul_cocycle {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : R)) (m k₁ k₂ k₃ : ℕ) :
    berthelotAngle R p m (k₁ + k₂ + k₃) (k₁ + k₂) * berthelotAngle R p m (k₁ + k₂) k₁ =
      berthelotAngle R p m (k₁ + k₂ + k₃) k₁ * berthelotAngle R p m (k₂ + k₃) k₂ := by
  let b₁ := berthelotBrace p m (k₁ + k₂ + k₃) (k₁ + k₂)
  let b₂ := berthelotBrace p m (k₁ + k₂) k₁
  let b₃ := berthelotBrace p m (k₁ + k₂ + k₃) k₁
  let b₄ := berthelotBrace p m (k₂ + k₃) k₂
  let d₁ := berthelotAngleDen p m (k₁ + k₂ + k₃) (k₁ + k₂)
  let d₂ := berthelotAngleDen p m (k₁ + k₂) k₁
  let d₃ := berthelotAngleDen p m (k₁ + k₂ + k₃) k₁
  let d₄ := berthelotAngleDen p m (k₂ + k₃) k₂
  have hcoc_nat : berthelotAngleNum p m (k₁ + k₂ + k₃) (k₁ + k₂) *
        berthelotAngleNum p m (k₁ + k₂) k₁ * (d₃ * d₄) =
      berthelotAngleNum p m (k₁ + k₂ + k₃) k₁ * berthelotAngleNum p m (k₂ + k₃) k₂ *
        (d₁ * d₂) := by
    have hbpos : 0 < b₁ * b₂ * b₃ * b₄ :=
      mul_pos (mul_pos (mul_pos (berthelotBrace_pos p m (Nat.le_add_right _ _))
        (berthelotBrace_pos p m (Nat.le_add_right _ _))) (berthelotBrace_pos p m (by omega)))
        (berthelotBrace_pos p m (Nat.le_add_right _ _))
    refine Nat.eq_of_mul_eq_mul_left hbpos ?_
    have hc : (k₁ + k₂ + k₃).choose (k₁ + k₂) * (k₁ + k₂).choose k₁ =
        (k₁ + k₂ + k₃).choose k₁ * (k₂ + k₃).choose k₂ := by
      simpa using berthelotBrace_mul_cocycle 1 0 k₁ k₂ k₃
    have hb : b₁ * b₂ = b₃ * b₄ := berthelotBrace_mul_cocycle p m k₁ k₂ k₃
    have h1 := Prime.berthelotBrace_mul_berthelotAngleNum hp m (k₁ + k₂ + k₃) (k₁ + k₂)
    have h2 := Prime.berthelotBrace_mul_berthelotAngleNum hp m (k₁ + k₂) k₁
    have h3 := Prime.berthelotBrace_mul_berthelotAngleNum hp m (k₁ + k₂ + k₃) k₁
    have h4 := Prime.berthelotBrace_mul_berthelotAngleNum hp m (k₂ + k₃) k₂
    calc
      b₁ * b₂ * b₃ * b₄ * _
        = (b₁ * berthelotAngleNum p m (k₁ + k₂ + k₃) (k₁ + k₂)) *
            (b₂ * berthelotAngleNum p m (k₁ + k₂) k₁) * (b₃ * b₄) * (d₃ * d₄) := by ring
      _ = ((k₁ + k₂ + k₃).choose (k₁ + k₂) * (k₁ + k₂).choose k₁) * (b₃ * b₄) *
            (d₁ * d₂ * d₃ * d₄) := by rw [h1, h2]; ring
      _ = (b₁ * b₂) * ((k₁ + k₂ + k₃).choose k₁ * d₃) * ((k₂ + k₃).choose k₂ * d₄) *
            (d₁ * d₂) := by rw [hc, hb]; ring
      _ = _ := by rw [← h3, ← h4]; ring
  have hu₁ : IsUnit (d₁ : R) := hunit d₁ (Prime.not_dvd_berthelotAngleDen hp _ _ _)
  have hu₂ : IsUnit (d₂ : R) := hunit d₂ (Prime.not_dvd_berthelotAngleDen hp _ _ _)
  have hu₃ : IsUnit (d₃ : R) := hunit d₃ (Prime.not_dvd_berthelotAngleDen hp _ _ _)
  have hu₄ : IsUnit (d₄ : R) := hunit d₄ (Prime.not_dvd_berthelotAngleDen hp _ _ _)
  have hnat := congrArg (Nat.cast (R := R)) hcoc_nat
  push_cast at hnat
  calc
    berthelotAngle R p m (k₁ + k₂ + k₃) (k₁ + k₂) * berthelotAngle R p m (k₁ + k₂) k₁
      = ((berthelotAngleNum p m (k₁ + k₂ + k₃) (k₁ + k₂) : R) *
          (berthelotAngleNum p m (k₁ + k₂) k₁ : R) * ((d₃ : R) * (d₄ : R))) *
          (Ring.inverse (d₁ : R) * Ring.inverse (d₂ : R) *
            Ring.inverse (d₃ : R) * Ring.inverse (d₄ : R)) := by
        simp only [berthelotAngle, d₁, d₂]
        calc
          _ = (berthelotAngleNum p m (k₁ + k₂ + k₃) (k₁ + k₂) : R) *
                (berthelotAngleNum p m (k₁ + k₂) k₁ : R) * ((d₃ : R) * Ring.inverse (d₃ : R)) *
                ((d₄ : R) * Ring.inverse (d₄ : R)) *
                (Ring.inverse (d₁ : R) * Ring.inverse (d₂ : R)) := by
              rw [Ring.mul_inverse_cancel _ hu₃, Ring.mul_inverse_cancel _ hu₄]; ring
          _ = _ := by ring
    _ = ((berthelotAngleNum p m (k₁ + k₂ + k₃) k₁ : R) *
          (berthelotAngleNum p m (k₂ + k₃) k₂ : R) * ((d₁ : R) * (d₂ : R))) *
          (Ring.inverse (d₁ : R) * Ring.inverse (d₂ : R) *
            Ring.inverse (d₃ : R) * Ring.inverse (d₄ : R)) := by rw [hnat]
    _ = berthelotAngle R p m (k₁ + k₂ + k₃) k₁ * berthelotAngle R p m (k₂ + k₃) k₂ := by
        simp only [berthelotAngle, d₃, d₄]
        calc
          _ = (berthelotAngleNum p m (k₁ + k₂ + k₃) k₁ : R) *
                (berthelotAngleNum p m (k₂ + k₃) k₂ : R) * ((d₁ : R) * Ring.inverse (d₁ : R)) *
                ((d₂ : R) * Ring.inverse (d₂ : R)) *
                (Ring.inverse (d₃ : R) * Ring.inverse (d₄ : R)) := by ring
          _ = _ := by rw [Ring.mul_inverse_cancel _ hu₁, Ring.mul_inverse_cancel _ hu₂]; ring

end BerthelotAngle

section MultiIndex

variable {ι : Type*} [Fintype ι]

/-- Multi-index level-`m` quotient factorial `∏ i, (q_{k i})!`. -/
def levelMMultiFactorial (p m : ℕ) (k : ι → ℕ) : ℕ := ∏ i, (levelMQuot p m (k i))!

/-- Multi-index binomial coefficient `∏ i, (k i).choose (k' i)`. -/
def multiChoose (k k' : ι → ℕ) : ℕ := ∏ i, (k i).choose (k' i)

/-- Multi-index Berthelot brace coefficient `∏ i, berthelotBrace p m (k i) (k' i)`. -/
def berthelotMultiBrace (p m : ℕ) (k k' : ι → ℕ) : ℕ := ∏ i, berthelotBrace p m (k i) (k' i)

/-- Multi-index Berthelot angle coefficient `∏ i, berthelotAngle R p m (k i) (k' i)`. -/
noncomputable def berthelotMultiAngle (R : Type*) [CommSemiring R] (p m : ℕ)
    (k k' : ι → ℕ) : R := ∏ i, berthelotAngle R p m (k i) (k' i)

theorem levelMMultiFactorial_def (p m : ℕ) (k : ι → ℕ) :
    levelMMultiFactorial p m k = ∏ i, (levelMQuot p m (k i))! := by rfl

theorem multiChoose_def (k k' : ι → ℕ) : multiChoose k k' = ∏ i, (k i).choose (k' i) := by rfl

theorem berthelotMultiBrace_def (p m : ℕ) (k k' : ι → ℕ) :
    berthelotMultiBrace p m k k' = ∏ i, berthelotBrace p m (k i) (k' i) := by rfl

theorem berthelotMultiAngle_def (R : Type*) [CommSemiring R] (p m : ℕ) (k k' : ι → ℕ) :
    berthelotMultiAngle R p m k k' = ∏ i, berthelotAngle R p m (k i) (k' i) := by rfl

theorem berthelotMultiBrace_mul_levelMMultiFactorial (p m : ℕ) {k k' : ι → ℕ} (h : k' ≤ k) :
    berthelotMultiBrace p m k k' *
        (levelMMultiFactorial p m k' * levelMMultiFactorial p m (k - k')) =
      levelMMultiFactorial p m k := by
  simp only [berthelotMultiBrace, levelMMultiFactorial, ← Finset.prod_mul_distrib, Pi.sub_apply]
  exact Finset.prod_congr rfl fun i _ ↦ berthelotBrace_mul_factorial p m (h i)

@[simp, grind =]
theorem berthelotMultiBrace_zero_right (p m : ℕ) (k : ι → ℕ) :
    berthelotMultiBrace p m k 0 = 1 := by simp [berthelotMultiBrace]

@[simp, grind =]
theorem berthelotMultiBrace_self (p m : ℕ) (k : ι → ℕ) :
    berthelotMultiBrace p m k k = 1 := by simp [berthelotMultiBrace]

@[simp, grind =]
theorem berthelotMultiBrace_zero_level (p : ℕ) (k k' : ι → ℕ) :
    berthelotMultiBrace p 0 k k' = multiChoose k k' := by simp [berthelotMultiBrace, multiChoose]

theorem berthelotMultiBrace_add_symm (p m : ℕ) (k₁ k₂ : ι → ℕ) :
    berthelotMultiBrace p m (k₁ + k₂) k₁ = berthelotMultiBrace p m (k₁ + k₂) k₂ := by
  simp only [berthelotMultiBrace, Pi.add_apply]
  exact Finset.prod_congr rfl fun i _ ↦ berthelotBrace_add_symm p m (k₁ i) (k₂ i)

@[simp, grind =]
theorem berthelotMultiAngle_zero_right (R : Type*) [CommSemiring R] (p m : ℕ) (k : ι → ℕ) :
    berthelotMultiAngle R p m k 0 = 1 := by simp [berthelotMultiAngle]

@[simp, grind =]
theorem berthelotMultiAngle_self (R : Type*) [CommSemiring R] (p m : ℕ) (k : ι → ℕ) :
    berthelotMultiAngle R p m k k = 1 := by simp [berthelotMultiAngle]

theorem berthelotMultiAngle_add_symm (R : Type*) [CommSemiring R] (p m : ℕ) (k₁ k₂ : ι → ℕ) :
    berthelotMultiAngle R p m (k₁ + k₂) k₁ = berthelotMultiAngle R p m (k₁ + k₂) k₂ := by
  simp only [berthelotMultiAngle, Pi.add_apply]
  exact Finset.prod_congr rfl fun i _ ↦ berthelotAngle_add_symm R p m (k₁ i) (k₂ i)

theorem berthelotMultiAngle_zero_level {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : R)) {k k' : ι → ℕ} (h : k' ≤ k) :
    berthelotMultiAngle R p 0 k k' = 1 :=
  Finset.prod_eq_one fun i _ ↦ berthelotAngle_zero_level hp hunit (h i)

/-- Multi-index product identity `{k \choose k'}_m * ⟨k \choose k'⟩_m = C(k, k')`. -/
theorem berthelotMultiBrace_mul_berthelotMultiAngle {R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : R)) (m : ℕ) (k k' : ι → ℕ) :
    (berthelotMultiBrace p m k k' : R) * berthelotMultiAngle R p m k k' =
      (multiChoose k k' : R) := by
  simp only [berthelotMultiBrace, berthelotMultiAngle, multiChoose, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    berthelotBrace_mul_berthelotAngle hp m (k i) (k' i)
      (hunit _ (Prime.not_dvd_berthelotAngleDen hp m (k i) (k' i)))

/-- Multi-index cocycle identity for `berthelotMultiBrace`. -/
theorem berthelotMultiBrace_mul_cocycle (p m : ℕ) (k₁ k₂ k₃ : ι → ℕ) :
    berthelotMultiBrace p m (k₁ + k₂ + k₃) (k₁ + k₂) * berthelotMultiBrace p m (k₁ + k₂) k₁ =
      berthelotMultiBrace p m (k₁ + k₂ + k₃) k₁ * berthelotMultiBrace p m (k₂ + k₃) k₂ := by
  simp only [berthelotMultiBrace, ← Finset.prod_mul_distrib, Pi.add_apply]
  exact Finset.prod_congr rfl fun i _ ↦ berthelotBrace_mul_cocycle p m (k₁ i) (k₂ i) (k₃ i)

/-- Multi-index cocycle identity for `berthelotMultiAngle`. -/
theorem berthelotMultiAngle_mul_cocycle {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : R)) (m : ℕ) (k₁ k₂ k₃ : ι → ℕ) :
    berthelotMultiAngle R p m (k₁ + k₂ + k₃) (k₁ + k₂) * berthelotMultiAngle R p m (k₁ + k₂) k₁ =
      berthelotMultiAngle R p m (k₁ + k₂ + k₃) k₁ * berthelotMultiAngle R p m (k₂ + k₃) k₂ := by
  simp only [berthelotMultiAngle, ← Finset.prod_mul_distrib, Pi.add_apply]
  exact Finset.prod_congr rfl fun i _ ↦ berthelotAngle_mul_cocycle hp hunit m (k₁ i) (k₂ i) (k₃ i)

end MultiIndex

end Nat

/-! ### 2. Berthelot's Frobenius Power Ideal `I^{(p^m)}` -/

namespace Ideal

open _root_.Ideal

variable {A : Type*} [CommSemiring A]

/-- Berthelot's `p ^ m`-th Frobenius power ideal `I^{(p^m)}`, generated by `{x ^ (p ^ m) | x ∈ I}`.
-/
def frobeniusPow (p m : ℕ) (I : Ideal A) : Ideal A :=
  Ideal.span ((· ^ (p ^ m)) '' (I : Set A))

theorem frobeniusPow_def (p m : ℕ) (I : Ideal A) :
    Ideal.frobeniusPow p m I = Ideal.span ((· ^ (p ^ m)) '' (I : Set A)) := by rfl

theorem pow_mem_frobeniusPow {p m : ℕ} {I : Ideal A} {x : A} (hx : x ∈ I) :
    x ^ (p ^ m) ∈ Ideal.frobeniusPow p m I := Ideal.subset_span ⟨x, hx, rfl⟩

theorem frobeniusPow_le_iff {p m : ℕ} {I J : Ideal A} :
    Ideal.frobeniusPow p m I ≤ J ↔ ∀ x ∈ I, x ^ (p ^ m) ∈ J := by
  rw [frobeniusPow_def, Ideal.span_le]
  exact ⟨fun h x hx ↦ h ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

@[simp, grind =]
theorem frobeniusPow_zero_level (p : ℕ) (I : Ideal A) : Ideal.frobeniusPow p 0 I = I := by
  refine le_antisymm ?_ fun x hx ↦ by simpa using pow_mem_frobeniusPow (p := p) (m := 0) hx
  rw [frobeniusPow_le_iff]; intro x hx; simpa using hx

/-- The Frobenius power ideal `I^{(p^m)}` is contained in the ordinary power `I ^ (p ^ m)`. -/
theorem frobeniusPow_le_pow (p m : ℕ) (I : Ideal A) :
    Ideal.frobeniusPow p m I ≤ I ^ (p ^ m) :=
  frobeniusPow_le_iff.mpr fun _ hx ↦ Ideal.pow_mem_pow hx (p ^ m)

/-- The Frobenius power of the zero ideal is `⊥` whenever `p ^ m ≠ 0`. -/
@[grind =]
theorem frobeniusPow_bot {p m : ℕ} (hpm : p ^ m ≠ 0) :
    Ideal.frobeniusPow p m (⊥ : Ideal A) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [frobeniusPow_le_iff]; intro x hx
  rw [Ideal.mem_bot.mp hx, zero_pow hpm]; exact Ideal.zero_mem _

/-- Characterization of Berthelot's level-`m` inclusion `I^{(p^m)} + p I ≤ J`. -/
theorem frobeniusPow_sup_mul_le_iff {p m : ℕ} {I J : Ideal A} :
    Ideal.frobeniusPow p m I ⊔ Ideal.span {(p : A)} * I ≤ J ↔
      (∀ x ∈ I, x ^ (p ^ m) ∈ J) ∧ (∀ x ∈ I, (p : A) * x ∈ J) := by
  rw [sup_le_iff, frobeniusPow_le_iff, Ideal.mul_le]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ h (p : A) (Ideal.mem_span_singleton_self _) x hx,
    fun h r hr x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
  simpa [mul_assoc, mul_left_comm] using J.mul_mem_left a (h x hx)

end Ideal

/-! ### 3. Level-`m` Divided Power Structures, Partial Divided Powers, and Morphisms -/

namespace DividedPowers

open _root_.DividedPowers
open scoped _root_.Nat

section LevelM

variable {A : Type*} [CommSemiring A]

/-- Berthelot's level-`m` divided power structure `(I, J, γ)` on an ideal `I` of a commutative
semiring `A` at base `p` and level `m`: a sub-ideal `pdIdeal ≤ I` carrying an ordinary divided
power structure `dpowJ` and satisfying `I^{(p^m)} + p I ≤ pdIdeal`. -/
structure LevelM (p m : ℕ) (I : Ideal A) where
  /-- The sub-ideal `J ≤ I` carrying a divided power structure. -/
  pdIdeal : Ideal A
  /-- The divided power structure `γ` on `pdIdeal`. -/
  dpowJ : DividedPowers pdIdeal
  /-- Inclusion `pdIdeal ≤ I`. -/
  pdIdeal_le : pdIdeal ≤ I
  /-- Berthelot's level-`m` condition `I^{(p^m)} + p I ≤ pdIdeal`. -/
  frobeniusPow_sup_le : Ideal.frobeniusPow p m I ⊔ Ideal.span {(p : A)} * I ≤ pdIdeal

namespace LevelM

variable {p m : ℕ} {I : Ideal A}

theorem pow_mem_pdIdeal (h : LevelM p m I) {x : A} (hx : x ∈ I) : x ^ (p ^ m) ∈ h.pdIdeal :=
  (Ideal.frobeniusPow_sup_mul_le_iff.mp h.frobeniusPow_sup_le).1 x hx

theorem prime_mul_mem_pdIdeal (h : LevelM p m I) {x : A} (hx : x ∈ I) :
    (p : A) * x ∈ h.pdIdeal :=
  (Ideal.frobeniusPow_sup_mul_le_iff.mp h.frobeniusPow_sup_le).2 x hx

@[simp, grind =]
theorem pdIdeal_eq_of_zero_level (h : LevelM p 0 I) : h.pdIdeal = I :=
  le_antisymm h.pdIdeal_le fun x hx ↦ by
    simpa using (Ideal.frobeniusPow_sup_mul_le_iff.mp h.frobeniusPow_sup_le).1 x hx

/-- Any ordinary divided power structure `hI : DividedPowers I` induces a level-`m` divided power
structure on `I` with `pdIdeal = I` whenever `p ^ m ≠ 0`. -/
def ofDividedPowers (hI : DividedPowers I) (hpm : p ^ m ≠ 0) : LevelM p m I where
  pdIdeal := I
  dpowJ := hI
  pdIdeal_le := le_rfl
  frobeniusPow_sup_le := Ideal.frobeniusPow_sup_mul_le_iff.mpr
    ⟨fun _ hx ↦ Ideal.pow_le_self hpm (Ideal.pow_mem_pow hx (p ^ m)),
     fun _ hx ↦ I.mul_mem_left (p : A) hx⟩

/-- The partial divided power operation `x^{\{k\}} = x^{r_k} \gamma_{q_k}(x^{p^m})` for `x ∈ I`,
extended by `0` outside `I`. -/
noncomputable def pdpow (h : LevelM p m I) (k : ℕ) (x : A) : A := by
  classical
  exact if x ∈ I then
    x ^ Nat.levelMRem p m k * h.dpowJ.dpow (Nat.levelMQuot p m k) (x ^ (p ^ m))
  else 0

theorem pdpow_of_mem (h : LevelM p m I) (k : ℕ) {x : A} (hx : x ∈ I) :
    h.pdpow k x = x ^ Nat.levelMRem p m k * h.dpowJ.dpow (Nat.levelMQuot p m k) (x ^ (p ^ m)) := by
  classical simp [pdpow, hx]

@[simp, grind =]
theorem pdpow_of_not_mem (h : LevelM p m I) (k : ℕ) {x : A} (hx : x ∉ I) : h.pdpow k x = 0 := by
  classical simp [pdpow, hx]

@[simp, grind =]
theorem pdpow_zero (h : LevelM p m I) {x : A} (hx : x ∈ I) : h.pdpow 0 x = 1 := by
  rw [h.pdpow_of_mem 0 hx, Nat.levelMRem_zero, Nat.levelMQuot_zero, pow_zero, one_mul,
    h.dpowJ.dpow_zero (h.pow_mem_pdIdeal hx)]

/-- For `k < p ^ m` and `x ∈ I`, `h.pdpow k x = x ^ k`. -/
theorem pdpow_eq_pow_of_lt (h : LevelM p m I) {k : ℕ} (hk : k < p ^ m) {x : A} (hx : x ∈ I) :
    h.pdpow k x = x ^ k := by
  rw [h.pdpow_of_mem k hx, Nat.levelMRem_eq_of_lt hk, Nat.levelMQuot_eq_zero_of_lt hk,
    h.dpowJ.dpow_zero (h.pow_mem_pdIdeal hx), mul_one]

@[simp, grind =]
theorem pdpow_one (h : LevelM p m I) {x : A} (hx : x ∈ I) : h.pdpow 1 x = x := by
  rcases lt_trichotomy (p ^ m) 1 with hlt | heq | hgt
  · have hpm0 : p ^ m = 0 := Nat.lt_one_iff.mp hlt
    rw [h.pdpow_of_mem 1 hx, Nat.levelMRem_def, Nat.levelMQuot_def, hpm0, Nat.mod_zero,
      Nat.div_zero, pow_one, h.dpowJ.dpow_zero (hpm0 ▸ h.pow_mem_pdIdeal hx), mul_one]
  · rw [h.pdpow_of_mem 1 hx, Nat.levelMRem_def, Nat.levelMQuot_def, heq, Nat.mod_one,
      Nat.div_one, pow_zero, one_mul, pow_one,
      h.dpowJ.dpow_one (by simpa [heq] using h.pow_mem_pdIdeal hx)]
  · simpa using h.pdpow_eq_pow_of_lt hgt hx

/-- Every positive partial divided power `h.pdpow k x` (`k ≠ 0`, `x ∈ I`) lies in `I`. -/
theorem pdpow_mem (h : LevelM p m I) {k : ℕ} (hk : k ≠ 0) {x : A} (hx : x ∈ I) :
    h.pdpow k x ∈ I := by
  rw [h.pdpow_of_mem k hx]
  by_cases hr : Nat.levelMRem p m k = 0
  · have hq : Nat.levelMQuot p m k ≠ 0 := fun hq0 ↦ by
      have hdiv := Nat.pow_mul_levelMQuot_add_levelMRem p m k
      rw [hq0, hr, mul_zero, add_zero] at hdiv; exact hk hdiv.symm
    rw [hr, pow_zero, one_mul]
    exact h.pdIdeal_le (h.dpowJ.dpow_mem hq (h.pow_mem_pdIdeal hx))
  · exact I.mul_mem_right _ (Ideal.pow_le_self hr (Ideal.pow_mem_pow hx _))

theorem pdpow_eval_zero (h : LevelM p m I) {k : ℕ} (hk : k ≠ 0) : h.pdpow k 0 = 0 := by
  rw [h.pdpow_of_mem k I.zero_mem]
  by_cases hr : Nat.levelMRem p m k = 0
  · have hdiv := Nat.pow_mul_levelMQuot_add_levelMRem p m k
    rw [hr, add_zero] at hdiv
    have hq : Nat.levelMQuot p m k ≠ 0 := fun hq0 ↦ hk (by simpa [hq0] using hdiv.symm)
    have hpm : p ^ m ≠ 0 := fun hpm0 ↦ hk (by simpa [hpm0] using hdiv.symm)
    rw [zero_pow hpm, h.dpowJ.dpow_eval_zero hq, mul_zero]
  · rw [zero_pow hr, zero_mul]

/-- Scalar homogeneity of partial divided powers: `(a * x)^{\{k\}} = a ^ k * x^{\{k\}}` for
`x ∈ I`. -/
theorem pdpow_mul_left (h : LevelM p m I) (k : ℕ) (a : A) {x : A} (hx : x ∈ I) :
    h.pdpow k (a * x) = a ^ k * h.pdpow k x := by
  rw [h.pdpow_of_mem k (I.mul_mem_left a hx), h.pdpow_of_mem k hx, mul_pow, mul_pow,
    h.dpowJ.dpow_mul (h.pow_mem_pdIdeal hx)]
  calc
    _ = a ^ (p ^ m * Nat.levelMQuot p m k + Nat.levelMRem p m k) *
          (x ^ Nat.levelMRem p m k * h.dpowJ.dpow (Nat.levelMQuot p m k) (x ^ (p ^ m))) := by
        rw [← pow_mul, pow_add]; ring
    _ = _ := by rw [Nat.pow_mul_levelMQuot_add_levelMRem]

/-- `SMul` form of `LevelM.pdpow_mul_left`: `(a • x)^{\{k\}} = a ^ k • x^{\{k\}}` for `x ∈ I`. -/
theorem pdpow_smul (h : LevelM p m I) (k : ℕ) (a : A) {x : A} (hx : x ∈ I) :
    h.pdpow k (a • x) = a ^ k • h.pdpow k x := by
  simpa only [smul_eq_mul] using h.pdpow_mul_left k a hx

@[simp, grind =]
theorem pdpow_zero_level (h : LevelM p 0 I) (k : ℕ) (x : A) :
    h.pdpow k x = h.dpowJ.dpow k x := by
  by_cases hx : x ∈ I
  · rw [h.pdpow_of_mem k hx, Nat.levelMRem_zero_level, Nat.levelMQuot_zero_level,
      pow_zero, one_mul, pow_zero, pow_one]
  · rw [h.pdpow_of_not_mem k hx, h.dpowJ.dpow_null (h.pdIdeal_eq_of_zero_level.symm ▸ hx)]

/-- Fundamental factorial identity `q_k! * x^{\{k\}} = x ^ k` for `x ∈ I`. -/
theorem factorial_mul_pdpow (h : LevelM p m I) (k : ℕ) {x : A} (hx : x ∈ I) :
    ((Nat.levelMQuot p m k)! : A) * h.pdpow k x = x ^ k := by
  rw [h.pdpow_of_mem k hx]
  calc
    _ = x ^ Nat.levelMRem p m k *
          (((Nat.levelMQuot p m k)! : A) *
            h.dpowJ.dpow (Nat.levelMQuot p m k) (x ^ (p ^ m))) := by ring
    _ = x ^ Nat.levelMRem p m k * (x ^ (p ^ m)) ^ Nat.levelMQuot p m k := by
        rw [h.dpowJ.factorial_mul_dpow_eq_pow (h.pow_mem_pdIdeal hx)]
    _ = x ^ (p ^ m * Nat.levelMQuot p m k + Nat.levelMRem p m k) := by
        rw [← pow_mul, ← pow_add, add_comm]
    _ = x ^ k := by rw [Nat.pow_mul_levelMQuot_add_levelMRem]

/-- Unconditional multiplication law for partial divided powers over any commutative semiring:
`x^{\{k\}} * x^{\{k'\}} = {k + k' \choose k}_m * x^{\{k + k'\}}` for `0 < p` and `x ∈ I`. -/
theorem pdpow_mul (h : LevelM p m I) (hp : 0 < p) (k k' : ℕ) {x : A} (hx : x ∈ I) :
    h.pdpow k x * h.pdpow k' x =
      (Nat.berthelotBrace p m (k + k') k : A) * h.pdpow (k + k') x := by
  have hxJ : x ^ (p ^ m) ∈ h.pdIdeal := h.pow_mem_pdIdeal hx
  let q := Nat.levelMQuot p m k
  let q' := Nat.levelMQuot p m k'
  let r := Nat.levelMRem p m k
  let r' := Nat.levelMRem p m k'
  have hprod : h.pdpow k x * h.pdpow k' x =
      x ^ (r + r') * (((q + q').choose q : A) * h.dpowJ.dpow (q + q') (x ^ (p ^ m))) := by
    rw [h.pdpow_of_mem k hx, h.pdpow_of_mem k' hx]
    calc
      _ = (x ^ r * x ^ r') * (h.dpowJ.dpow q (x ^ (p ^ m)) * h.dpowJ.dpow q' (x ^ (p ^ m))) := by
          ring
      _ = _ := by rw [← pow_add, h.dpowJ.mul_dpow hxJ]
  rcases lt_or_ge (r + r') (p ^ m) with hlt | hle
  · rw [hprod, Nat.berthelotBrace_add_of_lt hp hlt, h.pdpow_of_mem (k + k') hx,
      Nat.levelMQuot_add_of_lt hp hlt, Nat.levelMRem_add_of_lt hp hlt]; ring
  · have hdp1 : x ^ (p ^ m) * h.dpowJ.dpow (q + q') (x ^ (p ^ m)) =
        ((q + q' + 1 : ℕ) : A) * h.dpowJ.dpow (q + q' + 1) (x ^ (p ^ m)) := by
      calc
        x ^ (p ^ m) * h.dpowJ.dpow (q + q') (x ^ (p ^ m))
          = h.dpowJ.dpow 1 (x ^ (p ^ m)) * h.dpowJ.dpow (q + q') (x ^ (p ^ m)) := by
            rw [h.dpowJ.dpow_one hxJ]
        _ = _ := by rw [h.dpowJ.mul_dpow hxJ, add_comm 1 (q + q'), Nat.choose_one_right]
    rw [hprod, Nat.levelMRem_add_of_le hp hle, pow_add, Nat.berthelotBrace_add_of_le hp hle,
      h.pdpow_of_mem (k + k') hx, Nat.levelMQuot_add_of_le hp hle]
    calc
      _ = x ^ Nat.levelMRem p m (k + k') * ((q + q').choose q : A) *
            (x ^ (p ^ m) * h.dpowJ.dpow (q + q') (x ^ (p ^ m))) := by ring
      _ = x ^ Nat.levelMRem p m (k + k') * ((q + q').choose q : A) *
            (((q + q' + 1 : ℕ) : A) * h.dpowJ.dpow (q + q' + 1) (x ^ (p ^ m))) := by rw [hdp1]
      _ = _ := by push_cast; ring

/-- Factorial-scaled binomial addition formula for partial divided powers, holding over any
commutative semiring `A` in which natural numbers coprime to `p` are units. -/
theorem factorial_mul_pdpow_add (h : LevelM p m I) (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A)) (k : ℕ) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    ((Nat.levelMQuot p m k)! : A) * h.pdpow k (x + y) =
      ((Nat.levelMQuot p m k)! : A) *
        ∑ ij ∈ Finset.antidiagonal k,
          Nat.berthelotAngle A p m k ij.1 * (h.pdpow ij.1 x * h.pdpow ij.2 y) := by
  rw [h.factorial_mul_pdpow k (I.add_mem hx hy), add_pow,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hden : IsUnit (Nat.berthelotAngleDen p m k i : A) :=
    hunit _ (Nat.Prime.not_dvd_berthelotAngleDen hp m k i)
  have hfac : ((Nat.levelMQuot p m k)! : A) =
      (Nat.berthelotBrace p m k i : A) *
        (((Nat.levelMQuot p m i)! : A) * ((Nat.levelMQuot p m (k - i))! : A)) := by
    have h0 := congrArg (Nat.cast (R := A)) (Nat.berthelotBrace_mul_factorial p m hik).symm
    simpa only [Nat.cast_mul] using h0
  calc
    x ^ i * y ^ (k - i) * (k.choose i : A)
      = (k.choose i : A) * ((((Nat.levelMQuot p m i)! : A) * h.pdpow i x) *
          (((Nat.levelMQuot p m (k - i))! : A) * h.pdpow (k - i) y)) := by
        rw [h.factorial_mul_pdpow i hx, h.factorial_mul_pdpow (k - i) hy]; ring
    _ = ((Nat.berthelotBrace p m k i : A) * Nat.berthelotAngle A p m k i) *
          ((((Nat.levelMQuot p m i)! : A) * ((Nat.levelMQuot p m (k - i))! : A)) *
            (h.pdpow i x * h.pdpow (k - i) y)) := by
        rw [Nat.berthelotBrace_mul_berthelotAngle hp m k i hden]; ring
    _ = ((Nat.levelMQuot p m k)! : A) *
          (Nat.berthelotAngle A p m k i * (h.pdpow i x * h.pdpow (k - i) y)) := by rw [hfac]; ring

/-- Addition law for partial divided powers in an `ℕ`-torsion-free commutative semiring `A` in
which natural numbers coprime to `p` are units:
`(x + y)^{\{k\}} = ∑_{i + j = k} ⟨k \choose i⟩_m x^{\{i\}} y^{\{j\}}`. -/
theorem pdpow_add [IsAddTorsionFree A] (h : LevelM p m I) (hp : p.Prime)
    (hunit : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A)) (k : ℕ) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    h.pdpow k (x + y) =
      ∑ ij ∈ Finset.antidiagonal k,
        Nat.berthelotAngle A p m k ij.1 * (h.pdpow ij.1 x * h.pdpow ij.2 y) := by
  refine IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
    (Nat.factorial_ne_zero (Nat.levelMQuot p m k)) (AddCommute.all _ _) ?_
  simpa only [nsmul_eq_mul] using h.factorial_mul_pdpow_add hp hunit k hx hy

/-- A ring homomorphism `f : A →+* B` is a morphism of level-`m` divided power ideals from
`(I, J, γ)` to `(K, L, δ)` if `f(I) ⊆ K` and `f` is a divided power morphism from `(J, γ)` to
`(L, δ)`. -/
structure IsMorphism {B : Type*} [CommSemiring B] {K : Ideal B}
    (hI : LevelM p m I) (hK : LevelM p m K) (f : A →+* B) : Prop where
  /-- The ideal `I` maps into `K`. -/
  ideal_comp : I.map f ≤ K
  /-- The underlying divided power structures on `pdIdeal` are preserved. -/
  dpowJ_morphism : IsDPMorphism hI.dpowJ hK.dpowJ f

@[simp, grind =]
theorem isMorphism_iff {B : Type*} [CommSemiring B] {K : Ideal B}
    (hI : LevelM p m I) (hK : LevelM p m K) (f : A →+* B) :
    IsMorphism hI hK f ↔ I.map f ≤ K ∧ IsDPMorphism hI.dpowJ hK.dpowJ f :=
  ⟨fun h ↦ ⟨h.ideal_comp, h.dpowJ_morphism⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem IsMorphism.id (hI : LevelM p m I) : IsMorphism hI hI (RingHom.id A) where
  ideal_comp := by simp
  dpowJ_morphism := ⟨by simp, fun _ _ ↦ rfl⟩

theorem IsMorphism.comp {B C : Type*} [CommSemiring B] [CommSemiring C] {K : Ideal B} {L : Ideal C}
    {hI : LevelM p m I} {hK : LevelM p m K} {hL : LevelM p m L} {f : A →+* B} {g : B →+* C}
    (hg : IsMorphism hK hL g) (hf : IsMorphism hI hK f) :
    IsMorphism hI hL (g.comp f) where
  ideal_comp := le_trans (Ideal.map_map f g ▸ Ideal.map_mono hf.ideal_comp) hg.ideal_comp
  dpowJ_morphism := IsDPMorphism.comp hL.dpowJ hg.dpowJ_morphism hf.dpowJ_morphism

/-- Every level-`m` divided power morphism commutes with partial divided powers on `I`. -/
theorem IsMorphism.map_pdpow {B : Type*} [CommSemiring B] {K : Ideal B}
    {hI : LevelM p m I} {hK : LevelM p m K} {f : A →+* B} (hf : IsMorphism hI hK f)
    (k : ℕ) {x : A} (hx : x ∈ I) :
    f (hI.pdpow k x) = hK.pdpow k (f x) := by
  have hfx : f x ∈ K := hf.ideal_comp (Ideal.mem_map_of_mem f hx)
  rw [hI.pdpow_of_mem k hx, hK.pdpow_of_mem k hfx, map_mul, map_pow,
    hf.dpowJ_morphism.map_dpow (hI.pow_mem_pdIdeal hx), map_pow]

end LevelM

end LevelM

end DividedPowers

/-! ### 4. Ramified Valuation Criterion and Canonical Constructions -/

namespace Nat

open _root_.Nat
open scoped _root_.Nat

/-- Legendre's upper bound `(p - 1) * v_p(n!) ≤ n - 1` for every prime `p` and `n ≠ 0`. -/
theorem Prime.sub_one_mul_multiplicity_factorial_le {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (p - 1) * multiplicity p n ! ≤ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact Nat.le_sub_one_of_lt (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn)

/-- Arithmetic valuation criterion for divided powers on uniformizer powers: for a prime `p` and
`e, k : ℕ`, `e * v_p(n!) ≤ k * (n - 1)` holds for all `n ≥ 1` if and only if `e ≤ k * (p - 1)`. -/
theorem Prime.mul_multiplicity_factorial_le_iff {p : ℕ} (hp : p.Prime) (e k : ℕ) :
    (∀ n : ℕ, 1 ≤ n → e * multiplicity p n ! ≤ k * (n - 1)) ↔ e ≤ k * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h ↦ ?_, fun he n hn ↦ ?_⟩
  · have hpv := h p hp.one_lt.le
    have hval : multiplicity p p ! = 1 := by simpa using multiplicity_factorial_mul (p := p) 1
    simpa [hval] using hpv
  · calc
      e * multiplicity p n ! ≤ k * (p - 1) * multiplicity p n ! := Nat.mul_le_mul_right _ he
      _ = k * ((p - 1) * multiplicity p n !) := by ring
      _ ≤ k * (n - 1) :=
        Nat.mul_le_mul_left k (Prime.sub_one_mul_multiplicity_factorial_le hp (by omega))

end Nat

namespace DividedPowers

open _root_.DividedPowers
open scoped _root_.Nat

section TorsionFreeDividedPowers

variable {A : Type*} [CommSemiring A] [IsAddTorsionFree A]

private lemma eq_of_natCast_mul_eq {n : ℕ} (hn : n ≠ 0) {a b : A}
    (h : (n : A) * a = (n : A) * b) : a = b :=
  IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b)
    (by simpa only [nsmul_eq_mul] using h)

/-- Uniqueness of divided power structures on any ideal `I` of an `ℕ`-torsion-free commutative
semiring `A`. -/
theorem eq_of_isAddTorsionFree {I : Ideal A} (h₁ h₂ : DividedPowers I) : h₁ = h₂ := by
  ext n x hx
  exact eq_of_natCast_mul_eq (Nat.factorial_ne_zero n)
    ((h₁.factorial_mul_dpow_eq_pow hx).trans (h₂.factorial_mul_dpow_eq_pow hx).symm)

/-- General torsion-free constructor of `DividedPowers I`: in an `ℕ`-torsion-free commutative
semiring `A`, an ideal `I` carries a divided power structure whenever for every `n : ℕ` and
`x ∈ I`, there exists `y : A` (lying in `I` when `n ≠ 0`) satisfying `(n! : A) * y = x ^ n`. -/
noncomputable def ofFactorialDvd (I : Ideal A)
    (hdiv : ∀ (n : ℕ) {x : A}, x ∈ I → ∃ y : A, (n ≠ 0 → y ∈ I) ∧ (n ! : A) * y = x ^ n) :
    DividedPowers I := by
  classical
  let dp : ℕ → A → A := fun n x ↦ if hx : x ∈ I then (hdiv n hx).choose else 0
  have hdp_spec : ∀ {n : ℕ} {x : A}, x ∈ I → (n ! : A) * dp n x = x ^ n := fun hx ↦ by
    simpa only [dp, dite_eq_left hx] using (hdiv _ hx).choose_spec.2
  have hdp_mem : ∀ {n : ℕ} {x : A}, n ≠ 0 → x ∈ I → dp n x ∈ I := fun hn hx ↦ by
    simpa only [dp, dite_eq_left hx] using (hdiv _ hx).choose_spec.1 hn
  refine
    { dpow := dp
      dpow_null := fun hx ↦ by simp [dp, hx]
      dpow_zero := fun hx ↦ by simpa using hdp_spec (n := 0) hx
      dpow_one := fun hx ↦ by simpa using hdp_spec (n := 1) hx
      dpow_mem := fun hn hx ↦ hdp_mem hn hx
      dpow_add := fun {n x y} hx hy ↦ by
        refine eq_of_natCast_mul_eq (Nat.factorial_ne_zero n) ?_
        rw [hdp_spec (I.add_mem hx hy), add_pow,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hchoose : (n ! : A) = (n.choose i : A) * (i ! : A) * ((n - i)! : A) := by
          have h0 := congrArg (Nat.cast (R := A))
            (Nat.choose_mul_factorial_mul_factorial
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
          simpa only [Nat.cast_mul] using h0
        calc
          x ^ i * y ^ (n - i) * (n.choose i : A)
            = (n.choose i : A) * ((i ! : A) * dp i x) * (((n - i)! : A) * dp (n - i) y) := by
              rw [hdp_spec hx, hdp_spec hy]; ring
          _ = (n ! : A) * (dp i x * dp (n - i) y) := by rw [hchoose]; ring
      dpow_mul := fun {n a x} hx ↦ by
        refine eq_of_natCast_mul_eq (Nat.factorial_ne_zero n) ?_
        rw [hdp_spec (I.mul_mem_left a hx), mul_pow, ← hdp_spec hx]; ring
      mul_dpow := fun {m n x} hx ↦ by
        refine eq_of_natCast_mul_eq
          (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n)) ?_
        have hchoose_nat : m ! * n ! * (m + n).choose m = (m + n)! := by
          have h := Nat.add_choose_mul_factorial_mul_factorial m n
          rw [← Nat.choose_symm_add] at h; linarith [h]
        have hchoose := congrArg (Nat.cast (R := A)) hchoose_nat
        push_cast at hchoose
        calc
          ((m ! * n ! : ℕ) : A) * (dp m x * dp n x)
            = ((m ! : A) * dp m x) * ((n ! : A) * dp n x) := by push_cast; ring
          _ = x ^ (m + n) := by rw [hdp_spec hx, hdp_spec hx, ← pow_add]
          _ = ((m + n)! : A) * dp (m + n) x := (hdp_spec hx).symm
          _ = ((m ! * n ! : ℕ) : A) * (((m + n).choose m : A) * dp (m + n) x) := by
              rw [← hchoose]; push_cast; ring
      dpow_comp := fun {m n x} hn hx ↦ by
        refine eq_of_natCast_mul_eq
          (mul_ne_zero (pow_ne_zero m (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero m)) ?_
        have hbell_nat : n ! ^ m * m ! * Nat.uniformBell m n = (m * n)! := by
          linarith [Nat.uniformBell_mul_eq m hn]
        have hbell := congrArg (Nat.cast (R := A)) hbell_nat
        push_cast at hbell
        calc
          ((n ! ^ m * m ! : ℕ) : A) * dp m (dp n x)
            = (n ! : A) ^ m * ((m ! : A) * dp m (dp n x)) := by push_cast; ring
          _ = ((n ! : A) * dp n x) ^ m := by rw [hdp_spec (hdp_mem hn hx), mul_pow]
          _ = x ^ (m * n) := by rw [hdp_spec hx, ← pow_mul, mul_comm]
          _ = ((m * n)! : A) * dp (m * n) x := (hdp_spec hx).symm
          _ = ((n ! ^ m * m ! : ℕ) : A) * ((Nat.uniformBell m n : A) * dp (m * n) x) := by
              rw [← hbell]; push_cast; ring }

end TorsionFreeDividedPowers

section RamifiedCriterion

/-- In a commutative semiring `A` where integers coprime to `p` are units and `(p : A) = u * ϖ ^ e`
with `u` a unit, every factorial `(n! : A)` factors as a unit times `ϖ ^ (e * v_p(n!))`. -/
theorem factorial_eq_unit_mul_pow_of_prime_eq_unit_mul_pow {A : Type*} [CommSemiring A]
    {p : ℕ} (hp : p.Prime) (hcoprime : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A))
    {ϖ u : A} (hu : IsUnit u) {e : ℕ} (hp_eq : (p : A) = u * ϖ ^ e) (n : ℕ) :
    ∃ w : A, IsUnit w ∧ (n ! : A) = w * ϖ ^ (e * multiplicity p n !) := by
  let a := multiplicity p n !
  let d := (n !).divMaxPow p
  have hmul : p ^ a * d = n ! := Nat.pow_multiplicity_mul_divMaxPow p n !
  refine ⟨(d : A) * u ^ a,
    (hcoprime d (Nat.not_dvd_divMaxPow hp.one_lt (Nat.factorial_ne_zero n))).mul (hu.pow a), ?_⟩
  calc
    (n ! : A) = ((p ^ a * d : ℕ) : A) := by rw [hmul]
    _ = (d : A) * (u * ϖ ^ e) ^ a := by rw [← hp_eq]; push_cast; ring
    _ = (d : A) * u ^ a * ϖ ^ (e * a) := by rw [mul_pow, ← pow_mul]; ring

/-- When `e ≤ k * (p - 1)` and `(p : A) = u * ϖ ^ e` with `u` and coprime-to-`p` naturals
invertible, every `x ∈ (ϖ ^ k)` admits `y ∈ A` (with `y ∈ (ϖ ^ k)` when `n ≠ 0`) such that
`(n! : A) * y = x ^ n`. -/
theorem exists_factorial_mul_eq_pow_of_le_mul_sub_one {A : Type*} [CommSemiring A]
    {p : ℕ} (hp : p.Prime) (hcoprime : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A))
    {ϖ u : A} (hu : IsUnit u) {e k : ℕ} (hp_eq : (p : A) = u * ϖ ^ e)
    (he : e ≤ k * (p - 1)) (n : ℕ) {x : A} (hx : x ∈ Ideal.span {ϖ ^ k}) :
    ∃ y : A, (n ≠ 0 → y ∈ Ideal.span {ϖ ^ k}) ∧ (n ! : A) * y = x ^ n := by
  rcases n with _ | m
  · exact ⟨1, fun h ↦ (h rfl).elim, by simp⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨w, hw, hfac⟩ :=
      factorial_eq_unit_mul_pow_of_prime_eq_unit_mul_pow hp hcoprime hu hp_eq (m + 1)
    have hval : e * multiplicity p (m + 1)! ≤ k * m := by
      simpa using
        (Nat.Prime.mul_multiplicity_factorial_le_iff hp e k).mpr he (m + 1) (Nat.succ_pos m)
    let r := k * m - e * multiplicity p (m + 1)!
    let y := Ring.inverse w * c ^ (m + 1) * ϖ ^ r * ϖ ^ k
    refine ⟨y, fun _ ↦ Ideal.mem_span_singleton.mpr ⟨Ring.inverse w * c ^ (m + 1) * ϖ ^ r, by
      dsimp only [y]; ring⟩, ?_⟩
    have hexp : e * multiplicity p (m + 1)! + r + k = k * (m + 1) := by
      rw [Nat.add_sub_of_le hval]; ring
    calc
      ((m + 1)! : A) * y
        = (w * Ring.inverse w) * c ^ (m + 1) *
            (ϖ ^ (e * multiplicity p (m + 1)!) * ϖ ^ r * ϖ ^ k) := by
          rw [hfac]; dsimp only [y]; ring
      _ = c ^ (m + 1) * ϖ ^ (k * (m + 1)) := by
          rw [Ring.mul_inverse_cancel w hw, one_mul, ← pow_add, ← pow_add, hexp]
      _ = (ϖ ^ k * c) ^ (m + 1) := by rw [mul_pow, ← pow_mul]; ring

/-- Divisibility consequence: `(n! : A) ∣ (ϖ ^ k) ^ n` whenever `e ≤ k * (p - 1)`. -/
theorem factorial_dvd_pow_of_le_mul_sub_one {A : Type*} [CommSemiring A]
    {p : ℕ} (hp : p.Prime) (hcoprime : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A))
    {ϖ u : A} (hu : IsUnit u) {e k : ℕ} (hp_eq : (p : A) = u * ϖ ^ e)
    (he : e ≤ k * (p - 1)) (n : ℕ) :
    (n ! : A) ∣ (ϖ ^ k) ^ n := by
  obtain ⟨y, -, hy⟩ := exists_factorial_mul_eq_pow_of_le_mul_sub_one hp hcoprime hu hp_eq he n
    (Ideal.mem_span_singleton_self (ϖ ^ k))
  exact ⟨y, hy.symm⟩

/-- Canonical divided power structure on `Ideal.span {ϖ ^ k}` in an `ℕ`-torsion-free commutative
semiring `A` where integers coprime to `p` are units, `(p : A) = u * ϖ ^ e` (`u` a unit), and
`e ≤ k * (p - 1)`. -/
noncomputable def ofUniformizerPow {A : Type*} [CommSemiring A] [IsAddTorsionFree A]
    {p : ℕ} (hp : p.Prime) (hcoprime : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A))
    {ϖ u : A} (hu : IsUnit u) {e k : ℕ} (hp_eq : (p : A) = u * ϖ ^ e)
    (he : e ≤ k * (p - 1)) :
    DividedPowers (Ideal.span {ϖ ^ k}) :=
  ofFactorialDvd (Ideal.span {ϖ ^ k})
    (fun n _ hx ↦ exists_factorial_mul_eq_pow_of_le_mul_sub_one hp hcoprime hu hp_eq he n hx)

/-- Necessity of `e ≤ k * (p - 1)`: if `Ideal.span {ϖ ^ k}` admits any divided power structure in
a cancellation semiring `A` where `ϖ ≠ 0`, `¬ IsUnit ϖ`, and `(p : A) = u * ϖ ^ e`, then
`e ≤ k * (p - 1)`. -/
theorem le_mul_sub_one_of_dividedPowers_span_pow {A : Type*} [CommSemiring A] [IsCancelMulZero A]
    {p : ℕ} (hp : p.Prime) {ϖ u : A} (hϖ0 : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) {e k : ℕ}
    (hp_eq : (p : A) = u * ϖ ^ e) (hI : DividedPowers (Ideal.span {ϖ ^ k})) :
    e ≤ k * (p - 1) := by
  by_contra hlt
  push Not at hlt
  have hmem : ϖ ^ k ∈ Ideal.span {ϖ ^ k} := Ideal.mem_span_singleton_self (ϖ ^ k)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hI.dpow_mem hp.ne_zero hmem)
  have hfac := hI.factorial_mul_dpow_eq_pow (n := p) hmem
  rw [hc, ← pow_mul, ← Nat.mul_factorial_pred hp.ne_zero, Nat.cast_mul, hp_eq] at hfac
  have hexp : k * p < e + k := by
    have h1 : k * p = k * (p - 1) + k := by
      have hp1 := Nat.sub_add_cancel hp.one_lt.le
      calc
        k * p = k * (p - 1 + 1) := by rw [hp1]
        _ = k * (p - 1) + k := by ring
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hexp
  have heq : ϖ ^ (k * p) * (ϖ * (ϖ ^ d * u * ((p - 1)! : A) * c)) = ϖ ^ (k * p) * 1 := by
    calc
      _ = ϖ ^ (k * p + d + 1) * (u * ((p - 1)! : A) * c) := by rw [pow_add, pow_add, pow_one]; ring
      _ = ϖ ^ (e + k) * (u * ((p - 1)! : A) * c) := by rw [← hd]
      _ = u * ϖ ^ e * ((p - 1)! : A) * (ϖ ^ k * c) := by rw [pow_add]; ring
      _ = ϖ ^ (k * p) * 1 := by rw [hfac, mul_one]
  exact hϖu (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ (pow_ne_zero (k * p) hϖ0) heq))

/-- Full ramified valuation criterion: in an `ℕ`-torsion-free cancellation semiring `A` where
integers coprime to `p` are invertible, `ϖ ≠ 0` is a non-unit, and `(p : A) = u * ϖ ^ e` (`u` a
unit), `Ideal.span {ϖ ^ k}` admits a divided power structure if and only if `e ≤ k * (p - 1)`. -/
theorem nonempty_dividedPowers_span_pow_iff {A : Type*} [CommSemiring A] [IsCancelMulZero A]
    [IsAddTorsionFree A] {p : ℕ} (hp : p.Prime)
    (hcoprime : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A))
    {ϖ u : A} (hϖ0 : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) (hu : IsUnit u) {e k : ℕ}
    (hp_eq : (p : A) = u * ϖ ^ e) :
    Nonempty (DividedPowers (Ideal.span {ϖ ^ k})) ↔ e ≤ k * (p - 1) :=
  ⟨fun ⟨hI⟩ ↦ le_mul_sub_one_of_dividedPowers_span_pow hp hϖ0 hϖu hp_eq hI,
   fun he ↦ ⟨ofUniformizerPow hp hcoprime hu hp_eq he⟩⟩

/-- Canonical level-`m` divided power structure on `Ideal.span {ϖ}` induced by `Ideal.span {ϖ ^ k}`
when `(p : A) = u * ϖ ^ e`, `e ≤ k * (p - 1)`, `1 ≤ k`, `k ≤ p ^ m`, and `k ≤ e + 1`. -/
noncomputable def LevelM.ofUniformizer {A : Type*} [CommSemiring A] [IsAddTorsionFree A]
    {p : ℕ} (hp : p.Prime) (hcoprime : ∀ d : ℕ, ¬ p ∣ d → IsUnit (d : A))
    {ϖ u : A} (hu : IsUnit u) {e k m : ℕ} (hp_eq : (p : A) = u * ϖ ^ e)
    (he : e ≤ k * (p - 1)) (hk1 : 1 ≤ k) (hkm : k ≤ p ^ m) (hke : k ≤ e + 1) :
    LevelM p m (Ideal.span {ϖ}) where
  pdIdeal := Ideal.span {ϖ ^ k}
  dpowJ := ofUniformizerPow hp hcoprime hu hp_eq he
  pdIdeal_le := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self ϖ (by omega)
  frobeniusPow_sup_le := Ideal.frobeniusPow_sup_mul_le_iff.mpr
    ⟨fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine Ideal.mem_span_singleton.mpr ⟨ϖ ^ (p ^ m - k) * c ^ (p ^ m), ?_⟩
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hkm],
     fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine Ideal.mem_span_singleton.mpr ⟨u * ϖ ^ (e + 1 - k) * c, ?_⟩
      have hpow : ϖ ^ (e + 1) = ϖ ^ k * ϖ ^ (e + 1 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hke]
      calc
        (p : A) * (ϖ * c) = u * ϖ ^ (e + 1) * c := by rw [hp_eq, pow_succ]; ring
        _ = ϖ ^ k * (u * ϖ ^ (e + 1 - k) * c) := by rw [hpow]; ring⟩

/-- The principal ideal `(p) ⊆ ℤ` is prime for every prime `p`. -/
theorem isPrime_span_prime_int {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
  exact Nat.prime_iff_prime_int.mp hp

/-- Any natural number not divisible by `p` maps to a unit in `Localization.AtPrime (p)`. -/
theorem isUnit_zLocalization_of_not_dvd {p : ℕ} [(Ideal.span {(p : ℤ)}).IsPrime]
    {d : ℕ} (hd : ¬ p ∣ d) :
    IsUnit (d : Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have hmem : (d : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
    exact_mod_cast hd
  simpa using IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)})) ⟨(d : ℤ), hmem⟩

private lemma isAddTorsionFree_zLocalization {p : ℕ} [(Ideal.span {(p : ℤ)}).IsPrime] :
    IsAddTorsionFree (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have hle : (Ideal.span {(p : ℤ)}).primeCompl ≤ nonZeroDivisors ℤ := fun z hz ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hz (h0 ▸ Ideal.zero_mem _)
  have : IsDomain (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    IsLocalization.isDomain_localization hle
  have : CharZero (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    ⟨fun _ _ hab ↦ Int.ofNat.inj (IsLocalization.injective _ hle (by simpa using hab))⟩
  infer_instance

/-- The canonical divided power structure on `(p) ⊆ ℤ_{(p)}` for any prime `p`. -/
noncomputable def zLocalizationDividedPowers {p : ℕ} (hp : p.Prime)
    [(Ideal.span {(p : ℤ)}).IsPrime] :
    DividedPowers (Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)}))}) := by
  have := isAddTorsionFree_zLocalization (p := p)
  simpa using ofUniformizerPow (p := p) (k := 1) (e := 1) (u := 1)
    (ϖ := (p : Localization.AtPrime (Ideal.span {(p : ℤ)})))
    hp (fun _ hd ↦ isUnit_zLocalization_of_not_dvd hd) isUnit_one (by simp)
    (by have := hp.two_le; omega)

/-- The canonical level-`m` divided power structure on `(p) ⊆ ℤ_{(p)}` for any prime `p` and any
level `m : ℕ`. -/
noncomputable def LevelM.zLocalization {p : ℕ} (hp : p.Prime) (m : ℕ)
    [(Ideal.span {(p : ℤ)}).IsPrime] :
    LevelM p m (Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)}))}) :=
  LevelM.ofDividedPowers (zLocalizationDividedPowers hp) (pow_ne_zero m hp.ne_zero)

end RamifiedCriterion

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: for every prime `p` and level `m ≥ 1`, on `ℤ_{(p)}` the
canonical level-`m` divided power structure on `(p)` exists and its partial divided power at
degree `p` strictly differs from the ordinary divided power (`p^{\{p\}} = p^p ≠ p^p / p!`). -/
theorem LevelM.exists_pdpow_ne_dpow_zLocalization {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [(Ideal.span {(p : ℤ)}).IsPrime] :
    Nontrivial (Localization.AtPrime (Ideal.span {(p : ℤ)})) ∧
      ∃ h : LevelM p m (Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)}))}),
        h.pdpow p (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ≠
          h.dpowJ.dpow p (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have hle : (Ideal.span {(p : ℤ)}).primeCompl ≤ nonZeroDivisors ℤ := fun z hz ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hz (h0 ▸ Ideal.zero_mem _)
  have hinj := IsLocalization.injective (Localization.AtPrime (Ideal.span {(p : ℤ)})) hle
  have hnt : Nontrivial (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (hinj (by simp [h01]))⟩⟩
  refine ⟨hnt, LevelM.zLocalization hp m, ?_⟩
  have hq : Nat.levelMQuot p m p ≤ 1 := by
    rw [Nat.levelMQuot_def]
    exact Nat.div_le_of_le_mul (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hqfac : (Nat.levelMQuot p m p)! = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
    · simp [h0]
    · simp [h1]
  have hx : (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ∈
      Ideal.span {(p : Localization.AtPrime (Ideal.span {(p : ℤ)}))} :=
    Ideal.mem_span_singleton_self _
  have hpdpow : (LevelM.zLocalization hp m).pdpow p
      (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) =
      (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) ^ p := by
    have hfac := (LevelM.zLocalization hp m).factorial_mul_pdpow p hx
    simpa [hqfac] using hfac
  have hdpow := (zLocalizationDividedPowers hp).factorial_mul_dpow_eq_pow (n := p) hx
  intro heq
  change (LevelM.zLocalization hp m).pdpow p _ = (zLocalizationDividedPowers hp).dpow p _ at heq
  rw [← heq, hpdpow] at hdpow
  have hint : ((p ! : ℤ) * (p : ℤ) ^ p) = (p : ℤ) ^ p :=
    hinj (by simpa [map_mul, map_pow] using hdpow)
  have hfac1 : (p ! : ℤ) = 1 :=
    mul_right_cancel₀ (pow_ne_zero p (Nat.cast_ne_zero.mpr hp.ne_zero)) (by simpa using hint)
  have hfac_gt : 1 < p ! := by
    calc
      1 < 2 ! := by decide
      _ ≤ p ! := Nat.factorial_le hp.two_le
  omega

/-- Sharpness witness: Berthelot's brace coefficient `{6 \choose 3}_1 = 6` at `p = 2, m = 1` does
not divide `Nat.choose 6 3 = 20` in `ℕ`, confirming that `berthelotAngle` lives in `ℤ_{(p)}`
rather than `ℕ`. -/
theorem not_berthelotBrace_dvd_choose_example :
    ¬ Nat.berthelotBrace 2 1 6 3 ∣ Nat.choose 6 3 := by decide

/-- Negative `[Nontrivial]` witness for the ramified valuation criterion: the unit ideal
`⊤ = Ideal.span {2 ^ 0} ⊆ ℤ` carries no divided power structure, matching `e = 1 > 0 * (2 - 1)`. -/
theorem isEmpty_dividedPowers_top_int :
    Nontrivial ℤ ∧ IsEmpty (DividedPowers (⊤ : Ideal ℤ)) := by
  refine ⟨inferInstance, ⟨fun hI ↦ ?_⟩⟩
  have hspan : Ideal.span {((2 : ℤ) ^ 0)} = (⊤ : Ideal ℤ) := by simp
  have h2u : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
  have hle := le_mul_sub_one_of_dividedPowers_span_pow (p := 2) (ϖ := (2 : ℤ)) (u := 1)
    (e := 1) (k := 0) Nat.prime_two (by norm_num) h2u (by norm_num) (hspan.symm ▸ hI)
  omega

end Witnesses

end DividedPowers

end PaperLib
