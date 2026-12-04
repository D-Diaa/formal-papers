module

public import PaperLib.InformationTheory.Coding.ConstacyclicDuality
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Minimum Distance of Repeated-Root Constacyclic Codes

Minimum Hamming distance theory for repeated-root constacyclic codes of length `η * p ^ s` over an
arbitrary field `F` of prime characteristic `p` with `Nat.Coprime η p`:

1. **Base-`p` weight `basePWeight` and minimization**: digit-block identities, lower bounds,
   and single- and two-interval minimization formulas on `[i, p ^ s)`.
2. **Polynomial prerequisites and simple-root generator polynomials**: squarefreeness of
   `X ^ η - C a`, Frobenius power identity, `simpleRootGenPoly η a g t`, and code reductions.
3. **Castagnoli–Massey–Schoeller–von Seemann (1991) theorem, specializations, and witnesses**:
   exact minimum distance `sInf {basePWeight p t * d(Cbar_t) | t < p ^ s, 0 < d(Cbar_t)}`,
   binomial-power and two-linear-power formulas, and `ZMod 5` / `ZMod 2` witnesses.

All theorems are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `basePWeight`, `basePWeight_witness_Ico`, `le_basePWeight_of_Ico`, `sInf_basePWeight_Ico`,
  `sInf_two_mul_basePWeight_Ico`.
* `squarefree_X_pow_sub_C`, `X_pow_sub_C_pow_prime_pow`, `simpleRootGenPoly`,
  `irreducible_dvd_simpleRootGenPoly_iff`, `simpleRootGenPoly_associated_prod`,
  `hammingMinDist_cyclicCodeOfGenPoly_X_add_C_fin_two`.
* `hammingMinDist_cyclicCodeOfGenPoly_repeatedRoot`,
  `hammingMinDist_cyclicCodeOfGenPoly_binomial_pow`,
  `hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow`, and `ZMod 5` / `ZMod 2` witnesses.
-/

public section

namespace InformationTheory.Coding

open TauCeti Polynomial Finset

/-! ### Base-`p` weight `basePWeight` and minimization -/

section BasePWeight

/-- The base-`p` weight `∏ (dᵢ + 1)` over the base-`p` digits `dᵢ` of `t : ℕ`. -/
def basePWeight (p t : ℕ) : ℕ := ((Nat.digits p t).map (· + 1)).prod

/-- Defining equation for `basePWeight`. -/
theorem basePWeight_def (p t : ℕ) :
    basePWeight p t = ((Nat.digits p t).map (· + 1)).prod := (rfl)

/-- At `t = 0`, `basePWeight p 0 = 1`. -/
@[simp]
theorem basePWeight_zero (p : ℕ) : basePWeight p 0 = 1 := by simp [basePWeight]

/-- For `t < p`, `basePWeight p t = t + 1`. -/
theorem basePWeight_of_lt {p t : ℕ} (ht : t < p) : basePWeight p t = t + 1 := by
  rcases eq_or_ne t 0 with rfl | ht0 <;> [simp; simp [basePWeight, Nat.digits_of_lt p t ht0 ht]]

/-- Recursive digit expansion of `basePWeight p t` for `1 < p` and `0 < t`. -/
theorem basePWeight_of_pos {p t : ℕ} (hp : 1 < p) (ht : 0 < t) :
    basePWeight p t = (t % p + 1) * basePWeight p (t / p) := by
  rw [basePWeight_def, Nat.digits_def' hp ht]; simp [basePWeight_def]

/-- Appending a least-significant base-`p` digit `r < p` multiplies `basePWeight` by `r + 1`. -/
theorem basePWeight_add_mul {p : ℕ} (q : ℕ) {r : ℕ} (hr : r < p) :
    basePWeight p (q * p + r) = (r + 1) * basePWeight p q := by
  rcases le_or_gt p 1 with hp | hp
  · obtain rfl : p = 1 := by omega
    simp [show r = 0 by omega]
  · have hp0 : 0 < p := zero_lt_one.trans hp
    rcases eq_or_ne (q * p + r) 0 with h0 | hne
    · simp [(mul_eq_zero.mp (by omega : q * p = 0)).resolve_right hp0.ne', show r = 0 by omega]
    · rw [basePWeight_of_pos hp (Nat.pos_of_ne_zero hne), add_comm (q * p) r,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_mul_div_right _ _ hp0,
        Nat.div_eq_of_lt hr, zero_add]

/-- Base-`p` weight splits multiplicatively across `p ^ k` block boundaries (`t' < p ^ k`). -/
theorem basePWeight_mul_pow_add {p : ℕ} (hp : 1 < p) (q k : ℕ) {t' : ℕ} (ht' : t' < p ^ k) :
    basePWeight p (q * p ^ k + t') = basePWeight p q * basePWeight p t' := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  induction k generalizing t' with
  | zero => obtain rfl : t' = 0 := Nat.lt_one_iff.mp ht'; simp
  | succ k ih =>
    have hdiv_lt : t' / p < p ^ k := (Nat.div_lt_iff_lt_mul hp0).mpr (by rwa [← pow_succ])
    have hmod_lt : t' % p < p := Nat.mod_lt t' hp0
    have heq : q * p ^ (k + 1) + t' = (q * p ^ k + t' / p) * p + t' % p := by
      have := Nat.div_add_mod t' p; rw [pow_succ]; nlinarith
    rw [heq, basePWeight_add_mul _ hmod_lt, ih hdiv_lt, ← mul_assoc,
      mul_comm (t' % p + 1) (basePWeight p q), mul_assoc, ← basePWeight_add_mul (t' / p) hmod_lt,
      show t' / p * p + t' % p = t' by have := Nat.div_add_mod t' p; linarith]

/-- Prepending a most-significant base-`p` digit `r < p` ahead of `t' < p ^ k` multiplies
`basePWeight` by `r + 1`. -/
theorem basePWeight_add_mul_pow {p r k t' : ℕ} (hp : 1 < p) (hr : r < p) (ht' : t' < p ^ k) :
    basePWeight p (r * p ^ k + t') = (r + 1) * basePWeight p t' := by
  rw [basePWeight_mul_pow_add hp r k ht', basePWeight_of_lt hr]

/-- Multiplying by `p ^ k` preserves `basePWeight` when `1 < p`. -/
theorem basePWeight_mul_pow {p m k : ℕ} (hp : 1 < p) :
    basePWeight p (m * p ^ k) = basePWeight p m := by
  simpa using basePWeight_mul_pow_add hp m k (pow_pos (zero_lt_one.trans hp) k)

/-- For `1 < p`, `basePWeight p (p ^ d - 1) = p ^ d`. -/
theorem basePWeight_pow_sub_one {p : ℕ} (hp : 1 < p) (d : ℕ) :
    basePWeight p (p ^ d - 1) = p ^ d := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : p ^ (d + 1) = (p ^ d - 1) * p + p := by
      rw [pow_succ, ← add_one_mul, Nat.sub_add_cancel (Nat.one_le_pow d p hp0)]
    conv_lhs => rw [hmul, Nat.add_sub_assoc hp.le]
    rw [basePWeight_add_mul _ (Nat.sub_lt hp0 one_pos), Nat.sub_add_cancel hp.le, ih, pow_succ']

/-- Explicit `Finset.range m` product formula for `basePWeight p t` when `t < p ^ m`. -/
theorem basePWeight_eq_prod_range {p t m : ℕ} (hp : 1 < p) (ht : t < p ^ m) :
    basePWeight p t = ∏ j ∈ Finset.range m, (t / p ^ j % p + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  induction m generalizing t with
  | zero => simp [Nat.lt_one_iff.mp ht]
  | succ m ih =>
    have hdiv_lt : t / p < p ^ m := (Nat.div_lt_iff_lt_mul hp0).mpr (by rwa [← pow_succ])
    have hsplit : (t / p) * p + t % p = t := by have := Nat.div_add_mod t p; linarith
    conv_lhs => rw [← hsplit, basePWeight_add_mul _ (Nat.mod_lt t hp0), ih hdiv_lt]
    rw [Finset.prod_range_succ', pow_zero, Nat.div_one, mul_comm]
    exact congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ by
      rw [pow_succ', Nat.div_div_eq_div_mul])

private lemma one_le_prod_succ_list : ∀ L : List ℕ, 1 ≤ (L.map (· + 1)).prod
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.succ_pos a) (one_le_prod_succ_list L)

/-- Every `basePWeight p t` is at least `1`. -/
theorem one_le_basePWeight (p t : ℕ) : 1 ≤ basePWeight p t :=
  one_le_prod_succ_list (Nat.digits p t)

/-- For `1 < p` and `0 < t`, `2 ≤ basePWeight p t`. -/
theorem two_le_basePWeight {p t : ℕ} (hp : 1 < p) (ht : 0 < t) : 2 ≤ basePWeight p t := by
  induction t using Nat.strong_induction_on with | ind t ih =>
  rw [basePWeight_of_pos hp ht]
  by_cases hmod : t % p = 0
  · have hdiv_pos : 0 < t / p :=
      Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_of_mod_eq_zero hmod)) (zero_lt_one.trans hp)
    simpa [hmod] using ih (t / p) (Nat.div_lt_self ht hp) hdiv_pos
  · exact le_trans (by omega : 2 ≤ t % p + 1)
      (Nat.le_mul_of_pos_right _ (one_le_basePWeight p (t / p)))

/-- Minimum of `basePWeight p t` over `0 ≤ t < p ^ s` is `1`. -/
theorem sInf_basePWeight_Ico_zero {p : ℕ} (hp : 1 < p) (s : ℕ) :
    sInf {w : ℕ | ∃ t < p ^ s, basePWeight p t = w} = 1 :=
  le_antisymm (Nat.sInf_le ⟨0, pow_pos (zero_lt_one.trans hp) s, basePWeight_zero p⟩)
    (le_csInf ⟨1, 0, pow_pos (zero_lt_one.trans hp) s, basePWeight_zero p⟩
      fun _ ⟨t, _, ht⟩ ↦ ht ▸ one_le_basePWeight p t)

/-- Explicit minimizer `tStar = p ^ s - τ * p ^ (ν - 1)` in `[i, p ^ s)` and evaluation of its
base-`p` weight `(p - τ + 1) * p ^ (s - ν)`. -/
theorem basePWeight_witness_Ico {p s i : ℕ} (hp : 1 < p) (hi1 : 1 ≤ i) (hi2 : i < p ^ s) :
    let ν := Nat.log p (p ^ s - i) + 1
    let τ := (p ^ s - i) / p ^ (ν - 1)
    let tStar := p ^ s - τ * p ^ (ν - 1)
    1 ≤ ν ∧ ν ≤ s ∧ 1 ≤ τ ∧ τ < p ∧ i ≤ tStar ∧ tStar < p ^ s ∧
      basePWeight p tStar = (p - τ + 1) * p ^ (s - ν) := by
  intro ν τ tStar
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdiff_pos : 0 < p ^ s - i := Nat.sub_pos_of_lt hi2
  have hν1 : 1 ≤ ν := Nat.le_add_left 1 _
  have hνs : ν ≤ s := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hdiff_pos.ne' (by omega))
  have hpow_pos : 0 < p ^ (ν - 1) := pow_pos hp0 (ν - 1)
  have hpow_le : p ^ (ν - 1) ≤ p ^ s - i :=
    (Nat.add_sub_cancel _ 1 : ν - 1 = _).symm ▸ Nat.pow_log_le_self p hdiff_pos.ne'
  have hτ1 : 1 ≤ τ := (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hpow_le)
  have hτp : τ < p := (Nat.div_lt_iff_lt_mul hpow_pos).mpr
    (by simpa [ν, ← pow_succ'] using Nat.lt_pow_succ_log_self hp (p ^ s - i))
  have hτ_mul_le : τ * p ^ (ν - 1) ≤ p ^ s - i := Nat.div_mul_le_self _ _
  have hm_eq : p ^ (s - (ν - 1)) - τ = (p ^ (s - ν) - 1) * p + (p - τ) := by
    have hmul : p ^ (s - (ν - 1)) = (p ^ (s - ν) - 1) * p + p := by
      rw [show s - (ν - 1) = (s - ν) + 1 by omega, pow_succ, ← add_one_mul,
        Nat.sub_add_cancel (Nat.one_le_pow (s - ν) p hp0)]
    rw [hmul, Nat.add_sub_assoc hτp.le]
  have hw : basePWeight p tStar = (p - τ + 1) * p ^ (s - ν) := by
    have htStar_mul : tStar = (p ^ (s - (ν - 1)) - τ) * p ^ (ν - 1) := by
      dsimp [tStar]; rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [htStar_mul, basePWeight_mul_pow hp, hm_eq, basePWeight_add_mul _ (Nat.sub_lt hp0 hτ1),
      basePWeight_pow_sub_one hp]
  exact ⟨hν1, hνs, hτ1, hτp, by dsimp [tStar]; omega,
    Nat.sub_lt_self (Nat.mul_pos hτ1 hpow_pos) (hτ_mul_le.trans (Nat.sub_le _ _)), hw⟩

/-- Lower bound for `basePWeight p t` on the interval `[i, p ^ s)`. -/
theorem le_basePWeight_of_Ico {p s i t : ℕ} (hp : 1 < p) (hi1 : 1 ≤ i) (hi2 : i < p ^ s)
    (hit : i ≤ t) (ht : t < p ^ s) :
    let ν := Nat.log p (p ^ s - i) + 1
    let τ := (p ^ s - i) / p ^ (ν - 1)
    (p - τ + 1) * p ^ (s - ν) ≤ basePWeight p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  induction s generalizing i t with
  | zero => rw [pow_zero] at hi2; omega
  | succ s ih =>
    dsimp only; set d := p ^ (s + 1) - i; set ν := Nat.log p d + 1; set τ := d / p ^ (ν - 1)
    have hbw := basePWeight_witness_Ico hp hi1 hi2; dsimp only at hbw
    change 1 ≤ ν ∧ ν ≤ s + 1 ∧ 1 ≤ τ ∧ τ < p ∧ _ at hbw
    obtain ⟨_, hνs, hτ1, hτp, _⟩ := hbw
    rcases eq_or_lt_of_le hνs with hν_eq | hν_lt
    · have hk_eq : Nat.log p d = s := by dsimp [ν] at hν_eq; omega
      rw [show s + 1 - ν = 0 by omega, pow_zero, mul_one]
      have hps_pos : 0 < p ^ s := pow_pos hp0 s
      let q := t / p ^ s; let r := t % p ^ s
      have hq_lt : q < p := (Nat.div_lt_iff_lt_mul hps_pos).mpr (by rwa [← pow_succ'])
      have hr_lt : r < p ^ s := Nat.mod_lt t hps_pos
      have ht_eq : q * p ^ s + r = t := by
        have := Nat.div_add_mod t (p ^ s); dsimp [q, r]; linarith
      have hwt : basePWeight p t = (q + 1) * basePWeight p r := by
        rw [← ht_eq, basePWeight_add_mul_pow hp hq_lt hr_lt]
      have hd_lt : d < (τ + 1) * p ^ s := by
        rw [show τ = d / p ^ s by dsimp [τ, ν]; rw [hk_eq], add_one_mul]
        exact Nat.lt_div_mul_add hps_pos
      have hsub_ps : ∀ k, p ^ (s + 1) - k * p ^ s = (p - k) * p ^ s := fun k ↦ by
        rw [pow_succ', ← Nat.sub_mul]
      have hq_ge : p - τ - 1 ≤ q := by
        by_contra hlt
        have ht_lt : t < (p - τ - 1) * p ^ s := lt_of_lt_of_le (by nlinarith [ht_eq, hr_lt])
          (Nat.mul_le_mul_right _ (by omega : q + 1 ≤ p - τ - 1))
        exact hd_lt.not_ge ((show (τ + 1) * p ^ s = p ^ (s + 1) - (p - τ - 1) * p ^ s by
          rw [hsub_ps]; congr 1; omega).symm ▸ Nat.sub_le_sub_left (hit.trans ht_lt.le) _)
      by_cases hpτ : p - τ ≤ q
      · exact hwt ▸ le_trans (by omega) (Nat.mul_le_mul_left (q + 1) (one_le_basePWeight p r))
      · have hq_eq : q = p - τ - 1 := by omega
        have hr_pos : 0 < r := by
          by_contra hr0
          have ht_mul : t = (p - τ - 1) * p ^ s := by
            rw [← ht_eq, hq_eq, Nat.eq_zero_of_not_pos hr0, add_zero]
          exact hd_lt.not_ge ((show (τ + 1) * p ^ s = p ^ (s + 1) - t by
            rw [ht_mul, hsub_ps]; congr 1; omega).symm ▸ Nat.sub_le_sub_left hit _)
        exact hwt ▸ le_trans (by rw [hq_eq]; omega)
          (Nat.mul_le_mul_left (q + 1) (two_le_basePWeight hp hr_pos))
    · have hd_lt_pow : d < p ^ s :=
        (Nat.log_lt_iff_lt_pow hp (Nat.sub_pos_of_lt hi2).ne').mp
          (Nat.lt_of_succ_lt_succ hν_lt)
      have hps_split : p ^ (s + 1) = (p - 1) * p ^ s + p ^ s := by
        rw [pow_succ', ← add_one_mul, Nat.sub_add_cancel hp.le]
      have hi_gt : (p - 1) * p ^ s < i := by omega
      set i' := i - (p - 1) * p ^ s; set t' := t - (p - 1) * p ^ s
      have hih := ih (i := i') (t := t') (by omega) (by omega) (by omega) (by omega)
      dsimp only at hih; rw [show p ^ s - i' = d by omega] at hih
      have hwt : basePWeight p t = p * basePWeight p t' := by
        rw [← show (p - 1) * p ^ s + t' = t by omega, basePWeight_add_mul_pow hp
          (Nat.sub_lt hp0 one_pos) (by omega), Nat.sub_add_cancel hp.le]
      rw [hwt, show p ^ (s + 1 - ν) = p * p ^ (s - ν) by
        rw [show s + 1 - ν = (s - ν) + 1 by omega, pow_succ'], mul_left_comm]
      exact Nat.mul_le_mul_left p hih

/-- López-Permouth–Ozadam–Dinh base-`p` minimization formula over `[i, p ^ s)` (`1 ≤ i < p ^ s`).
-/
theorem sInf_basePWeight_Ico {p s i : ℕ} (hp : 1 < p) (hi1 : 1 ≤ i) (hi2 : i < p ^ s) :
    let ν := Nat.log p (p ^ s - i) + 1
    let τ := (p ^ s - i) / p ^ (ν - 1)
    sInf {w : ℕ | ∃ t, i ≤ t ∧ t < p ^ s ∧ basePWeight p t = w} =
      (p - τ + 1) * p ^ (s - ν) := by
  dsimp only; obtain ⟨_, _, _, _, hit, ht, hw⟩ := basePWeight_witness_Ico hp hi1 hi2
  refine le_antisymm (Nat.sInf_le ⟨_, hit, ht, hw⟩) (le_csInf ⟨_, _, hit, ht, hw⟩ ?_)
  rintro w ⟨t, hit', ht', rfl⟩; exact le_basePWeight_of_Ico hp hi1 hi2 hit' ht'

/-- Two-interval base-`p` minimization formula for `1 ≤ i < j < p ^ s`. -/
theorem sInf_two_mul_basePWeight_Ico {p s i j : ℕ} (hp : 1 < p) (hi1 : 1 ≤ i) (hij : i < j)
    (hj : j < p ^ s) :
    let ν₁ := Nat.log p (p ^ s - i) + 1
    let τ₁ := (p ^ s - i) / p ^ (ν₁ - 1)
    let ν₂ := Nat.log p (p ^ s - j) + 1
    let τ₂ := (p ^ s - j) / p ^ (ν₂ - 1)
    sInf {d : ℕ | (∃ t, i ≤ t ∧ t < j ∧ d = 2 * basePWeight p t) ∨
        (∃ t, j ≤ t ∧ t < p ^ s ∧ d = basePWeight p t)} =
      min (2 * ((p - τ₁ + 1) * p ^ (s - ν₁))) ((p - τ₂ + 1) * p ^ (s - ν₂)) := by
  dsimp only
  set ν₁ := Nat.log p (p ^ s - i) + 1; set τ₁ := (p ^ s - i) / p ^ (ν₁ - 1)
  set ν₂ := Nat.log p (p ^ s - j) + 1; set τ₂ := (p ^ s - j) / p ^ (ν₂ - 1)
  let m₁ := (p - τ₁ + 1) * p ^ (s - ν₁); let m₂ := (p - τ₂ + 1) * p ^ (s - ν₂)
  set S : Set ℕ := {d : ℕ | (∃ t, i ≤ t ∧ t < j ∧ d = 2 * basePWeight p t) ∨
    (∃ t, j ≤ t ∧ t < p ^ s ∧ d = basePWeight p t)}
  have hi2 : i < p ^ s := lt_trans hij hj; have hj1 : 1 ≤ j := le_trans hi1 hij.le
  obtain ⟨_, _, _, _, hit₁, ht₁, hw₁⟩ := basePWeight_witness_Ico hp hi1 hi2
  obtain ⟨_, _, _, _, hit₂, ht₂, hw₂⟩ := basePWeight_witness_Ico hp hj1 hj
  have hm₂_mem : m₂ ∈ S := Or.inr ⟨_, hit₂, ht₂, hw₂.symm⟩
  refine le_antisymm ?_ (le_csInf ⟨m₂, hm₂_mem⟩ ?_)
  · by_cases ht₁j : p ^ s - τ₁ * p ^ (ν₁ - 1) < j
    · exact le_min (Nat.sInf_le (Or.inl ⟨_, hit₁, ht₁j, by rw [hw₁]⟩)) (Nat.sInf_le hm₂_mem)
    · have hm₂_le_m₁ : m₂ ≤ m₁ := by
        dsimp only [m₁, m₂]; rw [← hw₁]
        exact le_basePWeight_of_Ico hp hj1 hj (Nat.le_of_not_lt ht₁j) ht₁
      rw [min_eq_right (le_trans hm₂_le_m₁ (Nat.le_mul_of_pos_left m₁ two_pos))]
      exact Nat.sInf_le hm₂_mem
  · rintro d (⟨t, hit, htj, rfl⟩ | ⟨t, hjt, hts, rfl⟩)
    · exact le_trans (min_le_left _ _)
        (Nat.mul_le_mul_left 2 (le_basePWeight_of_Ico hp hi1 hi2 hit (lt_trans htj hj)))
    · exact le_trans (min_le_right _ _) (le_basePWeight_of_Ico hp hj1 hj hjt hts)

/-- Two-interval base-`p` minimization at the left boundary `i = 0`, `1 ≤ j`. -/
theorem sInf_two_mul_basePWeight_Ico_zero {p s j : ℕ} (hp : 1 < p) (hj1 : 1 ≤ j) :
    sInf {d : ℕ | (∃ t, 0 ≤ t ∧ t < j ∧ d = 2 * basePWeight p t) ∨
        (∃ t, j ≤ t ∧ t < p ^ s ∧ d = basePWeight p t)} = 2 := by
  refine le_antisymm (Nat.sInf_le (Or.inl ⟨0, le_rfl, hj1, by simp⟩))
    (le_csInf ⟨2, Or.inl ⟨0, le_rfl, hj1, by simp⟩⟩ ?_)
  rintro d (⟨t, _, _, rfl⟩ | ⟨t, hjt, _, rfl⟩)
  · exact Nat.le_mul_of_pos_right 2 (one_le_basePWeight p t)
  · exact two_le_basePWeight hp (lt_of_lt_of_le hj1 hjt)

/-- Two-interval base-`p` minimization at the right boundary `1 ≤ i < j = p ^ s`. -/
theorem sInf_two_mul_basePWeight_Ico_right_eq {p s i : ℕ} (hp : 1 < p) (hi1 : 1 ≤ i)
    (hi2 : i < p ^ s) :
    let ν₁ := Nat.log p (p ^ s - i) + 1
    let τ₁ := (p ^ s - i) / p ^ (ν₁ - 1)
    sInf {d : ℕ | (∃ t, i ≤ t ∧ t < p ^ s ∧ d = 2 * basePWeight p t) ∨
        (∃ t, p ^ s ≤ t ∧ t < p ^ s ∧ d = basePWeight p t)} =
      2 * ((p - τ₁ + 1) * p ^ (s - ν₁)) := by
  dsimp only; obtain ⟨_, _, _, _, hit, ht, hw⟩ := basePWeight_witness_Ico hp hi1 hi2
  refine le_antisymm (Nat.sInf_le (Or.inl ⟨_, hit, ht, by rw [hw]⟩))
    (le_csInf ⟨_, Or.inl ⟨_, hit, ht, by rw [hw]⟩⟩ ?_)
  rintro d (⟨t, hit', ht', rfl⟩ | ⟨t, hge, hlt, _⟩)
  · exact Nat.mul_le_mul_left 2 (le_basePWeight_of_Ico hp hi1 hi2 hit' ht')
  · omega

end BasePWeight

/-! ### Polynomial prerequisites and simple-root generator polynomials -/

section PolynomialPrereqs

private lemma squarefree_X_pow_sub_C_aux {F : Type*} [Field F] {η : ℕ} (hη_pos : 0 < η)
    (hη : (η : F) ≠ 0) {a : F} (ha : a ≠ 0) : Squarefree (X ^ η - C a) := by
  have hcop : IsCoprime (X ^ η - C a) (derivative (X ^ η - C a)) := by
    refine ⟨-C a⁻¹, C a⁻¹ * C (η : F)⁻¹ * X, ?_⟩
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    have hmul : C a⁻¹ * C (η : F)⁻¹ * X * (C (η : F) * X ^ (η - 1)) = C a⁻¹ * X ^ η := by
      rw [show C a⁻¹ * C (η : F)⁻¹ * X * (C (η : F) * X ^ (η - 1)) =
        C a⁻¹ * C ((η : F)⁻¹ * (η : F)) * (X * X ^ (η - 1)) by simp only [C.map_mul]; ring,
        inv_mul_cancel₀ hη, C_1, mul_one, ← pow_succ', Nat.sub_add_cancel hη_pos]
    rw [hmul, neg_mul, mul_sub, ← C.map_mul, inv_mul_cancel₀ ha, C_1]; ring
  rintro d ⟨q, hq⟩
  refine hcop.isUnit_of_dvd' ⟨d * q, by rw [hq, mul_assoc]⟩ ?_
  rw [hq, derivative_mul, derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left d _) (dvd_mul_right d _)) q)
    (dvd_mul_of_dvd_left (dvd_mul_right d d) _)

/-- Over any field `F`, `X ^ η - C a` is squarefree whenever `(η : F) ≠ 0` and `a ≠ 0`. -/
theorem squarefree_X_pow_sub_C {F : Type*} [Field F] {η : ℕ} (hη : (η : F) ≠ 0) {a : F}
    (ha : a ≠ 0) : Squarefree (X ^ η - C a) :=
  squarefree_X_pow_sub_C_aux (Nat.pos_of_ne_zero fun h0 ↦ hη (by simp [h0])) hη ha

/-- Over a field `F` of prime characteristic `p`, `X ^ η - C a` is squarefree whenever
`0 < η`, `Nat.Coprime η p`, and `a ≠ 0`. -/
theorem squarefree_X_pow_sub_C_of_coprime {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) {η : ℕ} (hη : 0 < η) (hcop : Nat.Coprime η p) {a : F} (ha : a ≠ 0) :
    Squarefree (X ^ η - C a) :=
  squarefree_X_pow_sub_C_aux hη (fun h0 ↦ hp.ne_one
    (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd ((CharP.cast_eq_zero_iff F p η).mp h0) dvd_rfl)))
    ha

/-- Frobenius binomial power identity in characteristic `p`:
`(X ^ η - C a) ^ (p ^ s) = X ^ (η * p ^ s) - C (a ^ (p ^ s))`. -/
theorem X_pow_sub_C_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    (η s : ℕ) (a : R) :
    (X ^ η - C a) ^ (p ^ s) = X ^ (η * p ^ s) - C (a ^ (p ^ s)) := by
  let _ : Fact p.Prime := ⟨hp⟩; rw [sub_pow_char_pow, ← pow_mul, ← map_pow]

/-- Over any nontrivial commutative ring `R` (`n ≠ 0`), `cyclicCodeOfGenPoly n (X ^ n - C a) = ⊥`.
-/
theorem cyclicCodeOfGenPoly_X_pow_sub_C {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    [NeZero n] (a : R) :
    cyclicCodeOfGenPoly (R := R) n (X ^ n - C a) = ⊥ := by
  ext v; rw [mem_cyclicCodeOfGenPoly, Submodule.mem_bot]
  refine ⟨fun ⟨q, hq⟩ ↦ codewordToPoly_injective <| by
    rw [map_zero]; by_contra hv0
    have hq0 : q ≠ 0 := fun h ↦ hv0 (by simpa [h] using hq)
    have hle : (n : WithBot ℕ) ≤ (codewordToPoly v).degree := by
      rw [hq, mul_comm, (monic_X_pow_sub_C a (NeZero.ne n)).degree_mul,
        degree_X_pow_sub_C (NeZero.pos n) a, Polynomial.degree_eq_natDegree hq0]
      exact le_add_of_nonneg_left (WithBot.coe_le_coe.mpr (Nat.zero_le _))
    exact not_lt_of_ge hle (degree_codewordToPoly_lt v), fun h ↦ by simp [h]⟩

/-- Over any nontrivial commutative semiring `R`, the full code `cyclicCodeOfGenPoly η 1`
(`0 < η`) has minimum Hamming distance `1`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_one {R : Type*} [CommSemiring R] [Nontrivial R]
    [DecidableEq R] {η : ℕ} (hη : 0 < η) :
    (cyclicCodeOfGenPoly (R := R) η 1 : Set (Fin η → R)).hammingMinDist = 1 := by
  let e₀ : Fin η → R := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  have he₀_mem : e₀ ∈ cyclicCodeOfGenPoly (R := R) η 1 := by
    rw [cyclicCodeOfGenPoly_one]; exact Submodule.mem_top
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, hη⟩; simp [e₀] at h0
  have hnorm_e₀ : hammingNorm e₀ = 1 := by
    rw [hammingNorm, show (Finset.univ.filter fun i : Fin η ↦ e₀ i ≠ 0) = {⟨0, hη⟩} by
      ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, e₀]; split_ifs with h0 <;> simp [h0], Finset.card_singleton]
  have hle : (cyclicCodeOfGenPoly (R := R) η 1 : Set (Fin η → R)).hammingMinDist ≤ 1 :=
    hnorm_e₀ ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) he₀_mem he₀_ne
  have hpos : 0 < (cyclicCodeOfGenPoly (R := R) η 1 : Set (Fin η → R)).hammingMinDist :=
    (Set.hammingMinDist_pos_iff).mpr ⟨0, Submodule.zero_mem _, e₀, he₀_mem, he₀_ne.symm⟩
  omega

end PolynomialPrereqs

noncomputable section SimpleRootGenPoly

/-- The `t`-th simple-root generator polynomial
`gcd (X ^ η - C a) (g / gcd g ((X ^ η - C a) ^ t))` associated to a divisor `g` of a power of
`X ^ η - C a`. -/
def simpleRootGenPoly {F : Type*} [Field F] [DecidableEq F] (η : ℕ) (a : F) (g : F[X])
    (t : ℕ) : F[X] :=
  EuclideanDomain.gcd (X ^ η - C a) (g / EuclideanDomain.gcd g ((X ^ η - C a) ^ t))

/-- Defining equation for `simpleRootGenPoly`. -/
theorem simpleRootGenPoly_def {F : Type*} [Field F] [DecidableEq F] (η : ℕ) (a : F) (g : F[X])
    (t : ℕ) :
    simpleRootGenPoly η a g t =
      EuclideanDomain.gcd (X ^ η - C a) (g / EuclideanDomain.gcd g ((X ^ η - C a) ^ t)) :=
  (rfl)

/-- `simpleRootGenPoly η a g t` always divides `X ^ η - C a`. -/
theorem simpleRootGenPoly_dvd {F : Type*} [Field F] [DecidableEq F] (η : ℕ) (a : F) (g : F[X])
    (t : ℕ) : simpleRootGenPoly η a g t ∣ X ^ η - C a :=
  EuclideanDomain.gcd_dvd_left _ _

private lemma cyclicCodeOfGenPoly_eq_of_associated {R : Type*} [CommSemiring R] {n : ℕ}
    {g₁ g₂ : R[X]} (h : Associated g₁ g₂) :
    cyclicCodeOfGenPoly n g₁ = cyclicCodeOfGenPoly n g₂ := by
  ext v; simp only [mem_cyclicCodeOfGenPoly]; exact h.dvd_iff_dvd_left

private lemma emultiplicity_eq_one_of_squarefree_dvd {R : Type*} [CommRing R]
    {P m : R} (hsq : Squarefree P) (hm : Irreducible m) (hdvd : m ∣ P) :
    emultiplicity m P = 1 :=
  le_antisymm ((squarefree_iff_emultiplicity_le_one P).mp hsq m |>.resolve_right hm.not_isUnit)
    (Order.one_le_iff_pos.mpr (dvd_iff_emultiplicity_pos.mpr hdvd))

private lemma multiplicity_eq_one_of_squarefree_dvd {R : Type*} [CommRing R] [IsDomain R]
    {P m : R} (hsq : Squarefree P) (hm : Prime m) (hfP : FiniteMultiplicity m P)
    (hdvd : m ∣ P) : multiplicity m P = 1 := by
  have h1 := multiplicity_pos_of_dvd hdvd hfP
  have hle : multiplicity m P ≤ 1 := by
    exact_mod_cast hfP.emultiplicity_eq_multiplicity ▸
      (emultiplicity_eq_one_of_squarefree_dvd hsq hm.irreducible hdvd).le
  omega

private lemma multiplicity_eq_of_squarefree_iff {R : Type*} [CommRing R] [IsDomain R]
    {m x y : R} (hm : Prime m) (hfx : FiniteMultiplicity m x) (hfy : FiniteMultiplicity m y)
    (hx : Squarefree x) (hy : Squarefree y) (h : m ∣ x ↔ m ∣ y) :
    multiplicity m x = multiplicity m y := by
  by_cases hmx : m ∣ x
  · rw [multiplicity_eq_one_of_squarefree_dvd hx hm hfx hmx,
      multiplicity_eq_one_of_squarefree_dvd hy hm hfy (h.mp hmx)]
  · rw [multiplicity_eq_zero_of_not_dvd hmx, multiplicity_eq_zero_of_not_dvd (mt h.mpr hmx)]

private lemma enat_le_of_nat_le {x y : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) ≤ x → (k : ℕ∞) ≤ y) :
    x ≤ y := by
  cases x with
  | top => cases y with
    | top => exact le_rfl
    | coe n => have := h (n + 1) le_top; norm_cast at this; omega
  | coe k => exact h k le_rfl

private lemma emultiplicity_gcd_eq_min {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {m a b : R} :
    emultiplicity m (EuclideanDomain.gcd a b) = min (emultiplicity m a) (emultiplicity m b) := by
  refine le_antisymm (le_min
    (emultiplicity_le_emultiplicity_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _))
    (emultiplicity_le_emultiplicity_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _))) ?_
  refine enat_le_of_nat_le fun k hk ↦ ?_
  rw [le_min_iff] at hk; rw [← pow_dvd_iff_le_emultiplicity]
  exact EuclideanDomain.dvd_gcd (pow_dvd_of_le_emultiplicity hk.1)
    (pow_dvd_of_le_emultiplicity hk.2)

private lemma multiplicity_gcd_eq_min {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {m a b : R} (hm : Prime m) (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity m (EuclideanDomain.gcd a b) = min (multiplicity m a) (multiplicity m b) := by
  have hg : EuclideanDomain.gcd a b ≠ 0 := fun h0 ↦ ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have he := emultiplicity_gcd_eq_min (m := m) (a := a) (b := b)
  rw [(FiniteMultiplicity.of_prime_left hm hg).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hm ha).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hm hb).emultiplicity_eq_multiplicity] at he
  rcases le_total (multiplicity m a) (multiplicity m b) with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h), Nat.cast_inj] at he; rw [he, min_eq_left h]
  · rw [min_eq_right (Nat.cast_le.mpr h), Nat.cast_inj] at he; rw [he, min_eq_right h]

private lemma multiplicity_div_gcd {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {m a b : R} (hm : Prime m) (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity m (a / EuclideanDomain.gcd a b) = multiplicity m a - multiplicity m b := by
  set d := EuclideanDomain.gcd a b
  have hd0 : d ≠ 0 := fun h0 ↦ ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hmul : d * (a / d) = a :=
    EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left a b)
  have hsum := multiplicity_mul hm (FiniteMultiplicity.of_prime_left hm (hmul ▸ ha))
  rw [hmul, multiplicity_gcd_eq_min hm ha hb] at hsum; omega

private lemma euclidean_dvd_gcd_iff {R : Type*} [EuclideanDomain R] [DecidableEq R] {c a b : R} :
    c ∣ EuclideanDomain.gcd a b ↔ c ∣ a ∧ c ∣ b :=
  ⟨fun h ↦ ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
    h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩, fun h ↦ EuclideanDomain.dvd_gcd h.1 h.2⟩

/-- An irreducible polynomial `m` divides `simpleRootGenPoly η a g t` if and only if
`m ∣ X ^ η - C a` and `(t : ℕ∞) < emultiplicity m g` (assuming `Squarefree (X ^ η - C a)` and
`g ≠ 0`). -/
theorem irreducible_dvd_simpleRootGenPoly_iff {F : Type*} [Field F] [DecidableEq F]
    {η : ℕ} {a : F} (hsq : Squarefree (X ^ η - C a)) {g : F[X]} (hg : g ≠ 0) {t : ℕ}
    {m : F[X]} (hm : Irreducible m) :
    m ∣ simpleRootGenPoly η a g t ↔ m ∣ X ^ η - C a ∧ (t : ℕ∞) < emultiplicity m g := by
  set P := X ^ η - C a
  have hP0 : P ≠ 0 := hsq.ne_zero
  have hm_prime : Prime m := UniqueFactorizationMonoid.irreducible_iff_prime.mp hm
  have hfg := FiniteMultiplicity.of_prime_left hm_prime hg
  have hfP := FiniteMultiplicity.of_prime_left hm_prime hP0
  have hd0 : EuclideanDomain.gcd g (P ^ t) ≠ 0 :=
    fun h0 ↦ hg (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hq0 : g / EuclideanDomain.gcd g (P ^ t) ≠ 0 := fun h0 ↦ by
    have hmul := EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left g (P ^ t))
    rw [h0, mul_zero] at hmul; exact hg hmul.symm
  rw [simpleRootGenPoly_def, euclidean_dvd_gcd_iff]
  refine and_congr_right fun hmP ↦ ?_
  have hmPt : multiplicity m (P ^ t) = t := by
    rw [multiplicity_pow hm_prime,
      multiplicity_eq_one_of_squarefree_dvd hsq hm_prime hfP hmP, mul_one]
  rw [← dvd_iff_multiplicity_pos (FiniteMultiplicity.of_prime_left hm_prime hq0),
    multiplicity_div_gcd hm_prime hg (pow_ne_zero t hP0), hmPt, hfg.emultiplicity_eq_multiplicity,
    Nat.cast_lt]
  omega

/-- Product factorization of `simpleRootGenPoly`: if `g` is associated to
`∏ i ∈ s, m i ^ e i` for pairwise non-associated irreducibles `m i ∣ X ^ η - C a`, then
`simpleRootGenPoly η a g t` is associated to `∏ i ∈ s with t < e i, m i`. -/
theorem simpleRootGenPoly_associated_prod {F ι : Type*} [Field F] [DecidableEq F]
    {η : ℕ} {a : F} (hsq : Squarefree (X ^ η - C a)) {s : Finset ι} {m : ι → F[X]}
    {e : ι → ℕ} (hm_irr : ∀ i ∈ s, Irreducible (m i)) (hm_dvd : ∀ i ∈ s, m i ∣ X ^ η - C a)
    (hm_pair : (s : Set ι).Pairwise fun i j ↦ ¬ Associated (m i) (m j)) {g : F[X]}
    (hg : Associated g (∏ i ∈ s, m i ^ e i)) (t : ℕ) :
    Associated (simpleRootGenPoly η a g t) (∏ i ∈ s.filter (fun i ↦ t < e i), m i) := by
  classical
  let b := ∏ i ∈ s.filter (fun i ↦ t < e i), m i
  have hg0 : g ≠ 0 := fun h ↦ (Finset.prod_ne_zero_iff.mpr fun i hi ↦
    pow_ne_zero _ (hm_irr i hi).ne_zero) (hg.eq_zero_iff.mp h)
  have hb0 : b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hm_irr i (Finset.mem_filter.mp hi).1).ne_zero
  have hsr0 : simpleRootGenPoly η a g t ≠ 0 :=
    ne_zero_of_dvd_ne_zero hsq.ne_zero (simpleRootGenPoly_dvd η a g t)
  refine (UniqueFactorizationMonoid.associated_iff_multiplicity_eq hsr0 hb0).mpr fun q hq ↦ ?_
  have hq_irr := hq.irreducible; have hfq_b := FiniteMultiplicity.of_prime_left hq hb0
  have hfq_sr := FiniteMultiplicity.of_prime_left hq hsr0
  have hsr_sq := hsq.squarefree_of_dvd (simpleRootGenPoly_dvd η a g t)
  have he_g : emultiplicity q g = ∑ i ∈ s, (e i : ℕ∞) * emultiplicity q (m i) := by
    rw [emultiplicity_eq_of_associated_right hg, Finset.emultiplicity_prod hq]
    exact Finset.sum_congr rfl fun i _ ↦ emultiplicity_pow hq
  have he_b : emultiplicity q b = ∑ i ∈ s.filter (fun i ↦ t < e i), emultiplicity q (m i) :=
    Finset.emultiplicity_prod hq _ _
  by_cases hex : ∃ i ∈ s, Associated q (m i)
  · obtain ⟨i₀, hi₀, hqi₀⟩ := hex
    have huniq : ∀ i ∈ s, i ≠ i₀ → emultiplicity q (m i) = 0 := fun i hi hne ↦
      emultiplicity_eq_zero.mpr fun hdiv ↦ hm_pair hi₀ hi hne.symm
        (hqi₀.symm.trans ((hq_irr.dvd_irreducible_iff_associated (hm_irr i hi)).mp hdiv))
    have hq_mi₀ : emultiplicity q (m i₀) = 1 := by
      rw [emultiplicity_eq_of_associated_right hqi₀.symm]
      exact (FiniteMultiplicity.of_prime_left hq hq.ne_zero).emultiplicity_self
    have hg_eq : emultiplicity q g = e i₀ := by
      rw [he_g, Finset.sum_eq_single i₀ (fun i hi hne ↦ by rw [huniq i hi hne, mul_zero])
        (fun h ↦ absurd hi₀ h), hq_mi₀, mul_one]
    have hqd_iff : q ∣ simpleRootGenPoly η a g t ↔ t < e i₀ := by
      rw [irreducible_dvd_simpleRootGenPoly_iff hsq hg0 hq_irr, hg_eq, Nat.cast_lt]
      exact and_iff_right (hqi₀.dvd.trans (hm_dvd i₀ hi₀))
    by_cases hti : t < e i₀
    · have hb_eq : emultiplicity q b = 1 := by
        rw [he_b, Finset.sum_eq_single i₀ (fun i hi hne ↦ huniq i (Finset.mem_filter.mp hi).1 hne)
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hi₀, hti⟩) h), hq_mi₀]
      rw [multiplicity_eq_one_of_squarefree_dvd hsr_sq hq hfq_sr (hqd_iff.mpr hti)]
      rw [hfq_b.emultiplicity_eq_multiplicity] at hb_eq; exact_mod_cast hb_eq.symm
    · have hb_eq : emultiplicity q b = 0 := he_b ▸ Finset.sum_eq_zero fun i hi ↦
        huniq i (Finset.mem_filter.mp hi).1 fun heq ↦ hti (heq ▸ (Finset.mem_filter.mp hi).2)
      rw [multiplicity_eq_zero_of_not_dvd (mt hqd_iff.mp hti)]
      rw [hfq_b.emultiplicity_eq_multiplicity] at hb_eq; exact_mod_cast hb_eq.symm
  · push Not at hex
    have hzero : ∀ i ∈ s, emultiplicity q (m i) = 0 := fun i hi ↦ emultiplicity_eq_zero.mpr
      fun hdiv ↦ hex i hi ((hq_irr.dvd_irreducible_iff_associated (hm_irr i hi)).mp hdiv)
    have hnot : ¬ q ∣ simpleRootGenPoly η a g t := by
      rw [irreducible_dvd_simpleRootGenPoly_iff hsq hg0 hq_irr, he_g,
        Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]]; simp
    have hb_eq : emultiplicity q b = 0 :=
      he_b ▸ Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).1
    rw [multiplicity_eq_zero_of_not_dvd hnot, ← ENat.natCast_inj,
      ← hfq_b.emultiplicity_eq_multiplicity, hb_eq, Nat.cast_zero]

/-- For `0 < η` and `t < i`, `simpleRootGenPoly η a ((X ^ η - C a) ^ i) t` is associated to
`X ^ η - C a`. -/
theorem simpleRootGenPoly_pow_lt {F : Type*} [Field F] [DecidableEq F] {η : ℕ} (hη : 0 < η)
    (a : F) {i t : ℕ} (hti : t < i) :
    Associated (simpleRootGenPoly η a ((X ^ η - C a) ^ i) t) (X ^ η - C a) := by
  set P := X ^ η - C a; have hP0 : P ≠ 0 := (monic_X_pow_sub_C a hη.ne').ne_zero
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right (P ^ i) (P ^ t))
    (EuclideanDomain.dvd_gcd (pow_dvd_pow P hti.le) dvd_rfl)
  set d := EuclideanDomain.gcd (P ^ i) (P ^ t)
  have hd0 : d ≠ 0 := fun h0 ↦ pow_ne_zero t hP0 (by simpa [h0] using hu.symm)
  have hmul : d * (P ^ i / d) = d * (↑u * P ^ (i - t)) := by
    rw [EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left _ _), ← mul_assoc, hu,
      ← pow_add, Nat.add_sub_cancel' hti.le]
  rw [simpleRootGenPoly_def, mul_left_cancel₀ hd0 hmul]
  exact associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.dvd_gcd dvd_rfl
    (dvd_mul_of_dvd_right (dvd_pow_self P (Nat.sub_pos_of_lt hti).ne') _))

/-- For `0 < η` and `i ≤ t`, `simpleRootGenPoly η a ((X ^ η - C a) ^ i) t` is a unit (associated
to `1`). -/
theorem simpleRootGenPoly_pow_ge {F : Type*} [Field F] [DecidableEq F] {η : ℕ} (hη : 0 < η)
    (a : F) {i t : ℕ} (hit : i ≤ t) :
    Associated (simpleRootGenPoly η a ((X ^ η - C a) ^ i) t) 1 := by
  set P := X ^ η - C a; have hP0 : P ≠ 0 := (monic_X_pow_sub_C a hη.ne').ne_zero
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left (P ^ i) (P ^ t))
    (EuclideanDomain.dvd_gcd dvd_rfl (pow_dvd_pow P hit))
  set d := EuclideanDomain.gcd (P ^ i) (P ^ t)
  have hd0 : d ≠ 0 := fun h0 ↦ pow_ne_zero i hP0 (by simpa [h0] using hu.symm)
  have hmul : d * (P ^ i / d) = d * ↑u := by
    rw [EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left _ _), hu]
  rw [simpleRootGenPoly_def, mul_left_cancel₀ hd0 hmul]
  exact associated_one_iff_isUnit.mpr
    (isUnit_of_dvd_unit (EuclideanDomain.gcd_dvd_right _ _) u.isUnit)

/-- For `0 < η` and `t < i`,
`cyclicCodeOfGenPoly η (simpleRootGenPoly η a ((X ^ η - C a) ^ i) t) = ⊥`. -/
theorem cyclicCodeOfGenPoly_simpleRootGenPoly_pow_lt {F : Type*} [Field F] [DecidableEq F]
    {η : ℕ} (hη : 0 < η) (a : F) {i t : ℕ} (hti : t < i) :
    cyclicCodeOfGenPoly η (simpleRootGenPoly η a ((X ^ η - C a) ^ i) t) = ⊥ :=
  let _ : NeZero η := ⟨hη.ne'⟩
  (cyclicCodeOfGenPoly_eq_of_associated (simpleRootGenPoly_pow_lt hη a hti)).trans
    (cyclicCodeOfGenPoly_X_pow_sub_C η a)

/-- For `0 < η` and `i ≤ t`,
`cyclicCodeOfGenPoly η (simpleRootGenPoly η a ((X ^ η - C a) ^ i) t) = ⊤`. -/
theorem cyclicCodeOfGenPoly_simpleRootGenPoly_pow_ge {F : Type*} [Field F] [DecidableEq F]
    {η : ℕ} (hη : 0 < η) (a : F) {i t : ℕ} (hit : i ≤ t) :
    cyclicCodeOfGenPoly η (simpleRootGenPoly η a ((X ^ η - C a) ^ i) t) = ⊤ :=
  (cyclicCodeOfGenPoly_eq_of_associated (simpleRootGenPoly_pow_ge hη a hit)).trans
    (cyclicCodeOfGenPoly_one η)

/-- Simple-root generator code reduction for `g = (X - C δ) ^ i * (X + C δ) ^ j` (`i ≤ j`) at
length `2` when `(2 : F) ≠ 0` and `δ ≠ 0`. -/
theorem cyclicCodeOfGenPoly_simpleRootGenPoly_two_linear_pow {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {δ : F} (hδ : δ ≠ 0) {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    let g := (X - C δ) ^ i * (X + C δ) ^ j
    (t < i → cyclicCodeOfGenPoly 2 (simpleRootGenPoly 2 (δ ^ 2) g t) = ⊥) ∧
      (i ≤ t → t < j →
        cyclicCodeOfGenPoly 2 (simpleRootGenPoly 2 (δ ^ 2) g t) =
          cyclicCodeOfGenPoly 2 (X + C δ)) ∧
      (j ≤ t → cyclicCodeOfGenPoly 2 (simpleRootGenPoly 2 (δ ^ 2) g t) = ⊤) := by
  intro g
  have hsq : Squarefree (X ^ 2 - C (δ ^ 2)) := squarefree_X_pow_sub_C h2 (pow_ne_zero 2 hδ)
  have hfac : X ^ 2 - C (δ ^ 2) = (X - C δ) * (X + C δ) := by rw [map_pow]; ring
  let m : Fin 2 → F[X] := ![X - C δ, X + C δ]; let e : Fin 2 → ℕ := ![i, j]
  have hm_irr : ∀ k ∈ (Finset.univ : Finset (Fin 2)), Irreducible (m k) := fun k _ ↦ by
    fin_cases k
    · exact irreducible_of_degree_eq_one (degree_X_sub_C δ)
    · dsimp only [m]; rw [show X + C δ = X - C (-δ) by simp [sub_neg_eq_add]]
      exact irreducible_of_degree_eq_one (degree_X_sub_C (-δ))
  have hm_dvd : ∀ k ∈ (Finset.univ : Finset (Fin 2)), m k ∣ X ^ 2 - C (δ ^ 2) := fun k _ ↦ by
    rw [hfac]; fin_cases k <;> [exact dvd_mul_right _ _; exact dvd_mul_left _ _]
  have hnot_assoc : ¬ Associated (X - C δ) (X + C δ) := fun hassoc ↦ by
    have hroot : (X + C δ).eval δ = 0 := dvd_iff_isRoot.mp hassoc.dvd
    simp only [eval_add, eval_X, eval_C] at hroot
    exact (mul_eq_zero.mp (by rw [two_mul]; exact hroot : (2 : F) * δ = 0)).elim h2 hδ
  have hm_pair : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      fun k₁ k₂ ↦ ¬ Associated (m k₁) (m k₂) := fun k₁ _ k₂ _ hne ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact absurd rfl hne | exact hnot_assoc | exact fun h ↦ hnot_assoc h.symm
  have hmain := simpleRootGenPoly_associated_prod hsq hm_irr hm_dvd hm_pair
    (by rw [Fin.prod_univ_two]; exact Associated.rfl :
      Associated g (∏ k ∈ Finset.univ, m k ^ e k)) t
  refine ⟨fun hti ↦ ?_, fun hit htj ↦ ?_, fun hjt ↦ ?_⟩
  · have hfilt : Finset.univ.filter (fun k ↦ t < e k) = Finset.univ := by
      ext k; fin_cases k <;> simp [e, hti, lt_of_lt_of_le hti hij]
    rw [hfilt, Fin.prod_univ_two] at hmain; dsimp [m] at hmain; rw [← hfac] at hmain
    rw [cyclicCodeOfGenPoly_eq_of_associated hmain, cyclicCodeOfGenPoly_X_pow_sub_C]
  · have hfilt : Finset.univ.filter (fun k ↦ t < e k) = {1} := by
      ext k; fin_cases k <;> simp [e, not_lt_of_ge hit, htj]
    rw [hfilt, Finset.prod_singleton] at hmain; exact cyclicCodeOfGenPoly_eq_of_associated hmain
  · have hfilt : Finset.univ.filter (fun k ↦ t < e k) = ∅ := by
      ext k; fin_cases k <;> simp [e, not_lt_of_ge hjt, not_lt_of_ge (le_trans hij hjt)]
    rw [hfilt, Finset.prod_empty] at hmain
    rw [cyclicCodeOfGenPoly_eq_of_associated hmain, cyclicCodeOfGenPoly_one]

/-- Over any field `F`, `cyclicCodeOfGenPoly 2 (X + C δ)` (`δ ≠ 0`) has minimum Hamming distance
`2`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_X_add_C_fin_two {F : Type*} [Field F] [DecidableEq F]
    {δ : F} (hδ : δ ≠ 0) :
    (cyclicCodeOfGenPoly 2 (X + C δ) : Set (Fin 2 → F)).hammingMinDist = 2 := by
  have hmem_iff : ∀ v : Fin 2 → F,
      v ∈ cyclicCodeOfGenPoly 2 (X + C δ) ↔ v 0 = v 1 * δ := fun v ↦ by
    rw [mem_cyclicCodeOfGenPoly, show X + C δ = X - C (-δ) by simp [sub_neg_eq_add],
      dvd_iff_isRoot, IsRoot.def, eval_codewordToPoly, Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, Nat.one_mod, pow_one]
    exact ⟨fun h ↦ by rw [← add_zero (v 1 * δ), ← h]; ring, fun h ↦ by rw [h]; ring⟩
  let w : Fin 2 → F := ![δ, 1]
  have hw_mem : w ∈ cyclicCodeOfGenPoly 2 (X + C δ) := (hmem_iff w).mpr (by simp [w])
  have hw_ne : w ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [w] at h1
  have hw_norm : hammingNorm w = 2 := by
    rw [hammingNorm, show (Finset.univ.filter fun i : Fin 2 ↦ w i ≠ 0) = Finset.univ by
      ext i; fin_cases i <;> simp [w, hδ], Finset.card_univ, Fintype.card_fin]
  have hne_bot : (cyclicCodeOfGenPoly 2 (X + C δ)).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw_ne (AddSubgroup.mem_bot.mp (hbot ▸ hw_mem))
  refine le_antisymm (by
    conv_rhs => rw [← hw_norm]
    exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw_mem hw_ne) ?_
  change 2 ≤ ((cyclicCodeOfGenPoly 2 (X + C δ)).toAddSubgroup : Set (Fin 2 → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
  intro v hv hv0
  have hv_rel : v 0 = v 1 * δ := (hmem_iff v).mp hv
  have hv1 : v 1 ≠ 0 := fun h1 ↦ hv0 (by ext i; fin_cases i <;> simp [hv_rel, h1])
  rw [hammingNorm, show (Finset.univ.filter fun i : Fin 2 ↦ v i ≠ 0) = Finset.univ by
    ext i; fin_cases i <;> simp [hv_rel ▸ mul_ne_zero hv1 hδ, hv1],
    Finset.card_univ, Fintype.card_fin]

end SimpleRootGenPoly

/-! ### Castagnoli–Massey–Schoeller–von Seemann (1991) theorem and specializations -/

section CastagnoliMassey

private lemma reindex_cyclicCodeOfGenPoly {R : Type*} [CommSemiring R] [DecidableEq R]
    {m n : ℕ} (hmn : m = n) (g : R[X]) (v : Fin m → R) (hv : v ∈ cyclicCodeOfGenPoly m g) :
    ∃ v' : Fin n → R,
      v' ∈ cyclicCodeOfGenPoly n g ∧ (v ≠ 0 → v' ≠ 0) ∧ hammingNorm v' = hammingNorm v := by
  refine ⟨fun i ↦ v (Fin.cast hmn.symm i), ?_⟩; subst hmn; exact ⟨hv, id, rfl⟩

private lemma codewordToPoly_eq_sum {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    codewordToPoly v = ∑ i : Fin n, monomial (i : ℕ) (v i) :=
  congrArg (fun f : (Fin n → R) →ₗ[R] R[X] ↦ f v) (codewordToPoly_def n)

private lemma prod_range_sub_eq_factorial_mul_choose {F : Type*} [CommRing F] (k r : ℕ) :
    (∏ j ∈ Finset.range r, ((k : F) - (j : F))) = (Nat.factorial r : F) * (k.choose r : F) := by
  by_cases hkr : k < r
  · rw [Nat.choose_eq_zero_of_lt hkr, Nat.cast_zero, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hkr) (sub_self _)
  · push Not at hkr
    have hid : ∀ j ∈ Finset.range r, ((k : F) - (j : F)) = ((k - j : ℕ) : F) :=
      fun j hj ↦ (Nat.cast_sub (le_trans (Finset.mem_range.mp hj).le hkr)).symm
    rw [Finset.prod_congr rfl hid, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma card_support_ge_of_choose_moments {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] (hp : p.Prime) {q : ℕ} (hq : q < p) {u : Fin p → F}
    (hzero : ∀ r < q, ∑ k : Fin p, ((k : ℕ).choose r : F) * u k = 0)
    (hnz : ∑ k : Fin p, ((k : ℕ).choose q : F) * u k ≠ 0) :
    q + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ u k ≠ 0).card := by
  set S : Finset (Fin p) := Finset.univ.filter fun k : Fin p ↦ u k ≠ 0
  let P : ℕ → F[X] := fun r ↦ ∏ j ∈ Finset.range r, (X - C (j : F))
  have hP_monic : ∀ r, (P r).Monic := fun r ↦
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (j : F)
  have hP_deg : ∀ r, (P r).natDegree = r := fun r ↦ by
    simpa only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      using natDegree_prod_of_monic (Finset.range r) (fun j : ℕ ↦ X - C (j : F))
        fun j _ ↦ monic_X_sub_C (j : F)
  have hP_eval : ∀ r (k : Fin p),
      (P r).eval ((k : ℕ) : F) = (Nat.factorial r : F) * ((k : ℕ).choose r : F) := fun r k ↦ by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_range_sub_eq_factorial_mul_choose (F := F) k.1 r
  have hPr_zero : ∀ r < q, ∑ k : Fin p, (P r).eval ((k : ℕ) : F) * u k = 0 := fun r hr ↦ by
    rw [← mul_zero (Nat.factorial r : F), ← hzero r hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hP_eval, mul_assoc]
  have hpoly_zero : ∀ R : F[X], R.degree < (q : WithBot ℕ) →
      ∑ k : Fin p, R.eval ((k : ℕ) : F) * u k = 0 := by
    intro R
    induction hdeg : R.natDegree using Nat.strong_induction_on generalizing R with | ind d ih =>
    intro hR_lt; by_cases hR0 : R = 0
    · simp [hR0]
    · have hd_lt : d < q := hdeg ▸ (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr hR_lt
      let R' := R - C R.leadingCoeff * P d
      have hR'_deg_lt : R'.degree < R.degree := degree_sub_lt_left
        (by rw [degree_eq_natDegree hR0, hdeg, degree_C_mul (leadingCoeff_ne_zero.mpr hR0),
          degree_eq_natDegree (hP_monic d).ne_zero, hP_deg d])
        hR0 (by rw [leadingCoeff_mul, leadingCoeff_C, (hP_monic d).leadingCoeff, mul_one])
      have hR'_sum : ∑ k : Fin p, R'.eval ((k : ℕ) : F) * u k = 0 := by
        by_cases hR'0 : R' = 0
        · simp [hR'0]
        · exact ih R'.natDegree (hdeg ▸ Nat.cast_lt.mp (by
            rw [← degree_eq_natDegree hR'0, ← degree_eq_natDegree hR0]; exact hR'_deg_lt))
            R' rfl (lt_trans hR'_deg_lt hR_lt)
      rw [show R = R' + C R.leadingCoeff * P d by simp [R']]
      simp only [eval_add, eval_mul, eval_C, add_mul, Finset.sum_add_distrib, hR'_sum, zero_add,
        mul_assoc, ← Finset.mul_sum, hPr_zero d hd_lt, mul_zero]
  by_contra hlt
  let Q : F[X] := X ^ (q - S.card) * ∏ b ∈ S, (X - C ((b : ℕ) : F))
  have hQ_monic : Q.Monic :=
    (monic_X_pow _).mul (monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C ((b : ℕ) : F))
  have hQ_deg : Q.natDegree = q := by
    have hprod_deg : (∏ b ∈ S, (X - C ((b : ℕ) : F))).natDegree = S.card := by
      simpa only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] using
        natDegree_prod_of_monic S (fun b : Fin p ↦ X - C ((b : ℕ) : F))
          fun b _ ↦ monic_X_sub_C ((b : ℕ) : F)
    rw [show Q = X ^ (q - S.card) * ∏ b ∈ S, (X - C ((b : ℕ) : F)) from rfl,
      natDegree_mul (monic_X_pow (R := F) (q - S.card)).ne_zero
        (monic_prod_of_monic S _ fun b _ ↦ monic_X_sub_C ((b : ℕ) : F)).ne_zero,
      natDegree_X_pow, hprod_deg]; omega
  have hQ_sum : ∑ k : Fin p, Q.eval ((k : ℕ) : F) * u k = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : u k = 0
    · simp [hk]
    · dsimp only [Q]; rw [eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩ : k ∈ S)
          (by simp), mul_zero, zero_mul]
  have hdiff_deg : (P q - Q).degree < (q : WithBot ℕ) := by
    have hdeg_eq : (P q).degree = Q.degree := by
      rw [degree_eq_natDegree (hP_monic q).ne_zero, degree_eq_natDegree hQ_monic.ne_zero,
        hP_deg q, hQ_deg]
    simpa only [degree_eq_natDegree (hP_monic q).ne_zero, hP_deg q] using
      degree_sub_lt_left hdeg_eq (hP_monic q).ne_zero
        (by rw [(hP_monic q).leadingCoeff, hQ_monic.leadingCoeff])
  have hPq_zero : ∑ k : Fin p, (P q).eval ((k : ℕ) : F) * u k = 0 := by
    rw [show P q = Q + (P q - Q) by ring]
    simp only [eval_add, add_mul, Finset.sum_add_distrib, hQ_sum,
      hpoly_zero (P q - Q) hdiff_deg, zero_add]
  have hfac_sum : (Nat.factorial q : F) * ∑ k : Fin p, ((k : ℕ).choose q : F) * u k = 0 := by
    rw [← hPq_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hP_eval, mul_assoc]
  exact hnz ((mul_eq_zero.mp hfac_sum).resolve_left fun h0 ↦
    ((Nat.Prime.dvd_factorial hp).mp
      ((CharP.cast_eq_zero_iff F p (Nat.factorial q)).mp h0)).not_gt hq)

private lemma repeatedRoot_lower_bound {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] (hp : p.Prime) {η : ℕ} (hη : 0 < η) (hcop : Nat.Coprime η p) {a : F}
    (ha : a ≠ 0) :
    ∀ (s : ℕ) (g : F[X]), g ∣ (X ^ η - C a) ^ (p ^ s) →
      ∀ v ∈ cyclicCodeOfGenPoly (η * p ^ s) g, v ≠ 0 →
        ∃ t < p ^ s,
          let Cbar := cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t)
          0 < (Cbar : Set (Fin η → F)).hammingMinDist ∧
            basePWeight p t * (Cbar : Set (Fin η → F)).hammingMinDist ≤ hammingNorm v := by
  have hsq : Squarefree (X ^ η - C a) := squarefree_X_pow_sub_C_of_coprime hp hη hcop ha
  have hP0_ne : (X ^ η - C a : F[X]) ≠ 0 := hsq.ne_zero
  intro s; induction s with
  | zero =>
    intro g hg v hv hv0
    obtain ⟨v', hv'_mem, hv'_ne, hv'_norm⟩ :=
      reindex_cyclicCodeOfGenPoly (by simp : η * p ^ 0 = η) g v hv
    obtain ⟨u, hu⟩ := isUnit_of_dvd_unit (EuclideanDomain.gcd_dvd_right g 1) isUnit_one
    have hdiv : Associated (g / EuclideanDomain.gcd g ((X ^ η - C a) ^ 0)) g := ⟨u, by
      rw [pow_zero, ← hu, mul_comm]
      exact EuclideanDomain.mul_div_cancel' u.ne_zero (hu ▸ EuclideanDomain.gcd_dvd_left g 1)⟩
    have hsr : Associated (simpleRootGenPoly η a g 0) g :=
      simpleRootGenPoly_def η a g 0 ▸ (associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ _)
        (EuclideanDomain.dvd_gcd (hdiv.dvd.trans (by simpa using hg)) dvd_rfl)).trans hdiv
    refine ⟨0, by simp, ?_⟩; dsimp only
    rw [cyclicCodeOfGenPoly_eq_of_associated hsr, basePWeight_zero, one_mul, ← hv'_norm]
    exact ⟨(Set.hammingMinDist_pos_iff).mpr ⟨0, Submodule.zero_mem _, v', hv'_mem,
      (hv'_ne hv0).symm⟩, Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv'_mem
      (hv'_ne hv0)⟩
  | succ s ih =>
    intro g hg v hv hv0
    let M := η * p ^ s
    obtain ⟨v', hv'_mem, hv'_ne', hv'_norm⟩ := reindex_cyclicCodeOfGenPoly
      (by dsimp [M]; rw [pow_succ']; ring : η * p ^ (s + 1) = p * M) g v hv
    have hv'0 : v' ≠ 0 := hv'_ne' hv0
    let P : F[X] := (X ^ η - C a) ^ (p ^ s); let μ : F := a ^ (p ^ s)
    have hP_eq : P = X ^ M - C μ := X_pow_sub_C_pow_prime_pow hp η s a
    have hP_ne : P ≠ 0 := pow_ne_zero _ hP0_ne
    have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero p hP_ne)
      ((by dsimp [P]; rw [← pow_mul, pow_succ] : P ^ p = (X ^ η - C a) ^ (p ^ (s + 1))).symm ▸ hg)
    let w : Fin p → Fin M → F := fun k ℓ ↦ v' (finProdFinEquiv (k, ℓ))
    have hw_norm : hammingNorm v' = ∑ k : Fin p, hammingNorm (w k) := by
      rw [← Equiv.hammingNorm_comp finProdFinEquiv v']
      simp only [hammingNorm, Finset.card_filter, Function.comp_apply, Fintype.sum_prod_type]; rfl
    let c : F[X] := codewordToPoly v'
    have hc_ne : c ≠ 0 := fun h ↦ hv'0 (codewordToPoly_injective (h.trans (map_zero _).symm))
    have hc_dvd : g ∣ c := mem_cyclicCodeOfGenPoly.mp hv'_mem
    have hc_decomp : c = ∑ k : Fin p, codewordToPoly (w k) * X ^ (k.1 * M) := by
      dsimp only [c]; simp only [codewordToPoly_eq_sum]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hidx : (finProdFinEquiv (k, ℓ) : ℕ) = ℓ.1 + k.1 * M := by
          dsimp [finProdFinEquiv]; ring
        rw [hidx, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
          add_comm ℓ.1 (k.1 * M)]
    let vTilde : ℕ → Fin M → F := fun r ↦ ∑ k : Fin p, ((k.1.choose r : F) * μ ^ (k.1 - r)) • w k
    let cTilde : ℕ → F[X] := fun r ↦ codewordToPoly (vTilde r)
    have hc_in_P : c = ∑ r ∈ Finset.range p, P ^ r * cTilde r := by
      have hXM_pow : ∀ k : Fin p, X ^ (k.1 * M) =
          ∑ r ∈ Finset.range p, C ((k.1.choose r : F) * μ ^ (k.1 - r)) * P ^ r := fun k ↦ by
        rw [mul_comm k.1 M, pow_mul, show X ^ M = P + C μ by rw [hP_eq]; ring,
          (Commute.all P (C μ)).add_pow k.1,
          ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.2))]
        · exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, ← map_pow, ← C_eq_natCast]; ring
        · intro r _ hr; rw [Finset.mem_range, not_lt] at hr
          rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul, map_zero, zero_mul]
      calc c = ∑ k : Fin p, ∑ r ∈ Finset.range p,
              P ^ r * (C ((k.1.choose r : F) * μ ^ (k.1 - r)) * codewordToPoly (w k)) := by
            rw [hc_decomp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hXM_pow k, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r ∈ Finset.range p, P ^ r * cTilde r := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [cTilde, vTilde, map_sum, LinearMap.map_smul, smul_eq_C_mul, Finset.mul_sum]
    have hnonempty : ((Finset.range p).filter fun r ↦ cTilde r ≠ 0).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hc_ne (hc_in_P ▸ Finset.sum_eq_zero fun r hr ↦ by
        have hr0 : cTilde r = 0 := by_contra fun hne ↦ Finset.notMem_empty r
          (hempty ▸ Finset.mem_filter.mpr ⟨hr, hne⟩)
        rw [hr0, mul_zero])
    let q := ((Finset.range p).filter fun r ↦ cTilde r ≠ 0).min' hnonempty
    have hq_mem := Finset.min'_mem _ hnonempty
    have hq_lt : q < p := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
    have hvq_ne : vTilde q ≠ 0 := fun h ↦
      (Finset.mem_filter.mp hq_mem).2 (by dsimp [cTilde]; rw [h, map_zero])
    have hvr_zero : ∀ r < q, vTilde r = 0 := fun r hr ↦ codewordToPoly_injective <| by
      rw [map_zero]; exact by_contra fun hne ↦ (Finset.min'_le _ r
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hr hq_lt), hne⟩)).not_gt hr
    have hq_bound : (q + 1) * hammingNorm (vTilde q) ≤ hammingNorm v' := by
      have hcoord : ∀ ℓ : Fin M, vTilde q ℓ ≠ 0 →
          q + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ w k ℓ ≠ 0).card := by
        intro ℓ hℓ; let u : Fin p → F := fun k ↦ μ ^ k.1 * w k ℓ
        have hμ_ne : ∀ r, μ ^ r ≠ 0 := fun r ↦ pow_ne_zero r (pow_ne_zero _ ha)
        have hv_coeff : ∀ r,
            vTilde r ℓ = (μ ^ r)⁻¹ * ∑ k : Fin p, ((k : ℕ).choose r : F) * u k := fun r ↦ by
          simp only [vTilde, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hrk : r ≤ k.1
          · dsimp [u]; rw [← inv_mul_cancel_left₀ (hμ_ne r) (μ ^ (k.1 - r)), ← pow_add,
              Nat.add_sub_cancel' hrk]; ring
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul,
              zero_mul, mul_zero]
        have hzero : ∀ r < q, ∑ k : Fin p, ((k : ℕ).choose r : F) * u k = 0 := fun r hr ↦ by
          have hv0' := congrFun (hvr_zero r hr) ℓ; rw [hv_coeff r, Pi.zero_apply] at hv0'
          exact (mul_eq_zero.mp hv0').resolve_left (inv_ne_zero (hμ_ne r))
        rw [← show (Finset.univ.filter fun k : Fin p ↦ u k ≠ 0) =
            Finset.univ.filter fun k : Fin p ↦ w k ℓ ≠ 0 by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, ne_eq, mul_eq_zero,
            hμ_ne k.1, false_or]]
        exact card_support_ge_of_choose_moments hp hq_lt hzero
          fun hsum0 ↦ hℓ (by rw [hv_coeff q, hsum0, mul_zero])
      calc (q + 1) * hammingNorm (vTilde q)
          = ∑ _ ∈ Finset.univ.filter (fun ℓ : Fin M ↦ vTilde q ℓ ≠ 0), (q + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, hammingNorm]
        _ ≤ ∑ ℓ : Fin M, (Finset.univ.filter fun k : Fin p ↦ w k ℓ ≠ 0).card :=
            (Finset.sum_le_sum fun ℓ hℓ ↦ hcoord ℓ (Finset.mem_filter.mp hℓ).2).trans
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = hammingNorm v' := by
            rw [hw_norm]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.card_filter _ _).symm
    let cRem := ∑ r ∈ Finset.Ico (q + 1) p, P ^ (r - q) * cTilde r
    have hP_dvd_rem : P ∣ cRem := Finset.dvd_sum fun r hr ↦
      dvd_mul_of_dvd_left (dvd_pow_self P (Nat.sub_pos_of_lt (Finset.mem_Ico.mp hr).1).ne') _
    have hc_fac : c = P ^ q * (cTilde q + cRem) := by
      rw [hc_in_P, ← Finset.sum_range_add_sum_Ico _ hq_lt.le, Finset.sum_eq_zero fun r hr ↦ by
        rw [show cTilde r = 0 by
          dsimp [cTilde]; rw [hvr_zero r (Finset.mem_range.mp hr), map_zero], mul_zero],
        zero_add, Finset.sum_eq_sum_Ico_succ_bot hq_lt, mul_add]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ by
        rw [← mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (le_trans (Nat.le_succ q) (Finset.mem_Ico.mp hr).1)]
    let d := EuclideanDomain.gcd g (P ^ q); let h := EuclideanDomain.gcd (g / d) P
    have hd0 : d ≠ 0 := fun h0 ↦ hg0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hPq0 : P ^ q ≠ 0 := pow_ne_zero q hP_ne
    have hg_eq_mul : d * (g / d) = g :=
      EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left g (P ^ q))
    have hgd_dvd_sum : g / d ∣ cTilde q + cRem := by
      have hcop_div : IsCoprime (g / d) (P ^ q / d) := by
        let _ := EuclideanDomain.gcdMonoid F[X]; exact isCoprime_div_gcd_div_gcd hPq0
      refine hcop_div.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hd0).mp ?_)
      rw [hg_eq_mul, ← mul_assoc,
        EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_right g (P ^ q)), ← hc_fac]
      exact hc_dvd
    have hh_dvd_P : h ∣ P := EuclideanDomain.gcd_dvd_right _ _
    have hh_dvd_cq : h ∣ cTilde q := by
      simpa using dvd_sub ((EuclideanDomain.gcd_dvd_left _ _).trans hgd_dvd_sum)
        (hh_dvd_P.trans hP_dvd_rem)
    obtain ⟨t', ht', hpos', hle'⟩ :=
      ih h hh_dvd_P (vTilde q) (mem_cyclicCodeOfGenPoly.mpr hh_dvd_cq) hvq_ne
    have hsr_eq : Associated (simpleRootGenPoly η a h t')
        (simpleRootGenPoly η a g (q * p ^ s + t')) := by
      have hh0 : h ≠ 0 := ne_zero_of_dvd_ne_zero hP_ne hh_dvd_P
      have hsr_h_ne := ne_zero_of_dvd_ne_zero hP0_ne (simpleRootGenPoly_dvd η a h t')
      have hsr_g_ne :=
        ne_zero_of_dvd_ne_zero hP0_ne (simpleRootGenPoly_dvd η a g (q * p ^ s + t'))
      refine (UniqueFactorizationMonoid.associated_iff_multiplicity_eq hsr_h_ne hsr_g_ne).mpr
        fun m hm_prime ↦ multiplicity_eq_of_squarefree_iff hm_prime
          (FiniteMultiplicity.of_prime_left hm_prime hsr_h_ne)
          (FiniteMultiplicity.of_prime_left hm_prime hsr_g_ne)
          (hsq.squarefree_of_dvd (simpleRootGenPoly_dvd η a h t'))
          (hsq.squarefree_of_dvd (simpleRootGenPoly_dvd η a g (q * p ^ s + t'))) ?_
      rw [irreducible_dvd_simpleRootGenPoly_iff hsq hh0 hm_prime.irreducible,
        irreducible_dvd_simpleRootGenPoly_iff hsq hg0 hm_prime.irreducible]
      refine and_congr_right fun hmP0 ↦ ?_
      have hfm := fun x (hx : x ≠ 0) ↦ FiniteMultiplicity.of_prime_left hm_prime hx
      have hgd0 : g / d ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hg_eq_mul; exact hg0 hg_eq_mul.symm
      have hmP_mult : multiplicity m P = p ^ s := by
        rw [multiplicity_pow hm_prime,
          multiplicity_eq_one_of_squarefree_dvd hsq hm_prime (hfm _ hP0_ne) hmP0, mul_one]
      have hm_h : multiplicity m h = min (multiplicity m g - q * p ^ s) (p ^ s) := by
        rw [multiplicity_gcd_eq_min hm_prime hgd0 hP_ne, multiplicity_div_gcd hm_prime hg0 hPq0,
          multiplicity_pow hm_prime, hmP_mult]
      rw [(hfm _ hh0).emultiplicity_eq_multiplicity, (hfm _ hg0).emultiplicity_eq_multiplicity,
        Nat.cast_lt, Nat.cast_lt, hm_h]; omega
    refine ⟨q * p ^ s + t', by rw [pow_succ']; nlinarith, ?_⟩
    dsimp only; rw [← cyclicCodeOfGenPoly_eq_of_associated hsr_eq,
      basePWeight_add_mul_pow hp.one_lt hq_lt ht', mul_assoc]
    exact ⟨hpos', (Nat.mul_le_mul_left _ hle').trans (hq_bound.trans hv'_norm.le)⟩

private lemma support_mul_card_le {R : Type*} [Semiring R] (f g : R[X]) :
    (f * g).support.card ≤ f.support.card * g.support.card := by
  classical
  have hsub : (f * g).support ⊆ (f.support ×ˢ g.support).image fun x ↦ x.1 + x.2 := by
    intro k hk; rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hk
    obtain ⟨⟨i, j⟩, hij_mem, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hij_ne),
        Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hij_ne)⟩,
      Finset.mem_antidiagonal.mp hij_mem⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)

private lemma support_X_pow_sub_C_pow_card_le {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) (η : ℕ) (a : F) (m t : ℕ) (ht : t < p ^ m) :
    ((X ^ η - C a) ^ t).support.card ≤ basePWeight p t := by
  classical
  induction m generalizing t with
  | zero =>
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht; rw [pow_zero, basePWeight_zero]
    exact (Finset.card_le_card (fun n hn ↦ by
      by_contra h0; simp_all [Polynomial.coeff_one] : (1 : F[X]).support ⊆ {0})).trans
      (Finset.card_singleton 0).le
  | succ m ih =>
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    let q := t / p ^ m; let r := t % p ^ m
    have hq_lt : q < p := (Nat.div_lt_iff_lt_mul hpm_pos).mpr (by rwa [← pow_succ'])
    have hr_lt : r < p ^ m := Nat.mod_lt t hpm_pos
    have ht_eq : q * p ^ m + r = t := by have := Nat.div_add_mod t (p ^ m); dsimp [q, r]; linarith
    have hpow_split : (X ^ η - C a) ^ t =
        ((X ^ (η * p ^ m) - C (a ^ (p ^ m))) ^ q) * (X ^ η - C a) ^ r := by
      rw [← ht_eq, pow_add, mul_comm q (p ^ m), pow_mul, X_pow_sub_C_pow_prime_pow hp]
    have hPq_card : ((X ^ (η * p ^ m) - C (a ^ (p ^ m))) ^ q).support.card ≤ q + 1 := by
      have hexp : (X ^ (η * p ^ m) - C (a ^ (p ^ m))) ^ q = ∑ j ∈ Finset.range (q + 1),
          C ((-a ^ (p ^ m)) ^ (q - j) * (q.choose j : F)) * X ^ (j * (η * p ^ m)) := by
        rw [sub_eq_add_neg, ← map_neg,
          (Commute.all (X ^ (η * p ^ m)) (C (-a ^ (p ^ m)))).add_pow q]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← pow_mul, mul_comm (η * p ^ m) j, ← map_pow, ← C_eq_natCast, mul_assoc, ← map_mul,
            mul_comm (X ^ _)]
      have hsub : ((X ^ (η * p ^ m) - C (a ^ (p ^ m))) ^ q).support ⊆
          (Finset.range (q + 1)).image (· * (η * p ^ m)) := by
        intro n hn; rw [hexp, Polynomial.mem_support_iff, finsetSum_coeff] at hn
        obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        rw [coeff_C_mul_X_pow] at hj_ne; split_ifs at hj_ne with heq
        · exact Finset.mem_image.mpr ⟨j, hj, heq.symm⟩
        · exact absurd rfl hj_ne
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)
    rw [hpow_split, ← ht_eq, basePWeight_add_mul_pow hp.one_lt hq_lt hr_lt]
    exact (support_mul_card_le _ _).trans (Nat.mul_le_mul hPq_card (ih r hr_lt))

private lemma support_mod_X_pow_sub_C_card_le {F : Type*} [Field F] {N : ℕ} (hN : 0 < N)
    (μ : F) (h : F[X]) : (h % (X ^ N - C μ)).support.card ≤ h.support.card := by
  classical
  let grem : F[X] := ∑ k ∈ h.support, monomial (k % N) (h.coeff k * μ ^ (k / N))
  have hdvd : X ^ N - C μ ∣ h - grem := by
    have hsum : h - grem =
        ∑ k ∈ h.support, C (h.coeff k) * (X ^ k - C (μ ^ (k / N)) * X ^ (k % N)) := by
      conv_lhs => arg 1; rw [Polynomial.as_sum_support_C_mul_X_pow h]
      dsimp [grem]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← C_mul_X_pow_eq_monomial, map_mul]; ring
    rw [hsum]; refine Finset.dvd_sum fun k _ ↦ ?_
    have hsub_eq : X ^ k - C (μ ^ (k / N)) * X ^ (k % N) =
        ((X ^ N) ^ (k / N) - (C μ) ^ (k / N)) * X ^ (k % N) := by
      nth_rw 1 [(Nat.div_add_mod k N).symm]; rw [pow_add, pow_mul, map_pow]; ring
    rw [hsub_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (sub_dvd_pow_sub_pow (X ^ N) (C μ) _) _) _
  have hgrem_deg : grem.degree < (X ^ N - C μ).degree := by
    rw [degree_X_pow_sub_C hN μ]
    refine (Polynomial.degree_lt_iff_coeff_zero grem N).mpr fun n hn ↦ ?_
    dsimp [grem]; rw [finsetSum_coeff]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeff_monomial_apply]; split_ifs with heq
    · have : k % N < N := Nat.mod_lt k hN; omega
    · rfl
  have hmod_eq : h % (X ^ N - C μ) = grem := by
    rw [Polynomial.mod_eq_of_dvd_sub hdvd,
      Polynomial.mod_eq_self_iff (monic_X_pow_sub_C μ hN.ne').ne_zero]; exact hgrem_deg
  have hsub : grem.support ⊆ h.support.image (· % N) := by
    intro n hn; rw [Polynomial.mem_support_iff, finsetSum_coeff] at hn
    obtain ⟨k, hk, hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [coeff_monomial_apply] at hkn; split_ifs at hkn with heq
    · exact Finset.mem_image.mpr ⟨k, hk, heq⟩
    · exact absurd rfl hkn
  rw [hmod_eq]; exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma toAddSubgroup_ne_bot_of_ne_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S ≠ ⊥) : S.toAddSubgroup ≠ ⊥ := fun hbot ↦
  hS (Submodule.ext fun x ↦ by
    simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot x)

private lemma toAddSubgroup_ne_bot_of_hammingMinDist_pos {R ι : Type*} [Ring R] [Fintype ι]
    [DecidableEq R] {S : Submodule R (ι → R)} (hpos : 0 < (S : Set (ι → R)).hammingMinDist) :
    S.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
  rw [Set.hammingMinDist_pos_iff] at hpos; obtain ⟨x, hx, y, hy, hxy⟩ := hpos
  exact hxy ((AddSubgroup.mem_bot.mp (hbot ▸ hx)).trans (AddSubgroup.mem_bot.mp (hbot ▸ hy)).symm)

private lemma repeatedRoot_upper_bound {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] (hp : p.Prime) {η s : ℕ} (hη : 0 < η) (hcop : Nat.Coprime η p) {a : F}
    (ha : a ≠ 0) {g : F[X]} (hg : g ∣ (X ^ η - C a) ^ (p ^ s)) {t : ℕ} (ht : t < p ^ s)
    (hpos : 0 < (cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t) :
      Set (Fin η → F)).hammingMinDist) :
    (cyclicCodeOfGenPoly (η * p ^ s) g : Set (Fin (η * p ^ s) → F)).hammingMinDist ≤
      basePWeight p t *
        (cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t) : Set (Fin η → F)).hammingMinDist := by
  classical
  have hsq : Squarefree (X ^ η - C a) := squarefree_X_pow_sub_C_of_coprime hp hη hcop ha
  have hP0_ne : (X ^ η - C a : F[X]) ≠ 0 := hsq.ne_zero
  let Cbar := cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t)
  obtain ⟨wBar, hwBar_mem, hwBar_ne, hwBar_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (toAddSubgroup_ne_bot_of_hammingMinDist_pos hpos)
  let w : F[X] := codewordToPoly wBar; let N := η * p ^ s
  have hN_pos : 0 < N := Nat.mul_pos hη (pow_pos hp.pos s); have : NeZero N := ⟨hN_pos.ne'⟩
  let P : F[X] := (X ^ η - C a) ^ (p ^ s)
  have hP_eq : P = X ^ N - C (a ^ (p ^ s)) := X_pow_sub_C_pow_prime_pow hp η s a
  have hP_ne : P ≠ 0 := pow_ne_zero _ hP0_ne
  let c := (X ^ η - C a) ^ t * w ^ (p ^ s); let cRed := c % P
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero hP_ne hg
  have hg_dvd_c : g ∣ c := by
    refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hg_ne).mpr fun m hm_prime ↦ ?_
    by_cases hmP0 : m ∣ X ^ η - C a
    · have hmP0_1 := emultiplicity_eq_one_of_squarefree_dvd hsq hm_prime.irreducible hmP0
      have hm_le_ps : emultiplicity m g ≤ (p ^ s : ℕ) :=
        (emultiplicity_le_emultiplicity_of_dvd_right hg).trans_eq
          (by rw [emultiplicity_pow hm_prime, hmP0_1, mul_one])
      have he_c : emultiplicity m c = (t : ℕ∞) + (p ^ s : ℕ) * emultiplicity m w := by
        dsimp [c]; rw [emultiplicity_mul hm_prime, emultiplicity_pow hm_prime,
          emultiplicity_pow hm_prime, hmP0_1, mul_one]
      rw [he_c]; by_cases hgt : emultiplicity m g ≤ t
      · exact hgt.trans le_self_add
      · have hm_w : m ∣ w := ((irreducible_dvd_simpleRootGenPoly_iff hsq hg_ne
            hm_prime.irreducible).mpr ⟨hmP0, lt_of_not_ge hgt⟩).trans
          (mem_cyclicCodeOfGenPoly.mp hwBar_mem)
        exact hm_le_ps.trans ((by rw [mul_one] : ((p ^ s : ℕ) : ℕ∞) ≤ _).trans
          (mul_le_mul_right (Order.one_le_iff_pos.mpr (dvd_iff_emultiplicity_pos.mpr hm_w)) _
            |>.trans le_add_self))
    · simp [emultiplicity_eq_zero.mpr fun h ↦ hmP0 (hm_prime.dvd_of_dvd_pow (h.trans hg))]
  have hcRed_ne : cRed ≠ 0 := fun h0 ↦ by
    have hsub : P = (X ^ η - C a) ^ t * (X ^ η - C a) ^ (p ^ s - t) := by
      dsimp [P]; rw [← pow_add, Nat.add_sub_cancel' ht.le]
    have hP0_dvd_w := (hsq.dvd_pow_iff_dvd (pow_ne_zero s hp.ne_zero)).mp
      ((dvd_pow_self _ (Nat.sub_pos_of_lt ht).ne').trans
        ((mul_dvd_mul_iff_left (pow_ne_zero t hP0_ne)).mp
          (hsub ▸ EuclideanDomain.mod_eq_zero.mp h0)))
    have : NeZero η := ⟨hη.ne'⟩
    exact hwBar_ne ((Submodule.mem_bot F).mp <|
      (cyclicCodeOfGenPoly_X_pow_sub_C η a).symm ▸ mem_cyclicCodeOfGenPoly.mpr hP0_dvd_w)
  have hcRed_deg : cRed.degree < (N : WithBot ℕ) := by
    rw [← show P.degree = (N : WithBot ℕ) by rw [hP_eq, degree_X_pow_sub_C hN_pos]]
    exact Polynomial.degree_mod_lt c hP_ne
  let v := polyToCodeword N cRed
  have hv_mem : v ∈ cyclicCodeOfGenPoly N g := polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    hcRed_deg ((EuclideanDomain.dvd_mod_iff hg).mpr hg_dvd_c)
  have hv_ne : v ≠ 0 := fun h ↦ hcRed_ne (by
    rw [← codewordToPoly_polyToCodeword_of_degree_lt hcRed_deg]; change codewordToPoly v = 0
    rw [h, map_zero])
  have hv_norm : hammingNorm v ≤ cRed.support.card := by
    have hsub : Finset.univ.filter (fun i : Fin N ↦ v i ≠ 0) ⊆
        cRed.support.attach.image fun k ↦ Fin.ofNat N k.1 := fun i hi ↦
      Finset.mem_image.mpr ⟨⟨(i : ℕ), Polynomial.mem_support_iff.mpr
        (by simpa [v, polyToCodeword_apply] using (Finset.mem_filter.mp hi).2)⟩,
        Finset.mem_attach _ _, Fin.ext (by simp)⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_attach.le)
  have hwpow_card : (w ^ (p ^ s)).support.card ≤ hammingNorm wBar := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hw_pow : w ^ (p ^ s) = ∑ j : Fin η, monomial (j.1 * p ^ s) (wBar j ^ (p ^ s)) := by
      dsimp only [w]; rw [codewordToPoly_eq_sum, sum_pow_char_pow]
      exact Finset.sum_congr rfl fun j _ ↦ monomial_pow _ _ _
    have hsub : (w ^ (p ^ s)).support ⊆
        (Finset.univ.filter fun j : Fin η ↦ wBar j ≠ 0).image fun j ↦ j.1 * p ^ s := by
      intro n hn; rw [hw_pow, Polynomial.mem_support_iff, finsetSum_coeff] at hn
      obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [coeff_monomial_apply] at hj_ne; split_ifs at hj_ne with heq
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 ↦
          hj_ne (by rw [h0, zero_pow (pow_ne_zero s hp.ne_zero)])⟩, heq⟩
      · exact absurd rfl hj_ne
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcRed_le : cRed.support.card ≤ c.support.card := by
    simpa [cRed, hP_eq] using support_mod_X_pow_sub_C_card_le hN_pos (a ^ (p ^ s)) c
  have hcRed_card : cRed.support.card ≤ basePWeight p t * hammingNorm wBar :=
    hcRed_le.trans ((support_mul_card_le _ _).trans
      (Nat.mul_le_mul (support_X_pow_sub_C_pow_card_le hp η a s t ht) hwpow_card))
  have hmin_eq : hammingNorm wBar = (Cbar : Set (Fin η → F)).hammingMinDist := hwBar_norm
  rw [← hmin_eq]
  exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv_mem hv_ne).trans
    (hv_norm.trans hcRed_card)

private lemma dvd_of_cyclicCodeOfGenPoly_eq_bot {F : Type*} [Field F] {η : ℕ} (hη : 0 < η)
    {a : F} {g : F[X]} (hg : g ∣ X ^ η - C a) (hbot : cyclicCodeOfGenPoly η g = ⊥) :
    X ^ η - C a ∣ g := by
  have hP0_ne : (X ^ η - C a : F[X]) ≠ 0 := (monic_X_pow_sub_C a hη.ne').ne_zero
  have : NeZero η := ⟨hη.ne'⟩
  have hfr := finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C (a := a) hg
  rw [hbot, finrank_bot] at hfr
  obtain ⟨q, hq⟩ := hg; have hq0 : q ≠ 0 := fun h0 ↦ hP0_ne (by simpa [h0] using hq)
  have hdeg_sum := natDegree_mul (ne_zero_of_dvd_ne_zero hP0_ne ⟨q, hq⟩) hq0
  rw [← hq, natDegree_X_pow_sub_C] at hdeg_sum
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : q.natDegree = 0)
  have hc0 : c ≠ 0 := fun h0 ↦ hq0 (by rw [← hc, h0, map_zero])
  exact ⟨C c⁻¹, by rw [hq, ← hc, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, C_1, mul_one]⟩

private lemma X_pow_sub_C_dvd_simpleRootGenPoly_iff {F : Type*} [Field F] [DecidableEq F]
    {η : ℕ} {a : F} (hsq : Squarefree (X ^ η - C a)) {g : F[X]} (hg : g ≠ 0) (t : ℕ) :
    X ^ η - C a ∣ simpleRootGenPoly η a g t ↔ (X ^ η - C a) ^ (t + 1) ∣ g := by
  have hP0_ne : (X ^ η - C a : F[X]) ≠ 0 := hsq.ne_zero
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hP0_ne,
    UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero (t + 1) hP0_ne)]
  refine forall₂_congr fun m hm_prime ↦ ?_
  by_cases hmP0 : m ∣ X ^ η - C a
  · have h1 := emultiplicity_eq_one_of_squarefree_dvd hsq hm_prime.irreducible hmP0
    have hfm_g := FiniteMultiplicity.of_prime_left hm_prime hg
    rw [emultiplicity_pow hm_prime, h1, mul_one, Order.one_le_iff_pos, dvd_iff_emultiplicity_pos,
      irreducible_dvd_simpleRootGenPoly_iff hsq hg hm_prime.irreducible, and_iff_right hmP0,
      hfm_g.emultiplicity_eq_multiplicity, Nat.cast_lt, Nat.cast_le]; omega
  · simp [emultiplicity_eq_zero.mpr hmP0,
      emultiplicity_eq_zero.mpr fun h ↦ hmP0 (hm_prime.dvd_of_dvd_pow h)]

/-- **Castagnoli–Massey–Schoeller–von Seemann (1991) theorem**: over a field `F` of prime
characteristic `p`, for `0 < η` with `Nat.Coprime η p`, `a ≠ 0`, and
`g ∣ (X ^ η - C a) ^ (p ^ s)`, the minimum Hamming distance of `cyclicCodeOfGenPoly (η * p ^ s) g`
equals `sInf {basePWeight p t * d(Cbar_t) | t < p ^ s, 0 < d(Cbar_t)}`, where
`Cbar_t := cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t)`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_repeatedRoot {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} [CharP F p] (hp : p.Prime) {η s : ℕ} (hη : 0 < η) (hcop : Nat.Coprime η p)
    {a : F} (ha : a ≠ 0) {g : F[X]} (hg : g ∣ (X ^ η - C a) ^ (p ^ s)) :
    (cyclicCodeOfGenPoly (η * p ^ s) g : Set (Fin (η * p ^ s) → F)).hammingMinDist =
      sInf {d : ℕ | ∃ t < p ^ s,
        let Cbar := cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t)
        0 < (Cbar : Set (Fin η → F)).hammingMinDist ∧
        d = basePWeight p t * (Cbar : Set (Fin η → F)).hammingMinDist} := by
  let code := cyclicCodeOfGenPoly (η * p ^ s) g
  let S : Set ℕ := {d : ℕ | ∃ t < p ^ s,
    let Cbar := cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t)
    0 < (Cbar : Set (Fin η → F)).hammingMinDist ∧
    d = basePWeight p t * (Cbar : Set (Fin η → F)).hammingMinDist}
  change (code : Set (Fin (η * p ^ s) → F)).hammingMinDist = sInf S
  have hsq := squarefree_X_pow_sub_C_of_coprime hp hη hcop ha
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hsq.ne_zero) hg
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s; have hN_pos : 0 < η * p ^ s := mul_pos hη hps_pos
  by_cases hCbot : code = ⊥
  · have hP_pow_dvd : (X ^ η - C a) ^ (p ^ s) ∣ g := by
      rw [X_pow_sub_C_pow_prime_pow hp] at hg ⊢
      exact dvd_of_cyclicCodeOfGenPoly_eq_bot hN_pos hg hCbot
    have hS_empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun d ⟨t, ht, hpos, _⟩ ↦ by
      have : NeZero η := ⟨hη.ne'⟩
      have hCbar_bot : cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t) = ⊥ := eq_bot_iff.mpr
        ((cyclicCodeOfGenPoly_antitone ((X_pow_sub_C_dvd_simpleRootGenPoly_iff hsq hg_ne t).mpr
          ((pow_dvd_pow _ (Nat.succ_le_of_lt ht)).trans hP_pow_dvd))).trans
          (cyclicCodeOfGenPoly_X_pow_sub_C η a).le)
      rw [hCbar_bot, Submodule.bot_coe, Set.hammingMinDist_singleton] at hpos; omega
    rw [hCbot, Submodule.bot_coe, Set.hammingMinDist_singleton, hS_empty, Nat.sInf_empty]
  · obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot_of_ne_bot hCbot)
    obtain ⟨t₀, ht₀, hpos₀, hle₀⟩ := repeatedRoot_lower_bound hp hη hcop ha s g hg v hv_mem hv_ne
    have hS_ne : S.Nonempty := by
      let t₁ := p ^ s - 1
      have hsr_ne : ¬ X ^ η - C a ∣ simpleRootGenPoly η a g t₁ := fun hdvd ↦ by
        have hP_pow : (X ^ η - C a) ^ (p ^ s) ∣ g := by
          simpa only [t₁, Nat.sub_add_cancel hps_pos] using
            (X_pow_sub_C_dvd_simpleRootGenPoly_iff hsq hg_ne t₁).mp hdvd
        have : NeZero (η * p ^ s) := ⟨hN_pos.ne'⟩
        exact hCbot (eq_bot_iff.mpr <| (cyclicCodeOfGenPoly_antitone hP_pow).trans <| by
          rw [X_pow_sub_C_pow_prime_pow hp, cyclicCodeOfGenPoly_X_pow_sub_C])
      have hne1 : cyclicCodeOfGenPoly η (simpleRootGenPoly η a g t₁) ≠ ⊥ := fun hbot ↦
        hsr_ne (dvd_of_cyclicCodeOfGenPoly_eq_bot hη (simpleRootGenPoly_dvd η a g t₁) hbot)
      obtain ⟨w, hw_mem, hw_ne⟩ := (cyclicCodeOfGenPoly η
        (simpleRootGenPoly η a g t₁)).toAddSubgroup.bot_or_exists_ne_zero.resolve_left
        (toAddSubgroup_ne_bot_of_ne_bot hne1)
      exact ⟨_, t₁, Nat.sub_lt hps_pos one_pos, (Set.hammingMinDist_pos_iff).mpr
        ⟨0, Submodule.zero_mem _, w, hw_mem, hw_ne.symm⟩, rfl⟩
    refine le_antisymm (le_csInf hS_ne ?_)
      (((Nat.sInf_le (s := S) ⟨t₀, ht₀, hpos₀, rfl⟩).trans hle₀).trans hv_norm.le)
    rintro d ⟨t, ht, hpos, rfl⟩; exact repeatedRoot_upper_bound hp hη hcop ha hg ht hpos

/-- López-Permouth–Ozadam–Dinh binomial-power specialization (`sInf` form). -/
theorem hammingMinDist_cyclicCodeOfGenPoly_binomial_pow_eq_sInf {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime) {η s i : ℕ} (hη : 0 < η)
    (hcop : Nat.Coprime η p) {a : F} (ha : a ≠ 0) (hi : i ≤ p ^ s) :
    (cyclicCodeOfGenPoly (η * p ^ s) ((X ^ η - C a) ^ i) :
      Set (Fin (η * p ^ s) → F)).hammingMinDist =
      sInf {w : ℕ | ∃ t, i ≤ t ∧ t < p ^ s ∧ basePWeight p t = w} := by
  rw [hammingMinDist_cyclicCodeOfGenPoly_repeatedRoot hp hη hcop ha (pow_dvd_pow _ hi)]
  congr 1; ext d; constructor
  · rintro ⟨t, ht, hpos, rfl⟩
    by_cases hti : t < i
    · rw [cyclicCodeOfGenPoly_simpleRootGenPoly_pow_lt hη a hti, Submodule.bot_coe,
        Set.hammingMinDist_singleton] at hpos; omega
    · rw [cyclicCodeOfGenPoly_simpleRootGenPoly_pow_ge hη a (Nat.le_of_not_lt hti),
        ← cyclicCodeOfGenPoly_one, hammingMinDist_cyclicCodeOfGenPoly_one hη]
      exact ⟨t, Nat.le_of_not_lt hti, ht, (mul_one _).symm⟩
  · rintro ⟨t, hit, ht, rfl⟩; refine ⟨t, ht, ?_⟩; dsimp only
    rw [cyclicCodeOfGenPoly_simpleRootGenPoly_pow_ge hη a hit, ← cyclicCodeOfGenPoly_one,
      hammingMinDist_cyclicCodeOfGenPoly_one hη, mul_one]; exact ⟨Nat.one_pos, rfl⟩

/-- **López-Permouth–Ozadam–Dinh theorem** for binomial-power repeated-root constacyclic codes
(`1 ≤ i < p ^ s`). -/
theorem hammingMinDist_cyclicCodeOfGenPoly_binomial_pow {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} [CharP F p] (hp : p.Prime) {η s i : ℕ} (hη : 0 < η) (hcop : Nat.Coprime η p)
    {a : F} (ha : a ≠ 0) (hi1 : 1 ≤ i) (hi2 : i < p ^ s) :
    let ν := Nat.log p (p ^ s - i) + 1
    let τ := (p ^ s - i) / p ^ (ν - 1)
    (cyclicCodeOfGenPoly (η * p ^ s) ((X ^ η - C a) ^ i) :
      Set (Fin (η * p ^ s) → F)).hammingMinDist = (p - τ + 1) * p ^ (s - ν) :=
  (hammingMinDist_cyclicCodeOfGenPoly_binomial_pow_eq_sInf hp hη hcop ha hi2.le).trans
    (sInf_basePWeight_Ico hp.one_lt hi1 hi2)

/-- Two-linear-factor repeated-root minimum distance (`sInf` form) for
`g = (X - C δ) ^ i * (X + C δ) ^ j` (`i < j ≤ p ^ s`) at length `2 * p ^ s` when `(2 : F) ≠ 0` and
`δ ≠ 0`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_eq_sInf {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime) (h2 : (2 : F) ≠ 0) {s i j : ℕ}
    (hij : i < j) (hj : j ≤ p ^ s) {δ : F} (hδ : δ ≠ 0) :
    (cyclicCodeOfGenPoly (2 * p ^ s) ((X - C δ) ^ i * (X + C δ) ^ j) :
      Set (Fin (2 * p ^ s) → F)).hammingMinDist =
      sInf {d : ℕ | (∃ t, i ≤ t ∧ t < j ∧ d = 2 * basePWeight p t) ∨
        (∃ t, j ≤ t ∧ t < p ^ s ∧ d = basePWeight p t)} := by
  have hcop : Nat.Coprime 2 p := Nat.Coprime.symm
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ h2 ((CharP.cast_eq_zero_iff F p 2).mpr hdvd))
  have hg : (X - C δ) ^ i * (X + C δ) ^ j ∣ (X ^ 2 - C (δ ^ 2)) ^ (p ^ s) := by
    rw [show X ^ 2 - C (δ ^ 2) = (X - C δ) * (X + C δ) by rw [map_pow]; ring, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (le_trans hij.le hj)) (pow_dvd_pow _ hj)
  rw [hammingMinDist_cyclicCodeOfGenPoly_repeatedRoot hp two_pos hcop (pow_ne_zero 2 hδ) hg]
  congr 1; ext d
  have hred := fun t ↦ cyclicCodeOfGenPoly_simpleRootGenPoly_two_linear_pow h2 hδ hij.le t
  constructor
  · rintro ⟨t, ht, hpos, rfl⟩; obtain ⟨hlo, hmid, hhi⟩ := hred t
    by_cases hti : t < i
    · rw [hlo hti, Submodule.bot_coe, Set.hammingMinDist_singleton] at hpos; omega
    · by_cases htj : t < j
      · rw [hmid (Nat.le_of_not_lt hti) htj,
          hammingMinDist_cyclicCodeOfGenPoly_X_add_C_fin_two hδ, mul_comm]
        exact Or.inl ⟨t, Nat.le_of_not_lt hti, htj, rfl⟩
      · rw [hhi (Nat.le_of_not_lt htj), ← cyclicCodeOfGenPoly_one,
          hammingMinDist_cyclicCodeOfGenPoly_one two_pos, mul_one]
        exact Or.inr ⟨t, Nat.le_of_not_lt htj, ht, rfl⟩
  · rintro (⟨t, hit, htj, rfl⟩ | ⟨t, hjt, ht, rfl⟩)
    · refine ⟨t, lt_of_lt_of_le htj hj, ?_⟩; dsimp only
      rw [(hred t).2.1 hit htj, hammingMinDist_cyclicCodeOfGenPoly_X_add_C_fin_two hδ, mul_comm]
      exact ⟨two_pos, rfl⟩
    · refine ⟨t, ht, ?_⟩; dsimp only
      rw [(hred t).2.2 hjt, ← cyclicCodeOfGenPoly_one,
        hammingMinDist_cyclicCodeOfGenPoly_one two_pos, mul_one]; exact ⟨Nat.one_pos, rfl⟩

/-- **López-Permouth–Ozadam–Dinh two-linear-factor formula** (`1 ≤ i < j < p ^ s`): exact
minimum Hamming distance of `cyclicCodeOfGenPoly (2 * p ^ s) ((X - C δ) ^ i * (X + C δ) ^ j)`
when `(2 : F) ≠ 0` and `δ ≠ 0`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} [CharP F p] (hp : p.Prime) (h2 : (2 : F) ≠ 0) {s i j : ℕ} (hi1 : 1 ≤ i)
    (hij : i < j) (hj : j < p ^ s) {δ : F} (hδ : δ ≠ 0) :
    let ν₁ := Nat.log p (p ^ s - i) + 1
    let τ₁ := (p ^ s - i) / p ^ (ν₁ - 1)
    let ν₂ := Nat.log p (p ^ s - j) + 1
    let τ₂ := (p ^ s - j) / p ^ (ν₂ - 1)
    (cyclicCodeOfGenPoly (2 * p ^ s) ((X - C δ) ^ i * (X + C δ) ^ j) :
      Set (Fin (2 * p ^ s) → F)).hammingMinDist =
      min (2 * ((p - τ₁ + 1) * p ^ (s - ν₁))) ((p - τ₂ + 1) * p ^ (s - ν₂)) :=
  (hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_eq_sInf hp h2 hij hj.le hδ).trans
    (sInf_two_mul_basePWeight_Ico hp.one_lt hi1 hij hj)

/-- Boundary specialization of `hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_eq_sInf` at
`i = 0`, `1 ≤ j ≤ p ^ s`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_zero {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime) (h2 : (2 : F) ≠ 0) {s j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ p ^ s) {δ : F} (hδ : δ ≠ 0) :
    (cyclicCodeOfGenPoly (2 * p ^ s) ((X + C δ) ^ j) :
      Set (Fin (2 * p ^ s) → F)).hammingMinDist = 2 := by
  have h := hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_eq_sInf hp h2 hj1 hj2 hδ
  rw [pow_zero, one_mul] at h
  exact h.trans (sInf_two_mul_basePWeight_Ico_zero hp.one_lt hj1)

/-- Right-boundary specialization of `hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_eq_sInf`
at `1 ≤ i < j = p ^ s`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_right_eq {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime) (h2 : (2 : F) ≠ 0) {s i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < p ^ s) {δ : F} (hδ : δ ≠ 0) :
    let ν₁ := Nat.log p (p ^ s - i) + 1
    let τ₁ := (p ^ s - i) / p ^ (ν₁ - 1)
    (cyclicCodeOfGenPoly (2 * p ^ s) ((X - C δ) ^ i * (X + C δ) ^ (p ^ s)) :
      Set (Fin (2 * p ^ s) → F)).hammingMinDist = 2 * ((p - τ₁ + 1) * p ^ (s - ν₁)) :=
  (hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_eq_sInf hp h2 hi2 le_rfl hδ).trans
    (sInf_two_mul_basePWeight_Ico_right_eq hp.one_lt hi1 hi2)

end CastagnoliMassey

/-! ### Concrete witnesses over `ZMod 5` and `ZMod 2` -/

section ConcreteWitnesses

local instance instFactPrimeFiveRepeatedRoot : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeTwoRepeatedRoot : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma log_eq_zmod {b n k : ℕ} (h1 : b ^ k ≤ n) (h2 : n < b ^ (k + 1)) :
    Nat.log b n = k := Nat.log_eq_of_pow_le_of_lt_pow h1 h2

/-- Over `ZMod 5`, `cyclicCodeOfGenPoly 25 ((X + 1) ^ 6)` has minimum Hamming distance `3`. -/
theorem hammingMinDist_X_add_one_pow_six_zmod_five :
    (cyclicCodeOfGenPoly (R := ZMod 5) 25 ((X + 1) ^ 6) :
      Set (Fin 25 → ZMod 5)).hammingMinDist = 3 := by
  have h := hammingMinDist_cyclicCodeOfGenPoly_binomial_pow (F := ZMod 5) (p := 5)
    (by decide) (η := 1) (s := 2) (i := 6) one_pos (by decide) (a := (-1 : ZMod 5))
    (by decide) (by decide) (by decide)
  rw [show X ^ 1 - C (-1 : ZMod 5) = X + 1 by simp [sub_neg_eq_add]] at h
  rw [show Nat.log 5 (5 ^ 2 - 6) = 1 from log_eq_zmod (by decide) (by decide)] at h
  exact (show _ = _ from h).trans (by norm_num)

/-- Over `ZMod 5`, `cyclicCodeOfGenPoly 25 ((X + 1) ^ 21)` has minimum Hamming distance `10`. -/
theorem hammingMinDist_X_add_one_pow_twentyone_zmod_five :
    (cyclicCodeOfGenPoly (R := ZMod 5) 25 ((X + 1) ^ 21) :
      Set (Fin 25 → ZMod 5)).hammingMinDist = 10 := by
  have h := hammingMinDist_cyclicCodeOfGenPoly_binomial_pow (F := ZMod 5) (p := 5)
    (by decide) (η := 1) (s := 2) (i := 21) one_pos (by decide) (a := (-1 : ZMod 5))
    (by decide) (by decide) (by decide)
  rw [show X ^ 1 - C (-1 : ZMod 5) = X + 1 by simp [sub_neg_eq_add]] at h
  rw [show Nat.log 5 (5 ^ 2 - 21) = 0 from log_eq_zmod (by decide) (by decide)] at h
  exact (show _ = _ from h).trans (by norm_num)

/-- Over `ZMod 2`, `cyclicCodeOfGenPoly 4 ((X - 1) ^ 3)` has minimum Hamming distance `4`. -/
theorem hammingMinDist_X_sub_one_pow_three_zmod_two :
    (cyclicCodeOfGenPoly (R := ZMod 2) 4 ((X - 1) ^ 3) :
      Set (Fin 4 → ZMod 2)).hammingMinDist = 4 := by
  have h := hammingMinDist_cyclicCodeOfGenPoly_binomial_pow (F := ZMod 2) (p := 2)
    (by decide) (η := 1) (s := 2) (i := 3) one_pos (by decide) (a := (1 : ZMod 2))
    (by decide) (by decide) (by decide)
  rw [show X ^ 1 - C (1 : ZMod 2) = X - 1 by simp] at h
  rw [show Nat.log 2 (2 ^ 2 - 3) = 0 from log_eq_zmod (by decide) (by decide)] at h
  exact (show _ = _ from h).trans (by norm_num)

/-- Over `ZMod 5`, `cyclicCodeOfGenPoly 10 ((X - C 2) * (X + C 2) ^ 5)` has minimum Hamming
distance `4`. -/
theorem hammingMinDist_two_linear_zmod_five :
    (cyclicCodeOfGenPoly (R := ZMod 5) 10 ((X - C (2 : ZMod 5)) * (X + C (2 : ZMod 5)) ^ 5) :
      Set (Fin 10 → ZMod 5)).hammingMinDist = 4 := by
  nth_rw 1 [← pow_one (X - C (2 : ZMod 5))]
  have h := hammingMinDist_cyclicCodeOfGenPoly_two_linear_pow_right_eq (F := ZMod 5) (p := 5)
    (by decide) (by decide : (2 : ZMod 5) ≠ 0) (s := 1) (i := 1)
    le_rfl (by decide : 1 < 5 ^ 1) (δ := (2 : ZMod 5)) (by decide)
  rw [show Nat.log 5 (5 ^ 1 - 1) = 0 from log_eq_zmod (by decide) (by decide)] at h
  exact (show _ = _ from h).trans (by norm_num)

end ConcreteWitnesses

end InformationTheory.Coding
