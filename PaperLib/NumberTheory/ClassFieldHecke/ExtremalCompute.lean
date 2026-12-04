module

public import PaperLib.NumberTheory.ModularForms.JacobiForms.ExtremalMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Truncated Power Series and Odd-Index / Isolated Extremal Refutations

This module provides:
1. A computable `List ℤ` truncated power series engine (`HasCoeffsUpTo`, `lsOfFn`, `lsOne`,
   `lsMul`, `lsMulOneSubXPow`, `lsMulOneAddXPow`, `lsDivOneSubXPow`, `lsDivOneAddX`, `lsSubPow`,
   `lsPhi`, `lsPart`, `lsFermionSpec`) with (under standard Lean axioms) soundness theorems.
2. Exact kernel-verified refutations for the four isolated non-extremal indices
   `m ∈ {12, 19, 31, 41}` (`svSeriesP3_coeff_eight_ne`, `svSeriesP31_coeff_twelve_ne`,
   `svSeriesP31_coeff_twenty_ne`, `svSeriesP40_P4h_m41_ne`).
3. Complete refutation of all odd indices `m = 2 * k + 1 ∉ {1, 3, 5, 7, 11, 13, 19, 31, 41}`
   (`svSeriesPodd_coeff_ne`), combining a closed-form 5-segment Pythagorean polygon bound for
   `k ≥ 1431` with monotone checkpoint verification for `k < 1431`.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace TauCeti

open PaperLib.JacobiForm

/-! ## Section 1: Computable Truncated Power Series Engine -/

/-- A list `l : List ℤ` represents the coefficients of `f : ℤ⟦X⟧` through degree `N`. -/
def HasCoeffsUpTo (f : ℤ⟦X⟧) (N : ℕ) (l : List ℤ) : Prop :=
  ∀ k ≤ N, f.coeff k = l.getD k 0

/-- Construct a length-`N + 1` coefficient list from a function `c : ℕ → ℤ`. -/
def lsOfFn (N : ℕ) (c : ℕ → ℤ) : List ℤ :=
  (List.range (N + 1)).map c

@[simp]
theorem lsOfFn_length (N : ℕ) (c : ℕ → ℤ) : (lsOfFn N c).length = N + 1 := by
  simp [lsOfFn]

theorem lsOfFn_getD {N k : ℕ} (c : ℕ → ℤ) (hk : k ≤ N) :
    (lsOfFn N c).getD k 0 = c k := by
  have hlt : k < (lsOfFn N c).length := by
    simp [lsOfFn, Nat.lt_succ_of_le hk]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [lsOfFn]

theorem hasCoeffsUpTo_lsOfFn (f : ℤ⟦X⟧) (N : ℕ) (c : ℕ → ℤ)
    (hc : ∀ k ≤ N, f.coeff k = c k) : HasCoeffsUpTo f N (lsOfFn N c) := fun k hk ↦ by
  rw [lsOfFn_getD c hk, hc k hk]

/-- Truncated constant power series `1`. -/
def lsOne (N : ℕ) : List ℤ :=
  lsOfFn N fun k ↦ if k = 0 then 1 else 0

theorem hasCoeffsUpTo_lsOne (N : ℕ) : HasCoeffsUpTo (1 : ℤ⟦X⟧) N (lsOne N) :=
  hasCoeffsUpTo_lsOfFn 1 N _ fun k _ ↦ by
    cases k with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_one]

/-- Truncated addition of two coefficient lists. -/
def lsAdd (N : ℕ) (a b : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦ a.getD k 0 + b.getD k 0

/-- Truncated subtraction of two coefficient lists. -/
def lsSub (N : ℕ) (a b : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦ a.getD k 0 - b.getD k 0

theorem hasCoeffsUpTo_lsAdd {f g : ℤ⟦X⟧} {N : ℕ} {a b : List ℤ}
    (hf : HasCoeffsUpTo f N a) (hg : HasCoeffsUpTo g N b) :
    HasCoeffsUpTo (f + g) N (lsAdd N a b) :=
  hasCoeffsUpTo_lsOfFn (f + g) N _ fun k hk ↦ by
    rw [map_add, hf k hk, hg k hk]

theorem hasCoeffsUpTo_lsSub {f g : ℤ⟦X⟧} {N : ℕ} {a b : List ℤ}
    (hf : HasCoeffsUpTo f N a) (hg : HasCoeffsUpTo g N b) :
    HasCoeffsUpTo (f - g) N (lsSub N a b) :=
  hasCoeffsUpTo_lsOfFn (f - g) N _ fun k hk ↦ by
    rw [map_sub, hf k hk, hg k hk]

/-- Truncated Cauchy product of two coefficient lists. -/
def lsMul (N : ℕ) (a b : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦
    ((List.range (k + 1)).map fun i ↦ a.getD i 0 * b.getD (k - i) 0).sum

private theorem list_sum_range_eq_finset_sum (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ]

theorem hasCoeffsUpTo_lsMul {f g : ℤ⟦X⟧} {N : ℕ} {a b : List ℤ}
    (hf : HasCoeffsUpTo f N a) (hg : HasCoeffsUpTo g N b) :
    HasCoeffsUpTo (f * g) N (lsMul N a b) :=
  hasCoeffsUpTo_lsOfFn (f * g) N _ fun k hk ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      list_sum_range_eq_finset_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hf i (by omega), hg (k - i) (by omega)]

/-- Truncated power of a coefficient list. -/
def lsPow (N : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => lsOne N
  | e + 1 => lsMul N (lsPow N a e) a

theorem hasCoeffsUpTo_lsPow {f : ℤ⟦X⟧} {N : ℕ} {a : List ℤ}
    (hf : HasCoeffsUpTo f N a) (e : ℕ) :
    HasCoeffsUpTo (f ^ e) N (lsPow N a e) := by
  induction e with
  | zero => simpa [lsPow, pow_zero] using hasCoeffsUpTo_lsOne N
  | succ e ih =>
    rw [pow_succ, lsPow]
    exact hasCoeffsUpTo_lsMul ih hf

/-- Fast $O(N)$ truncated multiplication by $1 - X^d$. -/
def lsMulOneSubXPow (N d : ℕ) (a : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦ if d ≤ k then a.getD k 0 - a.getD (k - d) 0 else a.getD k 0

/-- Fast $O(N)$ truncated multiplication by $1 + X^d$. -/
def lsMulOneAddXPow (N d : ℕ) (a : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦ if d ≤ k then a.getD k 0 + a.getD (k - d) 0 else a.getD k 0

theorem hasCoeffsUpTo_lsMulOneSubXPow {f : ℤ⟦X⟧} {N d : ℕ} {a : List ℤ}
    (hf : HasCoeffsUpTo f N a) :
    HasCoeffsUpTo ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * f) N (lsMulOneSubXPow N d a) :=
  hasCoeffsUpTo_lsOfFn _ N _ fun k hk ↦ by
    rw [sub_mul, one_mul, map_sub, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d) f,
      PowerSeries.coeff_mul_X_pow']
    split_ifs with hdk
    · rw [hf k hk, hf (k - d) (by omega)]
    · rw [hf k hk, sub_zero]

theorem hasCoeffsUpTo_lsMulOneAddXPow {f : ℤ⟦X⟧} {N d : ℕ} {a : List ℤ}
    (hf : HasCoeffsUpTo f N a) :
    HasCoeffsUpTo ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * f) N (lsMulOneAddXPow N d a) :=
  hasCoeffsUpTo_lsOfFn _ N _ fun k hk ↦ by
    rw [add_mul, one_mul, map_add, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d) f,
      PowerSeries.coeff_mul_X_pow']
    split_ifs with hdk
    · rw [hf k hk, hf (k - d) (by omega)]
    · rw [hf k hk, add_zero]

/-- Truncated multiplication by $(1 - X^d)^{-1} = \sum_{j \ge 0} X^{jd}$. -/
def lsDivOneSubXPow (N d : ℕ) (a : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦
    ((List.range (k / d + 1)).map fun j ↦ a.getD (k - j * d) 0).sum

theorem hasCoeffsUpTo_lsDivOneSubXPow {f : ℤ⟦X⟧} {N d : ℕ} {a : List ℤ}
    (hd : 1 ≤ d) (hf : HasCoeffsUpTo f N a) :
    HasCoeffsUpTo (svInvOneSubXPow d * f) N (lsDivOneSubXPow N d a) :=
  hasCoeffsUpTo_lsOfFn _ N _ fun k hk ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      list_sum_range_eq_finset_sum]
    have hcoeff : ∀ i : ℕ, (svInvOneSubXPow d).coeff i = if d ∣ i then 1 else 0 :=
      fun i ↦ by
        rw [svInvOneSubXPow_def, coeff_svSubPow]
        split_ifs <;> simp
    simp_rw [hcoeff, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun j ↦ j * d) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_left d j⟩
      have hle : j * d ≤ (k / d) * d := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hj)
      have hdiv : (k / d) * d ≤ k := Nat.div_mul_le_self k d
      omega
    · intro j₁ _ j₂ _ h
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨j, rfl⟩ := hi.2
      refine ⟨j, ?_, by ring⟩
      rw [Finset.mem_coe, Finset.mem_range]
      have hle : j ≤ k / d := by
        have hlt : d * j < k + 1 := hi.1
        have : j * d ≤ k := by nlinarith
        exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr this
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact (hf (k - j * d) (by omega)).symm

/-- Truncated multiplication by $(1 + X)^{-1} = \sum_{j \ge 0} (-1)^j X^j$. -/
def lsDivOneAddX (N : ℕ) (a : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦
    ((List.range (k + 1)).map fun j ↦ (-1 : ℤ) ^ j * a.getD (k - j) 0).sum

theorem hasCoeffsUpTo_lsDivOneAddX {f : ℤ⟦X⟧} {N : ℕ} {a : List ℤ}
    (hf : HasCoeffsUpTo f N a) :
    HasCoeffsUpTo (svInvOneAddX * f) N (lsDivOneAddX N a) :=
  hasCoeffsUpTo_lsOfFn _ N _ fun k hk ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      list_sum_range_eq_finset_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [coeff_svInvOneAddX, hf (k - i) (by omega)]

/-- Truncated power substitution $f(X^d)$. -/
def lsSubPow (N d : ℕ) (a : List ℤ) : List ℤ :=
  lsOfFn N fun k ↦ if d ∣ k then a.getD (k / d) 0 else 0

theorem hasCoeffsUpTo_lsSubPow {f : ℤ⟦X⟧} {N d : ℕ} {a : List ℤ}
    (hf : HasCoeffsUpTo f N a) :
    HasCoeffsUpTo (svSubPow d f) N (lsSubPow N d a) :=
  hasCoeffsUpTo_lsOfFn _ N _ fun k hk ↦ by
    rw [coeff_svSubPow]
    split_ifs with hdk
    · exact hf (k / d) (le_trans (Nat.div_le_self k d) hk)
    · rfl

theorem hasCoeffsUpTo_of_eq {f : ℤ⟦X⟧} {N : ℕ} {a b : List ℤ}
    (hf : HasCoeffsUpTo f N a) (heq : a = b) : HasCoeffsUpTo f N b :=
  heq ▸ hf

theorem hasCoeffsUpTo_of_le {f : ℤ⟦X⟧} {N₁ N₂ : ℕ} {a : List ℤ}
    (hN : N₁ ≤ N₂) (hf : HasCoeffsUpTo f N₂ a) : HasCoeffsUpTo f N₁ a := fun k hk ↦
  hf k (le_trans hk hN)

/-- Verify truncated coefficients of the multiplicative inverse `g` of `f` by checking a single
truncated convolution `lsMul N a b = lsOne N`. -/
theorem hasCoeffsUpTo_inv_of_mul_eq_one {f g : ℤ⟦X⟧} {N : ℕ} {a b : List ℤ}
    (hfg : f * g = 1) (hf : HasCoeffsUpTo f N a) (hab : lsMul N a b = lsOne N) :
    HasCoeffsUpTo g N b := by
  set Q : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ b.getD k 0
  have hQ : HasCoeffsUpTo Q N b := fun k _ ↦ PowerSeries.coeff_mk k _
  have hfQ : HasCoeffsUpTo (f * Q) N (lsOne N) :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hf hQ) hab
  have h1 : ∀ k ≤ N, (f * Q).coeff k = (1 : ℤ⟦X⟧).coeff k := fun k hk ↦ by
    rw [hfQ k hk, ← hasCoeffsUpTo_lsOne N k hk]
  intro k hk
  have hmul : (g * (f * Q)).coeff k = (g * 1).coeff k :=
    coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun j hj ↦ h1 j (le_trans hj hk))
  rw [← mul_assoc, mul_comm g f, hfg, one_mul, mul_one] at hmul
  rw [← hmul, PowerSeries.coeff_mk]

/-- Direct $O(N^2)$ truncated Euler pentagonal series $\varphi(X)$ through degree `N`. -/
def lsPhiPent (N : ℕ) : List ℤ :=
  lsOfFn N fun n ↦
    ((List.range (N + 1)).map fun (k : ℕ) ↦
      (if k * (3 * k - 1) / 2 = n then (-1 : ℤ) ^ k else 0) +
      (if 1 ≤ k ∧ k * (3 * k + 1) / 2 = n then (-1 : ℤ) ^ k else 0)).sum

theorem hasCoeffsUpTo_lsPhiPent (N : ℕ) : HasCoeffsUpTo svPhiSeries N (lsPhiPent N) :=
  hasCoeffsUpTo_lsOfFn svPhiSeries N _ fun n hn ↦ by
    rw [list_sum_range_eq_finset_sum]
    have hpos : ∀ k : ℕ, k * (3 * k - 1) / 2 = pentagonal (k : ℤ) := fun k ↦ by
      have h2 := two_mul_natCast_pentagonal (k : ℤ)
      cases k with
      | zero => omega
      | succ k =>
        have h3 : ((3 * (k + 1) - 1 : ℕ) : ℤ) = 3 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
        have hev : 2 ∣ (k + 1) * (3 * (k + 1) - 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(2 * m + 1) * (3 * m + 1), by
              rw [show 3 * (m + m + 1) - 1 = 6 * m + 2 by omega]; ring⟩
          · exact ⟨(m + 1) * (6 * m + 5), by
              rw [show 3 * (2 * m + 1 + 1) - 1 = 6 * m + 5 by omega]; ring⟩
        have hmul : 2 * ((k + 1) * (3 * (k + 1) - 1) / 2) = (k + 1) * (3 * (k + 1) - 1) :=
          Nat.mul_div_cancel' hev
        have hZ : (2 : ℤ) * (((k + 1) * (3 * (k + 1) - 1) / 2 : ℕ) : ℤ) =
            ((k + 1 : ℕ) : ℤ) * (3 * ((k + 1 : ℕ) : ℤ) - 1) := by
          have : (2 : ℤ) * (((k + 1) * (3 * (k + 1) - 1) / 2 : ℕ) : ℤ) =
              (((k + 1) * (3 * (k + 1) - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
          rw [this, Nat.cast_mul, h3]
        omega
    have hneg : ∀ k : ℕ, k * (3 * k + 1) / 2 = pentagonal (-(k : ℤ)) := fun k ↦ by
      have h2 := two_mul_natCast_pentagonal (-(k : ℤ))
      have hev : 2 ∣ k * (3 * k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (6 * m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
      have hmul : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := Nat.mul_div_cancel' hev
      have hZ : (2 : ℤ) * ((k * (3 * k + 1) / 2 : ℕ) : ℤ) =
          (-(k : ℤ)) * (3 * (-(k : ℤ)) - 1) := by
        have hnat : (2 : ℤ) * ((k * (3 * k + 1) / 2 : ℕ) : ℤ) =
            ((k * (3 * k + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
        rw [hnat]; push_cast; ring
      omega
    simp_rw [hpos, hneg]
    by_cases hmem : n ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hmem
      have hcoeff : svPhiSeries.coeff (pentagonal j) = Int.negOnePow j :=
        PowerSeries.coeff_pentagonalSeries_pentagonal ℤ j
      rw [hcoeff]
      have h2p := two_mul_natCast_pentagonal j
      have hj_le : j.natAbs ≤ N := by
        have hsq : j.natAbs ≤ pentagonal j := by
          have : (j.natAbs : ℤ) ≤ (pentagonal j : ℤ) := by
            rcases le_or_gt 0 j with hj | hj
            · rw [Int.natAbs_of_nonneg hj]; nlinarith
            · have : (j.natAbs : ℤ) = -j := by omega
              rw [this]; nlinarith
          exact_mod_cast this
        omega
      rcases le_or_gt 0 j with hj | hj
      · set k := j.natAbs
        have hjk : j = (k : ℤ) := (Int.natAbs_of_nonneg hj).symm
        rw [hjk, Finset.sum_eq_single k]
        · have hne : ¬ (1 ≤ k ∧ pentagonal (-(k : ℤ)) = pentagonal k) := by
            rintro ⟨hk1, heq⟩
            have := pentagonal_injective heq
            omega
          simp only [↓reduceIte, hne, add_zero]
          rw [Int.negOnePow_def, zpow_natCast]; simp
        · intro m _ hmk
          have h1 : pentagonal (m : ℤ) ≠ pentagonal (k : ℤ) := fun h ↦
            hmk (by have := pentagonal_injective h; omega)
          have h2 : ¬ (1 ≤ m ∧ pentagonal (-(m : ℤ)) = pentagonal k) := by
            rintro ⟨hm1, h⟩
            have := pentagonal_injective h
            omega
          simp only [h1, h2, ↓reduceIte, add_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · set k := j.natAbs
        have hjk : j = -(k : ℤ) := by omega
        have hk1 : 1 ≤ k := by omega
        rw [hjk, Finset.sum_eq_single k]
        · have hne : pentagonal (k : ℤ) ≠ pentagonal (-(k : ℤ)) := fun h ↦
            by have := pentagonal_injective h; omega
          simp only [hne, hk1, and_self, ↓reduceIte, zero_add]
          rw [Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast]; simp
        · intro m _ hmk
          have h1 : pentagonal (m : ℤ) ≠ pentagonal (-(k : ℤ)) := fun h ↦
            by have := pentagonal_injective h; omega
          have h2 : ¬ (1 ≤ m ∧ pentagonal (-(m : ℤ)) = pentagonal (-(k : ℤ))) := by
            rintro ⟨_, h⟩
            exact hmk (by have := pentagonal_injective h; omega)
          simp only [h1, h2, ↓reduceIte, add_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hzero : svPhiSeries.coeff n = 0 :=
        PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : pentagonal (k : ℤ) ≠ n := fun h ↦ hmem ⟨(k : ℤ), h⟩
      have h2 : ¬ (1 ≤ k ∧ pentagonal (-(k : ℤ)) = n) := fun h ↦ hmem ⟨-(k : ℤ), h.2⟩
      simp only [h1, h2, ↓reduceIte, add_zero]

/-- Truncated Euler pentagonal series $\varphi(X)$ through degree `N`. -/
def lsPhiAux (N : ℕ) : ℕ → List ℤ
  | 0 => lsOne N
  | m + 1 => lsMulOneSubXPow N (m + 1) (lsPhiAux N m)

/-- Truncated Euler pentagonal series $\varphi(X)$ through degree `N`. -/
def lsPhi (N : ℕ) : List ℤ :=
  lsPhiAux N N

private theorem hasCoeffsUpTo_lsPhiAux (N m : ℕ) :
    HasCoeffsUpTo (∏ j ∈ Finset.range m, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) N
      (lsPhiAux N m) := by
  induction m with
  | zero => simpa [lsPhiAux] using hasCoeffsUpTo_lsOne N
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm, lsPhiAux]
    exact hasCoeffsUpTo_lsMulOneSubXPow ih

theorem hasCoeffsUpTo_lsPhi (N : ℕ) : HasCoeffsUpTo svPhiSeries N (lsPhi N) := fun k hk ↦ by
  rw [coeff_svPhiSeries_eq_prod hk]
  exact hasCoeffsUpTo_lsPhiAux N N k hk

/-- Truncated partition series $P(X)$ through degree `N`. -/
def lsPartAux (N : ℕ) : ℕ → List ℤ
  | 0 => lsOne N
  | m + 1 => lsDivOneSubXPow N (m + 1) (lsPartAux N m)

/-- Truncated partition series $P(X)$ through degree `N`. -/
def lsPart (N : ℕ) : List ℤ :=
  lsPartAux N N

private theorem hasCoeffsUpTo_lsPartAux (N m : ℕ) :
    HasCoeffsUpTo (∏ j ∈ Finset.range m, svInvOneSubXPow (j + 1)) N (lsPartAux N m) := by
  induction m with
  | zero => simpa [lsPartAux] using hasCoeffsUpTo_lsOne N
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm, lsPartAux]
    exact hasCoeffsUpTo_lsDivOneSubXPow (by omega) ih

theorem coeff_svPartSeries_eq_prod {n N : ℕ} (hN : n ≤ N) :
    svPartSeries.coeff n = (∏ j ∈ Finset.range N, svInvOneSubXPow (j + 1)).coeff n := by
  set F : ℤ⟦X⟧ := ∏ j ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))
  set G : ℤ⟦X⟧ := ∏ j ∈ Finset.range N, svInvOneSubXPow (j + 1)
  have hFG : F * G = 1 := by
    dsimp only [F, G]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ one_sub_X_pow_mul_svInvOneSubXPow (by omega)
  have h2 : ∀ k ≤ N, (F * svPartSeries).coeff k = (1 : ℤ⟦X⟧).coeff k := fun k hk ↦ by
    rw [coeff_mul_eq_of_coeff_eq (fun j hj ↦ (coeff_svPhiSeries_eq_prod (by omega)).symm)
        (fun _ _ ↦ rfl), svPhiSeries_mul_svPartSeries]
  have h3 : (G * (F * svPartSeries)).coeff n = (G * 1).coeff n :=
    coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun k hk ↦ h2 k (by omega))
  rw [← mul_assoc, mul_comm G F, hFG, one_mul, mul_one] at h3
  exact h3

theorem hasCoeffsUpTo_lsPart (N : ℕ) : HasCoeffsUpTo svPartSeries N (lsPart N) := fun k hk ↦ by
  rw [coeff_svPartSeries_eq_prod hk]
  exact hasCoeffsUpTo_lsPartAux N N k hk

/-- Single truncation step for `svFermionSpecTrunc M`. -/
def lsFermionStep (M N r : ℕ) (a : List ℤ) : List ℤ :=
  lsMulOneSubXPow N (M * (r + 2) - 1) (lsMulOneSubXPow N (M * (r + 1) + 1) a)

theorem hasCoeffsUpTo_svFermionSpecTrunc_zero {M : ℕ} (hM : 2 ≤ M) (N : ℕ) :
    HasCoeffsUpTo (svFermionSpecTrunc M 0) N (lsMulOneSubXPow N M (lsOne N)) := by
  rw [svFermionSpecTrunc_eq_prod hM 0, Finset.prod_range_zero, mul_one]
  simpa [mul_one] using hasCoeffsUpTo_lsMulOneSubXPow (d := M) (hasCoeffsUpTo_lsOne N)

theorem hasCoeffsUpTo_svFermionSpecTrunc_succ {M : ℕ} (hM : 2 ≤ M) {N r : ℕ} {a : List ℤ}
    (ha : HasCoeffsUpTo (svFermionSpecTrunc M r) N a) :
    HasCoeffsUpTo (svFermionSpecTrunc M (r + 1)) N (lsFermionStep M N r a) := by
  rw [svFermionSpecTrunc_eq_prod hM (r + 1), Finset.prod_range_succ]
  have heq :
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ M) *
          ((∏ j ∈ Finset.range r,
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (j + 1) + 1)) *
                (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (j + 2) - 1))) *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (r + 1) + 1)) *
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (r + 2) - 1)))) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (r + 2) - 1)) *
        ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (r + 1) + 1)) * svFermionSpecTrunc M r) := by
    rw [svFermionSpecTrunc_eq_prod hM r]; ring
  rw [heq, lsFermionStep]
  exact hasCoeffsUpTo_lsMulOneSubXPow (hasCoeffsUpTo_lsMulOneSubXPow ha)

private theorem coeff_one_sub_X_pow_mul_of_lt {f : ℤ⟦X⟧} {d j : ℕ} (h : j < d) :
    ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * f).coeff j = f.coeff j := by
  have hnot : ¬ d ≤ j := by omega
  rw [sub_mul, one_mul, map_sub, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d),
    PowerSeries.coeff_mul_X_pow']
  simp only [hnot, ↓reduceIte, sub_zero]

theorem hasCoeffsUpTo_svFermionSpec_of_trunc {M K N : ℕ} (hM : 2 ≤ M)
    (hK : N < M * (K + 1) + 1) {a : List ℤ}
    (ha : HasCoeffsUpTo (svFermionSpecTrunc M K) N a) :
    HasCoeffsUpTo (svFermionSpec M) N a := by
  have hstep : ∀ m, K ≤ m → ∀ j ≤ N,
      (svFermionSpecTrunc M m).coeff j = (svFermionSpecTrunc M K).coeff j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _ _; rfl
    | succ m hm ih =>
      intro j hj
      have heq : svFermionSpecTrunc M (m + 1) =
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (m + 2) - 1)) *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (M * (m + 1) + 1)) * svFermionSpecTrunc M m) := by
        rw [svFermionSpecTrunc_eq_prod hM (m + 1), Finset.prod_range_succ,
          svFermionSpecTrunc_eq_prod hM m]
        ring
      have hlt1 : j < M * (m + 1) + 1 := by nlinarith
      have hstepM : M * (m + 1) + 2 ≤ M * (m + 2) := by nlinarith
      have hlt2 : j < M * (m + 2) - 1 := by omega
      rw [heq, coeff_one_sub_X_pow_mul_of_lt hlt2, coeff_one_sub_X_pow_mul_of_lt hlt1, ih j hj]
  intro j hj
  rw [coeff_svFermionSpec_eq_trunc (k := max K j) (le_max_right K j),
    hstep (max K j) (le_max_left K j) j hj, ha j hj]

/-! ## Section 2: Exact Refutations for Isolated Indices `m ∈ {12, 19, 31, 41}` -/

/-- Computable divisor sum $\sum_{d \mid n, \, 3 \nmid d} d$ via `List.range`. -/
def sumDivNotThree (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun d ↦
    if 1 ≤ d ∧ d ∣ n ∧ d % 3 ≠ 0 then (d : ℤ) else 0).sum

private theorem sumDivNotThree_eq (n : ℕ) :
    sumDivNotThree n = ∑ d ∈ n.divisors.filter (fun d ↦ d % 3 ≠ 0), (d : ℤ) := by
  rw [sumDivNotThree, list_sum_range_eq_finset_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, h1, hdvd, h3⟩
    have hn0 : n ≠ 0 := by
      intro h0; subst h0; omega
    exact ⟨⟨hdvd, hn0⟩, h3⟩
  · rintro ⟨⟨hdvd, hn0⟩, h3⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    exact ⟨by omega, by omega, hdvd, h3⟩

/-- Truncated level-3 Eisenstein series `svSeriesE2Level3` through degree `N`. -/
def lsE2Level3 (N : ℕ) : List ℤ :=
  lsOfFn N fun n ↦ if n = 0 then 1 else 12 * sumDivNotThree n

theorem hasCoeffsUpTo_lsE2Level3 (N : ℕ) :
    HasCoeffsUpTo svSeriesE2Level3 N (lsE2Level3 N) :=
  hasCoeffsUpTo_lsOfFn _ N _ fun n _ ↦ by
    rw [coeff_svSeriesE2Level3, sumDivNotThree_eq]

private def phi30List : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]

private def part30List : List ℤ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792,
   1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604]

private theorem hasCoeffsUpTo_phi30 : HasCoeffsUpTo svPhiSeries 30 phi30List :=
  hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsPhiPent 30) (by decide)

private theorem hasCoeffsUpTo_part30 : HasCoeffsUpTo svPartSeries 30 part30List :=
  hasCoeffsUpTo_inv_of_mul_eq_one svPhiSeries_mul_svPartSeries hasCoeffsUpTo_phi30 (by decide)

private def f3_20List : List ℤ :=
  [1, 0, 0, -1, -1, -1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, -1, 0, 1, 0, -1]

private theorem hasCoeffsUpTo_f3_20 : HasCoeffsUpTo (svFermionSpec 3) 20 f3_20List := by
  have h0 := hasCoeffsUpTo_svFermionSpecTrunc_zero (M := 3) (by omega) 20
  have h3 : HasCoeffsUpTo (svFermionSpecTrunc 3 3) 20
      [1, 0, 0, -1, -1, -1, 0, 0, 0, 1, 0, 1, 1, 2, 1, 1, -1, -1, -1, -1, -2] :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
        (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
          (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega) h0))) (by decide)
  have h6 : HasCoeffsUpTo (svFermionSpecTrunc 3 6) 20 f3_20List :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
        (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
          (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega) h3))) (by decide)
  exact hasCoeffsUpTo_svFermionSpec_of_trunc (by omega) (by omega) h6

private def a3_20List : List ℤ :=
  [1, 0, 0, 1, -1, -1, 3, -2, -2, 6, -5, -4, 13, -9, -8, 24, -19, -15, 47, -33, -27]

private theorem hasCoeffsUpTo_a3_20 : HasCoeffsUpTo (svSeriesAN 3) 20 a3_20List := by
  have hp20 : HasCoeffsUpTo svPartSeries 20 part30List :=
    hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_part30
  have hp3 : HasCoeffsUpTo (svSubPow 3 svPartSeries) 20 (lsSubPow 20 3 part30List) :=
    hasCoeffsUpTo_lsSubPow hp20
  have hp3' : HasCoeffsUpTo (svSubPow 3 svPartSeries) 20
      [1, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 5, 0, 0, 7, 0, 0, 11, 0, 0] :=
    hasCoeffsUpTo_of_eq hp3 (by decide)
  have hp3sq : HasCoeffsUpTo ((svSubPow 3 svPartSeries) ^ 2) 20
      [1, 0, 0, 2, 0, 0, 5, 0, 0, 10, 0, 0, 20, 0, 0, 36, 0, 0, 65, 0, 0] := by
    rw [sq]
    exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hp3' hp3') (by decide)
  rw [svSeriesAN_def]
  exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hp3sq hasCoeffsUpTo_f3_20) (by decide)

/-- Exact computation $[s^8] P_3(s) = 238$ refuting $m = 12$. -/
theorem svSeriesP3_coeff_eight : svSeriesP3.coeff 8 = 238 := by
  have hA8 : HasCoeffsUpTo (svSeriesAN 3) 8 a3_20List :=
    hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_a3_20
  have hP3 : HasCoeffsUpTo svSeriesP3 8 (lsMul 8 (lsE2Level3 8) a3_20List) := by
    rw [svSeriesP3_def]
    exact hasCoeffsUpTo_lsMul (hasCoeffsUpTo_lsE2Level3 8) hA8
  rw [hP3 8 le_rfl]
  decide

/-- Refutation of $m = 12$: $[s^8] P_3(s) \ne 144$. -/
theorem svSeriesP3_coeff_eight_ne : svSeriesP3.coeff 8 ≠ 144 := by
  rw [svSeriesP3_coeff_eight]; decide

private def p31_20List : List ℤ :=
  lsMul 20 [1, 2, 5, 4, 8, 6, 14, 8, 14, 10, 21, 16, 20, 14, 28, 16, 31, 18, 40, 20, 32] a3_20List

private theorem hasCoeffsUpTo_p31_20 : HasCoeffsUpTo svSeriesP31 20 p31_20List := by
  have hphi20 : HasCoeffsUpTo svPhiSeries 20 phi30List :=
    hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_phi30
  have hp20 : HasCoeffsUpTo svPartSeries 20 part30List :=
    hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_part30
  have hphi3 : HasCoeffsUpTo (svSubPow 3 svPhiSeries) 20
      [1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsSubPow hphi20) (by decide)
  have hphi3_2 : HasCoeffsUpTo ((svSubPow 3 svPhiSeries) ^ 2) 20
      [1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, -2, 0, 0] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi3 hphi3) (by decide)
  have hphi3_4 : HasCoeffsUpTo ((svSubPow 3 svPhiSeries) ^ 4) 20
      [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0, 0, -10, 0, 0] := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi3_2 hphi3_2) (by decide)
  have hphi3_6 : HasCoeffsUpTo ((svSubPow 3 svPhiSeries) ^ 6) 20
      [1, 0, 0, -6, 0, 0, 9, 0, 0, 10, 0, 0, -30, 0, 0, 0, 0, 0, 11, 0, 0] := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add]
    exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi3_4 hphi3_2) (by decide)
  have hp2 : HasCoeffsUpTo (svPartSeries ^ 2) 20
      [1, 2, 5, 10, 20, 36, 65, 110, 185, 300, 481, 752, 1165, 1770, 2665, 3956, 5822, 8470,
       12230, 17490, 24842] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hp20 hp20) (by decide)
  have hleft : HasCoeffsUpTo ((svSubPow 3 svPhiSeries) ^ 6 * svPartSeries ^ 2) 20
      [1, 2, 5, 4, 8, 6, 14, 8, 14, 10, 21, 16, 20, 14, 28, 16, 31, 18, 40, 20, 32] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi3_6 hp2) (by decide)
  rw [svSeriesP31_def, p31_20List]
  exact hasCoeffsUpTo_lsMul hleft hasCoeffsUpTo_a3_20

/-- Exact computation $[s^{12}] P_{31}(s) = 26$ refuting $m = 19$. -/
theorem svSeriesP31_coeff_twelve : svSeriesP31.coeff 12 = 26 := by
  rw [hasCoeffsUpTo_p31_20 12 (by omega)]; decide

/-- Refutation of $m = 19$: $9 \cdot [s^{12}] P_{31}(s) \ne 225$. -/
theorem svSeriesP31_coeff_twelve_ne : 9 * svSeriesP31.coeff 12 ≠ 225 := by
  rw [svSeriesP31_coeff_twelve]; decide

/-- Exact computation $[s^{20}] P_{31}(s) = 42$ refuting $m = 31$. -/
theorem svSeriesP31_coeff_twenty : svSeriesP31.coeff 20 = 42 := by
  rw [hasCoeffsUpTo_p31_20 20 le_rfl]; decide

/-- Refutation of $m = 31$: $9 \cdot [s^{20}] P_{31}(s) \ne 369$. -/
theorem svSeriesP31_coeff_twenty_ne : 9 * svSeriesP31.coeff 20 ≠ 369 := by
  rw [svSeriesP31_coeff_twenty]; decide

private def f4_30List : List ℤ :=
  [1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -1, 1, -1, 1, -1, 1, -2,
   1, -2, 1]

private theorem hasCoeffsUpTo_f4_30 : HasCoeffsUpTo (svFermionSpec 4) 30 f4_30List := by
  have h0 := hasCoeffsUpTo_svFermionSpecTrunc_zero (M := 4) (by omega) 30
  have h2 : HasCoeffsUpTo (svFermionSpecTrunc 4 2) 30
      [1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0,
       0, 0, 1, 0] :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
        (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega) h0)) (by decide)
  have h5 : HasCoeffsUpTo (svFermionSpecTrunc 4 5) 30
      [1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -1, 1, -1, 1, 0, 1, -1,
       1, -2, 0] :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
        (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
          (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega) h2))) (by decide)
  have h7 : HasCoeffsUpTo (svFermionSpecTrunc 4 7) 30 f4_30List :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega)
        (hasCoeffsUpTo_svFermionSpecTrunc_succ (by omega) h5)) (by decide)
  exact hasCoeffsUpTo_svFermionSpec_of_trunc (by omega) (by omega) h7

/-- Exact computation $[s^{30}] P_{40}(s) = 52$. -/
theorem svSeriesP40_coeff_thirty : svSeriesP40.coeff 30 = 52 := by
  have hp4 : HasCoeffsUpTo (svSubPow 4 svPartSeries) 30
      [1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0,
       15, 0, 0] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsSubPow hasCoeffsUpTo_part30) (by decide)
  have hp4sq : HasCoeffsUpTo ((svSubPow 4 svPartSeries) ^ 2) 30
      [1, 0, 0, 0, 2, 0, 0, 0, 5, 0, 0, 0, 10, 0, 0, 0, 20, 0, 0, 0, 36, 0, 0, 0, 65, 0, 0, 0,
       110, 0, 0] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hp4 hp4) (by decide)
  have ha4 : HasCoeffsUpTo (svSeriesAN 4) 30
      [1, 0, 0, 0, 1, -1, 0, -1, 3, -2, 0, -2, 6, -5, 1, -5, 13, -10, 3, -10, 24, -21, 8, -21,
       47, -39, 18, -40, 83, -74, 38] := by
    rw [svSeriesAN_def]
    exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hp4sq hasCoeffsUpTo_f4_30) (by decide)
  have hphi4 : HasCoeffsUpTo (svSubPow 4 svPhiSeries) 30
      [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
       1, 0, 0] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsSubPow hasCoeffsUpTo_phi30) (by decide)
  have hphi4_2 : HasCoeffsUpTo ((svSubPow 4 svPhiSeries) ^ 2) 30
      [1, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0,
       0, 0, 0] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi4 hphi4) (by decide)
  have hphi4_4 : HasCoeffsUpTo ((svSubPow 4 svPhiSeries) ^ 4) 30
      [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5, 0, 0, 0, -4, 0, 0, 0, -10, 0, 0, 0,
       8, 0, 0] := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi4_2 hphi4_2) (by decide)
  have hphi2 : HasCoeffsUpTo (svSubPow 2 svPhiSeries) 30
      [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
       0, 0, -1] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsSubPow hasCoeffsUpTo_phi30) (by decide)
  have hphi2_2 : HasCoeffsUpTo ((svSubPow 2 svPhiSeries) ^ 2) 30
      [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2, 0, -2, 0, 1, 0, 0, 0, 0, 0, 2, 0,
       3, 0, -2] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi2 hphi2) (by decide)
  have hpart2 : HasCoeffsUpTo (svPartSeries ^ 2) 30
      [1, 2, 5, 10, 20, 36, 65, 110, 185, 300, 481, 752, 1165, 1770, 2665, 3956, 5822, 8470,
       12230, 17490, 24842, 35002, 49010, 68150, 94235, 129512, 177087, 240840, 326015, 439190,
       589128] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hasCoeffsUpTo_part30
      hasCoeffsUpTo_part30) (by decide)
  have h1 : HasCoeffsUpTo ((svSubPow 4 svPhiSeries) ^ 4 * (svSubPow 2 svPhiSeries) ^ 2) 30
      [1, 0, -2, 0, -5, 0, 10, 0, 7, 0, -10, 0, 0, 0, -20, 0, -5, 0, 28, 0, 14, 0, 22, 0, -35,
       0, 0, 0, 13, 0, -70] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hphi4_4 hphi2_2) (by decide)
  have h2 : HasCoeffsUpTo ((svSubPow 4 svPhiSeries) ^ 4 * (svSubPow 2 svPhiSeries) ^ 2 *
      svPartSeries ^ 2) 30
      [1, 2, 3, 6, 5, 6, 10, 8, 12, 14, 11, 12, 18, 18, 15, 26, 17, 18, 31, 20, 21, 30, 28, 30,
       39, 26, 27, 38, 36, 36, 42] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul h1 hpart2) (by decide)
  have hP40 := hasCoeffsUpTo_lsMul h2 ha4
  rw [svSeriesP40_def, hP40 30 le_rfl]
  decide

/-- Exact computation $[s^{10}] P_{4h}(s) = 45$. -/
theorem svSeriesP4h_coeff_ten : svSeriesP4h.coeff 10 = 45 := by
  have hphi10 : HasCoeffsUpTo svPhiSeries 10 phi30List :=
    hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_phi30
  have hp10 : HasCoeffsUpTo svPartSeries 10 part30List :=
    hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_part30
  have h1x : HasCoeffsUpTo ((1 - PowerSeries.X) * svInvOneAddX) 10
      [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2] := by
    rw [mul_comm]
    have h0 : HasCoeffsUpTo ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 1) * 1) 10
        (lsMulOneSubXPow 10 1 (lsOne 10)) :=
      hasCoeffsUpTo_lsMulOneSubXPow (hasCoeffsUpTo_lsOne 10)
    exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsDivOneAddX (by simpa [pow_one, mul_one] using h0))
      (by decide)
  have hphi3 : HasCoeffsUpTo (svPhiSeries ^ 3) 10 [1, -3, 0, 5, 0, 0, -7, 0, 0, 0, 9] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsPow hphi10 3) (by decide)
  have hphi4 : HasCoeffsUpTo (svSubPow 4 svPhiSeries) 10 [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsSubPow hphi10) (by decide)
  have hp2 : HasCoeffsUpTo (svSubPow 2 svPartSeries) 10 [1, 0, 1, 0, 2, 0, 3, 0, 5, 0, 7] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsSubPow hp10) (by decide)
  have hp2sq : HasCoeffsUpTo ((svSubPow 2 svPartSeries) ^ 2) 10
      [1, 0, 2, 0, 5, 0, 10, 0, 20, 0, 36] := by
    rw [sq]; exact hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMul hp2 hp2) (by decide)
  have h1 := hasCoeffsUpTo_lsMul (hasCoeffsUpTo_lsMul h1x hphi3) (hasCoeffsUpTo_lsMul hphi4 hp2sq)
  have heq : svSeriesP4h =
      ((1 - PowerSeries.X) * svInvOneAddX * svPhiSeries ^ 3) *
        (svSubPow 4 svPhiSeries * (svSubPow 2 svPartSeries) ^ 2) := by
    rw [svSeriesP4h_eq]; ring
  rw [heq, h1 10 le_rfl]
  decide

/-- Refutation of $m = 41$: $8 \cdot [s^{30}] P_{40}(s) + 2 \cdot [s^{10}] P_{4h}(s) \ne 490$. -/
theorem svSeriesP40_P4h_m41_ne :
    8 * svSeriesP40.coeff 30 + 2 * svSeriesP4h.coeff 10 ≠ 490 := by
  rw [svSeriesP40_coeff_thirty, svSeriesP4h_coeff_ten]; decide

/-! ## Section 3: Odd-Index Refutation via Triangular Lattice Count -/

/-- Exact number of pairs $(a, b) \in \mathbb{N}^2$ with $a(a+1)/2 + b(b+1)/2 < k$. -/
def triCountList (k : ℕ) : ℕ :=
  ((List.range (Nat.sqrt (2 * k) + 1)).map fun a ↦
    let t := a * (a + 1) / 2
    if t < k then (Nat.sqrt (8 * (k - 1 - t) + 1) + 1) / 2 else 0).sum

private theorem tri_lt_iff_le_sqrt {b r : ℕ} :
    b * (b + 1) / 2 ≤ r ↔ b < (Nat.sqrt (8 * r + 1) + 1) / 2 := by
  have heven : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
  have h1 : b * (b + 1) / 2 ≤ r ↔ (2 * b + 1) * (2 * b + 1) ≤ 8 * r + 1 := by
    constructor
    · intro h
      have hm : b * (b + 1) ≤ 2 * r := by omega
      nlinarith
    · intro h
      have hm : b * (b + 1) ≤ 2 * r := by nlinarith
      omega
  rw [h1, ← Nat.le_sqrt]
  omega

private theorem tri_le_of_lt {a k : ℕ} (h : a * (a + 1) / 2 < k) :
    a < Nat.sqrt (2 * k) + 1 := by
  have heven : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
  have hsq : a * a ≤ 2 * k := by
    have hm : a * (a + 1) ≤ 2 * k := by omega
    nlinarith
  have hle : a ≤ Nat.sqrt (2 * k) := Nat.le_sqrt.mpr hsq
  omega

private theorem triCountList_cast_eq_sum (k : ℕ) :
    (triCountList k : ℤ) =
      ∑ a ∈ Finset.range (Nat.sqrt (2 * k) + 1),
        if a * (a + 1) / 2 < k then
          (((Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2 : ℕ) : ℤ)
        else 0 := by
  rw [triCountList]
  have hmap : ∀ (L : List ℕ) (g : ℕ → ℕ),
      ((L.map g).sum : ℤ) = (L.map fun x ↦ (g x : ℤ)).sum := fun L g ↦ by
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [hmap, list_sum_range_eq_finset_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by dsimp only; split_ifs <;> simp

private theorem sum_range_coeff_svTriSeries_sq (k : ℕ) :
    ∑ j ∈ Finset.range k, (svTriSeries ^ 2).coeff j = (triCountList k : ℤ) := by
  rw [triCountList_cast_eq_sum]
  set M := Nat.sqrt (2 * k) + 1
  have hcard_rhs :
      (∑ a ∈ Finset.range M,
        if a * (a + 1) / 2 < k then
          (((Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2 : ℕ) : ℤ)
        else 0) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        if a * (a + 1) / 2 + b * (b + 1) / 2 < k then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · set B := (Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2
      have hBM : B ≤ M := by
        by_contra hlt
        push Not at hlt
        have hb : M * (M + 1) / 2 ≤ k - 1 - a * (a + 1) / 2 := tri_lt_iff_le_sqrt.mpr hlt
        have hlt2 : M * (M + 1) / 2 < k := by omega
        have := tri_le_of_lt hlt2
        omega
      rw [← Finset.sum_filter]
      have hfilt :
          (Finset.range M).filter (fun b ↦ a * (a + 1) / 2 + b * (b + 1) / 2 < k) =
            Finset.range B := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hlt⟩
          exact tri_lt_iff_le_sqrt.mp (by omega)
        · intro hb
          refine ⟨lt_of_lt_of_le hb hBM, ?_⟩
          have := tri_lt_iff_le_sqrt.mpr hb
          omega
      rw [hfilt]
      simp
    · symm
      exact Finset.sum_eq_zero fun b _ ↦ by
        have hnot : ¬ (a * (a + 1) / 2 + b * (b + 1) / 2 < k) := by omega
        simp only [hnot, ↓reduceIte]
  rw [hcard_rhs]
  have htri_M : ∀ x < k, svTriSeries.coeff x =
      ∑ a ∈ Finset.range M, if a * (a + 1) / 2 = x then (1 : ℤ) else 0 := by
    intro x hx
    rw [coeff_svTriSeries]
    have hsub1 : ∑ a ∈ Finset.range (x + 1), (if a * (a + 1) / 2 = x then (1 : ℤ) else 0) =
        ∑ a ∈ Finset.range (max (x + 1) M), if a * (a + 1) / 2 = x then (1 : ℤ) else 0 := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun a _ hnot ↦ ?_
      have hne : a * (a + 1) / 2 ≠ x := fun heq ↦ by
        have hev : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
        have hle : a ≤ a * (a + 1) / 2 := by
          cases a with
          | zero => simp
          | succ a =>
            have : 2 * (a + 1) ≤ (a + 1) * ((a + 1) + 1) := by nlinarith
            omega
        exact hnot (Finset.mem_range.mpr (by omega))
      simp only [hne, ↓reduceIte]
    have hsub2 : ∑ a ∈ Finset.range M, (if a * (a + 1) / 2 = x then (1 : ℤ) else 0) =
        ∑ a ∈ Finset.range (max (x + 1) M), if a * (a + 1) / 2 = x then (1 : ℤ) else 0 := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun a _ hnot ↦ ?_
      have hne : a * (a + 1) / 2 ≠ x := fun heq ↦
        hnot (Finset.mem_range.mpr (tri_le_of_lt (by omega)))
      simp only [hne, ↓reduceIte]
    exact hsub1.trans hsub2.symm
  have hsq : ∀ j < k, (svTriSeries ^ 2).coeff j =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        if a * (a + 1) / 2 + b * (b + 1) / 2 = j then (1 : ℤ) else 0 := fun j hj ↦ by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ x ∈ Finset.range (j + 1),
        svTriSeries.coeff x * svTriSeries.coeff (j - x) =
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          if a * (a + 1) / 2 = x ∧ b * (b + 1) / 2 = j - x then (1 : ℤ) else 0 := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [htri_M x (by omega), htri_M (j - x) (by omega), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hsum : a * (a + 1) / 2 + b * (b + 1) / 2 = j
    · simp only [hsum, ↓reduceIte]
      rw [Finset.sum_eq_single (a * (a + 1) / 2)]
      · have h2 : b * (b + 1) / 2 = j - a * (a + 1) / 2 := by omega
        simp [h2]
      · intro x _ hx
        have hnot : ¬ (a * (a + 1) / 2 = x ∧ b * (b + 1) / 2 = j - x) := fun h ↦ hx h.1.symm
        simp only [hnot, ↓reduceIte]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    · simp only [hsum, ↓reduceIte]
      exact Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_range] at hx
        have hnot : ¬ (a * (a + 1) / 2 = x ∧ b * (b + 1) / 2 = j - x) := by omega
        simp only [hnot, ↓reduceIte]
  rw [Finset.sum_congr rfl fun j hj ↦ hsq j (Finset.mem_range.mp hj), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hlt : a * (a + 1) / 2 + b * (b + 1) / 2 < k
  · simp only [hlt, ↓reduceIte]
    rw [Finset.sum_eq_single (a * (a + 1) / 2 + b * (b + 1) / 2)]
    · simp
    · intro j _ hj; simp only [Ne.symm hj, ↓reduceIte]
    · intro hn; exact absurd (Finset.mem_range.mpr hlt) hn
  · simp only [hlt, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hne : a * (a + 1) / 2 + b * (b + 1) / 2 ≠ j := by omega
      simp only [hne, ↓reduceIte]

theorem coeff_svSeriesPodd_eq_triCountList (k : ℕ) :
    svSeriesPodd.coeff k = (triCountList (k + 1) : ℤ) + (triCountList k : ℤ) := by
  have h1 := sum_range_coeff_svTriSeries_sq (k + 1)
  have h0 := sum_range_coeff_svTriSeries_sq k
  rw [Finset.sum_range_succ] at h1
  rw [coeff_svSeriesPodd, h0]
  linarith

theorem triCountList_mono : Monotone triCountList := by
  intro k₁ k₂ hle
  have h1 := sum_range_coeff_svTriSeries_sq k₁
  have h2 := sum_range_coeff_svTriSeries_sq k₂
  have hnn : ∀ j : ℕ, 0 ≤ (svTriSeries ^ 2).coeff j := fun j ↦ by
    rw [sq, PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ ?_ <;>
      · rw [coeff_svTriSeries]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsub : ∑ j ∈ Finset.range k₁, (svTriSeries ^ 2).coeff j ≤
      ∑ j ∈ Finset.range k₂, (svTriSeries ^ 2).coeff j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun j _ _ ↦ hnn j
  omega

/-- Lower bound for a single linear segment $\sum_{a=lo}^{hi-1} (\lfloor (C - p a)/q \rfloor + 1)$
scaled by $2 q$. -/
private theorem linear_seg_bound {lo hi C p q : ℕ} (hq : 1 ≤ q)
    (hlo : lo ≤ hi) (hC : ∀ a, lo ≤ a → a < hi → p * a ≤ C) :
    (2 * ((hi : ℤ) - (lo : ℤ)) * ((C : ℤ) + 1)) -
        (p : ℤ) * ((hi : ℤ) * ((hi : ℤ) - 1) - (lo : ℤ) * ((lo : ℤ) - 1)) ≤
      (2 * (q : ℤ)) * ∑ a ∈ Finset.Ico lo hi, (((C - p * a) / q + 1 : ℕ) : ℤ) := by
  have hstep : ∀ a ∈ Finset.Ico lo hi,
      ((C : ℤ) + 1 - (p : ℤ) * (a : ℤ)) ≤
        (q : ℤ) * (((C - p * a) / q + 1 : ℕ) : ℤ) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have hle := hC a ha.1 ha.2
    have hdiv : C - p * a + 1 ≤ q * ((C - p * a) / q + 1) := by
      have := Nat.div_add_mod (C - p * a) q
      have := Nat.mod_lt (C - p * a) (by omega : 0 < q)
      nlinarith
    have hdivZ : ((C - p * a : ℕ) : ℤ) + 1 ≤
        (q : ℤ) * (((C - p * a) / q + 1 : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    have hsubZ : ((C - p * a : ℕ) : ℤ) = (C : ℤ) - (p : ℤ) * (a : ℤ) := by
      rw [Int.ofNat_sub hle, Nat.cast_mul]
    linarith
  have hsum : ∑ a ∈ Finset.Ico lo hi, ((C : ℤ) + 1 - (p : ℤ) * (a : ℤ)) ≤
      (q : ℤ) * ∑ a ∈ Finset.Ico lo hi, (((C - p * a) / q + 1 : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have hsum_id : 2 * ∑ a ∈ Finset.Ico lo hi, ((C : ℤ) + 1 - (p : ℤ) * (a : ℤ)) =
      (2 * ((hi : ℤ) - (lo : ℤ)) * ((C : ℤ) + 1)) -
        (p : ℤ) * ((hi : ℤ) * ((hi : ℤ) - 1) - (lo : ℤ) * ((lo : ℤ) - 1)) := by
    have hsum_a : ∀ n : ℕ,
        2 * ∑ a ∈ Finset.range n, (a : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast; ring
    have hIco_a : 2 * ∑ a ∈ Finset.Ico lo hi, (a : ℤ) =
        (hi : ℤ) * ((hi : ℤ) - 1) - (lo : ℤ) * ((lo : ℤ) - 1) := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun a : ℕ ↦ (a : ℤ)) hlo
      have hhi := hsum_a hi
      have hlo' := hsum_a lo
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      ← Finset.mul_sum, mul_sub]
    have hhi_sub : ((hi - lo : ℕ) : ℤ) = (hi : ℤ) - (lo : ℤ) := Int.ofNat_sub hlo
    rw [hhi_sub]
    have hmul : 2 * ((p : ℤ) * ∑ a ∈ Finset.Ico lo hi, (a : ℤ)) =
        (p : ℤ) * (2 * ∑ a ∈ Finset.Ico lo hi, (a : ℤ)) := by ring
    rw [hmul, hIco_a]
    ring
  linarith

private theorem triCountList_ge_sum_of_sq_le {k R lo hi C p q : ℕ}
    (hR : R * R ≤ 8 * k)
    (hseg : ∀ a, lo ≤ a → a < hi →
      p * a ≤ C ∧ (2 * a + 1) ^ 2 + (2 * ((C - p * a) / q) + 1) ^ 2 ≤ R * R) :
    ∑ a ∈ Finset.Ico lo hi, (((C - p * a) / q + 1 : ℕ) : ℤ) ≤
      ∑ a ∈ Finset.Ico lo hi,
        if a * (a + 1) / 2 < k then
          (((Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2 : ℕ) : ℤ)
        else 0 := by
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha
  obtain ⟨_, hsq⟩ := hseg a ha.1 ha.2
  set b := (C - p * a) / q
  have h4 : 4 * (a * (a + 1)) + 4 * (b * (b + 1)) + 2 ≤ 8 * k := by nlinarith
  have hea : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
  have heb : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
  have hsum_lt : a * (a + 1) / 2 + b * (b + 1) / 2 < k := by omega
  have ha_lt : a * (a + 1) / 2 < k := by omega
  simp only [ha_lt, ↓reduceIte]
  have hb_lt : b < (Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2 :=
    tri_lt_iff_le_sqrt.mp (by omega)
  exact_mod_cast hb_lt

private theorem seg1_sq {x y R : ℕ} (h1 : x + 5 * y ≤ 5 * R) (h2 : 13 * x ≤ 5 * R) :
    x ^ 2 + y ^ 2 ≤ R * R := by
  zify at h1 h2 ⊢; nlinarith

private theorem seg2_sq {x y R : ℕ} (h1 : 4 * x + 7 * y ≤ 8 * R)
    (h2 : 5 * R ≤ 13 * x) (h3 : 5 * x ≤ 3 * R) :
    x ^ 2 + y ^ 2 ≤ R * R := by
  zify at h1 h2 h3 ⊢
  have hq : (13 * (x : ℤ) - 5 * (R : ℤ)) * (5 * (x : ℤ) - 3 * (R : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  nlinarith

private theorem seg3_sq {x y R : ℕ} (h1 : 5 * x + 5 * y ≤ 7 * R)
    (h2 : 3 * R ≤ 5 * x) (h3 : 5 * x ≤ 4 * R) :
    x ^ 2 + y ^ 2 ≤ R * R := by
  zify at h1 h2 h3 ⊢
  have hq : (5 * (x : ℤ) - 3 * (R : ℤ)) * (5 * (x : ℤ) - 4 * (R : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  nlinarith

private theorem seg4_sq {x y R : ℕ} (h1 : 7 * x + 4 * y ≤ 8 * R)
    (h2 : 4 * R ≤ 5 * x) (h3 : 13 * x ≤ 12 * R) :
    x ^ 2 + y ^ 2 ≤ R * R := by
  zify at h1 h2 h3 ⊢
  have hq : (5 * (x : ℤ) - 4 * (R : ℤ)) * (13 * (x : ℤ) - 12 * (R : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  nlinarith

private theorem seg5_sq {x y R : ℕ} (h1 : 5 * x + y ≤ 5 * R)
    (h2 : 12 * R ≤ 13 * x) (h3 : x ≤ R) :
    x ^ 2 + y ^ 2 ≤ R * R := by
  zify at h1 h2 h3 ⊢
  have hq : ((x : ℤ) - (R : ℤ)) * (13 * (x : ℤ) - 12 * (R : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  nlinarith

private theorem podd_poly_algebra {k R A1 A2 A3 A4 A5 T : ℤ}
    (hR114 : 114 ≤ R) (hkR : 8 * k + 1 ≤ (R + 1) ^ 2)
    (hA5_lo : R - 2 ≤ 2 * A5) (hA5_hi : 2 * A5 ≤ R - 1)
    (hS_le :
      28 * (2 * (A1 - 0) * (5 * R - 6 + 1) - 2 * (A1 * (A1 - 1) - 0 * (0 - 1))) +
      20 * (2 * (A2 - A1) * (8 * R - 11 + 1) - 8 * (A2 * (A2 - 1) - A1 * (A1 - 1))) +
      28 * (2 * (A3 - A2) * (7 * R - 10 + 1) - 10 * (A3 * (A3 - 1) - A2 * (A2 - 1))) +
      35 * (2 * (A4 - A3) * (8 * R - 11 + 1) - 14 * (A4 * (A4 - 1) - A3 * (A3 - 1))) +
      140 * (2 * (A5 - A4) * (5 * R - 6 + 1) - 10 * (A5 * (A5 - 1) - A4 * (A4 - 1))) ≤
      560 * T) :
    3 * k + 1 < 2 * T := by
  set S : ℤ :=
    28 * (2 * (A1 - 0) * (5 * R - 6 + 1) - 2 * (A1 * (A1 - 1) - 0 * (0 - 1))) +
    20 * (2 * (A2 - A1) * (8 * R - 11 + 1) - 8 * (A2 * (A2 - 1) - A1 * (A1 - 1))) +
    28 * (2 * (A3 - A2) * (7 * R - 10 + 1) - 10 * (A3 * (A3 - 1) - A2 * (A2 - 1))) +
    35 * (2 * (A4 - A3) * (8 * R - 11 + 1) - 14 * (A4 * (A4 - 1) - A3 * (A3 - 1))) +
    140 * (2 * (A5 - A4) * (5 * R - 6 + 1) - 10 * (A5 * (A5 - 1) - A4 * (A4 - 1)))
  have hS_id : 390 * S =
      15 * (52 * A1 - 10 * R + 4) ^ 2 +
      13 * (60 * A2 - 18 * R - 4) ^ 2 +
      91 * (30 * A3 - 12 * R - 1) ^ 2 +
      525 * (26 * A4 - 12 * R - 3) ^ 2 -
      15 * (10 * R - 4) ^ 2 -
      13 * (18 * R + 4) ^ 2 -
      91 * (12 * R + 1) ^ 2 -
      525 * (12 * R + 3) ^ 2 +
      390 * (350 * R ^ 2 - 350 * (2 * A5 - R) ^ 2) := by
    dsimp only [S]; ring
  have hA5_sq : (2 * A5 - R) ^ 2 ≤ 4 := by nlinarith
  have hS_lb :
      -15 * (10 * R - 4) ^ 2 - 13 * (18 * R + 4) ^ 2 -
        91 * (12 * R + 1) ^ 2 - 525 * (12 * R + 3) ^ 2 +
        390 * (350 * R ^ 2 - 1400) ≤ 390 * S := by
    have hq1 := sq_nonneg (52 * A1 - 10 * R + 4)
    have hq2 := sq_nonneg (60 * A2 - 18 * R - 4)
    have hq3 := sq_nonneg (30 * A3 - 12 * R - 1)
    have hq4 := sq_nonneg (26 * A4 - 12 * R - 3)
    linarith
  have hR_poly :
      390 * (210 * (R + 1) ^ 2 + 350) <
        2 * (-15 * (10 * R - 4) ^ 2 - 13 * (18 * R + 4) ^ 2 -
          91 * (12 * R + 1) ^ 2 - 525 * (12 * R + 3) ^ 2 +
          390 * (350 * R ^ 2 - 1400)) := by
    have hsq : 114 * (R - 114) ≤ R * (R - 114) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  linarith

/-- Closed-form 5-segment Pythagorean polygon lower bound: for all `k ≥ 1625`,
$[s^k] P_{\mathrm{odd}}(s) > 3k + 1$. -/
theorem svSeriesPodd_coeff_gt_of_ge (k : ℕ) (hk : 1625 ≤ k) :
    3 * (k : ℤ) + 1 < svSeriesPodd.coeff k := by
  set R := Nat.sqrt (8 * k)
  have hR_le : R * R ≤ 8 * k := Nat.sqrt_le (8 * k)
  have hR_gt : 8 * k < (R + 1) * (R + 1) := Nat.lt_succ_sqrt (8 * k)
  have hR114 : 114 ≤ R := Nat.le_sqrt.mpr (by omega)
  set A1 := (5 * R + 13) / 26
  set A2 := (3 * R + 5) / 10
  set A3 := (4 * R + 5) / 10
  set A4 := (12 * R + 13) / 26
  set A5 := (R - 1) / 2
  have hord : A1 ≤ A2 ∧ A2 ≤ A3 ∧ A3 ≤ A4 ∧ A4 ≤ A5 := by omega
  set f : ℕ → ℤ := fun a ↦
    if a * (a + 1) / 2 < k then
      (((Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2 : ℕ) : ℤ)
    else 0
  have hA5M : A5 ≤ Nat.sqrt (2 * k) + 1 := by
    have hA5_2 : 2 * A5 ≤ R := by omega
    have hsq : A5 * A5 ≤ 2 * k := by nlinarith
    have := Nat.le_sqrt.mpr hsq
    omega
  have htri_ge : ∑ a ∈ Finset.range A5, f a ≤ (triCountList k : ℤ) := by
    rw [triCountList_cast_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hA5M) fun a _ _ ↦ by
      dsimp only [f]; split_ifs <;> positivity
  have hsplit : ∑ a ∈ Finset.range A5, f a =
      (∑ a ∈ Finset.Ico 0 A1, f a) + (∑ a ∈ Finset.Ico A1 A2, f a) +
      (∑ a ∈ Finset.Ico A2 A3, f a) + (∑ a ∈ Finset.Ico A3 A4, f a) +
      (∑ a ∈ Finset.Ico A4 A5, f a) := by
    have h01 : Finset.Ico 0 A1 = Finset.range A1 := Nat.Ico_zero_eq_range A1
    rw [h01, Finset.sum_range_add_sum_Ico f hord.1,
      Finset.sum_range_add_sum_Ico f hord.2.1,
      Finset.sum_range_add_sum_Ico f hord.2.2.1,
      Finset.sum_range_add_sum_Ico f hord.2.2.2]
  have hs1 : ∑ a ∈ Finset.Ico 0 A1, (((5 * R - 6 - 2 * a) / 10 + 1 : ℕ) : ℤ) ≤
      ∑ a ∈ Finset.Ico 0 A1, f a := by
    refine triCountList_ge_sum_of_sq_le hR_le fun a _ ha ↦ ⟨by omega, ?_⟩
    have hb : 10 * ((5 * R - 6 - 2 * a) / 10) ≤ 5 * R - 6 - 2 * a := Nat.mul_div_le _ 10
    exact seg1_sq (by omega) (by omega)
  have hs2 : ∑ a ∈ Finset.Ico A1 A2, (((8 * R - 11 - 8 * a) / 14 + 1 : ℕ) : ℤ) ≤
      ∑ a ∈ Finset.Ico A1 A2, f a := by
    refine triCountList_ge_sum_of_sq_le hR_le fun a ha1 ha2 ↦ ⟨by omega, ?_⟩
    have hb : 14 * ((8 * R - 11 - 8 * a) / 14) ≤ 8 * R - 11 - 8 * a := Nat.mul_div_le _ 14
    exact seg2_sq (by omega) (by omega) (by omega)
  have hs3 : ∑ a ∈ Finset.Ico A2 A3, (((7 * R - 10 - 10 * a) / 10 + 1 : ℕ) : ℤ) ≤
      ∑ a ∈ Finset.Ico A2 A3, f a := by
    refine triCountList_ge_sum_of_sq_le hR_le fun a ha2 ha3 ↦ ⟨by omega, ?_⟩
    have hb : 10 * ((7 * R - 10 - 10 * a) / 10) ≤ 7 * R - 10 - 10 * a := Nat.mul_div_le _ 10
    exact seg3_sq (by omega) (by omega) (by omega)
  have hs4 : ∑ a ∈ Finset.Ico A3 A4, (((8 * R - 11 - 14 * a) / 8 + 1 : ℕ) : ℤ) ≤
      ∑ a ∈ Finset.Ico A3 A4, f a := by
    refine triCountList_ge_sum_of_sq_le hR_le fun a ha3 ha4 ↦ ⟨by omega, ?_⟩
    have hb : 8 * ((8 * R - 11 - 14 * a) / 8) ≤ 8 * R - 11 - 14 * a := Nat.mul_div_le _ 8
    exact seg4_sq (by omega) (by omega) (by omega)
  have hs5 : ∑ a ∈ Finset.Ico A4 A5, (((5 * R - 6 - 10 * a) / 2 + 1 : ℕ) : ℤ) ≤
      ∑ a ∈ Finset.Ico A4 A5, f a := by
    refine triCountList_ge_sum_of_sq_le hR_le fun a ha4 ha5 ↦ ⟨by omega, ?_⟩
    have hb : 2 * ((5 * R - 6 - 10 * a) / 2) ≤ 5 * R - 6 - 10 * a := Nat.mul_div_le _ 2
    exact seg5_sq (by omega) (by omega) (by omega)
  have hb1 := linear_seg_bound (lo := 0) (hi := A1) (C := 5 * R - 6) (p := 2) (q := 10)
    (by omega) (by omega) (fun a _ ha ↦ by omega)
  have hb2 := linear_seg_bound (lo := A1) (hi := A2) (C := 8 * R - 11) (p := 8) (q := 14)
    (by omega) hord.1 (fun a _ ha ↦ by omega)
  have hb3 := linear_seg_bound (lo := A2) (hi := A3) (C := 7 * R - 10) (p := 10) (q := 10)
    (by omega) hord.2.1 (fun a _ ha ↦ by omega)
  have hb4 := linear_seg_bound (lo := A3) (hi := A4) (C := 8 * R - 11) (p := 14) (q := 8)
    (by omega) hord.2.2.1 (fun a _ ha ↦ by omega)
  have hb5 := linear_seg_bound (lo := A4) (hi := A5) (C := 5 * R - 6) (p := 10) (q := 2)
    (by omega) hord.2.2.2 (fun a _ ha ↦ by omega)
  have hC1 : ((5 * R - 6 : ℕ) : ℤ) = 5 * (R : ℤ) - 6 := by omega
  have hC2 : ((8 * R - 11 : ℕ) : ℤ) = 8 * (R : ℤ) - 11 := by omega
  have hC3 : ((7 * R - 10 : ℕ) : ℤ) = 7 * (R : ℤ) - 10 := by omega
  rw [hC1] at hb1 hb5
  rw [hC2] at hb2 hb4
  rw [hC3] at hb3
  simp only [Nat.cast_ofNat, Nat.cast_zero] at hb1 hb2 hb3 hb4 hb5
  have hS_le :
      28 * (2 * ((A1 : ℤ) - 0) * (5 * (R : ℤ) - 6 + 1) -
        2 * ((A1 : ℤ) * ((A1 : ℤ) - 1) - 0 * (0 - 1))) +
      20 * (2 * ((A2 : ℤ) - (A1 : ℤ)) * (8 * (R : ℤ) - 11 + 1) -
        8 * ((A2 : ℤ) * ((A2 : ℤ) - 1) - (A1 : ℤ) * ((A1 : ℤ) - 1))) +
      28 * (2 * ((A3 : ℤ) - (A2 : ℤ)) * (7 * (R : ℤ) - 10 + 1) -
        10 * ((A3 : ℤ) * ((A3 : ℤ) - 1) - (A2 : ℤ) * ((A2 : ℤ) - 1))) +
      35 * (2 * ((A4 : ℤ) - (A3 : ℤ)) * (8 * (R : ℤ) - 11 + 1) -
        14 * ((A4 : ℤ) * ((A4 : ℤ) - 1) - (A3 : ℤ) * ((A3 : ℤ) - 1))) +
      140 * (2 * ((A5 : ℤ) - (A4 : ℤ)) * (5 * (R : ℤ) - 6 + 1) -
        10 * ((A5 : ℤ) * ((A5 : ℤ) - 1) - (A4 : ℤ) * ((A4 : ℤ) - 1))) ≤
      560 * (triCountList k : ℤ) := by
    linarith [hsplit, htri_ge, hs1, hs2, hs3, hs4, hs5, hb1, hb2, hb3, hb4, hb5]
  have hkR : 8 * (k : ℤ) + 1 ≤ ((R : ℤ) + 1) ^ 2 := by
    have : 8 * k + 1 ≤ (R + 1) * (R + 1) := hR_gt
    zify at this
    nlinarith
  have h2tri : 3 * (k : ℤ) + 1 < 2 * (triCountList k : ℤ) :=
    podd_poly_algebra (by exact_mod_cast hR114) hkR (by omega) (by omega) hS_le
  have hmono : (triCountList k : ℤ) ≤ (triCountList (k + 1) : ℤ) := by
    exact_mod_cast triCountList_mono (Nat.le_succ k)
  rw [coeff_svSeriesPodd_eq_triCountList]
  linarith

/-- Structural-recursion binary search finding $b$ with $b(b+1)/2 \le \text{rem}$. -/
def bsearchTri (rem : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * (mid + 1) / 2 ≤ rem then bsearchTri rem fuel mid hi
    else bsearchTri rem fuel lo mid

private theorem bsearchTri_le (rem : ℕ) :
    ∀ (fuel lo hi : ℕ), lo * (lo + 1) / 2 ≤ rem →
      let b := bsearchTri rem fuel lo hi
      b * (b + 1) / 2 ≤ rem
  | 0, lo, _, h => h
  | fuel + 1, lo, hi, h => by
    simp only [bsearchTri]
    split_ifs with hmid
    · exact bsearchTri_le rem fuel _ hi hmid
    · exact bsearchTri_le rem fuel lo _ h

/-- Fast kernel-reducible lower bound for `triCountList k` (exact for all `k ≤ 2000`). -/
def triCountLower (k : ℕ) : ℕ :=
  ((List.range 64).map fun a ↦
    let t := a * (a + 1) / 2
    if t < k then bsearchTri (k - 1 - t) 7 0 64 + 1 else 0).sum

private theorem list_sum_nat_range_eq_finset_sum (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ]

private theorem triCountLower_le_triCountList {k : ℕ} (hk : k ≤ 2000) :
    triCountLower k ≤ triCountList k := by
  rw [triCountLower, triCountList, list_sum_nat_range_eq_finset_sum,
    list_sum_nat_range_eq_finset_sum]
  set M := Nat.sqrt (2 * k) + 1
  have hM64 : M ≤ 64 := by
    have : Nat.sqrt (2 * k) < 64 := Nat.sqrt_lt'.mpr (by omega)
    omega
  have hsplit := Finset.sum_range_add_sum_Ico (fun a ↦
    let t := a * (a + 1) / 2
    if t < k then bsearchTri (k - 1 - t) 7 0 64 + 1 else 0) hM64
  rw [← hsplit]
  have hzero : ∑ a ∈ Finset.Ico M 64,
      (let t := a * (a + 1) / 2
       if t < k then bsearchTri (k - 1 - t) 7 0 64 + 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have hnot : ¬ (a * (a + 1) / 2 < k) := fun hlt ↦ by
      have := tri_le_of_lt hlt; omega
    simp only [hnot, ↓reduceIte]
  rw [hzero, add_zero]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  dsimp only
  split_ifs with hlt
  · have hb := bsearchTri_le (k - 1 - a * (a + 1) / 2) 7 0 64 (by simp)
    exact tri_lt_iff_le_sqrt.mp hb
  · exact le_rfl

/-- Exact kernel-reducible count for small `k ≤ 21`. -/
def triCountSmall (k : ℕ) : ℕ :=
  ((List.range 7).map fun a ↦
    ((List.range 7).map fun b ↦
      if a * (a + 1) / 2 + b * (b + 1) / 2 < k then 1 else 0).sum).sum

private theorem triCountSmall_eq_triCountList {k : ℕ} (hk : k ≤ 21) :
    (triCountSmall k : ℤ) = (triCountList k : ℤ) := by
  have hsm : (triCountSmall k : ℤ) =
      ∑ a ∈ Finset.range 7, ∑ b ∈ Finset.range 7,
        if a * (a + 1) / 2 + b * (b + 1) / 2 < k then (1 : ℤ) else 0 := by
    have hmap : ∀ (L : List ℕ) (g : ℕ → ℕ),
        ((L.map g).sum : ℤ) = (L.map fun x ↦ (g x : ℤ)).sum := fun L g ↦ by
      induction L with
      | nil => simp
      | cons x xs ih => simp [ih]
    rw [triCountSmall, hmap, list_sum_range_eq_finset_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hmap, list_sum_range_eq_finset_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  rw [hsm]
  have hlist : (triCountList k : ℤ) =
      ∑ a ∈ Finset.range (Nat.sqrt (2 * k) + 1), ∑ b ∈ Finset.range (Nat.sqrt (2 * k) + 1),
        if a * (a + 1) / 2 + b * (b + 1) / 2 < k then (1 : ℤ) else 0 := by
    rw [triCountList_cast_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · set B := (Nat.sqrt (8 * (k - 1 - a * (a + 1) / 2) + 1) + 1) / 2
      have hBM : B ≤ Nat.sqrt (2 * k) + 1 := by
        by_contra hlt; push Not at hlt
        have hb := tri_lt_iff_le_sqrt.mpr hlt
        have := tri_le_of_lt
          (by omega : (Nat.sqrt (2 * k) + 1) * ((Nat.sqrt (2 * k) + 1) + 1) / 2 < k)
        omega
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (Nat.sqrt (2 * k) + 1)).filter
          (fun b ↦ a * (a + 1) / 2 + b * (b + 1) / 2 < k) = Finset.range B := by
        ext b; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hlt⟩; exact tri_lt_iff_le_sqrt.mp (by omega)
        · intro hb; exact ⟨lt_of_lt_of_le hb hBM, by have := tri_lt_iff_le_sqrt.mpr hb; omega⟩
      rw [hfilt]; simp
    · symm; exact Finset.sum_eq_zero fun b _ ↦ by
        have hnot : ¬ (a * (a + 1) / 2 + b * (b + 1) / 2 < k) := by omega
        simp only [hnot, ↓reduceIte]
  rw [hlist]
  have hM7 : Nat.sqrt (2 * k) + 1 ≤ 7 := by
    have : Nat.sqrt (2 * k) < 7 := Nat.sqrt_lt'.mpr (by omega)
    omega
  have hinner : ∀ a : ℕ,
      (∑ b ∈ Finset.range (Nat.sqrt (2 * k) + 1),
        if a * (a + 1) / 2 + b * (b + 1) / 2 < k then (1 : ℤ) else 0) =
      ∑ b ∈ Finset.range 7,
        if a * (a + 1) / 2 + b * (b + 1) / 2 < k then (1 : ℤ) else 0 := fun a ↦ by
    refine Finset.sum_subset (Finset.range_mono hM7) fun b _ hnot ↦ ?_
    have hb7 : ¬ (a * (a + 1) / 2 + b * (b + 1) / 2 < k) := fun hlt ↦
      hnot (Finset.mem_range.mpr (tri_le_of_lt (by omega)))
    simp only [hb7, ↓reduceIte]
  symm
  rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
  refine Finset.sum_subset (Finset.range_mono hM7) fun a _ hnot ↦ ?_
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have ha7 : ¬ (a * (a + 1) / 2 + b * (b + 1) / 2 < k) := fun hlt ↦
    hnot (Finset.mem_range.mpr (tri_le_of_lt (by omega)))
  simp only [ha7, ↓reduceIte]

/-- Monotone checkpoint chain verifier for $P_{\mathrm{odd}}[m] > 3m + 1$ over `lo ≤ m < hi`. -/
def checkPoddChain (lo : ℕ) : List ℕ → ℕ → Bool
  | [], hi => decide (hi ≤ lo)
  | next :: rest, hi =>
    decide (lo < next ∧ 3 * next ≤ triCountLower (lo + 1) + triCountLower lo + 1) &&
      checkPoddChain next rest hi

private theorem checkPoddChain_sound :
    ∀ (lo : ℕ) (ks : List ℕ) (hi : ℕ), hi ≤ 1999 → checkPoddChain lo ks hi = true →
      ∀ m, lo ≤ m → m < hi → 3 * m + 1 < triCountList (m + 1) + triCountList m
  | lo, [], hi, _, h, m, hlo, hhi => by
    simp only [checkPoddChain, decide_eq_true_eq] at h; omega
  | lo, next :: rest, hi, hhi, h, m, hlo, hmhi => by
    simp only [checkPoddChain, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hstep : m < next
    · have hlo1 : triCountLower lo ≤ triCountList lo := triCountLower_le_triCountList (by omega)
      have hlo2 : triCountLower (lo + 1) ≤ triCountList (lo + 1) :=
        triCountLower_le_triCountList (by omega)
      have h1 : triCountList lo ≤ triCountList m := triCountList_mono hlo
      have h2 : triCountList (lo + 1) ≤ triCountList (m + 1) :=
        triCountList_mono (Nat.succ_le_succ hlo)
      omega
    · exact checkPoddChain_sound next rest hi hhi h.2 m (by omega) hmhi

private theorem podd_mid_bound {k : ℕ} (hlo : 21 ≤ k) (hhi : k < 1625) :
    3 * k + 1 < triCountList (k + 1) + triCountList k := by
  have c1 : checkPoddChain 21
      [22, 24, 25, 27, 28, 29, 31, 33, 35, 36, 37, 39, 42, 44, 46] 46 = true := by decide
  have c2 : checkPoddChain 46
      [49, 52, 55, 57, 61, 65, 67, 71, 75, 78, 81, 85, 90, 93, 98, 103] 103 = true := by decide
  have c3 : checkPoddChain 103
      [108, 114, 120, 125, 131, 137, 145, 152, 159, 168, 175, 185, 193, 203, 213, 224]
      224 = true := by decide
  have c4 : checkPoddChain 224
      [233, 245, 257, 271, 283, 298, 312, 329, 345, 361, 379, 395, 413, 433, 452, 474, 499]
      499 = true := by decide
  have c5 : checkPoddChain 499
      [523, 546, 573, 601, 630, 657, 688, 723, 758, 795, 834, 873, 915, 960, 1006, 1055]
      1055 = true := by decide
  have c6 : checkPoddChain 1055
      [1104, 1158, 1213, 1270, 1330, 1392, 1459, 1531, 1603, 1681] 1625 = true := by decide
  by_cases h1 : k < 46
  · exact checkPoddChain_sound _ _ _ (by omega) c1 k hlo h1
  · by_cases h2 : k < 103
    · exact checkPoddChain_sound _ _ _ (by omega) c2 k (by omega) h2
    · by_cases h3 : k < 224
      · exact checkPoddChain_sound _ _ _ (by omega) c3 k (by omega) h3
      · by_cases h4 : k < 499
        · exact checkPoddChain_sound _ _ _ (by omega) c4 k (by omega) h4
        · by_cases h5 : k < 1055
          · exact checkPoddChain_sound _ _ _ (by omega) c5 k (by omega) h5
          · exact checkPoddChain_sound _ _ _ (by omega) c6 k (by omega) hhi

/-- Complete odd-index refutation: for every $k \in \mathbb{N}$ with
$2k + 1 \notin \{1, 3, 5, 7, 11, 13, 19, 31, 41\}$, $[s^k] P_{\mathrm{odd}}(s) \ne 3k + 1$. -/
theorem svSeriesPodd_coeff_ne {k : ℕ}
    (hk : 2 * k + 1 ∉ ({1, 3, 5, 7, 11, 13, 19, 31, 41} : Finset ℕ)) :
    svSeriesPodd.coeff k ≠ 3 * (k : ℤ) + 1 := by
  by_cases hbig : 1625 ≤ k
  · exact ne_of_gt (svSeriesPodd_coeff_gt_of_ge k hbig)
  · by_cases hmid : 21 ≤ k
    · have hgt := podd_mid_bound hmid (by omega)
      rw [coeff_svSeriesPodd_eq_triCountList]
      omega
    · rw [coeff_svSeriesPodd_eq_triCountList, ← triCountSmall_eq_triCountList (by omega),
        ← triCountSmall_eq_triCountList (by omega)]
      have hsmall : ∀ j ∈ Finset.range 21,
          2 * j + 1 ∉ ({1, 3, 5, 7, 11, 13, 19, 31, 41} : Finset ℕ) →
          triCountSmall (j + 1) + triCountSmall j ≠ 3 * j + 1 := by decide
      have hne := hsmall k (Finset.mem_range.mpr (by omega)) hk
      omega

end TauCeti


