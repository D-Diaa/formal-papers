module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.Permutation.PermCycle.StirlingBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# The Hammersley–Erdős Theorem on Distinct Consecutive Unsigned Stirling Numbers

This module proves the Hammersley–Erdős theorem (`PaperLib.Nat.stirlingFirst_succ_ne`,
Hammersley 1951; Erdős 1953): for every integer $n \ge 3$ and every $k \le n$, consecutive unsigned
Stirling numbers of the first kind in the same row are distinct:
\[
  \genfrac{[}{]}{0pt}{}{n}{k + 1} \neq \genfrac{[}{]}{0pt}{}{n}{k}.
\]

The proof combines:
1. The subset-product formula expressing $\genfrac{[}{]}{0pt}{}{m + 1}{j + 1}$ as the sum of
   products of complements of $j$-subsets of $\{1, \dots, m\}$, together with exact closed forms for
   columns $1, 2, 3$ in terms of harmonic numbers $H_m$ and $H_m^{(2)}$.
2. The strict harmonic peak inequality $k \genfrac{[}{]}{0pt}{}{m + 1}{k + 1} < H_m
   \genfrac{[}{]}{0pt}{}{m + 1}{k}$ for $m \ge 2$ and $2 \le k \le m$, which forces
   $m > (2718 / 1000)^{k - 1}$ whenever equality holds.
3. A prime-in-interval divisibility obstruction: if $p$ is prime and $t p \le m < (t + 1) p$ with
   $k \le t$, then equality forces $p \mid \genfrac{[}{]}{0pt}{}{t + 1}{k + 1}$; specialized to
   $t = k$, this refutes equality whenever $m \in \bigcup_{p \text{ prime}} [k p, (k + 1) p)$, and
   across $k \le t < 3 k$ with Chebyshev's $\theta(x)$ bounds it forces every prime
   $p \in (m / (3 k), m / k]$ to divide $\prod_{t = k}^{3 k - 1} \genfrac{[}{]}{0pt}{}{t + 1}{k +
   1} \le (3 k)^{4 k^2}$, which is impossible for large $m / k$.
4. Explicit overlapping prime chains for $3 \le k \le 15$ bridging the harmonic lower bound to the
   Chebyshev asymptotic threshold (while $(2718 / 1000)^{k - 1}$ already exceeds the threshold for
   all $k \ge 16$), together with small-$m$ computational verification.

## Main declarations

- `PaperLib.Nat.stirlingSubsetProd`: sum of complement products
  $\sum_{U \in \binom{[m]}{j}} \prod_{i \in [m] \setminus U} i$.
- `PaperLib.Nat.stirlingFirst_succ_eq_sum_powersetCard_prod`: subset-product formula
  $(m + 1).\mathrm{stirlingFirst}\,(j + 1) = \mathrm{stirlingSubsetProd}\,m\,j$.
- `PaperLib.Nat.stirlingFirst_two_right_eq`, `PaperLib.Nat.stirlingFirst_three_right_eq`:
  harmonic-number formulas for columns $2$ and $3$.
- `PaperLib.Nat.mul_stirlingFirst_lt_harmonic_mul`: strict harmonic bound
  $(k : \mathbb{Q}) \genfrac{[}{]}{0pt}{}{m + 1}{k + 1} < H_m \genfrac{[}{]}{0pt}{}{m + 1}{k}$
  for $m \ge 2$ and $2 \le k \le m$.
- `PaperLib.Nat.stirlingFirst_succ_ne`: the Hammersley–Erdős theorem
  `n.stirlingFirst (k + 1) ≠ n.stirlingFirst k` for $3 \le n$ and $k \le n$.
- `PaperLib.Nat.stirlingFirst_succ_ne_sharpness_two`: sharpness witness showing
  $\genfrac{[}{]}{0pt}{}{2}{2} = \genfrac{[}{]}{0pt}{}{2}{1} = 1$ fails at $n = 2$.

## References

- M. Bóna, *Combinatorics of Permutations*, CRC Press, 2022 (DOI: `10.1201/9780429274107`).
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, 1974
  (DOI: `10.1007/978-94-010-2196-8`).
- P. Erdős, *On a Conjecture of Hammersley*, J. London Math. Soc., 1953
  (DOI: `10.1112/jlms/s1-28.2.232`).
- J. M. Hammersley, *The Sums of Products of the Natural Numbers*, Proc. London Math. Soc., 1951
  (DOI: `10.1112/plms/s3-1.1.435`).
-/

public section

open scoped Finset

namespace PaperLib.Nat

open _root_.Nat

/-! ### Subset-product expansion and harmonic identities for `stirlingFirst` -/

section SubsetProduct

/-- The sum of products of complements of $j$-element subsets of $\{1, \dots, m\}$:
$\sum_{U \in \binom{[m]}{j}} \prod_{i \in [m] \setminus U} i$. -/
def stirlingSubsetProd (m j : ℕ) : ℕ :=
  ∑ U ∈ (Finset.Icc 1 m).powersetCard j, ∏ i ∈ Finset.Icc 1 m \ U, i

/-- Definitional characterization of `PaperLib.Nat.stirlingSubsetProd`. -/
theorem stirlingSubsetProd_def (m j : ℕ) :
    stirlingSubsetProd m j =
      ∑ U ∈ (Finset.Icc 1 m).powersetCard j, ∏ i ∈ Finset.Icc 1 m \ U, i := by
  rfl

@[simp] theorem stirlingSubsetProd_zero_left (j : ℕ) :
    stirlingSubsetProd 0 j = if j = 0 then 1 else 0 := by
  rw [stirlingSubsetProd_def, show Finset.Icc 1 0 = ∅ from rfl]
  cases j with
  | zero => simp
  | succ k =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp)]
    simp

@[simp] theorem stirlingSubsetProd_self (m : ℕ) : stirlingSubsetProd m m = 1 := by
  have h : (Finset.Icc 1 m).powersetCard m = {Finset.Icc 1 m} := by
    ext U
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    · rintro rfl
      exact ⟨Finset.Subset.refl _, by simp⟩
  simp [stirlingSubsetProd_def, h]

theorem stirlingSubsetProd_eq_zero_of_lt {m j : ℕ} (hmj : m < j) :
    stirlingSubsetProd m j = 0 := by
  rw [stirlingSubsetProd_def, Finset.powersetCard_eq_empty.mpr (by simp; omega)]
  simp

private lemma powersetCard_Icc_succ (m j : ℕ) :
    (Finset.Icc 1 (m + 1)).powersetCard (j + 1) =
      ((Finset.Icc 1 m).powersetCard (j + 1)) ∪
        ((Finset.Icc 1 m).powersetCard j).image (insert (m + 1)) := by
  ext U
  simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcard⟩
    by_cases hmem : m + 1 ∈ U
    · right
      refine ⟨U.erase (m + 1), ⟨fun x hx ↦ ?_, ?_⟩, Finset.insert_erase hmem⟩
      · have hxU := hsub (Finset.erase_subset _ _ hx)
        have hne : x ≠ m + 1 := Finset.ne_of_mem_erase hx
        simp only [Finset.mem_Icc] at hxU ⊢
        omega
      · rw [Finset.card_erase_of_mem hmem, hcard, Nat.add_sub_cancel]
    · left
      refine ⟨fun x hx ↦ ?_, hcard⟩
      have hxU := hsub hx
      have hne : x ≠ m + 1 := fun h ↦ hmem (h ▸ hx)
      simp only [Finset.mem_Icc] at hxU ⊢
      omega
  · rintro (⟨hsub, hcard⟩ | ⟨V, ⟨hsub, hcard⟩, rfl⟩)
    · exact ⟨hsub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ m)), hcard⟩
    · refine ⟨Finset.insert_subset_iff.mpr ⟨by simp,
        hsub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ m))⟩, ?_⟩
      have hnot : m + 1 ∉ V := fun h ↦ by have := Finset.mem_Icc.mp (hsub h); omega
      rw [Finset.card_insert_of_notMem hnot, hcard]

private lemma disjoint_powersetCard_Icc_succ (m j : ℕ) :
    Disjoint ((Finset.Icc 1 m).powersetCard (j + 1))
      (((Finset.Icc 1 m).powersetCard j).image (insert (m + 1))) := by
  rw [Finset.disjoint_left]
  rintro U hU hIm
  rw [Finset.mem_powersetCard] at hU
  rw [Finset.mem_image] at hIm
  rcases hIm with ⟨_, _, rfl⟩
  have h1 : m + 1 ∈ Finset.Icc 1 m := hU.1 (Finset.mem_insert_self (m + 1) _)
  simp only [Finset.mem_Icc] at h1
  omega

private lemma Icc_succ_sdiff_of_subset {m : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 m) :
    Finset.Icc 1 (m + 1) \ U = insert (m + 1) (Finset.Icc 1 m \ U) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hx1, hxm⟩, hxU⟩
    rcases Nat.eq_or_lt_of_le hxm with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hx1, Nat.lt_succ_iff.mp hlt⟩, hxU⟩
  · rintro (rfl | ⟨⟨hx1, hxm⟩, hxU⟩)
    · exact ⟨⟨by omega, by omega⟩, fun h ↦ by have := Finset.mem_Icc.mp (hU h); omega⟩
    · exact ⟨⟨hx1, by omega⟩, hxU⟩

private lemma Icc_succ_sdiff_insert {m : ℕ} {V : Finset ℕ} :
    Finset.Icc 1 (m + 1) \ insert (m + 1) V = Finset.Icc 1 m \ V := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨hx1, hxm⟩, hne, hxV⟩
    exact ⟨⟨hx1, by omega⟩, hxV⟩
  · rintro ⟨⟨hx1, hxm⟩, hxV⟩
    exact ⟨⟨hx1, by omega⟩, by omega, hxV⟩

private lemma prod_Icc_one_eq_factorial (k : ℕ) : ∏ i ∈ Finset.Icc 1 k, i = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, mul_comm]

/-- Subset-product identity for unsigned Stirling numbers of the first kind: for all $m, j \in
\mathbb{N}$, $\genfrac{[}{]}{0pt}{}{m + 1}{j + 1} = \sum_{U \in \binom{[m]}{j}} \prod_{i \in [m]
\setminus U} i$. -/
theorem stirlingFirst_succ_eq_sum_powersetCard_prod (m j : ℕ) :
    (m + 1).stirlingFirst (j + 1) = stirlingSubsetProd m j := by
  induction m generalizing j with
  | zero =>
    rw [stirlingSubsetProd_zero_left]
    cases j with
    | zero => decide
    | succ k => simp [Nat.stirlingFirst_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ m ih =>
    cases j with
    | zero =>
      rw [stirlingFirst_one_right_of_pos (Nat.succ_pos (m + 1))]
      simp only [stirlingSubsetProd_def, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.sdiff_empty]
      have hsub : m + 1 + 1 - 1 = m + 1 := rfl
      rw [hsub, prod_Icc_one_eq_factorial]
    | succ j =>
      rw [stirlingFirst_succ_succ, ih (j + 1), ih j, stirlingSubsetProd_def,
        stirlingSubsetProd_def, stirlingSubsetProd_def, powersetCard_Icc_succ,
        Finset.sum_union (disjoint_powersetCard_Icc_succ m j), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hsub : U ⊆ Finset.Icc 1 m := (Finset.mem_powersetCard.mp hU).1
        have hnot : m + 1 ∉ Finset.Icc 1 m \ U := fun h ↦ by
          have := (Finset.mem_sdiff.mp h).1; simp at this
        rw [Icc_succ_sdiff_of_subset hsub, Finset.prod_insert hnot]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Icc_succ_sdiff_insert]
        · intro V₁ hV₁ V₂ hV₂ heq
          have hnot₁ : m + 1 ∉ V₁ := fun h ↦ by
            have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hV₁).1 h); omega
          have hnot₂ : m + 1 ∉ V₂ := fun h ↦ by
            have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hV₂).1 h); omega
          have h1 := Finset.erase_insert hnot₁
          have h2 := Finset.erase_insert hnot₂
          rw [← h1, ← h2, heq]

/-- Closed form for the second column of unsigned Stirling numbers of the first kind:
$\genfrac{[}{]}{0pt}{}{m + 1}{2} = m! \sum_{i = 1}^{m} \frac{1}{i}$ in $\mathbb{Q}$. -/
theorem stirlingFirst_two_right_eq (m : ℕ) :
    ((m + 1).stirlingFirst 2 : ℚ) = (m.factorial : ℚ) * ∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ)) := by
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < 2)]
  | succ m ih =>
    rw [stirlingFirst_succ_succ, Nat.stirlingFirst_one_right_of_pos (Nat.succ_pos m)]
    have hsub : m + 1 - 1 = m := rfl
    rw [hsub, Nat.cast_add, Nat.cast_mul, ih, Nat.factorial_succ, Nat.cast_mul,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [hm1]

/-- Closed form for the third column of unsigned Stirling numbers of the first kind:
$2 \genfrac{[}{]}{0pt}{}{m + 1}{3} = m! \left( \left(\sum_{i=1}^m \frac{1}{i}\right)^2 -
\sum_{i=1}^m \frac{1}{i^2} \right)$ in $\mathbb{Q}$. -/
theorem stirlingFirst_three_right_eq (m : ℕ) :
    (2 : ℚ) * ((m + 1).stirlingFirst 3 : ℚ) =
      (m.factorial : ℚ) *
        ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) ^ 2 -
          ∑ i ∈ Finset.Icc 1 m, (1 / ((i : ℚ) ^ 2))) := by
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < 3)]
  | succ m ih =>
    rw [stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, mul_add, mul_left_comm (2 : ℚ), ih,
      stirlingFirst_two_right_eq, Nat.factorial_succ, Nat.cast_mul,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [hm1]
    ring

end SubsetProduct

/-! ### Harmonic upper bound on Stirling column ratios -/

section HarmonicBound

private lemma mul_stirlingFirst_le_harmonic_aux (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    ((k - 1 : ℕ) : ℚ) * ((m + 1).stirlingFirst k : ℚ) ≤
      (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (k - 1) : ℚ) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    have h12 : Nat.stirlingFirst 2 2 = 1 := by decide
    have h11 : Nat.stirlingFirst 2 1 = 1 := by decide
    have h13 : Nat.stirlingFirst 2 3 = 0 := by decide
    rcases show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with rfl | rfl | hk4
    · norm_num [h12, h11, Finset.sum_Icc_succ_top]
    · norm_num [h13, h12, Finset.sum_Icc_succ_top]
    · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : 2 < k),
        Nat.stirlingFirst_eq_zero_of_lt (by omega : 2 < k - 1)]
      simp
  | succ m hm ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsub : j + 2 - 1 = j + 1 := by omega
    rw [hsub]
    have hc1 : (((j + 1 : ℕ) : ℚ)) = (j : ℚ) + 1 := by push_cast; ring
    have hrec1 : ((m + 1 + 1).stirlingFirst (j + 2) : ℚ) =
        ((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ) +
          ((m + 1).stirlingFirst (j + 1) : ℚ) := by
      have hc := congrArg (Nat.cast (R := ℚ)) (stirlingFirst_succ_succ (m + 1) (j + 1))
      push_cast at hc
      exact hc
    have hrec0 : ((m + 1 + 1).stirlingFirst (j + 1) : ℚ) =
        ((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 1) : ℚ) +
          ((m + 1).stirlingFirst j : ℚ) := by
      have hc := congrArg (Nat.cast (R := ℚ)) (stirlingFirst_succ_succ (m + 1) j)
      push_cast at hc
      exact hc
    have ih1 : ((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ) ≤
        (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ) := by
      have hraw := ih (j + 2) (by omega)
      rw [hsub] at hraw
      rwa [hc1] at hraw
    have ih0 : (j : ℚ) * ((m + 1).stirlingFirst (j + 1) : ℚ) ≤
        (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst j : ℚ) := by
      cases j with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
      | succ j' =>
        have hraw := ih (j' + 2) (by omega)
        have hsub' : j' + 2 - 1 = j' + 1 := by omega
        rw [hsub'] at hraw
        exact hraw
    have hH : ∑ i ∈ Finset.Icc 1 (m + 1), (1 / (i : ℚ)) =
        (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) + 1 / ((m : ℚ) + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one]
    have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have : ((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 1) : ℚ) ≤
        ((m + 1).stirlingFirst (j + 1) : ℚ) +
          (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst j : ℚ) := by
      linarith
    have hnonneg : 0 ≤ (1 / ((m : ℚ) + 1)) * ((m + 1).stirlingFirst j : ℚ) := by positivity
    have hmul_le : ((m : ℚ) + 1) *
        (((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ)) ≤
        ((m : ℚ) + 1) *
          ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) :=
      mul_le_mul_of_nonneg_left ih1 hm1_pos.le
    have hstep_le :
        ((m : ℚ) + 1) * (((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ)) +
          ((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 1) : ℚ) ≤
        ((m : ℚ) + 1) *
          ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) +
          (((m + 1).stirlingFirst (j + 1) : ℚ) +
            (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst j : ℚ)) := by
      linarith
    rw [hrec1, hrec0, hH, hc1]
    calc
      ((j : ℚ) + 1) *
          (((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ) +
            ((m + 1).stirlingFirst (j + 1) : ℚ))
        = ((m : ℚ) + 1) * (((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ)) +
            ((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 1) : ℚ) := by ring
      _ ≤ ((m : ℚ) + 1) *
            ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) +
            (((m + 1).stirlingFirst (j + 1) : ℚ) +
              (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst j : ℚ)) :=
          hstep_le
      _ ≤ ((m : ℚ) + 1) *
            ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) +
            (((m + 1).stirlingFirst (j + 1) : ℚ) +
              (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst j : ℚ)) +
            (1 / ((m : ℚ) + 1)) * ((m + 1).stirlingFirst j : ℚ) :=
          le_add_of_nonneg_right hnonneg
      _ = ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) + 1 / ((m : ℚ) + 1)) *
            (((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 1) : ℚ) +
              ((m + 1).stirlingFirst j : ℚ)) := by
          have hm1_ne : (m : ℚ) + 1 ≠ 0 := hm1_pos.ne'
          field_simp [hm1_ne]
          ring

/-- Strict harmonic bound on column ratios of unsigned Stirling numbers of the first kind: for
$m \ge 2$ and $2 \le k \le m$,
$(k : \mathbb{Q}) \genfrac{[}{]}{0pt}{}{m + 1}{k + 1} <
\left(\sum_{i = 1}^{m} \frac{1}{i}\right) \genfrac{[}{]}{0pt}{}{m + 1}{k}$. -/
theorem mul_stirlingFirst_lt_harmonic_mul {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) :
    (k : ℚ) * ((m + 1).stirlingFirst (k + 1) : ℚ) <
      (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst k : ℚ) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    obtain rfl : k = 2 := by omega
    have h23 : Nat.stirlingFirst 3 3 = 1 := by decide
    have h22 : Nat.stirlingFirst 3 2 = 3 := by decide
    norm_num [h23, h22, Finset.sum_Icc_succ_top]
  | succ m hm _ =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hrec1 : ((m + 1 + 1).stirlingFirst (j + 3) : ℚ) =
        ((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 3) : ℚ) +
          ((m + 1).stirlingFirst (j + 2) : ℚ) := by
      have hc := congrArg (Nat.cast (R := ℚ)) (stirlingFirst_succ_succ (m + 1) (j + 2))
      push_cast at hc
      exact hc
    have hrec0 : ((m + 1 + 1).stirlingFirst (j + 2) : ℚ) =
        ((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ) +
          ((m + 1).stirlingFirst (j + 1) : ℚ) := by
      have hc := congrArg (Nat.cast (R := ℚ)) (stirlingFirst_succ_succ (m + 1) (j + 1))
      push_cast at hc
      exact hc
    have hH : ∑ i ∈ Finset.Icc 1 (m + 1), (1 / (i : ℚ)) =
        (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) + 1 / ((m : ℚ) + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one]
    have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have hm1_ne : (m : ℚ) + 1 ≠ 0 := hm1_pos.ne'
    have hpos1 : (0 : ℚ) < ((m + 1).stirlingFirst (j + 1) : ℚ) :=
      Nat.cast_pos.mpr (stirlingFirst_pos (by omega) (by omega))
    have hpos_extra : 0 < (1 / ((m : ℚ) + 1)) * ((m + 1).stirlingFirst (j + 1) : ℚ) :=
      mul_pos (one_div_pos.mpr hm1_pos) hpos1
    have hc2 : (((j + 2 : ℕ) : ℚ)) = (j : ℚ) + 2 := by push_cast; ring
    have hc1 : (((j + 1 : ℕ) : ℚ)) = (j : ℚ) + 1 := by push_cast; ring
    have hsub3 : j + 3 - 1 = j + 2 := by omega
    have hsub2 : j + 2 - 1 = j + 1 := by omega
    have hle_top : ((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 3) : ℚ) ≤
        (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 2) : ℚ) := by
      have hraw := mul_stirlingFirst_le_harmonic_aux m (by omega) (j + 3) (by omega)
      rw [hsub3] at hraw
      rwa [hc2] at hraw
    have hle_bot : ((j : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ) ≤
        (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ) := by
      have hraw := mul_stirlingFirst_le_harmonic_aux m (by omega) (j + 2) (by omega)
      rw [hsub2] at hraw
      rwa [hc1] at hraw
    have : ((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 2) : ℚ) ≤
        ((m + 1).stirlingFirst (j + 2) : ℚ) +
          (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ) := by
      linarith
    have hmul_top : ((m : ℚ) + 1) * (((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 3) : ℚ)) ≤
        ((m : ℚ) + 1) *
          ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 2) : ℚ)) :=
      mul_le_mul_of_nonneg_left hle_top hm1_pos.le
    have hstep_lt :
        ((m : ℚ) + 1) * (((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 3) : ℚ)) +
          ((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 2) : ℚ) ≤
        ((m : ℚ) + 1) *
          ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 2) : ℚ)) +
          (((m + 1).stirlingFirst (j + 2) : ℚ) +
            (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) := by
      linarith
    rw [hrec1, hrec0, hH, hc2]
    calc
      ((j : ℚ) + 2) *
          (((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 3) : ℚ) +
            ((m + 1).stirlingFirst (j + 2) : ℚ))
        = ((m : ℚ) + 1) * (((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 3) : ℚ)) +
            ((j : ℚ) + 2) * ((m + 1).stirlingFirst (j + 2) : ℚ) := by ring
      _ ≤ ((m : ℚ) + 1) *
            ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 2) : ℚ)) +
            (((m + 1).stirlingFirst (j + 2) : ℚ) +
              (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) :=
          hstep_lt
      _ < ((m : ℚ) + 1) *
            ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 2) : ℚ)) +
            (((m + 1).stirlingFirst (j + 2) : ℚ) +
              (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst (j + 1) : ℚ)) +
            (1 / ((m : ℚ) + 1)) * ((m + 1).stirlingFirst (j + 1) : ℚ) :=
          lt_add_of_pos_right _ hpos_extra
      _ = ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) + 1 / ((m : ℚ) + 1)) *
            (((m : ℚ) + 1) * ((m + 1).stirlingFirst (j + 2) : ℚ) +
              ((m + 1).stirlingFirst (j + 1) : ℚ)) := by
          field_simp [hm1_ne]
          ring

private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℝ))) ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv_pos : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hdiv : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
      field_simp [hm1_pos.ne']
      ring
    linarith

private lemma exp_lower_of_stirlingFirst_eq {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m)
    (heq : (m + 1).stirlingFirst (k + 1) = (m + 1).stirlingFirst k) :
    ((2718 / 1000 : ℝ)) ^ (k - 1) < (m : ℝ) := by
  have hltQ := mul_stirlingFirst_lt_harmonic_mul hm hk hkm
  rw [heq] at hltQ
  have hposQ : (0 : ℚ) < ((m + 1).stirlingFirst k : ℚ) :=
    Nat.cast_pos.mpr (Nat.stirlingFirst_pos (by omega) (by omega))
  have hk_lt_HQ : (k : ℚ) < ∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ)) := by
    by_contra! hle
    have : (∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ))) * ((m + 1).stirlingFirst k : ℚ) ≤
        (k : ℚ) * ((m + 1).stirlingFirst k : ℚ) :=
      mul_le_mul_of_nonneg_right hle hposQ.le
    linarith
  have hk_lt_HR : ((k : ℚ) : ℝ) < ((∑ i ∈ Finset.Icc 1 m, (1 / (i : ℚ)) : ℚ) : ℝ) :=
    Rat.cast_strictMono hk_lt_HQ
  push_cast at hk_lt_HR
  have hlog : ((k - 1 : ℕ) : ℝ) < Real.log m := by
    have hH := harmonic_le_one_add_log m (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp ((k - 1 : ℕ) : ℝ) < (m : ℝ) := by
    calc
      Real.exp ((k - 1 : ℕ) : ℝ) < Real.exp (Real.log m) := Real.exp_lt_exp.mpr hlog
      _ = (m : ℝ) := Real.exp_log hm_pos
  have hbase : ((2718 / 1000 : ℝ)) ^ (k - 1) ≤ Real.exp ((k - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.exp_one_rpow]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (Nat.cast_nonneg _)
  exact hbase.trans_lt hexp

end HarmonicBound

/-! ### Prime-in-interval divisibility obstruction -/

section PrimeObstruction

private lemma not_prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ (s : Finset ℕ), (∀ x ∈ s, ¬ p ∣ x) → ¬ p ∣ ∏ x ∈ s, x := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ hdvd
    exact hp.not_dvd_one hdvd
  | @insert a s ha ih =>
    intro hall hdvd
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact hall a (Finset.mem_insert_self a s) hpa
    · exact ih (fun x hx ↦ hall x (Finset.mem_insert_of_mem hx)) hps

private lemma stirlingSubsetProd_mod_prime_mul {m k t p : ℕ} (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hkt : k ≤ t) (htl : t * p ≤ m) (htu : m < (t + 1) * p) :
    p ^ (t - k + 1) ∣ stirlingSubsetProd m (k - 1) ∧
      ∃ P : ℕ, ¬ p ∣ P ∧
        stirlingSubsetProd m k % (p ^ (t - k + 1)) =
          (P * p ^ (t - k) * stirlingSubsetProd t k) % (p ^ (t - k + 1)) := by
  classical
  have hp_pos : 0 < p := hp.pos
  let M : Finset ℕ := (Finset.Icc 1 t).image (· * p)
  have hMinj : Function.Injective (· * p) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hp_pos h
  have hMcard : M.card = t := by
    rw [Finset.card_image_of_injective _ hMinj, Nat.card_Icc, Nat.add_sub_cancel]
  have hMsub : M ⊆ Finset.Icc 1 m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    simp only [Finset.mem_Icc] at hr ⊢
    exact ⟨by nlinarith, (Nat.mul_le_mul_right p hr.2).trans htl⟩
  have hMdvd : ∀ x ∈ M, p ∣ x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact dvd_mul_left p r
  have hNotMdvd : ∀ x ∈ Finset.Icc 1 m \ M, ¬ p ∣ x := by
    intro x hx ⟨r, hr⟩
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hx1, _⟩, hxM⟩
    apply hxM
    rw [Finset.mem_image]
    have hrp : r * p = x := by rw [hr, mul_comm]
    refine ⟨r, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hrp⟩
    · by_contra! hr0
      have hr_zero : r = 0 := by omega
      rw [hr_zero, mul_zero] at hr
      omega
    · by_contra! hrt
      have h1 : (t + 1) * p ≤ r * p := Nat.mul_le_mul_right p hrt
      omega
  have hpow_dvd_of_card : ∀ (j : ℕ) (U : Finset ℕ), U ∈ (Finset.Icc 1 m).powersetCard j →
      t - U.card ≤ (M \ U).card := by
    intro _ U _
    have h1 : M.card ≤ (M \ U).card + U.card := by
      calc
        M.card ≤ (M ∪ U).card := Finset.card_le_card Finset.subset_union_left
        _ = (M \ U ∪ U).card := by rw [Finset.sdiff_union_self_eq_union]
        _ ≤ (M \ U).card + U.card := Finset.card_union_le _ _
    omega
  have hdvd_sdiff : ∀ (e : ℕ) (U : Finset ℕ), U ⊆ Finset.Icc 1 m → e ≤ (M \ U).card →
      p ^ e ∣ ∏ x ∈ Finset.Icc 1 m \ U, x := by
    intro e U _ he
    have hsub : M \ U ⊆ Finset.Icc 1 m \ U := Finset.sdiff_subset_sdiff hMsub (Finset.Subset.refl _)
    have hp1 : p ^ (M \ U).card ∣ ∏ x ∈ M \ U, x := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun x hx ↦ hMdvd x (Finset.mem_sdiff.mp hx).1
    have hp2 : (∏ x ∈ M \ U, x) ∣ ∏ x ∈ Finset.Icc 1 m \ U, x :=
      Finset.prod_dvd_prod_of_subset (M \ U) (Finset.Icc 1 m \ U) id hsub
    exact (Nat.pow_dvd_pow p he).trans (hp1.trans hp2)
  refine ⟨?_, ?_⟩
  · rw [stirlingSubsetProd_def]
    refine Finset.dvd_sum fun U hU ↦ ?_
    have hUsub := (Finset.mem_powersetCard.mp hU).1
    have hUcard : U.card = k - 1 := (Finset.mem_powersetCard.mp hU).2
    have h1 : t - (k - 1) ≤ (M \ U).card := hUcard ▸ hpow_dvd_of_card (k - 1) U hU
    have hle : t - k + 1 ≤ (M \ U).card := by omega
    exact hdvd_sdiff (t - k + 1) U hUsub hle
  · refine ⟨∏ x ∈ Finset.Icc 1 m \ M, x, not_prime_dvd_finset_prod hp _ hNotMdvd, ?_⟩
    rw [stirlingSubsetProd_def]
    set S := (Finset.Icc 1 m).powersetCard k
    rw [← Finset.sum_filter_add_sum_filter_not S (fun U ↦ U ⊆ M)]
    have hnot_dvd : p ^ (t - k + 1) ∣
        ∑ U ∈ S.filter (fun U ↦ ¬ U ⊆ M), ∏ x ∈ Finset.Icc 1 m \ U, x := by
      refine Finset.dvd_sum fun U hU ↦ ?_
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
      rcases hU with ⟨⟨hUsub, hUcard⟩, hUnot⟩
      obtain ⟨y, hyU, hyM⟩ := Finset.not_subset.mp hUnot
      have hMsubU : M \ U = M \ (U.erase y) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hxM, hxU⟩
          exact ⟨hxM, fun ⟨_, hx⟩ ↦ hxU hx⟩
        · rintro ⟨hxM, hx⟩
          exact ⟨hxM, fun hxU ↦ if hxy : x = y then hyM (hxy ▸ hxM) else hx ⟨hxy, hxU⟩⟩
      have h1 : M.card ≤ (M \ (U.erase y)).card + (U.erase y).card := by
        calc
          M.card ≤ (M ∪ U.erase y).card := Finset.card_le_card Finset.subset_union_left
          _ = (M \ U.erase y ∪ U.erase y).card := by rw [Finset.sdiff_union_self_eq_union]
          _ ≤ (M \ U.erase y).card + (U.erase y).card := Finset.card_union_le _ _
      have herase : (U.erase y).card = k - 1 := by
        rw [Finset.card_erase_of_mem hyU, hUcard]
      have hcard_eq : (M \ U).card = (M \ U.erase y).card := congrArg Finset.card hMsubU
      have hle : t - k + 1 ≤ (M \ U).card := by omega
      exact hdvd_sdiff (t - k + 1) U hUsub hle
    have hnot_mod :
        (∑ U ∈ S.filter (fun U ↦ ¬ U ⊆ M), ∏ x ∈ Finset.Icc 1 m \ U, x) %
          (p ^ (t - k + 1)) = 0 :=
      Nat.mod_eq_zero_of_dvd hnot_dvd
    rw [Nat.add_mod, hnot_mod, add_zero, Nat.mod_mod]
    have him_eq : S.filter (fun U ↦ U ⊆ M) =
        ((Finset.Icc 1 t).powersetCard k).image (Finset.image (· * p)) := by
      ext U
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hUcard⟩, hUM⟩
        refine ⟨(Finset.Icc 1 t).filter (fun r ↦ r * p ∈ U),
          ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
        · have hsubU : U ⊆ ((Finset.Icc 1 t).filter (fun r ↦ r * p ∈ U)).image (· * p) := by
            intro x hx
            rcases Finset.mem_image.mp (hUM hx) with ⟨r, hr, rfl⟩
            exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hx⟩, rfl⟩
          have hUsub2 : ((Finset.Icc 1 t).filter (fun r ↦ r * p ∈ U)).image (· * p) ⊆ U := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨_, hr, rfl⟩
            exact (Finset.mem_filter.mp hr).2
          have heqU := Finset.Subset.antisymm hsubU hUsub2
          rw [← Finset.card_image_of_injective _ hMinj, ← heqU, hUcard]
        · ext x
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨r, ⟨_, hrU⟩, rfl⟩
            exact hrU
          · intro hx
            rcases Finset.mem_image.mp (hUM hx) with ⟨r, hr, rfl⟩
            exact ⟨r, ⟨hr, hx⟩, rfl⟩
      · rintro ⟨V, ⟨hVsub, hVcard⟩, rfl⟩
        have hVM : V.image (· * p) ⊆ M := Finset.image_subset_image hVsub
        exact ⟨⟨hVM.trans hMsub,
          (Finset.card_image_of_injective V hMinj).trans hVcard⟩, hVM⟩
    have hinj_im : Set.InjOn (Finset.image (· * p)) ((Finset.Icc 1 t).powersetCard k : Set _) :=
      fun _ _ _ _ heq ↦ Finset.image_injective hMinj heq
    rw [him_eq, Finset.sum_image hinj_im, stirlingSubsetProd_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hVsub := (Finset.mem_powersetCard.mp hV).1
    have hVcard := (Finset.mem_powersetCard.mp hV).2
    have hsdiff_eq : Finset.Icc 1 m \ V.image (· * p) =
        (Finset.Icc 1 m \ M) ∪ ((Finset.Icc 1 t \ V).image (· * p)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, M]
      constructor
      · rintro ⟨hxm, hxV⟩
        by_cases hxM : ∃ r ∈ Finset.Icc 1 t, r * p = x
        · rcases hxM with ⟨r, hr, rfl⟩
          exact Or.inr ⟨r, ⟨hr, fun hrV ↦ hxV ⟨r, hrV, rfl⟩⟩, rfl⟩
        · exact Or.inl ⟨hxm, hxM⟩
      · rintro (⟨hxm, hxM⟩ | ⟨r, ⟨hr, hrV⟩, rfl⟩)
        · exact ⟨hxm, fun ⟨r, hr, hrx⟩ ↦ hxM ⟨r, hVsub hr, hrx⟩⟩
        · exact ⟨hMsub (Finset.mem_image.mpr ⟨r, hr, rfl⟩),
            fun ⟨_, _, hs⟩ ↦ hrV (hMinj hs ▸ ‹_›)⟩
    have hdisj : Disjoint (Finset.Icc 1 m \ M) ((Finset.Icc 1 t \ V).image (· * p)) := by
      rw [Finset.disjoint_left]
      intro x hx hIm
      rcases Finset.mem_image.mp hIm with ⟨r, hr, rfl⟩
      exact (Finset.mem_sdiff.mp hx).2
        (Finset.mem_image.mpr ⟨r, (Finset.mem_sdiff.mp hr).1, rfl⟩)
    rw [hsdiff_eq, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ hMinj h)]
    have hprod_mul : ∏ r ∈ Finset.Icc 1 t \ V, (r * p) =
        (∏ r ∈ Finset.Icc 1 t \ V, r) * p ^ (t - k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_sdiff_of_subset hVsub, Nat.card_Icc, Nat.add_sub_cancel, hVcard]
    rw [hprod_mul]
    ring

private lemma prime_dvd_stirling_of_eq {m k t p : ℕ} (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hkt : k ≤ t) (htl : t * p ≤ m) (htu : m < (t + 1) * p)
    (heq : (m + 1).stirlingFirst (k + 1) = (m + 1).stirlingFirst k) :
    p ∣ (t + 1).stirlingFirst (k + 1) := by
  have hk_pred : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have h1 : (m + 1).stirlingFirst (k + 1) = stirlingSubsetProd m k :=
    stirlingFirst_succ_eq_sum_powersetCard_prod m k
  have h0 : (m + 1).stirlingFirst k = stirlingSubsetProd m (k - 1) := by
    conv_lhs => rw [← hk_pred]
    exact stirlingFirst_succ_eq_sum_powersetCard_prod m (k - 1)
  have ht : (t + 1).stirlingFirst (k + 1) = stirlingSubsetProd t k :=
    stirlingFirst_succ_eq_sum_powersetCard_prod t k
  obtain ⟨hdvd, P, hPn, hmod⟩ := stirlingSubsetProd_mod_prime_mul hp hk hkt htl htu
  have hmod0 : stirlingSubsetProd m k % (p ^ (t - k + 1)) = 0 := by
    rw [← h1, heq, h0]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hdvd_prod : p ^ (t - k + 1) ∣ P * p ^ (t - k) * stirlingSubsetProd t k :=
    Nat.dvd_of_mod_eq_zero (hmod.symm.trans hmod0)
  have hpow_split : p ^ (t - k + 1) = p ^ (t - k) * p := pow_succ p (t - k)
  have hmul_assoc : P * p ^ (t - k) * stirlingSubsetProd t k =
      p ^ (t - k) * (P * stirlingSubsetProd t k) := by ring
  rw [hpow_split, hmul_assoc,
    Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (t - k))] at hdvd_prod
  rw [ht]
  exact (hp.dvd_mul.mp hdvd_prod).resolve_left hPn

private lemma stirlingFirst_ne_of_prime_interval {m k p : ℕ} (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hkl : k * p ≤ m) (hku : m < (k + 1) * p) :
    (m + 1).stirlingFirst (k + 1) ≠ (m + 1).stirlingFirst k := by
  intro heq
  have hdvd := prime_dvd_stirling_of_eq hp hk le_rfl hkl hku heq
  rw [stirlingFirst_self] at hdvd
  exact absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one

end PrimeObstruction

/-! ### Chebyshev tail bound and explicit prime chains -/

section ChebyshevTail

private lemma stirlingFirst_le_pow_of_lt {M t j : ℕ} (ht : t < M) :
    (t + 1).stirlingFirst j ≤ M ^ t := by
  induction t generalizing j with
  | zero =>
    have h11 : Nat.stirlingFirst 1 1 = 1 := by decide
    cases j with
    | zero => simp
    | succ j' =>
      cases j' with
      | zero => simp [h11]
      | succ j'' => simp [Nat.stirlingFirst_eq_zero_of_lt (show 1 < j'' + 2 by omega)]
  | succ t ih =>
    have iht : t < M := by omega
    cases j with
    | zero => simp
    | succ j' =>
      rw [stirlingFirst_succ_succ]
      calc
        (t + 1) * (t + 1).stirlingFirst (j' + 1) + (t + 1).stirlingFirst j'
          ≤ (t + 1) * M ^ t + M ^ t :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (ih iht)) (ih iht)
        _ = (t + 2) * M ^ t := by ring
        _ ≤ M * M ^ t := Nat.mul_le_mul_right _ ht
        _ = M ^ (t + 1) := by rw [pow_succ']

private def intervalProdBound (k : ℕ) : ℕ :=
  ∏ t ∈ Finset.Icc k (3 * k - 1), (t + 1).stirlingFirst (k + 1)

private lemma intervalProdBound_pos (k : ℕ) : 0 < intervalProdBound k :=
  Finset.prod_pos fun t ht ↦
    Nat.stirlingFirst_pos (Nat.succ_pos k) (by have := (Finset.mem_Icc.mp ht).1; omega)

private lemma sum_Icc_mul_two_eq {a b : ℕ} (hab : a ≤ b + 1) :
    2 * ∑ t ∈ Finset.Icc a b, t + a * (a - 1) = (b + 1) * b := by
  induction b with
  | zero =>
    rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
    · simp
    · rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Finset.Icc_eq_empty (by omega)]; simp
    · rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), mul_add]
      have h1 := ih (by omega)
      have hcalc : (b + 1) * b + 2 * (b + 1) = (b + 1 + 1) * (b + 1) := by ring
      omega

private lemma intervalProdBound_le {k : ℕ} (hk : 3 ≤ k) :
    intervalProdBound k ≤ (3 * k) ^ (4 * k ^ 2) := by
  have h1 : intervalProdBound k ≤ ∏ t ∈ Finset.Icc k (3 * k - 1), (3 * k) ^ t :=
    Finset.prod_le_prod fun t ht ↦ stirlingFirst_le_pow_of_lt (M := 3 * k)
      (by have := (Finset.mem_Icc.mp ht).2; omega)
  rw [Finset.prod_pow_eq_pow_sum] at h1
  have hsum_eq := sum_Icc_mul_two_eq (a := k) (b := 3 * k - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 * k)] at hsum_eq
  have hsum : ∑ t ∈ Finset.Icc k (3 * k - 1), t ≤ 4 * k ^ 2 := by
    zify [show 1 ≤ k by omega, show 1 ≤ 3 * k by omega] at hsum_eq ⊢
    nlinarith
  exact h1.trans (Nat.pow_le_pow_right (by omega) hsum)

private lemma log_intervalProdBound_lt {k : ℕ} (hk : 3 ≤ k)
    (hlog_bound : k ≤ 14 → Real.log ((3 * k : ℕ) : ℝ) ≤ 9 / 2)
    (hlog_ge15 : 15 ≤ k → Real.log ((3 * k : ℕ) : ℝ) ≤ (k : ℝ) / 3) :
    Real.log (intervalProdBound k : ℝ) ≤
      if k ≤ 14 then 18 * (k : ℝ) ^ 2 else (4 / 3) * (k : ℝ) ^ 3 := by
  have hpos : (0 : ℝ) < (intervalProdBound k : ℝ) :=
    Nat.cast_pos.mpr (intervalProdBound_pos (by omega))
  have hle : Real.log (intervalProdBound k : ℝ) ≤
      ((4 * k ^ 2 : ℕ) : ℝ) * Real.log ((3 * k : ℕ) : ℝ) := by
    calc
      Real.log (intervalProdBound k : ℝ)
        ≤ Real.log (((3 * k) ^ (4 * k ^ 2) : ℕ) : ℝ) :=
          Real.log_le_log hpos (by exact_mod_cast intervalProdBound_le hk)
      _ = ((4 * k ^ 2 : ℕ) : ℝ) * Real.log ((3 * k : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
  have hcast : ((4 * k ^ 2 : ℕ) : ℝ) = 4 * (k : ℝ) ^ 2 := by push_cast; ring
  rw [hcast] at hle
  split_ifs with hk14
  · have hl := hlog_bound hk14
    have hnonneg : 0 ≤ 4 * (k : ℝ) ^ 2 := by positivity
    calc
      Real.log (intervalProdBound k : ℝ) ≤ 4 * (k : ℝ) ^ 2 * Real.log ((3 * k : ℕ) : ℝ) := hle
      _ ≤ 4 * (k : ℝ) ^ 2 * (9 / 2) := mul_le_mul_of_nonneg_left hl hnonneg
      _ = 18 * (k : ℝ) ^ 2 := by ring
  · have hl := hlog_ge15 (by omega)
    have hnonneg : 0 ≤ 4 * (k : ℝ) ^ 2 := by positivity
    calc
      Real.log (intervalProdBound k : ℝ) ≤ 4 * (k : ℝ) ^ 2 * Real.log ((3 * k : ℕ) : ℝ) := hle
      _ ≤ 4 * (k : ℝ) ^ 2 * ((k : ℝ) / 3) := mul_le_mul_of_nonneg_left hl hnonneg
      _ = (4 / 3) * (k : ℝ) ^ 3 := by ring

private lemma log_le_div_two_pow_add {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log x ≤ x / (2 : ℝ) ^ n - 1 + (n : ℝ) * Real.log 2 := by
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsplit : Real.log x = Real.log (x / (2 : ℝ) ^ n) + (n : ℝ) * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hpow_ne]
  rw [hsplit]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < x / (2 : ℝ) ^ n)]

private lemma log_three_mul_le_of_le_14 {k : ℕ} (hk : 3 ≤ k) (hk14 : k ≤ 14) :
    Real.log ((3 * k : ℕ) : ℝ) ≤ 9 / 2 := by
  have h3k_pos : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by positivity
  have hle42 : ((3 * k : ℕ) : ℝ) ≤ 42 := by exact_mod_cast (by omega : 3 * k ≤ 42)
  have h1 : Real.log ((3 * k : ℕ) : ℝ) ≤ Real.log 42 := Real.log_le_log h3k_pos hle42
  have h2 := log_le_div_two_pow_add (by norm_num : (0 : ℝ) < 42) 5
  have hpow : (2 : ℝ) ^ 5 = 32 := by norm_num
  have hnat : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [hpow, hnat] at h2
  linarith [Real.log_two_lt_d9]

private lemma log_three_mul_le_of_ge_15 {k : ℕ} (hk : 15 ≤ k) :
    Real.log ((3 * k : ℕ) : ℝ) ≤ (k : ℝ) / 3 := by
  have h3k_pos : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by positivity
  have h2 := log_le_div_two_pow_add h3k_pos 5
  have hpow : (2 : ℝ) ^ 5 = 32 := by norm_num
  have hnat : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have hcast : ((3 * k : ℕ) : ℝ) / 32 = (3 / 32 : ℝ) * (k : ℝ) := by push_cast; ring
  rw [hpow, hnat, hcast] at h2
  have hk15 : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [Real.log_two_lt_d9]

private lemma theta_diff_lower {x : ℝ} (hx : 20736 ≤ x) :
    (2 / 25 : ℝ) * x ≤ Chebyshev.theta x - Chebyshev.theta (x / 3) := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx3 : 0 ≤ x / 3 := by linarith
  have hge := Chebyshev.theta_ge' hx1
  have hle := Chebyshev.theta_le_log4_mul_x hx3
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  set y : ℝ := x ^ ((1 / 4 : ℝ))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy12 : 12 ≤ y := by
    have h12 : (12 : ℝ) = (20736 : ℝ) ^ ((1 / 4 : ℝ)) := by
      rw [show (20736 : ℝ) = (12 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h12]
    exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have hy4 : y ^ 4 = x := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hy2 : y ^ 2 = Real.sqrt x := by
    dsimp only [y]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hlog_x : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    norm_num
  have hlog_y : Real.log y ≤ (43 / 200 : ℝ) * y := by
    have h1 := log_le_div_two_pow_add hy_pos 3
    have hpow : (2 : ℝ) ^ 3 = 8 := by norm_num
    have hnat : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have hy8 : y / 8 = (1 / 8 : ℝ) * y := by ring
    rw [hpow, hnat, hy8] at h1
    linarith [Real.log_two_lt_d9]
  have hterm1 : 2 * Real.sqrt x * Real.log x ≤ (43 / 300 : ℝ) * x := by
    rw [← hy2, hlog_x]
    have hy3 : y ^ 3 ≤ x / 12 := by
      have h1 : 12 * y ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hy12 (by positivity)
      have : y * y ^ 3 = x := by rw [← hy4]; ring
      linarith
    calc
      2 * y ^ 2 * (4 * Real.log y) = 8 * y ^ 2 * Real.log y := by ring
      _ ≤ 8 * y ^ 2 * ((43 / 200 : ℝ) * y) :=
          mul_le_mul_of_nonneg_left hlog_y (by positivity)
      _ = (43 / 25 : ℝ) * y ^ 3 := by ring
      _ ≤ (43 / 25 : ℝ) * (x / 12) := mul_le_mul_of_nonneg_left hy3 (by positivity)
      _ = (43 / 300 : ℝ) * x := by ring
  have hterm2 : Real.log (x + 2) ≤ 1 + (1 / 2000 : ℝ) * x := by
    have hx2 : x + 2 ≤ 2 * x := by linarith
    have h1 : Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hx2
    have h2 : Real.log (2 * x) = Real.log 2 + 4 * Real.log y := by
      rw [Real.log_mul (by norm_num) hx_pos.ne', hlog_x]
    have hy_le : y ≤ (1 / 1728 : ℝ) * x := by
      have h12_3 : (1728 : ℝ) ≤ y ^ 3 := by nlinarith
      have hmul : 1728 * y ≤ y ^ 3 * y := mul_le_mul_of_nonneg_right h12_3 hy_pos.le
      have : y ^ 3 * y = x := by rw [← hy4]; ring
      linarith
    linarith [Real.log_two_lt_d9]
  have hge_exp : (x - 1) * Real.log 2 = x * Real.log 2 - Real.log 2 := by ring
  have hle_exp : Real.log 4 * (x / 3) = (2 / 3 : ℝ) * (x * Real.log 2) := by rw [hlog4]; ring
  have hxlog2_lo : (69314718 / 100000000 : ℝ) * x ≤ x * Real.log 2 :=
    mul_comm x (Real.log 2) ▸
      mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) hx_pos.le
  have hxlog2_hi : x * Real.log 2 ≤ (693147181 / 1000000000 : ℝ) * x :=
    mul_comm x (Real.log 2) ▸
      mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hx_pos.le
  rw [hge_exp] at hge
  rw [hle_exp] at hle
  linarith [Real.log_two_lt_d9]

private lemma floor_nat_div (m d : ℕ) (hd : 0 < d) :
    ⌊(m : ℝ) / (d : ℝ)⌋₊ = m / d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self m d
  · rw [div_lt_iff₀ hd_pos]
    have h := Nat.lt_mul_div_succ m hd
    rw [mul_comm] at h
    exact_mod_cast h

private lemma stirlingFirst_ne_of_chebyshev {m k : ℕ} (hk : 3 ≤ k)
    (hm_x : 20736 * k ≤ m)
    (hm_k : if k ≤ 14 then 230 * k ^ 3 ≤ m else 25 * k ^ 4 ≤ m) :
    (m + 1).stirlingFirst (k + 1) ≠ (m + 1).stirlingFirst k := by
  intro heq
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hx_ge : 20736 ≤ (m : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkR_pos]; exact_mod_cast hm_x
  have htheta_gap := theta_diff_lower hx_ge
  have hlog_B := log_intervalProdBound_lt hk (log_three_mul_le_of_le_14 hk)
    log_three_mul_le_of_ge_15
  have hstrict_log : Real.log (intervalProdBound k : ℝ) <
      Chebyshev.theta ((m : ℝ) / (k : ℝ)) - Chebyshev.theta ((m : ℝ) / (k : ℝ) / 3) := by
    by_cases hk14 : k ≤ 14
    · simp only [hk14, ↓reduceIte] at hlog_B hm_k
      have hmk : (230 * k ^ 3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_k
      have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
      have hdiv : 225 * (k : ℝ) ^ 2 < (m : ℝ) / (k : ℝ) := by
        rw [lt_div_iff₀ hkR_pos]; linarith
      linarith
    · simp only [hk14, ↓reduceIte] at hlog_B hm_k
      have hmk : (25 * k ^ 4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_k
      have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      have hdiv : (50 / 3 : ℝ) * (k : ℝ) ^ 3 < (m : ℝ) / (k : ℝ) := by
        rw [lt_div_iff₀ hkR_pos]; linarith
      linarith
  have hdiv3 : (m : ℝ) / (k : ℝ) / 3 = (m : ℝ) / ((3 * k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hdiv3] at hstrict_log
  let Pset : Finset ℕ :=
    (Finset.Ioc (m / (3 * k)) (m / k)).filter Nat.Prime
  have hsub : Finset.Ioc 0 (m / (3 * k)) ⊆ Finset.Ioc 0 (m / k) :=
    Finset.Ioc_subset_Ioc_right (Nat.div_le_div_left (by omega) (by omega))
  have htheta_eq : Chebyshev.theta ((m : ℝ) / (k : ℝ)) -
      Chebyshev.theta ((m : ℝ) / ((3 * k : ℕ) : ℝ)) =
      ∑ p ∈ Pset, Real.log p := by
    rw [Chebyshev.theta, Chebyshev.theta, floor_nat_div m k hk_pos,
      floor_nat_div m (3 * k) (by omega)]
    have hsdiff : Finset.Ioc 0 (m / k) \ Finset.Ioc 0 (m / (3 * k)) =
        Finset.Ioc (m / (3 * k)) (m / k) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hpk⟩, hnot⟩
        exact ⟨Nat.lt_of_not_ge fun hle ↦ hnot ⟨by omega, hle⟩, hpk⟩
      · rintro ⟨hp3, hpk⟩
        exact ⟨⟨Nat.zero_lt_of_lt hp3, hpk⟩, fun h ↦ absurd h.2 (not_le_of_gt hp3)⟩
    have hsum1 : ∑ p ∈ Finset.Ioc 0 (m / k) with Nat.Prime p, Real.log p =
        (∑ p ∈ Finset.Ioc 0 (m / (3 * k)) with Nat.Prime p, Real.log p) +
          ∑ p ∈ Pset, Real.log p := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_sdiff hsub, hsdiff, add_comm]
    linarith
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ Pset, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos)
  have htheta_prod : Chebyshev.theta ((m : ℝ) / (k : ℝ)) -
      Chebyshev.theta ((m : ℝ) / ((3 * k : ℕ) : ℝ)) =
      Real.log ((∏ p ∈ Pset, p : ℕ) : ℝ) := by
    rw [htheta_eq, Nat.cast_prod,
      Real.log_prod (fun p hp ↦ (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos).ne')]
  rw [htheta_prod] at hstrict_log
  have hlt_nat : intervalProdBound k < ∏ p ∈ Pset, p := by
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr (intervalProdBound_pos k))
      hprod_pos).mp hstrict_log
  have hdvd_B : ∏ p ∈ Pset, p ∣ intervalProdBound k := by
    refine Finset.prod_primes_dvd (intervalProdBound k)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.prime) fun p hp ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hplo, hphi⟩, hprime⟩
    have hp_pos : 0 < p := hprime.pos
    have hkp : k * p ≤ m := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk_pos).mp hphi
    have hlt_3kp : m < 3 * k * p := by
      have : m / (3 * k) + 1 ≤ p := hplo
      have h2 := Nat.lt_mul_div_succ m (by omega : 0 < 3 * k)
      nlinarith
    set t : ℕ := m / p
    have hkt : k ≤ t := (Nat.le_div_iff_mul_le hp_pos).mpr hkp
    have htl : t * p ≤ m := Nat.div_mul_le_self m p
    have htu : m < (t + 1) * p := by rw [mul_comm]; exact Nat.lt_mul_div_succ m hp_pos
    have ht_lt : t < 3 * k := by
      by_contra! hge
      have h1 : 3 * k * p ≤ t * p := Nat.mul_le_mul_right p hge
      omega
    have ht_mem : t ∈ Finset.Icc k (3 * k - 1) := Finset.mem_Icc.mpr ⟨hkt, by omega⟩
    have hdvd_t : p ∣ (t + 1).stirlingFirst (k + 1) :=
      prime_dvd_stirling_of_eq hprime hk_pos hkt htl htu heq
    exact hdvd_t.trans (Finset.dvd_prod_of_mem _ ht_mem)
  have hle_B : ∏ p ∈ Pset, p ≤ intervalProdBound k :=
    Nat.le_of_dvd (intervalProdBound_pos k) hdvd_B
  omega

private def primeChainValid : ℕ → List ℕ → Bool
  | _, [] => false
  | _, [_] => true
  | k, p :: q :: rest => decide (k * q ≤ (k + 1) * p) && primeChainValid k (q :: rest)

private def primeChainHead : List ℕ → ℕ
  | [] => 0
  | p :: _ => p

private def primeChainLast : List ℕ → ℕ
  | [] => 0
  | [p] => p
  | _ :: q :: rest => primeChainLast (q :: rest)

private lemma exists_prime_interval_of_chain {k : ℕ} :
    ∀ (ps : List ℕ) (_ : ∀ p ∈ ps, Nat.Prime p)
      (_ : primeChainValid k ps = true) {m : ℕ},
      k * primeChainHead ps ≤ m → m < (k + 1) * primeChainLast ps →
      ∃ p : ℕ, Nat.Prime p ∧ k * p ≤ m ∧ m < (k + 1) * p
  | [], _, hvalid, _, _, _ => by simp [primeChainValid] at hvalid
  | [p], hprimes, _, m, hlo, hhi =>
    ⟨p, hprimes p (List.mem_cons.mpr (Or.inl rfl)), hlo, hhi⟩
  | p :: q :: rest, hprimes, hvalid, m, hlo, hhi => by
    simp only [primeChainValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hstep, htail⟩
    have hp : Nat.Prime p := hprimes p (List.mem_cons.mpr (Or.inl rfl))
    by_cases hlt : m < (k + 1) * p
    · exact ⟨p, hp, hlo, hlt⟩
    · have hq_le : k * q ≤ m := le_trans hstep (not_lt.mp hlt)
      exact exists_prime_interval_of_chain (q :: rest)
        (fun x hx ↦ hprimes x (List.mem_cons_of_mem p hx)) htail hq_le hhi

private lemma stirlingFirst_ne_of_primeChain {k : ℕ} (hk : 1 ≤ k) (ps : List ℕ)
    (hprimes : ∀ p ∈ ps, Nat.Prime p) (hvalid : primeChainValid k ps = true)
    {m : ℕ} (hlo : k * primeChainHead ps ≤ m) (hhi : m < (k + 1) * primeChainLast ps) :
    (m + 1).stirlingFirst (k + 1) ≠ (m + 1).stirlingFirst k := by
  obtain ⟨p, hp, hkl, hku⟩ := exists_prime_interval_of_chain ps hprimes hvalid hlo hhi
  exact stirlingFirst_ne_of_prime_interval hp hk hkl hku

private lemma exp_ge_16_bounds (r : ℕ) :
    20736 * ((r + 16 : ℕ) : ℝ) < ((2718 / 1000 : ℝ)) ^ (r + 15) ∧
      25 * ((r + 16 : ℕ) : ℝ) ^ 4 < ((2718 / 1000 : ℝ)) ^ (r + 15) := by
  induction r with
  | zero =>
    constructor <;> norm_num
  | succ r ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hr16 : (16 : ℝ) ≤ ((r + 16 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ r + 16)
    have : (0 : ℝ) < ((2718 / 1000 : ℝ)) ^ (r + 15) := by positivity
    have hstep1 : 20736 * ((r + 1 + 16 : ℕ) : ℝ) ≤
        20736 * ((r + 16 : ℕ) : ℝ) * (17 / 16) := by
      push_cast
      nlinarith
    have hmul1 : 20736 * ((r + 16 : ℕ) : ℝ) * (17 / 16) <
        ((2718 / 1000 : ℝ)) ^ (r + 15) * (2718 / 1000 : ℝ) := by
      nlinarith
    have hstep4 : ((r + 1 + 16 : ℕ) : ℝ) ^ 4 ≤
        ((r + 16 : ℕ) : ℝ) ^ 4 * (17 / 16) ^ 4 := by
      have hratio : ((r + 1 + 16 : ℕ) : ℝ) ≤ ((r + 16 : ℕ) : ℝ) * (17 / 16) := by
        push_cast
        nlinarith
      have h4 := pow_le_pow_left₀ (by positivity) hratio 4
      rw [mul_pow] at h4
      exact h4
    have hmul2 : 25 * ((r + 1 + 16 : ℕ) : ℝ) ^ 4 ≤
        25 * ((r + 16 : ℕ) : ℝ) ^ 4 * (2718 / 1000 : ℝ) := by
      have h17_16 : (17 / 16 : ℝ) ^ 4 ≤ 2718 / 1000 := by norm_num
      have : 25 * ((r + 1 + 16 : ℕ) : ℝ) ^ 4 ≤
          25 * (((r + 16 : ℕ) : ℝ) ^ 4 * (17 / 16) ^ 4) :=
        mul_le_mul_of_nonneg_left hstep4 (by norm_num)
      have h2 : 25 * (((r + 16 : ℕ) : ℝ) ^ 4 * (17 / 16) ^ 4) ≤
          25 * (((r + 16 : ℕ) : ℝ) ^ 4 * (2718 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h17_16 (by positivity)) (by norm_num)
      linarith
    have hmul3 : 25 * ((r + 16 : ℕ) : ℝ) ^ 4 * (2718 / 1000 : ℝ) <
        ((2718 / 1000 : ℝ)) ^ (r + 15) * (2718 / 1000 : ℝ) :=
      mul_lt_mul_of_pos_right ih2 (by norm_num)
    constructor
    · rw [pow_succ]
      exact hstep1.trans_lt hmul1
    · rw [pow_succ]
      exact hmul2.trans_lt hmul3

private def stirlingNextRow (n : ℕ) (row : List ℕ) : List ℕ :=
  List.zipWith (fun prev curr ↦ n * curr + prev) (0 :: row) (row ++ [0])

private def stirlingRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => stirlingNextRow n (stirlingRow n)

private lemma stirlingRow_length (n : ℕ) : (stirlingRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [stirlingRow, stirlingNextRow, ih]

private lemma stirlingRow_getElem (n k : ℕ) (hk : k < n + 1) :
    (stirlingRow n)[k]'(by rw [stirlingRow_length]; exact hk) = n.stirlingFirst k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    have hlen : (stirlingRow n).length = n + 1 := stirlingRow_length n
    cases k with
    | zero =>
      simp only [stirlingRow, stirlingNextRow, List.getElem_zipWith, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega), ih 0 (Nat.succ_pos n), add_zero]
      cases n with
      | zero => decide
      | succ m => simp [Nat.stirlingFirst_succ_zero]
    | succ k' =>
      simp only [stirlingRow, stirlingNextRow, List.getElem_zipWith, List.getElem_cons_succ]
      rw [ih k' (by omega)]
      by_cases hk1_lt : k' + 1 < n + 1
      · have hk1_len : k' + 1 < (stirlingRow n).length := by rw [stirlingRow_length]; exact hk1_lt
        rw [List.getElem_append_left hk1_len, ih (k' + 1) hk1_lt, Nat.stirlingFirst_succ_succ]
      · have hgt : n < k' + 1 := by omega
        have hnot_lt : (stirlingRow n).length ≤ k' + 1 := by rw [stirlingRow_length]; omega
        rw [List.getElem_append_right hnot_lt]
        have hidx0 : k' + 1 - (stirlingRow n).length = 0 := by rw [stirlingRow_length]; omega
        simp only [hidx0, List.getElem_cons_zero, mul_zero, zero_add]
        rw [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_eq_zero_of_lt hgt, mul_zero, zero_add]

private def stirlingRangeNeLoop (k : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | count + 1, n, row =>
    decide (row[k + 1]! ≠ row[k]!) &&
      stirlingRangeNeLoop k count (n + 1) (stirlingNextRow n row)

private def stirlingRangeNe (k lo hi : ℕ) : Bool :=
  stirlingRangeNeLoop k (hi - lo + 1) (lo + 1) (stirlingRow (lo + 1))

private lemma stirlingFirst_ne_of_rangeNeLoop {k : ℕ} :
    ∀ (count m₀ d : ℕ), k ≤ m₀ → d < count →
      stirlingRangeNeLoop k count (m₀ + 1) (stirlingRow (m₀ + 1)) = true →
      (m₀ + d + 1).stirlingFirst (k + 1) ≠ (m₀ + d + 1).stirlingFirst k
  | 0, _, _, _, hd, _ => by omega
  | count + 1, m₀, 0, hk, _, hvalid => by
    simp only [stirlingRangeNeLoop, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have hk1 : k + 1 < (stirlingRow (m₀ + 1)).length := by rw [stirlingRow_length]; omega
    have hk0 : k < (stirlingRow (m₀ + 1)).length := by rw [stirlingRow_length]; omega
    have hne := hvalid.1
    rw [getElem!_pos (stirlingRow (m₀ + 1)) (k + 1) hk1,
      getElem!_pos (stirlingRow (m₀ + 1)) k hk0,
      stirlingRow_getElem (m₀ + 1) (k + 1) (by omega),
      stirlingRow_getElem (m₀ + 1) k (by omega)] at hne
    simpa using hne
  | count + 1, m₀, d + 1, hk, hd, hvalid => by
    simp only [stirlingRangeNeLoop, Bool.and_eq_true] at hvalid
    have ih := stirlingFirst_ne_of_rangeNeLoop count (m₀ + 1) d (by omega) (by omega) hvalid.2
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

private lemma stirlingFirst_ne_of_rangeNe {k lo hi m : ℕ} (hk : k ≤ lo)
    (hvalid : stirlingRangeNe k lo hi = true) (hlo : lo ≤ m) (hhi : m ≤ hi) :
    (m + 1).stirlingFirst (k + 1) ≠ (m + 1).stirlingFirst k := by
  have h := stirlingFirst_ne_of_rangeNeLoop (hi - lo + 1) lo (m - lo) hk (by omega) hvalid
  simpa [show lo + (m - lo) + 1 = m + 1 by omega] using h

private def hasDivInRange : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, _, _, 0 => false
  | _ + 1, n, lo, 1 => decide (lo < n ∧ n % lo = 0)
  | fuel + 1, n, lo, span =>
    if n < lo * lo then false
    else
      let half := span / 2
      hasDivInRange fuel n lo half || hasDivInRange fuel n (lo + half) (span - half)

private lemma not_dvd_of_hasDivInRange_eq_false :
    ∀ (fuel n lo span d : ℕ),
      hasDivInRange fuel n lo span = false → d * d ≤ n → d < n → lo ≤ d → d < lo + span →
        ¬ d ∣ n
  | 0, _, _, _, _, h, _, _, _, _ => by simp [hasDivInRange] at h
  | fuel + 1, n, lo, span, d, h, hd_sq, hdn, hlo, hhi => by
    rcases show span = 0 ∨ span = 1 ∨ 2 ≤ span by omega with rfl | rfl | hspan
    · omega
    · simp only [hasDivInRange, decide_eq_false_iff_not, not_and] at h
      obtain rfl : d = lo := by omega
      exact fun hdvd ↦ h hdn (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    · rw [show hasDivInRange (fuel + 1) n lo span =
          (if n < lo * lo then false
           else hasDivInRange fuel n lo (span / 2) ||
             hasDivInRange fuel n (lo + span / 2) (span - span / 2)) from by
        rcases span with _ | _ | k
        · omega
        · omega
        · rfl] at h
      split_ifs at h with hlt
      · exact absurd ((Nat.mul_le_mul hlo hlo).trans hd_sq) (not_le_of_gt hlt)
      · simp only [Bool.or_eq_false_iff] at h
        by_cases hd : d < lo + span / 2
        · exact not_dvd_of_hasDivInRange_eq_false fuel n lo (span / 2) d h.1
            hd_sq hdn hlo hd
        · exact not_dvd_of_hasDivInRange_eq_false fuel n (lo + span / 2) (span - span / 2) d h.2
            hd_sq hdn (by omega) (by omega)

private lemma fastPrime_of_lt {p : ℕ} (hp2 : 2 ≤ p) (hlt : p ≤ 264196)
    (hcheck : hasDivInRange 10 p 2 512 = false) : Nat.Prime p := by
  by_contra hnot
  have h1 : p ≠ 1 := by omega
  set d : ℕ := p.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime h1
  have hd_le_sq : d * d ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hd2 : 2 ≤ d := hd_prime.two_le
  have hd_lt_p : d < p := by
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
    omega
  have hd514 : d < 2 + 512 := by
    by_contra! hle
    have hsq : 514 * 514 ≤ p := (Nat.mul_le_mul hle hle).trans hd_le_sq
    have hd_eq : d = 514 := by nlinarith
    rw [hd_eq] at hd_prime
    have h2 : 514 = 2 := hd_prime.even_iff.mp (by decide)
    omega
  exact not_dvd_of_hasDivInRange_eq_false 10 p 2 512 d hcheck hd_le_sq hd_lt_p hd2 hd514
    (Nat.minFac_dvd p)

private lemma forall_prime_of_all_fastPrime {ps : List ℕ}
    (hall : (ps.all fun p ↦ decide (2 ≤ p ∧ p ≤ 264196) && !hasDivInRange 10 p 2 512) = true) :
    ∀ p ∈ ps, Nat.Prime p := by
  intro p hp
  rw [List.all_eq_true] at hall
  have hmem := hall p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact fastPrime_of_lt hmem.1.1 hmem.1.2 hmem.2

private def primeChainSmall : ℕ → List ℕ
  | 3 => [11, 13, 17, 19, 23, 29, 37, 47, 61, 79, 103, 137, 181, 241, 317, 421, 557, 739, 983,
      1307, 1741, 2311, 3079, 4099, 5449, 7253, 9661, 12853, 17137]
  | 4 => [29, 31, 37, 43, 53, 61, 73, 89, 109, 131, 163, 199, 241, 293, 359, 443, 547, 683, 853,
      1063, 1327, 1657, 2069, 2579, 3221, 4021, 5023, 6277, 7841, 9791, 12227, 15277, 19087]
  | 5 => [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409,
      487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177,
      8609, 10321, 12379, 14851, 17807]
  | _ => [37, 43, 47, 53, 61, 71, 79, 89, 103, 113, 131, 151, 173, 199, 229, 263, 293, 337, 389,
      449, 523, 607, 701, 811, 941, 1097, 1279, 1489, 1733, 2017, 2351, 2741, 3191, 3719, 4337,
      5059, 5897, 6871, 8011, 9343, 10891, 12703, 14813, 17257, 20129]

private def smallThreshold : ℕ → ℕ
  | 3 => 32
  | 4 => 115
  | 5 => 144
  | _ => 221

private def primeChainMid : ℕ → List ℕ
  | 7 => [53, 59, 67, 73, 83, 89, 101, 113, 127, 139, 157, 179, 199, 227, 257, 293, 331, 373,
      421, 479, 547, 619, 701, 797, 907, 1033, 1171, 1327, 1511, 1723, 1951, 2221, 2531, 2887,
      3299, 3769, 4297, 4909, 5591, 6389, 7297, 8329, 9511, 10867, 12413, 14177, 16193, 18503]
  | 8 => [137, 151, 167, 181, 199, 223, 241, 271, 293, 317, 353, 397, 443, 491, 547, 613, 683,
      761, 853, 953, 1069, 1201, 1327, 1489, 1669, 1877, 2111, 2371, 2663, 2971, 3331, 3739,
      4201, 4723, 5309, 5953, 6691, 7523, 8461, 9511, 10691, 12011, 13499, 15173, 17053, 19183]
  | 9 => [331, 367, 401, 443, 491, 541, 601, 661, 733, 811, 887, 983, 1091, 1201, 1327, 1471,
      1627, 1801, 1999, 2221, 2467, 2741, 3041, 3373, 3739, 4153, 4603, 5113, 5669, 6287, 6983,
      7757, 8609, 9551, 10607, 11783, 13063, 14503, 16111, 17891, 19867]
  | 10 => [809, 887, 971, 1063, 1163, 1279, 1399, 1531, 1669, 1831, 2011, 2207, 2423, 2663,
      2927, 3217, 3533, 3881, 4261, 4679, 5119, 5623, 6173, 6781, 7459, 8191, 9007, 9907,
      10891, 11971, 13163, 14479, 15923, 17509, 19259, 21179]
  | 11 => [1999, 2179, 2377, 2593, 2819, 3067, 3343, 3643, 3967, 4327, 4703, 5119, 5581, 6079,
      6619, 7219, 7873, 8581, 9349, 10193, 11119, 12119, 13219, 14419, 15727, 17137, 18691,
      20389, 22229, 24247, 26449]
  | 12 => [4973, 5387, 5827, 6311, 6833, 7393, 8009, 8669, 9391, 10169, 11003, 11909, 12899,
      13967, 15121, 16381, 17737, 19213, 20809, 22543, 24421, 26449, 28649, 31033]
  | 13 => [12503, 13463, 14489, 15601, 16787, 18077, 19463, 20959, 22571, 24281, 26141, 28151,
      30313, 32633, 35141, 37831]
  | _ => [31547, 33797, 36209, 38791, 41549, 44507]

private lemma midExpMin_lt_m {m k : ℕ} (hk7 : 7 ≤ k) (hk14 : k ≤ 14)
    (hexp : ((2718 / 1000 : ℝ)) ^ (k - 1) < (m : ℝ)) :
    k * primeChainHead (primeChainMid k) ≤ m := by
  have hlt_pow : (k * primeChainHead (primeChainMid k) - 1 : ℕ) <
      ((2718 / 1000 : ℝ)) ^ (k - 1) := by
    have hcert : ((List.range 8).map (· + 7)).all (fun j ↦
        decide ((j * primeChainHead (primeChainMid j) - 1) * 1000 ^ (j - 1) <
          2718 ^ (j - 1))) = true := by decide
    have hmem : k ∈ (List.range 8).map (· + 7) := by
      rw [List.mem_map]
      exact ⟨k - 7, List.mem_range.mpr (by omega), by omega⟩
    have hj := (List.all_eq_true.mp hcert) _ hmem
    simp only [decide_eq_true_eq] at hj
    have hjR : ((k * primeChainHead (primeChainMid k) - 1 : ℕ) : ℝ) * (1000 : ℝ) ^ (k - 1) <
        (2718 : ℝ) ^ (k - 1) := by exact_mod_cast hj
    have hdiv_eq : (2718 : ℝ) ^ (k - 1) / (1000 : ℝ) ^ (k - 1) =
        ((2718 / 1000 : ℝ)) ^ (k - 1) := by rw [div_pow]
    rw [← hdiv_eq, lt_div_iff₀ (by positivity)]
    exact hjR
  have hlt_m : ((k * primeChainHead (primeChainMid k) - 1 : ℕ) : ℝ) < (m : ℝ) :=
    hlt_pow.trans hexp
  have hlt_nat : k * primeChainHead (primeChainMid k) - 1 < m := by exact_mod_cast hlt_m
  omega

private lemma stirlingFirst_ne_of_k_ge_3 {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m + 1) :
    (m + 1).stirlingFirst (k + 1) ≠ (m + 1).stirlingFirst k := by
  by_cases heq_top : k = m + 1
  · subst heq_top
    rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _), stirlingFirst_self]
    exact zero_ne_one
  have hkm_le : k ≤ m := by omega
  intro heq
  have hexp : ((2718 / 1000 : ℝ)) ^ (k - 1) < (m : ℝ) :=
    exp_lower_of_stirlingFirst_eq hm (by omega) hkm_le heq
  by_cases hk6 : k ≤ 6
  · have hcert : ((List.range 4).map (· + 3)).all (fun j ↦
        let ps := primeChainSmall j
        let lo := smallThreshold j
        stirlingRangeNe j j lo &&
        (ps.all fun p ↦ decide (2 ≤ p ∧ p ≤ 264196) && !hasDivInRange 10 p 2 512) &&
        primeChainValid j ps &&
        decide (j * primeChainHead ps ≤ lo + 1) &&
        decide (max (20736 * j) (230 * j ^ 3) ≤ (j + 1) * primeChainLast ps)) = true := by
      decide
    have hmem : k ∈ (List.range 4).map (· + 3) := by
      rw [List.mem_map]
      exact ⟨k - 3, List.mem_range.mpr (by omega), by omega⟩
    have hrow := (List.all_eq_true.mp hcert) k hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ⟨⟨⟨⟨hrange, hprimes⟩, hvalid⟩, hhead⟩, htail⟩
    by_cases hmlo : m ≤ smallThreshold k
    · exact stirlingFirst_ne_of_rangeNe le_rfl hrange hkm_le hmlo heq
    · have hm_ge : k * primeChainHead (primeChainSmall k) ≤ m := le_trans hhead (by omega)
      by_cases hm_hi : m < (k + 1) * primeChainLast (primeChainSmall k)
      · exact stirlingFirst_ne_of_primeChain (by omega) (primeChainSmall k)
          (forall_prime_of_all_fastPrime hprimes) hvalid hm_ge hm_hi heq
      · have hm_cheb : max (20736 * k) (230 * k ^ 3) ≤ m := htail.trans (not_lt.mp hm_hi)
        exact stirlingFirst_ne_of_chebyshev hk (le_trans (le_max_left _ _) hm_cheb)
          (by simp only [show k ≤ 14 from by omega, ↓reduceIte]
              exact le_trans (le_max_right _ _) hm_cheb) heq
  · by_cases hk14 : k ≤ 14
    · have hk7 : 7 ≤ k := by omega
      have hm_ge : k * primeChainHead (primeChainMid k) ≤ m := midExpMin_lt_m hk7 hk14 hexp
      have hcert : ((List.range 8).map (· + 7)).all (fun j ↦
          let ps := primeChainMid j
          (ps.all fun p ↦ decide (2 ≤ p ∧ p ≤ 264196) && !hasDivInRange 10 p 2 512) &&
          primeChainValid j ps &&
          decide (max (20736 * j) (230 * j ^ 3) ≤ (j + 1) * primeChainLast ps)) = true := by
        decide
      have hmem : k ∈ (List.range 8).map (· + 7) := by
        rw [List.mem_map]
        exact ⟨k - 7, List.mem_range.mpr (by omega), by omega⟩
      have hrow := (List.all_eq_true.mp hcert) k hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
      rcases hrow with ⟨⟨hprimes, hvalid⟩, htail⟩
      by_cases hm_hi : m < (k + 1) * primeChainLast (primeChainMid k)
      · exact stirlingFirst_ne_of_primeChain (by omega) (primeChainMid k)
          (forall_prime_of_all_fastPrime hprimes) hvalid hm_ge hm_hi heq
      · have hm_cheb : max (20736 * k) (230 * k ^ 3) ≤ m := htail.trans (not_lt.mp hm_hi)
        exact stirlingFirst_ne_of_chebyshev hk (le_trans (le_max_left _ _) hm_cheb)
          (by simp only [hk14, ↓reduceIte]; exact le_trans (le_max_right _ _) hm_cheb) heq
    · by_cases hk15 : k = 15
      · subst hk15
        have hm_lo : 1200860 ≤ m := by
          have h1 : (1200859 : ℝ) < ((2718 / 1000 : ℝ)) ^ 14 := by norm_num
          have h2 : (1200859 : ℝ) < (m : ℝ) := h1.trans hexp
          exact_mod_cast h2
        by_cases hm_hi : m < 16 * 80051
        · exact stirlingFirst_ne_of_primeChain (by omega) [80051]
            (forall_prime_of_all_fastPrime (by decide)) (by decide)
            (by dsimp [primeChainHead]; omega) hm_hi heq
        · exact stirlingFirst_ne_of_chebyshev (by omega) (by omega)
            (by simp only [show ¬(15 ≤ 14) from by omega, ↓reduceIte]; omega) heq
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 16 ≤ k)
        obtain ⟨hb1, hb2⟩ := exp_ge_16_bounds r
        rw [show r + 16 - 1 = r + 15 by omega] at hexp
        have hm1 : 20736 * (r + 16) ≤ m := by
          have hlt : (20736 * ((r + 16 : ℕ) : ℝ)) < (m : ℝ) := hb1.trans hexp
          exact_mod_cast hlt.le
        have hm2 : 25 * (r + 16) ^ 4 ≤ m := by
          have hlt : (25 * ((r + 16 : ℕ) : ℝ) ^ 4) < (m : ℝ) := hb2.trans hexp
          exact_mod_cast hlt.le
        exact stirlingFirst_ne_of_chebyshev (by omega) hm1
          (by simp only [show ¬(r + 16 ≤ 14) from by omega, ↓reduceIte]; exact hm2) heq

end ChebyshevTail

/-! ### Main Hammersley–Erdős theorem and small-row sharpness -/

private lemma harmonic_sq_sub_sum_inv_sq_gt {m : ℕ} (hm : 9 ≤ m) :
    (2 : ℚ) * (∑ i ∈ (Finset.Icc 1 m : Finset ℕ), (1 / (i : ℚ))) <
      (∑ i ∈ (Finset.Icc 1 m : Finset ℕ), (1 / (i : ℚ))) ^ 2 -
        ∑ i ∈ (Finset.Icc 1 m : Finset ℕ), (1 / ((i : ℚ) ^ 2)) := by
  set H : ℚ := ∑ i ∈ (Finset.Icc 1 m : Finset ℕ), (1 / (i : ℚ))
  set H2 : ℚ := ∑ i ∈ (Finset.Icc 1 m : Finset ℕ), (1 / ((i : ℚ) ^ 2))
  have hH_gt : (7129 / 2520 : ℚ) ≤ H := by
    have h9 : (7129 / 2520 : ℚ) = ∑ i ∈ (Finset.Icc 1 9 : Finset ℕ), (1 / (i : ℚ)) := by
      norm_num [Finset.sum_Icc_succ_top]
    exact h9 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
      fun _ _ _ ↦ by positivity
  have hH2_lt2 : H2 < 2 := by
    have hsplit : H2 = 1 + ∑ i ∈ (Finset.Icc 2 m : Finset ℕ), (1 / ((i : ℚ) ^ 2)) := by
      have hset : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by ext x; simp; omega
      simp only [H2, hset, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 m), Nat.cast_one,
        one_pow, div_one]
    have hterm : ∑ i ∈ (Finset.Icc 2 m : Finset ℕ), (1 / ((i : ℚ) ^ 2)) ≤
        ∑ i ∈ (Finset.Icc 2 m : Finset ℕ), (1 / ((i : ℚ) - 1) - 1 / (i : ℚ)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi2 : (2 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      rw [div_sub_div _ _ (by linarith) (by linarith), one_mul, mul_one,
        show (i : ℚ) - ((i : ℚ) - 1) = 1 by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith))
        (by nlinarith)
    have htele : ∑ i ∈ (Finset.Icc 2 m : Finset ℕ), (1 / ((i : ℚ) - 1) - 1 / (i : ℚ)) =
        1 - 1 / (m : ℚ) := by
      clear hsplit hterm hH_gt
      induction m, hm using Nat.le_induction with
      | base => norm_num [Finset.sum_Icc_succ_top]
      | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]; push_cast; ring
    have hm_pos : (0 : ℚ) < 1 / (m : ℚ) := one_div_pos.mpr (by positivity)
    linarith
  nlinarith

private lemma stirlingFirst_three_ne_two {m : ℕ} (hm : 2 ≤ m) :
    (m + 1).stirlingFirst 3 ≠ (m + 1).stirlingFirst 2 := by
  by_cases hm8 : m ≤ 8
  · have hsmall : ∀ k ∈ Finset.Icc 2 8,
        (k + 1).stirlingFirst 3 ≠ (k + 1).stirlingFirst 2 := by decide
    exact hsmall m (Finset.mem_Icc.mpr ⟨hm, hm8⟩)
  · intro heq
    have hlt := harmonic_sq_sub_sum_inv_sq_gt (by omega : 9 ≤ m)
    have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 := stirlingFirst_two_right_eq m
    have h2 := stirlingFirst_three_right_eq m
    rw [heq] at h2
    have hmul := mul_lt_mul_of_pos_left hlt hfac_pos
    linarith

/-- **Hammersley–Erdős Theorem**: for every integer $n \ge 3$ and every $k \le n$, consecutive
unsigned Stirling numbers of the first kind in row $n$ are distinct:
\[
  \genfrac{[}{]}{0pt}{}{n}{k + 1} \neq \genfrac{[}{]}{0pt}{}{n}{k}.
\] -/
theorem stirlingFirst_succ_ne {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    n.stirlingFirst (k + 1) ≠ n.stirlingFirst k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 = (m + 2) + 1 by ring] at hk ⊢
  have hm2 : 2 ≤ m + 2 := by omega
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega with rfl | rfl | rfl | hk3
  · simp [Nat.stirlingFirst_one_right_of_pos (Nat.succ_pos _), Nat.factorial_ne_zero]
  · intro heq
    have h1 : (m + 2 + 1).stirlingFirst 1 = (m + 2).factorial := by
      simp [Nat.stirlingFirst_one_right_of_pos (Nat.succ_pos _)]
    have heq2 : (m + 2 + 1).stirlingFirst 2 = (m + 2).factorial := by
      simpa [h1] using heq
    have h2 := stirlingFirst_two_right_eq (m + 2)
    rw [heq2] at h2
    have hfac_pos : (0 : ℚ) < ((m + 2).factorial : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hH_gt : (1 : ℚ) < ∑ i ∈ (Finset.Icc 1 (m + 2) : Finset ℕ), (1 / (i : ℚ)) := by
      have h12 : (∑ i ∈ (Finset.Icc 1 2 : Finset ℕ), (1 / (i : ℚ))) ≤
          ∑ i ∈ (Finset.Icc 1 (m + 2) : Finset ℕ), (1 / (i : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun _ _ _ ↦ by positivity
      have h32 : (∑ i ∈ (Finset.Icc 1 2 : Finset ℕ), (1 / (i : ℚ))) = 3 / 2 := by
        norm_num [Finset.sum_Icc_succ_top]
      linarith
    have hmul : ((m + 2).factorial : ℚ) * 1 <
        ((m + 2).factorial : ℚ) * ∑ i ∈ (Finset.Icc 1 (m + 2) : Finset ℕ), (1 / (i : ℚ)) :=
      mul_lt_mul_of_pos_left hH_gt hfac_pos
    rw [mul_one, ← h2] at hmul
    exact absurd hmul (lt_irrefl _)
  · exact stirlingFirst_three_ne_two hm2
  · exact stirlingFirst_ne_of_k_ge_3 hm2 hk3 hk

/-- Sharpness witness for `PaperLib.Nat.stirlingFirst_succ_ne`: at $n = 2$,
$\genfrac{[}{]}{0pt}{}{2}{2} = \genfrac{[}{]}{0pt}{}{2}{1} = 1$, so the hypothesis $3 \le n$ is
tight. -/
theorem stirlingFirst_succ_ne_sharpness_two :
    Nat.stirlingFirst 2 2 = Nat.stirlingFirst 2 1 := by
  decide

end PaperLib.Nat
