module

public import PaperLib.Combinatorics.PolynomialMethod.MultilinearRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Croot–Lev–Pach Exponential Upper Bound on 3-AP-Free Sets in $(\mathbb{Z}/4\mathbb{Z})^n$

This module formalizes the Croot–Lev–Pach polynomial-method theorem showing that every
subset of `Fin n → ZMod 4` avoiding three-term arithmetic progressions with distinct endpoints
(`a ≠ c → a + c ≠ 2 • b`, and in particular every `ThreeAPFree` subset) has size at most
`2 * (297887 / 82500) ^ n` (so `O(4 ^ (0.9262 * n))`), together with Sanders' `o(4 ^ n / n)`
asymptotic corollary and non-vacuity / sharpness witnesses:

1. **The Order-Two Subgroup `F_n = {0, 2}^n ≤ (Fin n → ZMod 4)`**:
   - `ZMod.fourHalfSubgroup`: the subgroup `2 • (⊤ : AddSubgroup (Fin n → ZMod 4))` of elements
     with coordinates in `{0, 2}`, characterized by `ZMod.mem_fourHalfSubgroup_iff` and
     `ZMod.card_fourHalfSubgroup`.
   - `ZMod.fourHalfEquiv`: the explicit additive group isomorphism
     `↥(ZMod.fourHalfSubgroup n) ≃+ (Fin n → ZMod 2)`.
   - `ZMod.fourHalfCosetReps`: the canonical `{0, 1}^n` coset representatives of `F_n`,
     establishing unique decomposition `v = f + t` (`f ∈ F_n`, `t ∈ U₀`) and injectivity of
     `t ↦ 2 • t` on `U₀`.
2. **Restricted Sumset Disjointness**:
   - `Finset.zmodFourFiber` (`S'_t`) and `Finset.zmodFourDoubleImage` (`S'`): for any
     `S : Finset (Fin n → ZMod 4)` with no three-term progression having distinct endpoints
     (`∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b`)—and hence in particular for any
     `ThreeAPFree` set—distinct elements `u₁, u₂ ∈ S'_t` satisfy `u₁ + u₂ + ρ(2 • t) ∉ S'`.
3. **Multilinear Dimension Counting over `ZMod 2`**:
   - `MvPolynomial.eq_zero_of_forall_eval_zero_zmod2`: any multilinear polynomial in
     `MvPolynomial (Fin n) (ZMod 2)` vanishing on all of `Fin n → ZMod 2` is `0`.
   - `MvPolynomial.exists_nonzero_multilinear_vanishing_on`: any set `E : Finset (Fin n → ZMod 2)`
     with `E.card < ∑ i ∈ Finset.range (d + 1), n.choose i` admits a multilinear polynomial of
     total degree at most `d` vanishing on `E` and nonzero at some point outside `E`.
4. **Tail Bound, Layer-Cake Sum, Chernoff Bound, and Sanders' Corollary**:
   - `Finset.card_filter_zmodFourFiber_gt_le`: combining `exists_nonzero_multilinear_vanishing_on`
     at degree `2 * k - 1` with `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one`
     (`PaperLib.Combinatorics.PolynomialMethod.MultilinearRank`) bounds the number of large
     fibers by `∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r`.
   - `Finset.card_le_two_mul_rat_pow_of_distinctThreeAPFree` and
     `Finset.card_le_two_mul_rat_pow_of_threeAPFree_zmod_four`: Abel summation and a rational
     Chernoff bound at `q = 33 / 50` yield `S.card ≤ 2 * (297887 / 82500) ^ n`.
   - `Finset.exists_exp_lt_four_rpow_of_distinctThreeAPFree` (and `ThreeAPFree` corollary
     `Finset.exists_exp_lt_four_rpow_of_threeAPFree_zmod_four`): proves `0.9261 < c < 0.9262` for
     `c = Real.log (297887 / 82500) / Real.log 4` and `< (4 : ℝ) ^ ((0.927 : ℝ) * n)` for large
     `n` under the distinct-endpoint `3`-AP-free condition.
   - `ZMod.maxDistinctThreeAPFreeZModFour`,
     `ZMod.tendsto_maxDistinctThreeAPFreeZModFour_div_pow_div`,
     `ZMod.tendsto_card_zmod_four_div_pow_div_of_distinctThreeAPFree`, and
     `ZMod.tendsto_addRothNumber_four_div_pow_div`: deduces the `o(4 ^ n / n)` bound for
     distinct-endpoint `3`-AP-free subsets of `(ℤ / 4ℤ)^n` (as well as `addRothNumber`).
5. **Non-Vacuity and Sharpness Witnesses**:
   - `{![0], ![1]} : Finset (Fin 1 → ZMod 4)` is `ThreeAPFree`; `{![0], ![1], ![2]}` is not
     `ThreeAPFree`; `{![0], ![2]}` avoids `3`-APs with distinct endpoints while failing
     `ThreeAPFree`; `{![0, 1], ![0, 2], ![1, 0], ![1, 2], ![2, 0], ![2, 1]} ⊆ Fin 2 → ZMod 4`
     has cardinality `6 > 2 ^ 2` while avoiding `3`-APs with distinct endpoints.

## Main declarations

* `ZMod.fourHalfSubgroup`, `ZMod.fourHalfSubgroup_def`, `ZMod.mem_fourHalfSubgroup_iff`,
  `ZMod.two_nsmul_mem_fourHalfSubgroup`, `ZMod.card_fourHalfSubgroup`
* `ZMod.fourHalfEquiv`, `ZMod.fourHalfEquiv_apply`, `ZMod.fourHalfEquiv_symm_apply`
* `ZMod.fourHalfCosetReps`, `ZMod.fourHalfCosetReps_def`, `ZMod.mem_fourHalfCosetReps_iff`,
  `ZMod.card_fourHalfCosetReps`, `ZMod.existsUnique_add_mem_fourHalfSubgroup_fourHalfCosetReps`,
  `ZMod.eq_of_two_nsmul_eq_of_mem_fourHalfCosetReps`
* `Finset.zmodFourFiber`, `Finset.zmodFourFiber_def`, `Finset.mem_zmodFourFiber_iff`,
  `Finset.zmodFourDoubleImage`, `Finset.zmodFourDoubleImage_def`,
  `Finset.mem_zmodFourDoubleImage_iff`, `Finset.card_eq_sum_card_zmodFourFiber`,
  `Finset.add_add_two_nsmul_notMem_zmodFourDoubleImage_of_distinctThreeAPFree`,
  `Finset.add_add_two_nsmul_notMem_zmodFourDoubleImage_of_threeAPFree`
* `MvPolynomial.eq_zero_of_forall_eval_zero_zmod2`,
  `MvPolynomial.exists_nonzero_multilinear_vanishing_on`
* `Finset.card_filter_zmodFourFiber_gt_le`,
  `Finset.card_le_two_mul_rat_pow_of_distinctThreeAPFree`,
  `Finset.card_le_two_mul_rat_pow_of_threeAPFree_zmod_four`,
  `Finset.exists_exp_lt_four_rpow_of_distinctThreeAPFree`,
  `Finset.exists_exp_lt_four_rpow_of_threeAPFree_zmod_four`,
  `ZMod.maxDistinctThreeAPFreeZModFour`, `ZMod.maxDistinctThreeAPFreeZModFour_def`,
  `ZMod.maxDistinctThreeAPFreeZModFour_le`, `ZMod.maxDistinctThreeAPFreeZModFour_spec`,
  `ZMod.card_le_maxDistinctThreeAPFreeZModFour`,
  `ZMod.addRothNumber_le_maxDistinctThreeAPFreeZModFour`,
  `ZMod.tendsto_maxDistinctThreeAPFreeZModFour_div_pow_div`,
  `ZMod.tendsto_card_zmod_four_div_pow_div_of_distinctThreeAPFree`,
  `ZMod.tendsto_addRothNumber_four_div_pow_div`
* `Finset.threeAPFree_zmodFour_zero_one`, `Finset.not_threeAPFree_zmodFour_zero_one_two`,
  `Finset.distinctThreeAPFree_not_threeAPFree_zmodFour_zero_two`,
  `Finset.distinctThreeAPFree_zmodFour_finTwo_card_six`

## Source correspondence

* Croot, Lev, and Pach (2017), *Progression-free sets in $\mathbb{Z}_4^n$ are exponentially
  small*, Ann. of Math. 185(1), 331–337 (Theorem 1 and Proposition 1).
* Sanders (2009), *On Roth's theorem in $\mathbb{Z}_4^n$*, Anal. PDE 2(2), 211–234
  (`ZMod.tendsto_maxDistinctThreeAPFreeZModFour_div_pow_div`).
-/

@[expose] public section

/-! ### 1. The Subgroup `F_n = {0, 2}^n ≤ (Fin n → ZMod 4)` and Coset Representatives -/

namespace ZMod

open scoped Pointwise

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨k, hk⟩
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  rcases a with ⟨k, hk⟩
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

private lemma two_nsmul_zmod4_eq_zero_or_two (a : ZMod 4) : 2 • a = 0 ∨ 2 • a = 2 := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The additive subgroup `2 • ⊤ = {0, 2}^n` of `Fin n → ZMod 4`. -/
def fourHalfSubgroup (n : ℕ) : AddSubgroup (Fin n → ZMod 4) :=
  (2 : ℕ) • (⊤ : AddSubgroup (Fin n → ZMod 4))

theorem fourHalfSubgroup_def (n : ℕ) :
    fourHalfSubgroup n = (2 : ℕ) • (⊤ : AddSubgroup (Fin n → ZMod 4)) :=
  rfl

@[simp, grind =]
theorem mem_fourHalfSubgroup_iff {n : ℕ} {x : Fin n → ZMod 4} :
    x ∈ fourHalfSubgroup n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 2 := by
  rw [fourHalfSubgroup_def, AddSubgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨s, -, rfl⟩ i
    exact two_nsmul_zmod4_eq_zero_or_two (s i)
  · intro hx
    refine ⟨fun i ↦ if x i = 0 then 0 else 1, trivial, funext fun i ↦ ?_⟩
    rcases hx i with hi | hi
    · simp [hi]
    · have hne : (2 : ZMod 4) ≠ 0 := by decide
      simp [hi, hne]

/-- Twice any element of `Fin n → ZMod 4` lies in `fourHalfSubgroup n`. -/
theorem two_nsmul_mem_fourHalfSubgroup {n : ℕ} (v : Fin n → ZMod 4) :
    2 • v ∈ fourHalfSubgroup n :=
  mem_fourHalfSubgroup_iff.mpr fun i ↦ two_nsmul_zmod4_eq_zero_or_two (v i)

/-- Every element of `fourHalfSubgroup n` has additive order dividing `2`. -/
theorem two_nsmul_eq_zero_of_mem_fourHalfSubgroup {n : ℕ} {f : Fin n → ZMod 4}
    (hf : f ∈ fourHalfSubgroup n) : 2 • f = 0 := by
  ext i
  rcases mem_fourHalfSubgroup_iff.mp hf i with hi | hi
  · rw [Pi.smul_apply, hi, Pi.zero_apply]; decide
  · rw [Pi.smul_apply, hi, Pi.zero_apply]; decide

/-- Explicit additive group isomorphism between `fourHalfSubgroup n` and `Fin n → ZMod 2`. -/
def fourHalfEquiv (n : ℕ) : ↥(fourHalfSubgroup n) ≃+ (Fin n → ZMod 2) where
  toFun x i := if x.1 i = 0 then 0 else 1
  invFun u :=
    ⟨fun i ↦ if u i = 0 then 0 else 2,
      mem_fourHalfSubgroup_iff.mpr fun i ↦ by split_ifs <;> simp⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    rcases mem_fourHalfSubgroup_iff.mp x.2 i with hi | hi
    · simp [hi]
    · have hne2 : (2 : ZMod 4) ≠ 0 := by decide
      have hne1 : (1 : ZMod 2) ≠ 0 := by decide
      simp [hi, hne2, hne1]
  right_inv u := funext fun i ↦ by
    rcases zmod2_eq_zero_or_one (u i) with hi | hi
    · simp [hi]
    · have hne1 : (1 : ZMod 2) ≠ 0 := by decide
      have hne2 : (2 : ZMod 4) ≠ 0 := by decide
      simp [hi, hne1, hne2]
  map_add' x y := funext fun i ↦ by
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases mem_fourHalfSubgroup_iff.mp x.2 i with hxi | hxi <;>
      rcases mem_fourHalfSubgroup_iff.mp y.2 i with hyi | hyi
    · simp [hxi, hyi]
    · simp [hxi, hyi, h20]
    · simp [hxi, hyi, h20]
    · simp [hxi, hyi, h20, h22, h11]

@[simp, grind =]
theorem fourHalfEquiv_apply (n : ℕ) (x : ↥(fourHalfSubgroup n)) (i : Fin n) :
    fourHalfEquiv n x i = if x.1 i = 0 then 0 else 1 :=
  rfl

@[simp, grind =]
theorem fourHalfEquiv_symm_apply (n : ℕ) (u : Fin n → ZMod 2) (i : Fin n) :
    ((fourHalfEquiv n).symm u : Fin n → ZMod 4) i = if u i = 0 then 0 else 2 :=
  rfl

/-- Cardinality of the subgroup `fourHalfSubgroup n` is `2 ^ n`. -/
theorem card_fourHalfSubgroup (n : ℕ) : Nat.card (fourHalfSubgroup n) = 2 ^ n := by
  rw [Nat.card_congr (fourHalfEquiv n).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card]

/-- Canonical `{0, 1}^n` coset representatives of `fourHalfSubgroup n` in `Fin n → ZMod 4`. -/
def fourHalfCosetReps (n : ℕ) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter fun t ↦ ∀ i : Fin n, t i = 0 ∨ t i = 1

theorem fourHalfCosetReps_def (n : ℕ) :
    fourHalfCosetReps n = Finset.univ.filter fun t ↦ ∀ i : Fin n, t i = 0 ∨ t i = 1 :=
  rfl

@[simp, grind =]
theorem mem_fourHalfCosetReps_iff {n : ℕ} {t : Fin n → ZMod 4} :
    t ∈ fourHalfCosetReps n ↔ ∀ i : Fin n, t i = 0 ∨ t i = 1 := by
  simp [fourHalfCosetReps_def]

/-- There are `2 ^ n` canonical coset representatives in `fourHalfCosetReps n`. -/
theorem card_fourHalfCosetReps (n : ℕ) : (fourHalfCosetReps n).card = 2 ^ n := by
  have heq : fourHalfCosetReps n =
      Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset (ZMod 4)) := by
    ext t
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  have h01 : ({0, 1} : Finset (ZMod 4)).card = 2 := by decide
  simp [h01]

/-- Multiplication by `2` is injective on `fourHalfCosetReps n`. -/
theorem eq_of_two_nsmul_eq_of_mem_fourHalfCosetReps {n : ℕ} {t₁ t₂ : Fin n → ZMod 4}
    (ht₁ : t₁ ∈ fourHalfCosetReps n) (ht₂ : t₂ ∈ fourHalfCosetReps n)
    (heq : 2 • t₁ = 2 • t₂) : t₁ = t₂ := by
  ext i
  have h1 := mem_fourHalfCosetReps_iff.mp ht₁ i
  have h2 := mem_fourHalfCosetReps_iff.mp ht₂ i
  have hi := congrFun heq i
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h1.trans h2.symm
  · exfalso; rw [Pi.smul_apply, Pi.smul_apply, h1, h2] at hi; exact absurd hi (by decide)
  · exfalso; rw [Pi.smul_apply, Pi.smul_apply, h1, h2] at hi; exact absurd hi (by decide)
  · exact h1.trans h2.symm

/-- Every vector `v : Fin n → ZMod 4` decomposes uniquely as `f + t` with
`f ∈ fourHalfSubgroup n` and `t ∈ fourHalfCosetReps n`. -/
theorem existsUnique_add_mem_fourHalfSubgroup_fourHalfCosetReps {n : ℕ}
    (v : Fin n → ZMod 4) :
    ∃! p : (Fin n → ZMod 4) × (Fin n → ZMod 4),
      p.1 ∈ fourHalfSubgroup n ∧ p.2 ∈ fourHalfCosetReps n ∧ p.1 + p.2 = v := by
  let t : Fin n → ZMod 4 := fun i ↦ if v i = 0 ∨ v i = 2 then 0 else 1
  let f : Fin n → ZMod 4 := v - t
  have hf_mem : f ∈ fourHalfSubgroup n := by
    refine mem_fourHalfSubgroup_iff.mpr fun i ↦ ?_
    dsimp [f, t]
    rcases zmod4_cases (v i) with hvi | hvi | hvi | hvi <;> rw [hvi] <;> decide
  have ht_mem : t ∈ fourHalfCosetReps n :=
    mem_fourHalfCosetReps_iff.mpr fun i ↦ by dsimp [t]; split_ifs <;> simp
  refine ⟨⟨f, t⟩, ⟨hf_mem, ht_mem, sub_add_cancel v t⟩, ?_⟩
  rintro ⟨f', t'⟩ ⟨hf', ht', hsum⟩
  have h2 : 2 • t' = 2 • t := by
    have hsub : 2 • (f' + t') = 2 • (f + t) := by
      rw [hsum]
      dsimp [f]
      rw [sub_add_cancel]
    rw [nsmul_add, nsmul_add, two_nsmul_eq_zero_of_mem_fourHalfSubgroup hf',
      two_nsmul_eq_zero_of_mem_fourHalfSubgroup hf_mem, zero_add, zero_add] at hsub
    exact hsub
  have hteq : t' = t := eq_of_two_nsmul_eq_of_mem_fourHalfCosetReps ht' ht_mem h2
  have hfeq : f' = f := by
    have hft := hsum.trans (sub_add_cancel v t).symm
    rw [hteq] at hft
    exact add_right_cancel hft
  exact Prod.ext hfeq hteq

/-- The map `t ↦ fourHalfEquiv n ⟨2 • t, two_nsmul_mem_fourHalfSubgroup t⟩` is a bijection
from `fourHalfCosetReps n` onto `Finset.univ : Finset (Fin n → ZMod 2)`. -/
theorem image_fourHalfEquiv_two_nsmul_fourHalfCosetReps (n : ℕ) :
    (fourHalfCosetReps n).image
        (fun t ↦ fourHalfEquiv n ⟨2 • t, two_nsmul_mem_fourHalfSubgroup t⟩) =
      Finset.univ := by
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, iff_true]
  refine ⟨fun i ↦ if u i = 0 then (0 : ZMod 4) else 1,
    mem_fourHalfCosetReps_iff.mpr fun i ↦ by split_ifs <;> simp, ?_⟩
  ext i
  rw [fourHalfEquiv_apply]
  rcases zmod2_eq_zero_or_one (u i) with h | h
  · simp [h]
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    have h2 : (2 : ZMod 4) ≠ 0 := by decide
    simp [h, hne, h2]

/-- Injectivity of `t ↦ fourHalfEquiv n ⟨2 • t, ...⟩` on `fourHalfCosetReps n`. -/
theorem fourHalfEquiv_two_nsmul_injOn_fourHalfCosetReps (n : ℕ) :
    Set.InjOn
      (fun t : Fin n → ZMod 4 ↦ fourHalfEquiv n ⟨2 • t, two_nsmul_mem_fourHalfSubgroup t⟩)
      (fourHalfCosetReps n) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h2 : (⟨2 • t₁, two_nsmul_mem_fourHalfSubgroup t₁⟩ : ↥(fourHalfSubgroup n)) =
      ⟨2 • t₂, two_nsmul_mem_fourHalfSubgroup t₂⟩ :=
    (fourHalfEquiv n).injective heq
  exact eq_of_two_nsmul_eq_of_mem_fourHalfCosetReps ht₁ ht₂ (congrArg Subtype.val h2)

end ZMod

/-! ### 2. Fibers, Double Image, and Restricted Sumset Disjointness -/

namespace Finset

private lemma zmod4_cases' (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
  ZMod.zmod4_cases a

/-- The `Fin n → ZMod 2` fiber of `S ⊆ Fin n → ZMod 4` along the coset shift `t`. -/
def zmodFourFiber {n : ℕ} (S : Finset (Fin n → ZMod 4)) (t : Fin n → ZMod 4) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun u : Fin n → ZMod 2 ↦
    ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) + t ∈ S

theorem zmodFourFiber_def {n : ℕ} (S : Finset (Fin n → ZMod 4)) (t : Fin n → ZMod 4) :
    S.zmodFourFiber t =
      Finset.univ.filter fun u : Fin n → ZMod 2 ↦
        ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) + t ∈ S :=
  rfl

@[simp, grind =]
theorem mem_zmodFourFiber_iff {n : ℕ} {S : Finset (Fin n → ZMod 4)}
    {t : Fin n → ZMod 4} {u : Fin n → ZMod 2} :
    u ∈ S.zmodFourFiber t ↔ ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) + t ∈ S := by
  simp [zmodFourFiber_def]

/-- The image `ρ(2 • S) ⊆ Fin n → ZMod 2` under `ZMod.fourHalfEquiv`. -/
def zmodFourDoubleImage {n : ℕ} (S : Finset (Fin n → ZMod 4)) :
    Finset (Fin n → ZMod 2) :=
  S.image fun s ↦ ZMod.fourHalfEquiv n ⟨2 • s, ZMod.two_nsmul_mem_fourHalfSubgroup s⟩

theorem zmodFourDoubleImage_def {n : ℕ} (S : Finset (Fin n → ZMod 4)) :
    S.zmodFourDoubleImage =
      S.image fun s ↦ ZMod.fourHalfEquiv n ⟨2 • s, ZMod.two_nsmul_mem_fourHalfSubgroup s⟩ :=
  rfl

@[simp, grind =]
theorem mem_zmodFourDoubleImage_iff {n : ℕ} {S : Finset (Fin n → ZMod 4)}
    {y : Fin n → ZMod 2} :
    y ∈ S.zmodFourDoubleImage ↔
      ∃ s ∈ S, ZMod.fourHalfEquiv n ⟨2 • s, ZMod.two_nsmul_mem_fourHalfSubgroup s⟩ = y := by
  simp [zmodFourDoubleImage_def]

/-- Partition identity: `#S` equals the sum of `#(S.zmodFourFiber t)` over canonical coset
representatives `t ∈ ZMod.fourHalfCosetReps n`. -/
theorem card_eq_sum_card_zmodFourFiber {n : ℕ} (S : Finset (Fin n → ZMod 4)) :
    S.card = ∑ t ∈ ZMod.fourHalfCosetReps n, (S.zmodFourFiber t).card := by
  let proj : (Fin n → ZMod 4) → Fin n → ZMod 4 :=
    fun v i ↦ if v i = 0 ∨ v i = 2 then 0 else 1
  have hmaps : ∀ v ∈ S, proj v ∈ ZMod.fourHalfCosetReps n := fun v _ ↦
    ZMod.mem_fourHalfCosetReps_iff.mpr fun i ↦ by dsimp [proj]; split_ifs <;> simp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  symm
  refine Finset.card_bij
    (fun u _ ↦ ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) + t) ?_ ?_ ?_
  · intro u hu
    rw [mem_zmodFourFiber_iff] at hu
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    ext i
    change (if ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) i + t i = 0 ∨
        ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) i + t i = 2 then 0 else 1) = t i
    have hti := ZMod.mem_fourHalfCosetReps_iff.mp ht i
    have hui := ZMod.mem_fourHalfSubgroup_iff.mp ((ZMod.fourHalfEquiv n).symm u).2 i
    rcases hui with hui | hui <;> rcases hti with hti | hti <;>
      rw [hui, hti] <;> decide
  · intro u₁ _ u₂ _ heq
    have hf : ((ZMod.fourHalfEquiv n).symm u₁ : Fin n → ZMod 4) =
        ((ZMod.fourHalfEquiv n).symm u₂ : Fin n → ZMod 4) := add_right_cancel heq
    exact (ZMod.fourHalfEquiv n).symm.injective (Subtype.ext hf)
  · intro v hv
    obtain ⟨hvS, hvt⟩ := Finset.mem_filter.mp hv
    have hdiff : v - t ∈ ZMod.fourHalfSubgroup n := by
      refine ZMod.mem_fourHalfSubgroup_iff.mpr fun i ↦ ?_
      have hi := congrFun hvt i
      dsimp [proj] at hi
      rw [Pi.sub_apply, ← hi]
      rcases zmod4_cases' (v i) with hvi | hvi | hvi | hvi <;> rw [hvi] <;> decide
    refine ⟨ZMod.fourHalfEquiv n ⟨v - t, hdiff⟩, ?_, ?_⟩
    · rw [mem_zmodFourFiber_iff]
      simpa [sub_add_cancel] using hvS
    · simp [sub_add_cancel]

/-- **Restricted sumset disjointness**: if `S ⊆ Fin n → ZMod 4` has no nontrivial three-term
arithmetic progression with distinct endpoints (`a ≠ c → a + c ≠ 2 • b`), then for every
`t : Fin n → ZMod 4` and distinct `u₁, u₂ ∈ S.zmodFourFiber t`,
`u₁ + u₂ + ρ(2 • t) ∉ S.zmodFourDoubleImage`. -/
theorem add_add_two_nsmul_notMem_zmodFourDoubleImage_of_distinctThreeAPFree {n : ℕ}
    {S : Finset (Fin n → ZMod 4)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b)
    {t : Fin n → ZMod 4} {u₁ u₂ : Fin n → ZMod 2}
    (hu₁ : u₁ ∈ S.zmodFourFiber t) (hu₂ : u₂ ∈ S.zmodFourFiber t) (hne : u₁ ≠ u₂) :
    u₁ + u₂ + ZMod.fourHalfEquiv n ⟨2 • t, ZMod.two_nsmul_mem_fourHalfSubgroup t⟩ ∉
      S.zmodFourDoubleImage := by
  intro hmem
  rw [mem_zmodFourDoubleImage_iff] at hmem
  rcases hmem with ⟨b, hbS, hbeq⟩
  let f₁ : ↥(ZMod.fourHalfSubgroup n) := (ZMod.fourHalfEquiv n).symm u₁
  let f₂ : ↥(ZMod.fourHalfSubgroup n) := (ZMod.fourHalfEquiv n).symm u₂
  have hsum_eq :
      ZMod.fourHalfEquiv n ⟨2 • b, ZMod.two_nsmul_mem_fourHalfSubgroup b⟩ =
        ZMod.fourHalfEquiv n (f₁ + f₂ + ⟨2 • t, ZMod.two_nsmul_mem_fourHalfSubgroup t⟩) := by
    rw [map_add, map_add, hbeq]
    simp [f₁, f₂]
  have hval : 2 • b = (f₁ : Fin n → ZMod 4) + (f₂ : Fin n → ZMod 4) + 2 • t := by
    have hinj := congrArg Subtype.val ((ZMod.fourHalfEquiv n).injective hsum_eq)
    simpa [AddSubgroup.coe_add] using hinj
  have haS : (f₁ : Fin n → ZMod 4) + t ∈ S := mem_zmodFourFiber_iff.mp hu₁
  have hcS : (f₂ : Fin n → ZMod 4) + t ∈ S := mem_zmodFourFiber_iff.mp hu₂
  have hne_ac : (f₁ : Fin n → ZMod 4) + t ≠ (f₂ : Fin n → ZMod 4) + t := by
    intro heq
    apply hne
    have hf : f₁ = f₂ := Subtype.ext (add_right_cancel heq)
    simpa [f₁, f₂] using congrArg (ZMod.fourHalfEquiv n) hf
  have hprog : ((f₁ : Fin n → ZMod 4) + t) + ((f₂ : Fin n → ZMod 4) + t) = 2 • b := by
    rw [hval, two_nsmul]
    abel
  exact hS _ haS b hbS _ hcS hne_ac hprog

/-- Corollary of restricted sumset disjointness under `ThreeAPFree`. -/
theorem add_add_two_nsmul_notMem_zmodFourDoubleImage_of_threeAPFree {n : ℕ}
    {S : Finset (Fin n → ZMod 4)} (hS : ThreeAPFree (S : Set (Fin n → ZMod 4)))
    {t : Fin n → ZMod 4} {u₁ u₂ : Fin n → ZMod 2}
    (hu₁ : u₁ ∈ S.zmodFourFiber t) (hu₂ : u₂ ∈ S.zmodFourFiber t) (hne : u₁ ≠ u₂) :
    u₁ + u₂ + ZMod.fourHalfEquiv n ⟨2 • t, ZMod.two_nsmul_mem_fourHalfSubgroup t⟩ ∉
      S.zmodFourDoubleImage := by
  refine add_add_two_nsmul_notMem_zmodFourDoubleImage_of_distinctThreeAPFree
    (fun a ha b hb c hc hne_ac hprog ↦ hne_ac ?_) hu₁ hu₂ hne
  have hprog' : a + c = b + b := by rw [← two_nsmul]; exact hprog
  have hab : a = b := hS ha hb hc hprog'
  have hbc : b = c := hS.eq_right ha hb hc hprog'
  exact hab.trans hbc

end Finset

/-! ### 3. Vanishing Multilinear Polynomials over `ZMod 2` -/

namespace MvPolynomial

/-- Any multilinear polynomial in `MvPolynomial (Fin n) (ZMod 2)` that vanishes at every point
of `Fin n → ZMod 2` is identically zero. -/
theorem eq_zero_of_forall_eval_zero_zmod2 {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (hml : ∀ i : Fin n, f.degreeOf i ≤ 1)
    (heval : ∀ x : Fin n → ZMod 2, eval x f = 0) : f = 0 := by
  classical
  by_contra hf0
  have hsupp_ne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact hf0 (support_eq_empty.mp hempty)
  obtain ⟨m₀, hm₀_supp, hm₀_min⟩ :=
    Finset.exists_min_image f.support (fun m : Fin n →₀ ℕ ↦ m.support.card) hsupp_ne
  have hsupp_ml := (forall_degreeOf_le_one_iff_support_le_one f).mp hml
  let x : Fin n → ZMod 2 := fun i ↦ if i ∈ m₀.support then 1 else 0
  have hev_x : eval x f = f.coeff m₀ := by
    calc eval x f
        = ∑ m ∈ f.support, f.coeff m * ∏ i ∈ m.support, x i ^ m i := eval_eq x f
      _ = f.coeff m₀ * ∏ i ∈ m₀.support, x i ^ m₀ i := by
          refine Finset.sum_eq_single m₀ (fun m hm hne ↦ ?_) (fun hc ↦ absurd hm₀_supp hc)
          have hnot_sub : ¬ (m.support ⊆ m₀.support) := by
            intro hsub
            have hle_card : m.support.card ≤ m₀.support.card := Finset.card_le_card hsub
            have heq_supp : m.support = m₀.support :=
              Finset.eq_of_subset_of_card_le hsub (le_antisymm hle_card (hm₀_min m hm)).ge
            apply hne
            ext i
            by_cases hi : i ∈ m.support
            · have hi0 : i ∈ m₀.support := heq_supp ▸ hi
              have hm1 : m i = 1 := by
                have := hsupp_ml m hm i
                have hne0 := Finsupp.mem_support_iff.mp hi
                omega
              have hm01 : m₀ i = 1 := by
                have := hsupp_ml m₀ hm₀_supp i
                have hne0 := Finsupp.mem_support_iff.mp hi0
                omega
              exact hm1.trans hm01.symm
            · have hi0 : i ∉ m₀.support := heq_supp ▸ hi
              rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi0]
          obtain ⟨i, him, him0⟩ := Finset.not_subset.mp hnot_sub
          have hm1 : m i = 1 := by
            have := hsupp_ml m hm i
            have hne0 := Finsupp.mem_support_iff.mp him
            omega
          have hxi : x i = 0 := by
            dsimp [x]
            simp only [him0, ↓reduceIte]
          have hprod0 : (∏ j ∈ m.support, x j ^ m j) = 0 :=
            Finset.prod_eq_zero him (by rw [hxi, hm1, pow_one])
          rw [hprod0, mul_zero]
      _ = f.coeff m₀ := by
          have hprod1 : (∏ j ∈ m₀.support, x j ^ m₀ j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have hxj : x j = 1 := by
                dsimp [x]
                simp only [hj, ↓reduceIte]
              rw [hxj, one_pow]
          rw [hprod1, mul_one]
  have hc0 : f.coeff m₀ = 0 := hev_x.symm.trans (heval x)
  exact (mem_support_iff.mp hm₀_supp) hc0

private lemma finset_sum_single_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ s, Finsupp.single j 1) i = if i ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hia : a = i <;> by_cases his : i ∈ s
    · subst hia; exact absurd his ha
    · simp [hia, his, Finset.mem_insert]
    · simp [hia, his, Finset.mem_insert, Ne.symm hia]
    · simp [hia, his, Finset.mem_insert, Ne.symm hia]

private lemma prod_X_finset_eq_monomial {n : ℕ} (s : Finset (Fin n)) :
    (∏ j ∈ s, (X j : MvPolynomial (Fin n) (ZMod 2))) =
      monomial (∑ j ∈ s, Finsupp.single j 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih,
      show (X a : MvPolynomial (Fin n) (ZMod 2)) = monomial (Finsupp.single a 1) 1 from rfl,
      monomial_mul_monomial, mul_one, Finset.sum_insert ha, add_comm]

/-- **Dimension counting over `ZMod 2`**: if `E : Finset (Fin n → ZMod 2)` satisfies
`E.card < ∑ i ∈ Finset.range (d + 1), n.choose i`, there exists a multilinear polynomial
`f : MvPolynomial (Fin n) (ZMod 2)` of total degree at most `d` vanishing on `E` and nonzero
at some point outside `E`. -/
theorem exists_nonzero_multilinear_vanishing_on {n d : ℕ} (E : Finset (Fin n → ZMod 2))
    (hcard : E.card < ∑ i ∈ Finset.range (d + 1), n.choose i) :
    ∃ f : MvPolynomial (Fin n) (ZMod 2),
      (∀ i : Fin n, f.degreeOf i ≤ 1) ∧ f.totalDegree ≤ d ∧
      (∀ x ∈ E, eval x f = 0) ∧ (∃ x ∉ E, eval x f ≠ 0) := by
  classical
  have hprime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  let Low : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) ↦ I.card ≤ d
  have hLow_card : Low.card = ∑ i ∈ Finset.range (d + 1), n.choose i := by
    have hbi : Low = (Finset.range (d + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
      ext I
      simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨I.card, h, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I hIi hIj
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hIi hIj
      exact hij (hIi.symm.trans hIj)
  let Φ : (↥Low → ZMod 2) →ₗ[ZMod 2] (↥E → ZMod 2) :=
    { toFun := fun c x ↦ ∑ I : ↥Low, c I * ∏ j ∈ I.1, x.1 j
      map_add' := fun c₁ c₂ ↦ funext fun x ↦ by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c ↦ funext fun x ↦ by
        simp [mul_assoc, ← Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank (ZMod 2) (↥Low → ZMod 2) = Low.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hcod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ E.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card (ZMod 2)).trans (Fintype.card_coe E)
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let f : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ I : ↥Low, C (c I) * ∏ j ∈ I.1, X j
  have hf_ml : ∀ i : Fin n, f.degreeOf i ≤ 1 := fun i ↦ by
    refine (degreeOf_sum_le i Finset.univ _).trans (Finset.sup_le fun I _ ↦ ?_)
    refine (degreeOf_mul_le i _ _).trans ?_
    simpa [degreeOf_C] using degreeOf_prod_X_finset_le_one I.1 i
  have hf_deg : f.totalDegree ≤ d := by
    refine totalDegree_finsetSum_le fun I _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    have hC : (C (c I) : MvPolynomial (Fin n) (ZMod 2)).totalDegree = 0 := totalDegree_C _
    have hP : (∏ j ∈ I.1, (X j : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ I.1.card := by
      refine (totalDegree_finsetProd I.1 _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ (totalDegree_X j).le).trans_eq ?_
      simp
    have hI : I.1.card ≤ d := (Finset.mem_filter.mp I.2).2
    omega
  have hf_eval_E : ∀ x ∈ E, eval x f = 0 := fun x hx ↦ by
    have h0 := congrFun hc_ker ⟨x, hx⟩
    simpa [f, Φ, map_sum, map_mul, map_prod, eval_C, eval_X] using h0
  have hf_ne : f ≠ 0 := by
    obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ↥Low, c I₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    let ind : Finset (Fin n) → (Fin n →₀ ℕ) := fun s ↦ ∑ j ∈ s, Finsupp.single j 1
    have hind_inj : Function.Injective ind := by
      intro s₁ s₂ heq
      ext j
      have hj := congrFun (congrArg DFunLike.coe heq) j
      rw [finset_sum_single_apply s₁ j, finset_sum_single_apply s₂ j] at hj
      by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · simp only [h1, h2, ↓reduceIte] at hj; exact absurd hj (by decide)
      · simp only [h1, h2, ↓reduceIte] at hj; exact absurd hj (by decide)
      · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
    have hcoeff : f.coeff (ind I₀.1) = c I₀ := by
      simp only [f, coeff_sum, prod_X_finset_eq_monomial]
      have hterm : ∀ I : ↥Low,
          (C (c I) * monomial (∑ j ∈ I.1, Finsupp.single j 1) 1).coeff (ind I₀.1) =
            if I = I₀ then c I else 0 := fun I ↦ by
        rw [C_mul_monomial, mul_one, coeff_monomial]
        by_cases hI : I = I₀
        · subst hI
          change (if ind I.1 = ind I.1 then c I else 0) = if I = I then c I else 0
          simp
        · have hne : (∑ j ∈ I.1, Finsupp.single j 1) ≠ ind I₀.1 :=
            fun heq ↦ hI (Subtype.ext (hind_inj heq))
          simp [hI, hne]
      simp_rw [hterm]
      simp
    intro hf0
    have h0 := congrArg (fun p : MvPolynomial (Fin n) (ZMod 2) ↦ p.coeff (ind I₀.1)) hf0
    have hz : (0 : MvPolynomial (Fin n) (ZMod 2)).coeff (ind I₀.1) = 0 := by simp
    rw [hcoeff, hz] at h0
    exact hI₀ h0
  have hnot_all : ¬ ∀ x : Fin n → ZMod 2, eval x f = 0 :=
    fun hall ↦ hf_ne (eq_zero_of_forall_eval_zero_zmod2 f hf_ml hall)
  push Not at hnot_all
  obtain ⟨x₀, hx₀⟩ := hnot_all
  exact ⟨f, hf_ml, hf_deg, hf_eval_E, x₀, fun hx₀E ↦ hx₀ (hf_eval_E x₀ hx₀E), hx₀⟩

end MvPolynomial

/-! ### 4. Tail Bound, Abel Summation, Chernoff Bound, and Sanders' Corollary -/

namespace Finset

private lemma two_pow_le_two_mul_sum_range_choose {n k : ℕ} (hnk : n < 2 * k) :
    2 ^ n ≤ 2 * ∑ i ∈ Finset.range k, n.choose i := by
  have hk_ge : n / 2 + 1 ≤ k := by omega
  have hmono : ∑ i ∈ Finset.range (n / 2 + 1), n.choose i ≤
      ∑ i ∈ Finset.range k, n.choose i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hk_ge)
  suffices h : 2 ^ n ≤ 2 * ∑ i ∈ Finset.range (n / 2 + 1), n.choose i from
    h.trans (Nat.mul_le_mul_left 2 hmono)
  have hsum : ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := Nat.sum_range_choose n
  have hico : ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose i ≤
      ∑ i ∈ Finset.range (n / 2 + 1), n.choose i := by
    have hbij : ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose i =
        ∑ r ∈ (Finset.Ico (n / 2 + 1) (n + 1)).image (fun i ↦ n - i), n.choose r := by
      have hsym : ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose i =
          ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose (n - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact (Nat.choose_symm (by omega)).symm
      rw [hsym]
      exact (Finset.sum_image (f := fun i ↦ n.choose i) fun a ha b hb heq ↦ by
        rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
        omega).symm
    rw [hbij]
    refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  calc 2 ^ n = ∑ i ∈ Finset.range (n + 1), n.choose i := hsum.symm
    _ = (∑ i ∈ Finset.range (n / 2 + 1), n.choose i) +
          ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose i :=
        (Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n + 1)).symm
    _ ≤ (∑ i ∈ Finset.range (n / 2 + 1), n.choose i) +
          ∑ i ∈ Finset.range (n / 2 + 1), n.choose i :=
        Nat.add_le_add_left hico _
    _ = 2 * ∑ i ∈ Finset.range (n / 2 + 1), n.choose i := (two_mul _).symm

private lemma sum_range_choose_add_tail {n k : ℕ} (hk : 2 * k ≤ n) :
    (∑ i ∈ Finset.range (2 * k), n.choose i) +
      (∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r) = 2 ^ n := by
  have h1 : ∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r =
      ∑ i ∈ Finset.Ico (2 * k) (n + 1), n.choose i := by
    refine Finset.sum_bij (fun r _ ↦ n - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Ico]
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      exact (Nat.choose_symm (by omega)).symm
  rw [h1, Finset.sum_range_add_sum_Ico _ (by omega : 2 * k ≤ n + 1), Nat.sum_range_choose]

private lemma degreeOf_prod_X_add_C_le_one {n : ℕ} (s : Finset (Fin n)) (x₀ : Fin n → ZMod 2)
    (i : Fin n) :
    (∏ j ∈ s, (MvPolynomial.X j + MvPolynomial.C (x₀ j))).degreeOf i ≤ 1 := by
  refine (MvPolynomial.degreeOf_prod_le i s _).trans ?_
  have hterm : ∀ j ∈ s,
      (MvPolynomial.X j + MvPolynomial.C (x₀ j) : MvPolynomial (Fin n) (ZMod 2)).degreeOf i ≤
        if j = i then 1 else 0 := fun j _ ↦ by
    refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, Nat.max_zero]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, MvPolynomial.degreeOf_X_of_ne (Ne.symm hji)]
  refine (Finset.sum_le_sum hterm).trans ?_
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun h ↦ absurd hi h)]
    simp
  · simp [hi]

private lemma exists_multilinear_translate {n d : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (hf_ml : ∀ i : Fin n, f.degreeOf i ≤ 1) (hf_deg : f.totalDegree ≤ d)
    (x₀ : Fin n → ZMod 2) :
    ∃ g : MvPolynomial (Fin n) (ZMod 2),
      (∀ i : Fin n, g.degreeOf i ≤ 1) ∧ g.totalDegree ≤ d ∧
      (∀ u : Fin n → ZMod 2, MvPolynomial.eval u g = MvPolynomial.eval (u + x₀) f) := by
  have hprime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  let g : MvPolynomial (Fin n) (ZMod 2) :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (x₀ i)) f
  have hsupp_ml := (MvPolynomial.forall_degreeOf_le_one_iff_support_le_one f).mp hf_ml
  have hf_expand : f =
      ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * ∏ j ∈ m.support, MvPolynomial.X j := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmon_eq : m = ∑ j ∈ m.support, Finsupp.single j 1 := by
      ext i
      rw [MvPolynomial.finset_sum_single_apply]
      by_cases him : i ∈ m.support
      · have hm1 : m i = 1 := by
          have := hsupp_ml m hm i
          have hne0 := Finsupp.mem_support_iff.mp him
          omega
        simp [him, hm1]
      · have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp him
        simp [him, hm0]
    have hmon1 : MvPolynomial.monomial m (1 : ZMod 2) =
        MvPolynomial.monomial (∑ j ∈ m.support, Finsupp.single j 1) 1 :=
      congrArg (fun k ↦ MvPolynomial.monomial k (1 : ZMod 2)) hmon_eq
    rw [← mul_one (f.coeff m), ← MvPolynomial.C_mul_monomial, hmon1,
      ← MvPolynomial.prod_X_finset_eq_monomial m.support, mul_one]
  have hg_expand : g =
      ∑ m ∈ f.support,
        MvPolynomial.C (f.coeff m) *
          ∏ j ∈ m.support, (MvPolynomial.X j + MvPolynomial.C (x₀ j)) := by
    dsimp [g]
    conv_lhs => rw [hf_expand]
    simp [map_sum, map_mul, map_prod]
  refine ⟨g, fun i ↦ ?_, ?_, fun u ↦ ?_⟩
  · rw [hg_expand]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    simpa [MvPolynomial.degreeOf_C] using degreeOf_prod_X_add_C_le_one m.support x₀ i
  · rw [hg_expand]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : (MvPolynomial.C (f.coeff m) : MvPolynomial (Fin n) (ZMod 2)).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hP :
        (∏ j ∈ m.support, (MvPolynomial.X j + MvPolynomial.C (x₀ j))).totalDegree ≤
          m.support.card := by
      refine (MvPolynomial.totalDegree_finsetProd m.support _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le (MvPolynomial.totalDegree_X j).le (by simp))).trans_eq ?_
      simp
    have hm_card : m.support.card ≤ d := by
      have hsum1 : m.support.card = m.sum fun _ e ↦ e := by
        rw [Finset.card_eq_sum_ones, Finsupp.sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := hsupp_ml m hm i
        have hne0 := Finsupp.mem_support_iff.mp hi
        omega
      exact hsum1 ▸ (MvPolynomial.le_totalDegree hm).trans hf_deg
    omega
  · dsimp [g]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hcomp : (MvPolynomial.eval u).comp
        (algebraMap (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) = RingHom.id (ZMod 2) := by
      ext x
      simp
    rw [hcomp]
    rfl

/-- **Tail bound on large coset fibers**: if `S : Finset (Fin n → ZMod 4)` avoids three-term
arithmetic progressions with distinct endpoints, then for every `k : ℕ`, the number of canonical
coset representatives `t ∈ ZMod.fourHalfCosetReps n` with
`#(S.zmodFourFiber t) > 2 * ∑ i ∈ Finset.range k, n.choose i` is at most
`∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r`. -/
theorem card_filter_zmodFourFiber_gt_le {n : ℕ} {S : Finset (Fin n → ZMod 4)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) (k : ℕ) :
    ((ZMod.fourHalfCosetReps n).filter
        fun t ↦ 2 * ∑ i ∈ Finset.range k, n.choose i < (S.zmodFourFiber t).card).card ≤
      ∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r := by
  classical
  let Tk : Finset (Fin n → ZMod 4) :=
    (ZMod.fourHalfCosetReps n).filter
      fun t ↦ 2 * ∑ i ∈ Finset.range k, n.choose i < (S.zmodFourFiber t).card
  change Tk.card ≤ ∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.sum_range_choose]
    exact (Finset.card_filter_le _ _).trans_eq (ZMod.card_fourHalfCosetReps n)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  by_cases h2kn : n < 2 * k
  · have hsub : n + 1 - 2 * k = 0 := by omega
    rw [hsub, Finset.sum_range_zero, Nat.le_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    push Not
    have hfib_le : (S.zmodFourFiber t).card ≤ 2 ^ n := by
      have := Finset.card_le_univ (S.zmodFourFiber t)
      simpa [Fintype.card_pi, ZMod.card] using this
    exact hfib_le.trans (two_pow_le_two_mul_sum_range_choose h2kn)
  have h2kn_le : 2 * k ≤ n := Nat.le_of_not_lt h2kn
  by_contra hgt
  push Not at hgt
  let d : ℕ := 2 * k - 1
  have hd_succ : d + 1 = 2 * k := by omega
  have hd_half : d / 2 + 1 = k := by omega
  let ρ : (Fin n → ZMod 4) → (Fin n → ZMod 2) :=
    fun t ↦ ZMod.fourHalfEquiv n ⟨2 • t, ZMod.two_nsmul_mem_fourHalfSubgroup t⟩
  let E : Finset (Fin n → ZMod 2) := Finset.univ \ Tk.image ρ
  have hρ_inj : Set.InjOn ρ Tk :=
    (ZMod.fourHalfEquiv_two_nsmul_injOn_fourHalfCosetReps n).mono (Finset.filter_subset _ _)
  have hE_card : E.card = 2 ^ n - Tk.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hρ_inj]
  have hTk_le : Tk.card ≤ 2 ^ n :=
    (Finset.card_filter_le _ _).trans_eq (ZMod.card_fourHalfCosetReps n)
  have hE_lt : E.card < ∑ i ∈ Finset.range (d + 1), n.choose i := by
    have hsum_eq := sum_range_choose_add_tail h2kn_le
    rw [hd_succ, hE_card]
    omega
  obtain ⟨f, hf_ml, hf_deg, hf_E, x₀, hx₀_notE, hx₀_ne⟩ :=
    MvPolynomial.exists_nonzero_multilinear_vanishing_on E hE_lt
  have hx₀_img : x₀ ∈ Tk.image ρ := by
    by_contra hnot
    exact hx₀_notE (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
  obtain ⟨t, ht_Tk, rfl⟩ := Finset.mem_image.mp hx₀_img
  have hprime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨g, hg_ml, hg_deg, hg_eval_eq⟩ := exists_multilinear_translate f hf_ml hf_deg (ρ t)
  have hg_card : 2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i < (S.zmodFourFiber t).card := by
    rw [hd_half]
    exact (Finset.mem_filter.mp ht_Tk).2
  have himg_sub : Tk.image ρ ⊆ S.zmodFourDoubleImage := by
    intro y hy
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hy
    have hpos : 0 < (S.zmodFourFiber t').card := by
      have hgt0 := (Finset.mem_filter.mp ht').2
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hsS : ((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) + t' ∈ S :=
      mem_zmodFourFiber_iff.mp hu
    refine mem_zmodFourDoubleImage_iff.mpr ⟨_, hsS, ?_⟩
    have h2s : 2 • (((ZMod.fourHalfEquiv n).symm u : Fin n → ZMod 4) + t') = 2 • t' := by
      rw [nsmul_add,
        ZMod.two_nsmul_eq_zero_of_mem_fourHalfSubgroup ((ZMod.fourHalfEquiv n).symm u).2,
        zero_add]
    exact congrArg (ZMod.fourHalfEquiv n) (Subtype.ext h2s)
  have hg_zero_diff : ∀ a ∈ S.zmodFourFiber t, ∀ b ∈ S.zmodFourFiber t,
      a ≠ b → MvPolynomial.eval (a - b) g = 0 := fun a ha b hb hab ↦ by
    rw [hg_eval_eq]
    have hsub_add : a - b = a + b := by
      ext i
      have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
        rcases c with ⟨k, hk⟩
        match k with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr rfl
      rcases hz2 (a i) with hai | hai <;> rcases hz2 (b i) with hbi | hbi <;>
        rw [Pi.sub_apply, Pi.add_apply, hai, hbi] <;> rfl
    rw [hsub_add]
    have hnotS' : a + b + ρ t ∉ S.zmodFourDoubleImage :=
      add_add_two_nsmul_notMem_zmodFourDoubleImage_of_distinctThreeAPFree hS ha hb hab
    have hinE : a + b + ρ t ∈ E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ hnotS' (himg_sub hm)⟩
    exact hf_E _ hinE
  have hg0 : MvPolynomial.eval 0 g = 0 :=
    MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one g hg_ml hg_deg
      (S.zmodFourFiber t) hg_card hg_zero_diff
  rw [hg_eval_eq, zero_add] at hg0
  exact hx₀_ne hg0

private lemma le_two_mul_sum_choose_filter {n m : ℕ} (hm : m ≤ 2 ^ n) :
    m ≤ 2 * ∑ k ∈ Finset.range (n + 1),
      n.choose k * (if 2 * ∑ i ∈ Finset.range k, n.choose i < m then 1 else 0) := by
  let a : ℕ → ℕ := fun k ↦ 2 * ∑ i ∈ Finset.range k, n.choose i
  have ha0 : a 0 = 0 := by simp [a]
  have ha_mono : Monotone a := fun i j hij ↦
    Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.range_mono hij))
  have ha_step : ∀ k : ℕ, a (k + 1) = a k + 2 * n.choose k := fun k ↦ by
    simp [a, Finset.sum_range_succ, mul_add]
  have hgen : ∀ N : ℕ, m ≤ a N →
      m ≤ ∑ k ∈ Finset.range N, (a (k + 1) - a k) * (if a k < m then 1 else 0) := by
    intro N
    induction N with
    | zero =>
      intro h0
      rw [ha0] at h0
      have : m = 0 := by omega
      subst this
      simp
    | succ N ih =>
      intro hN
      by_cases hmN : m ≤ a N
      · refine (ih hmN).trans ?_
        rw [Finset.sum_range_succ]
        exact Nat.le_add_right _ _
      · have hltN : a N < m := Nat.lt_of_not_le hmN
        have hsum_all :
            ∑ k ∈ Finset.range (N + 1), (a (k + 1) - a k) * (if a k < m then 1 else 0) =
              ∑ k ∈ Finset.range (N + 1), (a (k + 1) - a k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hlt : a k < m := (ha_mono hle).trans_lt hltN
          simp [hlt]
        have htelesc : ∀ M : ℕ, ∑ k ∈ Finset.range M, (a (k + 1) - a k) = a M := fun M ↦ by
          induction M with
          | zero => simp [ha0]
          | succ M ihM =>
            rw [Finset.sum_range_succ, ihM]
            have hle : a M ≤ a (M + 1) := ha_mono (Nat.le_succ M)
            omega
        rw [hsum_all, htelesc]
        exact hN
  have hm_a : m ≤ a (n + 1) := by
    dsimp [a]
    rw [Nat.sum_range_choose]
    omega
  have hfin := hgen (n + 1) hm_a
  have hrew : ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * (if a k < m then 1 else 0) =
      2 * ∑ k ∈ Finset.range (n + 1),
        n.choose k * (if 2 * ∑ i ∈ Finset.range k, n.choose i < m then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : a (k + 1) - a k = 2 * n.choose k := by rw [ha_step]; omega
    rw [this, mul_assoc]
  rwa [hrew] at hfin

/-- **Croot–Lev–Pach exponential upper bound** (under the weaker distinct-endpoint 3-AP-free
hypothesis `a ≠ c → a + c ≠ 2 • b`): `#S ≤ 2 * (297887 / 82500) ^ n`. -/
theorem card_le_two_mul_rat_pow_of_distinctThreeAPFree {n : ℕ}
    {S : Finset (Fin n → ZMod 4)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) :
    (S.card : ℝ) ≤ 2 * (297887 / 82500 : ℝ) ^ n := by
  have hfib_le : ∀ t ∈ ZMod.fourHalfCosetReps n, (S.zmodFourFiber t).card ≤ 2 ^ n := fun t _ ↦ by
    have := Finset.card_le_univ (S.zmodFourFiber t)
    simpa [Fintype.card_pi, ZMod.card] using this
  have hS_nat : S.card ≤ 2 * ∑ k ∈ Finset.range (n + 1),
      n.choose k * ∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r := by
    calc S.card
        = ∑ t ∈ ZMod.fourHalfCosetReps n, (S.zmodFourFiber t).card :=
          card_eq_sum_card_zmodFourFiber S
      _ ≤ ∑ t ∈ ZMod.fourHalfCosetReps n,
            2 * ∑ k ∈ Finset.range (n + 1), n.choose k *
              (if 2 * ∑ i ∈ Finset.range k, n.choose i < (S.zmodFourFiber t).card
               then 1 else 0) :=
          Finset.sum_le_sum fun t ht ↦ le_two_mul_sum_choose_filter (hfib_le t ht)
      _ = 2 * ∑ t ∈ ZMod.fourHalfCosetReps n, ∑ k ∈ Finset.range (n + 1), n.choose k *
            (if 2 * ∑ i ∈ Finset.range k, n.choose i < (S.zmodFourFiber t).card
             then 1 else 0) := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.range (n + 1), n.choose k *
            ((ZMod.fourHalfCosetReps n).filter
              fun t ↦ 2 * ∑ i ∈ Finset.range k, n.choose i < (S.zmodFourFiber t).card).card := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_filter, Finset.mul_sum (a := n.choose k)]
      _ ≤ 2 * ∑ k ∈ Finset.range (n + 1),
            n.choose k * ∑ r ∈ Finset.range (n + 1 - 2 * k), n.choose r :=
          Nat.mul_le_mul_left 2 <| Finset.sum_le_sum fun k _ ↦
            Nat.mul_le_mul_left _ (card_filter_zmodFourFiber_gt_le hS k)
  let q : ℚ := 33 / 50
  have hq_pos : (0 : ℚ) < q := by norm_num [q]
  have hq_le : q ≤ 1 := by norm_num [q]
  have hrat_sum :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * ∑ r ∈ Finset.range (n + 1 - 2 * k), (n.choose r : ℚ)) * q ^ n ≤
      ((1 + q ^ 2) * (1 + q)) ^ n := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℚ) * ∑ r ∈ Finset.range (n + 1 - 2 * k), (n.choose r : ℚ)) * q ^ n
        = ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1 - 2 * k),
            (n.choose k : ℚ) * (n.choose r : ℚ) * q ^ n := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1 - 2 * k),
            (n.choose k : ℚ) * (n.choose r : ℚ) * (q ^ (2 * k) * q ^ r) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r hr ↦ ?_
          have hkr : 2 * k + r ≤ n := by
            have hr' := Finset.mem_range.mp hr
            omega
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_pos.le hq_le hkr)
            (by positivity)
      _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ((n.choose k : ℚ) * (q ^ 2) ^ k) * ((n.choose r : ℚ) * q ^ r) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega : n + 1 - 2 * k ≤ n + 1))
            (fun _ _ _ ↦ by positivity)).trans' ?_
          refine Finset.sum_le_sum fun r _ ↦ le_of_eq ?_
          rw [pow_mul]
          ring
      _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (q ^ 2) ^ k) *
            (∑ r ∈ Finset.range (n + 1), (n.choose r : ℚ) * q ^ r) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = (1 + q ^ 2) ^ n * (1 + q) ^ n := by
          have hpow1 : (1 + q ^ 2) ^ n =
              ∑ k ∈ Finset.range (n + 1), (q ^ 2) ^ k * 1 ^ (n - k) * (n.choose k : ℚ) := by
            rw [add_comm 1 (q ^ 2)]
            exact add_pow (q ^ 2) 1 n
          have hpow2 : (1 + q) ^ n =
              ∑ r ∈ Finset.range (n + 1), q ^ r * 1 ^ (n - r) * (n.choose r : ℚ) := by
            rw [add_comm 1 q]
            exact add_pow q 1 n
          rw [hpow1, hpow2]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((1 + q ^ 2) * (1 + q)) ^ n := (mul_pow _ _ n).symm
  have hrat_bound :
      (S.card : ℚ) ≤ 2 * (297887 / 82500 : ℚ) ^ n := by
    have hS_rat : (S.card : ℚ) ≤
        2 * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * ∑ r ∈ Finset.range (n + 1 - 2 * k), (n.choose r : ℚ) := by
      exact_mod_cast hS_nat
    have hsum_le :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * ∑ r ∈ Finset.range (n + 1 - 2 * k), (n.choose r : ℚ)) ≤
        (297887 / 82500 : ℚ) ^ n := by
      have hdiv := (le_div_iff₀ (pow_pos hq_pos n)).mpr hrat_sum
      have hbase : (1 + q ^ 2) * (1 + q) / q = (297887 / 82500 : ℚ) := by
        norm_num [q]
      rwa [← div_pow, hbase] at hdiv
    linarith
  have hreal : ((S.card : ℚ) : ℝ) ≤ ((2 * (297887 / 82500 : ℚ) ^ n : ℚ) : ℝ) :=
    Rat.cast_le.mpr hrat_bound
  simpa using hreal

/-- **Croot–Lev–Pach exponential upper bound** for `ThreeAPFree` subsets of `Fin n → ZMod 4`. -/
theorem card_le_two_mul_rat_pow_of_threeAPFree_zmod_four {n : ℕ}
    {S : Finset (Fin n → ZMod 4)} (hS : ThreeAPFree (S : Set (Fin n → ZMod 4))) :
    (S.card : ℝ) ≤ 2 * (297887 / 82500 : ℝ) ^ n := by
  refine card_le_two_mul_rat_pow_of_distinctThreeAPFree fun a ha b hb c hc hne hprog ↦ hne ?_
  have hprog' : a + c = b + b := by rw [← two_nsmul]; exact hprog
  have hab : a = b := hS ha hb hc hprog'
  have hbc : b = c := hS.eq_right ha hb hc hprog'
  exact hab.trans hbc

/-- Exponential base bound and large-`n` strict bound `< 4 ^ (0.927 * n)` under the
distinct-endpoint `3`-AP-free hypothesis `a ≠ c → a + c ≠ 2 • b` in `Fin n → ZMod 4`:
`0.9261 < c < 0.9262` where `c = Real.log (297887 / 82500) / Real.log 4`,
`(S.card : ℝ) < (4 : ℝ) ^ (c * n + 1)` for all `n`, and `(S.card : ℝ) < (4 : ℝ) ^ (0.927 * n)`
for all sufficiently large `n`. -/
theorem exists_exp_lt_four_rpow_of_distinctThreeAPFree :
    let c : ℝ := Real.log (297887 / 82500) / Real.log 4
    0.9261 < c ∧ c < 0.9262 ∧
    (∀ (n : ℕ) (S : Finset (Fin n → ZMod 4)),
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) →
      (S.card : ℝ) < (4 : ℝ) ^ (c * (n : ℝ) + 1)) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → ZMod 4),
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) →
      (S.card : ℝ) < (4 : ℝ) ^ ((0.927 : ℝ) * (n : ℝ)) := by
  let c : ℝ := Real.log (297887 / 82500) / Real.log 4
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_gt : 2 * 0.6931471803 < Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have hlog4_lt : Real.log 4 < 2 * 0.6931471808 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  let x : ℝ := 32113 / 330000
  have hx_abs : |x| < 1 := by norm_num [x]
  have htail := Real.abs_log_sub_add_sum_range_le hx_abs 4
  have h1mx : (1 : ℝ) - x = 297887 / 330000 := by norm_num [x]
  have hlog_eq : Real.log (297887 / 82500) = Real.log 4 + Real.log (1 - x) := by
    rw [h1mx, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have hsum4 : ∑ i ∈ Finset.range 4, x ^ (i + 1) / (i + 1) =
      x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  have herr : |x| ^ (4 + 1) / (1 - |x|) ≤ (1 : ℝ) / 10 ^ 5 := by norm_num [x]
  have hlog1mx_lo : -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) - 1 / 10 ^ 5 ≤ Real.log (1 - x) := by
    have h1 := (abs_le.mp (htail.trans herr)).1
    rw [hsum4] at h1
    linarith
  have hlog1mx_hi : Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) + 1 / 10 ^ 5 := by
    have h2 := (abs_le.mp (htail.trans herr)).2
    rw [hsum4] at h2
    linarith
  have hc_lo : 0.9261 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hlog4_pos, hlog_eq]
    have hnum_lo : -(0.10239 : ℝ) ≤ Real.log (1 - x) := by
      refine le_trans ?_ hlog1mx_lo
      norm_num [x]
    linarith [hlog4_gt]
  have hc_hi : c < 0.9262 := by
    dsimp [c]
    rw [div_lt_iff₀ hlog4_pos, hlog_eq]
    have hnum_hi : Real.log (1 - x) ≤ -(0.10236 : ℝ) := by
      refine le_trans hlog1mx_hi ?_
      norm_num [x]
    linarith [hlog4_lt]
  have h_all : ∀ (n : ℕ) (S : Finset (Fin n → ZMod 4)),
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) →
      (S.card : ℝ) < (4 : ℝ) ^ (c * (n : ℝ) + 1) := by
    intro n S hS
    have hbase : (4 : ℝ) ^ c = 297887 / 82500 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hmul : Real.log 4 * c = Real.log (297887 / 82500) := by
        dsimp [c]
        exact mul_div_cancel₀ _ hlog4_pos.ne'
      rw [hmul, Real.exp_log (by norm_num)]
    have hpow : (297887 / 82500 : ℝ) ^ n = (4 : ℝ) ^ (c * (n : ℝ)) := by
      rw [← hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hcard_le := card_le_two_mul_rat_pow_of_distinctThreeAPFree hS
    have hpos_pow : 0 < (4 : ℝ) ^ (c * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h4_eq : (4 : ℝ) ^ (c * (n : ℝ) + 1) = 4 * (4 : ℝ) ^ (c * (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    rw [hpow] at hcard_le
    linarith
  refine ⟨hc_lo, hc_hi, h_all, 1251, fun n hn S hS ↦ ?_⟩
  refine (h_all n S hS).trans ?_
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) ?_
  have hn_real : (1251 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Specialization of `Finset.exists_exp_lt_four_rpow_of_distinctThreeAPFree` to `ThreeAPFree`
subsets of `Fin n → ZMod 4`. -/
theorem exists_exp_lt_four_rpow_of_threeAPFree_zmod_four :
    let c : ℝ := Real.log (297887 / 82500) / Real.log 4
    0.9261 < c ∧ c < 0.9262 ∧
    (∀ (n : ℕ) (S : Finset (Fin n → ZMod 4)),
      ThreeAPFree (S : Set (Fin n → ZMod 4)) →
      (S.card : ℝ) < (4 : ℝ) ^ (c * (n : ℝ) + 1)) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → ZMod 4),
      ThreeAPFree (S : Set (Fin n → ZMod 4)) →
      (S.card : ℝ) < (4 : ℝ) ^ ((0.927 : ℝ) * (n : ℝ)) := by
  obtain ⟨hc_lo, hc_hi, h_all, n₀, hn₀⟩ := exists_exp_lt_four_rpow_of_distinctThreeAPFree
  have to_dist : ∀ {n : ℕ} {S : Finset (Fin n → ZMod 4)},
      ThreeAPFree (S : Set (Fin n → ZMod 4)) →
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b := by
    intro n S hS a ha b hb c hc hne hprog
    apply hne
    have hprog' : a + c = b + b := by rw [← two_nsmul]; exact hprog
    exact (hS ha hb hc hprog').trans (hS.eq_right ha hb hc hprog')
  exact ⟨hc_lo, hc_hi, fun n S hS ↦ h_all n S (to_dist hS),
    n₀, fun n hn S hS ↦ hn₀ n hn S (to_dist hS)⟩

end Finset

namespace ZMod

/-- Maximum cardinality of a subset `S ⊆ Fin n → ZMod 4` containing no three-term arithmetic
progression with distinct endpoints (`a ≠ c → a + c ≠ 2 • b`). -/
def maxDistinctThreeAPFreeZModFour (n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m ↦ ∃ S : Finset (Fin n → ZMod 4), S.card = m ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b)
    (4 ^ n)

/-- Definitional unfolding of `ZMod.maxDistinctThreeAPFreeZModFour`. -/
theorem maxDistinctThreeAPFreeZModFour_def (n : ℕ) :
    maxDistinctThreeAPFreeZModFour n =
      Nat.findGreatest
        (fun m ↦ ∃ S : Finset (Fin n → ZMod 4), S.card = m ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b)
        (4 ^ n) :=
  rfl

/-- `ZMod.maxDistinctThreeAPFreeZModFour n` is at most `4 ^ n`. -/
theorem maxDistinctThreeAPFreeZModFour_le (n : ℕ) : maxDistinctThreeAPFreeZModFour n ≤ 4 ^ n :=
  Nat.findGreatest_le
    (P := fun m ↦ ∃ S : Finset (Fin n → ZMod 4), S.card = m ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b)
    (4 ^ n)

/-- Witness subset attaining `ZMod.maxDistinctThreeAPFreeZModFour n`. -/
theorem maxDistinctThreeAPFreeZModFour_spec (n : ℕ) :
    ∃ S : Finset (Fin n → ZMod 4), S.card = maxDistinctThreeAPFreeZModFour n ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b :=
  Nat.findGreatest_spec
    (P := fun m ↦ ∃ S : Finset (Fin n → ZMod 4), S.card = m ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b)
    (Nat.zero_le _) ⟨∅, Finset.card_empty, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Any distinct-endpoint `3`-AP-free subset `S ⊆ Fin n → ZMod 4` satisfies
`S.card ≤ ZMod.maxDistinctThreeAPFreeZModFour n`. -/
theorem card_le_maxDistinctThreeAPFreeZModFour {n : ℕ} {S : Finset (Fin n → ZMod 4)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) :
    S.card ≤ maxDistinctThreeAPFreeZModFour n := by
  have hle : S.card ≤ 4 ^ n := by
    simpa [Fintype.card_pi, ZMod.card] using Finset.card_le_univ S
  exact Nat.le_findGreatest
    (P := fun m ↦ ∃ S : Finset (Fin n → ZMod 4), S.card = m ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b)
    hle ⟨S, rfl, hS⟩

/-- Every `ThreeAPFree` subset satisfies the distinct-endpoint condition, so
`addRothNumber Finset.univ ≤ maxDistinctThreeAPFreeZModFour n`. -/
theorem addRothNumber_le_maxDistinctThreeAPFreeZModFour (n : ℕ) :
    addRothNumber (Finset.univ : Finset (Fin n → ZMod 4)) ≤ maxDistinctThreeAPFreeZModFour n := by
  obtain ⟨S, _, hScard, hS3ap⟩ := addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod 4))
  rw [← hScard]
  refine card_le_maxDistinctThreeAPFreeZModFour fun a ha b hb c hc hne hprog ↦ hne ?_
  have hprog' : a + c = b + b := by rw [← two_nsmul]; exact hprog
  exact (hS3ap ha hb hc hprog').trans (hS3ap.eq_right ha hb hc hprog')

/-- **Sanders' `o(4 ^ n / n)` corollary** for `ZMod.maxDistinctThreeAPFreeZModFour`, deduced
from the Croot–Lev–Pach exponential bound. -/
theorem tendsto_maxDistinctThreeAPFreeZModFour_div_pow_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (maxDistinctThreeAPFreeZModFour n : ℝ) / ((4 : ℝ) ^ n / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  let r : ℝ := 297887 / 330000
  have hr_nonneg : 0 ≤ r := by norm_num [r]
  have hr_lt : r < 1 := by norm_num [r]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) * r ^ n)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_self_mul_const_pow_of_lt_one hr_nonneg hr_lt).const_mul 2
  refine squeeze_zero' ?_ ?_ hlim
  · refine Filter.Eventually.of_forall fun n ↦ by positivity
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨S, hScard, hSdist⟩ := maxDistinctThreeAPFreeZModFour_spec n
    have hbound := Finset.card_le_two_mul_rat_pow_of_distinctThreeAPFree hSdist
    rw [hScard] at hbound
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    rw [div_div_eq_mul_div, div_le_iff₀ h4_pos]
    calc (maxDistinctThreeAPFreeZModFour n : ℝ) * (n : ℝ)
        ≤ (2 * (297887 / 82500 : ℝ) ^ n) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hbound hn_pos.le
      _ = 2 * ((n : ℝ) * r ^ n) * (4 : ℝ) ^ n := by
          have hr4 : r * 4 = (297887 / 82500 : ℝ) := by norm_num [r]
          rw [mul_assoc (2 : ℝ) ((n : ℝ) * r ^ n), mul_assoc ((n : ℝ)) (r ^ n) ((4 : ℝ) ^ n),
            ← mul_pow r 4 n, hr4]
          ring

/-- Family `o(4 ^ n / n)` corollary for any sequence of distinct-endpoint `3`-AP-free subsets
`S n ⊆ Fin n → ZMod 4`. -/
theorem tendsto_card_zmod_four_div_pow_div_of_distinctThreeAPFree
    (S : (n : ℕ) → Finset (Fin n → ZMod 4))
    (hS : ∀ n : ℕ, ∀ a ∈ S n, ∀ b ∈ S n, ∀ c ∈ S n, a ≠ c → a + c ≠ 2 • b) :
    Filter.Tendsto (fun n : ℕ ↦ ((S n).card : ℝ) / ((4 : ℝ) ^ n / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    tendsto_maxDistinctThreeAPFreeZModFour_div_pow_div
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hle : ((S n).card : ℝ) ≤ (maxDistinctThreeAPFreeZModFour n : ℝ) :=
    Nat.cast_le.mpr (card_le_maxDistinctThreeAPFreeZModFour (hS n))
  have hden : 0 ≤ (4 : ℝ) ^ n / (n : ℝ) := by positivity
  exact div_le_div_of_nonneg_right hle hden

/-- **Sanders' `o(4 ^ n / n)` corollary** for `addRothNumber` (`ThreeAPFree`) in
`Fin n → ZMod 4`. -/
theorem tendsto_addRothNumber_four_div_pow_div :
    Filter.Tendsto
      (fun n : ℕ ↦
        (addRothNumber (Finset.univ : Finset (Fin n → ZMod 4)) : ℝ) / ((4 : ℝ) ^ n / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    tendsto_maxDistinctThreeAPFreeZModFour_div_pow_div
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hle : (addRothNumber (Finset.univ : Finset (Fin n → ZMod 4)) : ℝ) ≤
      (maxDistinctThreeAPFreeZModFour n : ℝ) :=
    Nat.cast_le.mpr (addRothNumber_le_maxDistinctThreeAPFreeZModFour n)
  exact div_le_div_of_nonneg_right hle (by positivity)

end ZMod

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Finset

/-- Positive non-vacuity witness: `{![0], ![1]} : Finset (Fin 1 → ZMod 4)` is `ThreeAPFree`. -/
theorem threeAPFree_zmodFour_zero_one :
    ThreeAPFree (({![0], ![1]} : Finset (Fin 1 → ZMod 4)) : Set (Fin 1 → ZMod 4)) := by
  decide

/-- Negative witness: `{![0], ![1], ![2]} : Finset (Fin 1 → ZMod 4)` is not `ThreeAPFree`. -/
theorem not_threeAPFree_zmodFour_zero_one_two :
    ¬ ThreeAPFree (({![0], ![1], ![2]} : Finset (Fin 1 → ZMod 4)) : Set (Fin 1 → ZMod 4)) := by
  decide

/-- Sharpness witness distinguishing `ThreeAPFree` from the weaker distinct-endpoint condition:
`S = {![0], ![2]} : Finset (Fin 1 → ZMod 4)` satisfies `a ≠ c → a + c ≠ 2 • b` for all
`a, b, c ∈ S`, yet fails `ThreeAPFree`. -/
theorem distinctThreeAPFree_not_threeAPFree_zmodFour_zero_two :
    let S : Finset (Fin 1 → ZMod 4) := {![0], ![2]}
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) ∧
      ¬ ThreeAPFree (S : Set (Fin 1 → ZMod 4)) := by
  decide

/-- Distinct-endpoint `3`-AP-free witness exceeding `2 ^ n`: in `Fin 2 → ZMod 4`, the `6`-element
set `{![0, 1], ![0, 2], ![1, 0], ![1, 2], ![2, 0], ![2, 1]}` avoids all `3`-term progressions
with distinct endpoints while having cardinality `6 > 2 ^ 2`. -/
theorem distinctThreeAPFree_zmodFour_finTwo_card_six :
    let S : Finset (Fin 2 → ZMod 4) :=
      {![0, 1], ![0, 2], ![1, 0], ![1, 2], ![2, 0], ![2, 1]}
    S.card = 6 ∧ 2 ^ 2 < S.card ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c → a + c ≠ 2 • b) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

end Finset
