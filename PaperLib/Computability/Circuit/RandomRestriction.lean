module

public import CslibFrontier.Computability.DecisionTree.CanonicalTree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted random restrictions and single-DNF switching lemma

This module develops `p`-random restrictions relative to an arbitrary base partial assignment `ρ₀`,
finite binomial–geometric tail bounds, partial decision tree validity, the Fourier expectation
identity under `p`-random restrictions, and a weighted version of Håstad's single-DNF switching
lemma.

## Main definitions

* `PaperLib.Computability.PTreeValid`: validity of a partial decision tree `DecisionTree ι Unit`
  relative to a base restriction and a leaf predicate.
* `PaperLib.Computability.randomRestrictionWeight`: probability weight of an extension `ρ` of `ρ₀`
  under the `p`-random restriction distribution on `ρ₀.free`.

## Main results

* `PaperLib.Computability.randomRestrictionWeight_eq_of_extends` and
  `PaperLib.Computability.randomRestrictionWeight_eq_zero_of_not_extends`: branch evaluation
  identities for `randomRestrictionWeight`.
* `PaperLib.Computability.sum_choose_mul_inv_two_pow_le`: finite binomial–geometric bound
  `∑_{t = k}^N C(t - 1, k - 1) * (1 / 2)^t ≤ 1`.
* `PaperLib.Computability.sum_randomRestrictionWeight_mul_fourierCoeff`: expected Fourier
  coefficient under a `p`-random restriction scales by `p^#S`.
* `PaperLib.Computability.sum_randomRestrictionWeight_pathLength_ge_le`: weighted single-DNF
  switching lemma at `p = 1 / (32 * w)`.

## References

* J. Håstad, *On the correlation of parity and small-depth circuits*, SIAM Journal on Computing
  43(5), 2014, 1699–1708, doi:10.1137/120897432.
* A. Tal, *Tight Bounds on the Fourier Spectrum of AC⁰*, Proceedings of the 32nd Computational
  Complexity Conference (CCC 2017), LIPIcs 79, 2017, doi:10.4230/LIPIcs.CCC.2017.15.
-/

public section

noncomputable section

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL
open scoped BigOperators

namespace PaperLib.Computability

/-! ### Finite binomial–geometric tail bounds -/

/-- Exact telescoping identity:
`∑_{t = k}^N C(t - 1, k - 1) 2^{-t} = ∑_{t = k - 1}^{N - 1} C(t - 1, k - 2) 2^{-t} -
  C(N - 1, k - 1) 2^{-N}` for `2 ≤ k ≤ N`. -/
private lemma sum_choose_inv_two_pow_step {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) :
    ∑ t ∈ Icc k N, (Nat.choose (t - 1) (k - 1) : ℝ) * (1 / 2 : ℝ) ^ t =
      (∑ t ∈ Icc (k - 1) (N - 1), (Nat.choose (t - 1) (k - 2) : ℝ) * (1 / 2 : ℝ) ^ t) -
        (Nat.choose (N - 1) (k - 1) : ℝ) * (1 / 2 : ℝ) ^ N := by
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    simp only [Icc_self, sum_singleton, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul,
      show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega, pow_succ]
    ring
  | succ N hN ih =>
    have h1 : Icc k (N + 1) = insert (N + 1) (Icc k N) := by
      ext t; simp only [mem_Icc, mem_insert]; omega
    have h2 : Icc (k - 1) N = insert N (Icc (k - 1) (N - 1)) := by
      ext t; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : N + 1 ∉ Icc k N := by simp
    have hnot2 : N ∉ Icc (k - 1) (N - 1) := by simp; omega
    rw [h1, sum_insert hnot1, ih, Nat.add_sub_cancel, h2, sum_insert hnot2]
    have hpas : (Nat.choose N (k - 1) : ℝ) =
        (Nat.choose (N - 1) (k - 2) : ℝ) + (Nat.choose (N - 1) (k - 1) : ℝ) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show k' + 2 - 1 = k' + 1 by omega]
      exact_mod_cast Nat.choose_succ_succ N' k'
    rw [pow_succ (1 / 2 : ℝ) N, hpas]
    ring

/-- Finite binomial–geometric tail bound: for every `k ≥ 1` and `N : ℕ`,
`∑_{t = k}^N C(t - 1, k - 1) * (1 / 2)^t ≤ 1`. -/
theorem sum_choose_mul_inv_two_pow_le (k N : ℕ) (hk : 1 ≤ k) :
    ∑ t ∈ Icc k N, (Nat.choose (t - 1) (k - 1) : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 := by
  induction k generalizing N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hgeom : ∀ M : ℕ, ∑ t ∈ Icc 1 M, (1 / 2 : ℝ) ^ t = 1 - (1 / 2 : ℝ) ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          have h1 : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
            ext t; simp only [mem_Icc, mem_insert]; omega
          rw [h1, sum_insert (by simp), ihM, pow_succ]
          ring
      have h1 : ∑ t ∈ Icc 1 N, (Nat.choose (t - 1) (1 - 1) : ℝ) * (1 / 2 : ℝ) ^ t =
          ∑ t ∈ Icc 1 N, (1 / 2 : ℝ) ^ t := by
        refine sum_congr rfl fun t _ ↦ by simp
      rw [h1, hgeom N]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    | succ k =>
      by_cases hN : k + 2 ≤ N
      · rw [sum_choose_inv_two_pow_step (by omega) hN]
        have hprev : ∑ t ∈ Icc (k + 1) (N - 1),
            (Nat.choose (t - 1) k : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 := by
          simpa only [Nat.add_sub_cancel] using ih (N - 1) (by omega)
        simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
        have hnn : 0 ≤ (Nat.choose (N - 1) (k + 1) : ℝ) * (1 / 2 : ℝ) ^ N := by positivity
        linarith
      · have hemp : Icc (k + 2) N = ∅ := by ext t; simp; omega
        rw [hemp, sum_empty]
        norm_num

/-- Telescoping hockey-stick identity for `Nat.choose`:
`C(D, k) = ∑_{t ∈ Icc k D} C(t - 1, k - 1)` for `k ≥ 1`. -/
theorem choose_eq_sum_Icc {D k : ℕ} (hk : 1 ≤ k) :
    Nat.choose D k = ∑ t ∈ Icc k D, Nat.choose (t - 1) (k - 1) := by
  induction D with
  | zero =>
    have hemp : Icc k 0 = ∅ := by ext t; simp; omega
    rw [hemp, sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ D ih =>
    by_cases hDk : k ≤ D + 1
    · have h1 : Icc k (D + 1) = insert (D + 1) (Icc k D) := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), ← ih, Nat.add_sub_cancel]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact Nat.choose_succ_succ D k'
    · have hemp : Icc k (D + 1) = ∅ := by ext t; simp; omega
      rw [hemp, sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

/-- Hockey-stick tail split at threshold `q`:
`C(D, k) ≤ C(q, k) + ∑_{t ∈ Icc (q + 1) D} C(t - 1, k - 1)` for `k ≥ 1`. -/
theorem choose_le_choose_add_sum_Icc {D q k : ℕ} (hk : 1 ≤ k) :
    Nat.choose D k ≤ Nat.choose q k + ∑ t ∈ Icc (q + 1) D, Nat.choose (t - 1) (k - 1) := by
  by_cases hDq : D ≤ q
  · exact (Nat.choose_le_choose k hDq).trans (Nat.le_add_right _ _)
  · rw [choose_eq_sum_Icc hk, choose_eq_sum_Icc hk]
    have hsub : Icc k D ⊆ Icc k q ∪ Icc (q + 1) D := by
      intro t ht; simp only [mem_Icc, mem_union] at ht ⊢; omega
    have hdisj : Disjoint (Icc k q) (Icc (q + 1) D) := by
      rw [disjoint_left]; intro t ht1 ht2; simp only [mem_Icc] at ht1 ht2; omega
    rw [← sum_union hdisj]
    exact sum_le_sum_of_subset hsub

/-! ### Partial decision tree validity -/

/-- Predicate stating that every leaf restriction `ρ'` reached by following `t` from `ρ` satisfies
`P ρ'`, and that every internal query of `t` queries a currently free coordinate. -/
@[expose] def PTreeValid {ι : Type*} [DecidableEq ι] (P : PartialAssignment ι → Prop) :
    DecisionTree ι Unit → PartialAssignment ι → Prop
  | .leaf _, ρ => P ρ
  | .node i t₀ t₁, ρ =>
      ρ i = none ∧
      PTreeValid P t₀ (Function.update ρ i (some false)) ∧
      PTreeValid P t₁ (Function.update ρ i (some true))

theorem ptreeValid_mono {ι : Type*} [DecidableEq ι] {P Q : PartialAssignment ι → Prop}
    (hPQ : ∀ ρ, P ρ → Q ρ)
    {t : DecisionTree ι Unit} {ρ : PartialAssignment ι} (hv : PTreeValid P t ρ) :
    PTreeValid Q t ρ := by
  induction t generalizing ρ with
  | leaf _ => exact hPQ ρ hv
  | node i t₀ t₁ ih₀ ih₁ => exact ⟨hv.1, ih₀ hv.2.1, ih₁ hv.2.2⟩

/-! ### `p`-random restrictions relative to a base restriction `ρ₀` -/

section RandomRestrictions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability weight of a restriction `ρ` extending `ρ₀` under the `p`-random restriction
distribution on `ρ₀.free`: each free variable of `ρ₀` stays free with probability `p` and is fixed
to `false` or `true` with probability `(1 - p) / 2` each. -/
@[expose] def randomRestrictionWeight (p : ℝ) (ρ₀ ρ : PartialAssignment ι) : ℝ :=
  if ρ.Extends ρ₀ then
    p ^ #ρ.free * ((1 - p) / 2) ^ (#ρ₀.free - #ρ.free)
  else 0

omit [DecidableEq ι] in
theorem randomRestrictionWeight_eq_of_extends {p : ℝ} {ρ₀ ρ : PartialAssignment ι}
    (h : ρ.Extends ρ₀) :
    randomRestrictionWeight p ρ₀ ρ =
      p ^ #ρ.free * ((1 - p) / 2) ^ (#ρ₀.free - #ρ.free) := by
  simp [randomRestrictionWeight, h]

omit [DecidableEq ι] in
theorem randomRestrictionWeight_eq_zero_of_not_extends {p : ℝ} {ρ₀ ρ : PartialAssignment ι}
    (h : ¬ ρ.Extends ρ₀) :
    randomRestrictionWeight p ρ₀ ρ = 0 := by
  simp [randomRestrictionWeight, h]

omit [DecidableEq ι] in
theorem randomRestrictionWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ₀ ρ : PartialAssignment ι) : 0 ≤ randomRestrictionWeight p ρ₀ ρ := by
  unfold randomRestrictionWeight
  split_ifs
  · positivity
  · exact le_rfl

omit [DecidableEq ι] in
private lemma randomRestrictionWeight_eq_prod {p : ℝ} (ρ₀ ρ : PartialAssignment ι) :
    randomRestrictionWeight p ρ₀ ρ = ∏ i : ι,
      if ρ₀ i = none then
        match ρ i with
        | none => p
        | some _ => (1 - p) / 2
      else if ρ i = ρ₀ i then 1 else 0 := by
  classical
  unfold randomRestrictionWeight
  by_cases hext : ρ.Extends ρ₀
  · rw [ite_eq_left hext]
    have hsplit : ∀ i : ι,
        (if ρ₀ i = none then match ρ i with | none => p | some _ => (1 - p) / 2
         else if ρ i = ρ₀ i then 1 else 0) =
        if i ∈ ρ.free then p else if i ∈ ρ₀.free \ ρ.free then (1 - p) / 2 else 1 := by
      intro i
      by_cases hi₀ : ρ₀ i = none
      · rw [ite_eq_left hi₀]
        cases hρi : ρ i with
        | none =>
          have hm : i ∈ ρ.free := PartialAssignment.mem_free.2 hρi
          simp [hm]
        | some b =>
          have hm : i ∉ ρ.free := by simp [PartialAssignment.mem_free, hρi]
          have hm₀ : i ∈ ρ₀.free := PartialAssignment.mem_free.2 hi₀
          simp [hm, mem_sdiff, hm₀]
      · rw [ite_eq_right hi₀]
        cases hρ₀ : ρ₀ i with
        | none => exact absurd hρ₀ hi₀
        | some b =>
          have hρb : ρ i = some b := hext i b hρ₀
          have hm : i ∉ ρ.free := by simp [PartialAssignment.mem_free, hρb]
          have hm₀ : i ∉ ρ₀.free := by simp [PartialAssignment.mem_free, hρ₀]
          simp [hρb, hm, mem_sdiff, hm₀]
    simp_rw [hsplit]
    rw [prod_ite, prod_const, prod_ite, prod_const, prod_const_one, mul_one]
    have h1 : (univ.filter fun i : ι ↦ i ∈ ρ.free) = ρ.free := by ext i; simp
    have h2 : ((univ.filter fun i : ι ↦ i ∉ ρ.free).filter fun i : ι ↦ i ∈ ρ₀.free \ ρ.free) =
        ρ₀.free \ ρ.free := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; tauto
    rw [h1, h2, card_sdiff_of_subset hext.free_subset]
  · rw [ite_eq_right hext]
    have hnot : ∃ i b, ρ₀ i = some b ∧ ρ i ≠ some b := by
      by_contra hall
      push Not at hall
      exact hext fun i b hb ↦ hall i b hb
    obtain ⟨i, b, hb₀, hb⟩ := hnot
    symm
    refine prod_eq_zero (mem_univ i) ?_
    simp [hb₀, hb]

theorem sum_randomRestrictionWeight {p : ℝ} (ρ₀ : PartialAssignment ι) :
    ∑ ρ : PartialAssignment ι, randomRestrictionWeight p ρ₀ ρ = 1 := by
  let w : ι → Option Bool → ℝ := fun i o ↦
    if ρ₀ i = none then
      match o with
      | none => p
      | some _ => (1 - p) / 2
    else if o = ρ₀ i then 1 else 0
  have hrew : ∑ ρ : PartialAssignment ι, randomRestrictionWeight p ρ₀ ρ =
      ∑ ρ : ι → Option Bool, ∏ i : ι, w i (ρ i) :=
    sum_congr rfl fun ρ _ ↦ randomRestrictionWeight_eq_prod ρ₀ ρ
  rw [hrew, ← Fintype.prod_sum w]
  refine prod_eq_one fun i _ ↦ ?_
  dsimp [w]
  by_cases hi₀ : ρ₀ i = none
  · simp only [hi₀, ↓reduceIte]
    rw [Fintype.sum_option, Fintype.sum_bool]
    ring
  · cases hρ₀ : ρ₀ i with
    | none => exact absurd hρ₀ hi₀
    | some b =>
      simp only [reduceCtorEq, ↓reduceIte]
      rw [sum_eq_single (some b)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (mem_univ _) h

/-- Under `ρ ~ R_p(ρ₀)`, the expected character `chi ℝ U (ρ.fill x)` equals
`p^(#(U ∩ ρ₀.free)) * chi ℝ U (ρ₀.fill x)`. -/
theorem sum_randomRestrictionWeight_mul_chi {p : ℝ} (ρ₀ : PartialAssignment ι) (U : Finset ι)
    (x : ι → Bool) :
    ∑ ρ : PartialAssignment ι, randomRestrictionWeight p ρ₀ ρ * chi ℝ U (ρ.fill x) =
      p ^ #(U ∩ ρ₀.free) * chi ℝ U (ρ₀.fill x) := by
  let w : ι → Option Bool → ℝ := fun i o ↦
    if ρ₀ i = none then
      match o with
      | none => p * (if i ∈ U then signVal (x i) else 1)
      | some b => ((1 - p) / 2) * (if i ∈ U then signVal b else 1)
    else if o = ρ₀ i then (if i ∈ U then signVal (ρ₀.fill x i) else 1) else 0
  have hterm (ρ : PartialAssignment ι) :
      randomRestrictionWeight p ρ₀ ρ * chi ℝ U (ρ.fill x) = ∏ i : ι, w i (ρ i) := by
    rw [randomRestrictionWeight_eq_prod, chi_eq_prod_signVal, ← univ_inter U,
      (prod_ite_mem univ U (fun i ↦ signVal (ρ.fill x i))).symm, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    dsimp [w]
    by_cases hi₀ : ρ₀ i = none
    · simp only [hi₀, ↓reduceIte]
      cases hρ : ρ i with
      | none => simp [PartialAssignment.fill, hρ]
      | some b => simp [PartialAssignment.fill, hρ]
    · simp only [hi₀, ↓reduceIte]
      by_cases heq : ρ i = ρ₀ i
      · simp only [heq, ↓reduceIte, one_mul, PartialAssignment.fill]
      · simp [heq]
  have hrew : ∑ ρ : PartialAssignment ι, randomRestrictionWeight p ρ₀ ρ * chi ℝ U (ρ.fill x) =
      ∑ ρ : ι → Option Bool, ∏ i : ι, w i (ρ i) :=
    sum_congr rfl fun ρ _ ↦ hterm ρ
  have hchi_prod : chi ℝ U (ρ₀.fill x) = ∏ i : ι, if i ∈ U then signVal (ρ₀.fill x i) else 1 := by
    rw [prod_ite_mem, univ_inter, chi_eq_prod_signVal]
  have hpow : p ^ #(U ∩ ρ₀.free) = ∏ i : ι, if i ∈ U ∩ ρ₀.free then p else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2; ext i; simp
  rw [hrew, ← Fintype.prod_sum w, hchi_prod, hpow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  dsimp [w]
  by_cases hi₀ : ρ₀ i = none
  · have hm₀ : i ∈ ρ₀.free := PartialAssignment.mem_free.2 hi₀
    simp only [hi₀, ↓reduceIte, mem_inter, hm₀, and_true]
    rw [Fintype.sum_option, Fintype.sum_bool]
    by_cases hiU : i ∈ U
    · simp [hiU, PartialAssignment.fill, hi₀, signVal]
    · simp [hiU]
  · have hm₀ : i ∉ ρ₀.free := by simp [PartialAssignment.mem_free, hi₀]
    cases hρ₀ : ρ₀ i with
    | none => exact absurd hρ₀ hi₀
    | some b =>
      simp only [reduceCtorEq, ↓reduceIte, mem_inter, hm₀, and_false, one_mul]
      rw [sum_eq_single (some b)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (mem_univ _) h

/-- If `g` does not depend on coordinate `i`, then `fourierCoeff g S = 0` whenever `i ∈ S`. -/
private lemma fourierCoeff_eq_zero_of_indep' {g : (ι → Bool) → ℝ} {i : ι}
    (hg : ∀ x b, g (Function.update x i b) = g x) {S : Finset ι} (hi : i ∈ S) :
    fourierCoeff g S = 0 := by
  have h1 : 𝔼 x : ι → Bool, g x * chi ℝ S x =
      𝔼 x : ι → Bool, g (Function.update x i (!x i)) * chi ℝ S (Function.update x i (!x i)) := by
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun x ↦ Function.update x i (!x i)
        invFun := fun x ↦ Function.update x i (!x i)
        left_inv := fun x ↦ by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        right_inv := fun x ↦ by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji] }
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have h2 : ∀ x : ι → Bool,
      g (Function.update x i (!x i)) * chi ℝ S (Function.update x i (!x i)) =
        -(g x * chi ℝ S x) := by
    intro x
    have hsplit : chi ℝ S x = (-1 : ℝ) ^ (x i).toNat * chi ℝ (S.erase i) x := by
      rw [chi, ← mul_prod_erase S _ hi, ← chi]
    rw [hg x (!x i), chi_update_of_mem hi, hsplit]
    cases x i <;> norm_num
  have h3 : fourierCoeff g S = -fourierCoeff g S := by
    unfold fourierCoeff
    conv_lhs => rw [h1]
    simp_rw [h2]
    rw [Fintype.expect_eq_sum_div_card, sum_neg_distrib, neg_div, ← Fintype.expect_eq_sum_div_card]
  linarith

/-- **Random restriction identity for Fourier coefficients**:
`∑ ρ, randomRestrictionWeight p ρ₀ ρ * fourierCoeff (f ∘ ρ.fill) S =
  p^#S * fourierCoeff (f ∘ ρ₀.fill) S`. -/
theorem sum_randomRestrictionWeight_mul_fourierCoeff {p : ℝ} (ρ₀ : PartialAssignment ι)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    ∑ ρ : PartialAssignment ι,
        randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S =
      p ^ #S * fourierCoeff (fun x ↦ f (ρ₀.fill x)) S := by
  by_cases hS : S ⊆ ρ₀.free
  · have hstep : ∑ ρ : PartialAssignment ι,
          randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S =
        𝔼 x : ι → Bool, (∑ ρ, randomRestrictionWeight p ρ₀ ρ * f (ρ.fill x)) * chi ℝ S x := by
      calc ∑ ρ : PartialAssignment ι,
              randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S
          = ∑ ρ : PartialAssignment ι,
              𝔼 x : ι → Bool, randomRestrictionWeight p ρ₀ ρ * (f (ρ.fill x) * chi ℝ S x) := by
            refine sum_congr rfl fun ρ _ ↦ ?_
            rw [fourierCoeff, mul_expect]
        _ = 𝔼 x : ι → Bool, ∑ ρ : PartialAssignment ι,
              randomRestrictionWeight p ρ₀ ρ * (f (ρ.fill x) * chi ℝ S x) :=
            (expect_sum_comm _ _ _).symm
        _ = 𝔼 x : ι → Bool, (∑ ρ, randomRestrictionWeight p ρ₀ ρ * f (ρ.fill x)) * chi ℝ S x := by
            refine expect_congr rfl fun x _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun ρ _ ↦ by ring
    rw [hstep]
    have hinner (x : ι → Bool) :
        ∑ ρ : PartialAssignment ι, randomRestrictionWeight p ρ₀ ρ * f (ρ.fill x) =
          ∑ U : Finset ι, fourierCoeff f U * p ^ #(U ∩ ρ₀.free) * chi ℝ U (ρ₀.fill x) := by
      have hexp (ρ : PartialAssignment ι) :
          f (ρ.fill x) = ∑ U : Finset ι, fourierCoeff f U * chi ℝ U (ρ.fill x) :=
        (sum_fourierCoeff_mul_chi f (ρ.fill x)).symm
      simp_rw [hexp, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun U _ ↦ ?_
      rw [show (∑ ρ, randomRestrictionWeight p ρ₀ ρ * (fourierCoeff f U * chi ℝ U (ρ.fill x))) =
          fourierCoeff f U * ∑ ρ, randomRestrictionWeight p ρ₀ ρ * chi ℝ U (ρ.fill x) by
        rw [mul_sum]; refine sum_congr rfl fun ρ _ ↦ by ring]
      rw [sum_randomRestrictionWeight_mul_chi]
      ring
    have hrhs_inner (x : ι → Bool) :
        f (ρ₀.fill x) = ∑ U : Finset ι, fourierCoeff f U * chi ℝ U (ρ₀.fill x) :=
      (sum_fourierCoeff_mul_chi f (ρ₀.fill x)).symm
    have hchi_eval (U : Finset ι) :
        𝔼 x : ι → Bool, chi ℝ U (ρ₀.fill x) * chi ℝ S x =
          if U ∩ ρ₀.free = S then chi ℝ (U \ ρ₀.free) (ρ₀.fill fun _ ↦ false) else 0 := by
      have hpw (x : ι → Bool) : ρ₀.fill x = ρ₀.free.piecewise x (ρ₀.fill fun _ ↦ false) := by
        funext i
        by_cases hi : i ∈ ρ₀.free
        · simp only [PartialAssignment.fill, PartialAssignment.mem_free.1 hi, Option.getD_none,
            Finset.piecewise_eq_of_mem _ _ _ hi]
        · cases hρi : ρ₀ i with
          | none => exact absurd (PartialAssignment.mem_free.2 hρi) hi
          | some b =>
            simp only [PartialAssignment.fill, hρi, Option.getD_some,
              Finset.piecewise_eq_of_notMem _ _ _ hi]
      have hchi_pw (x : ι → Bool) :
          chi ℝ U (ρ₀.fill x) =
            chi ℝ (U ∩ ρ₀.free) x * chi ℝ (U \ ρ₀.free) (ρ₀.fill fun _ ↦ false) := by
        rw [hpw x, chi, chi, chi, ← prod_piecewise]
        refine prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ ρ₀.free <;> simp [hi]
      simp_rw [hchi_pw]
      rw [show (𝔼 x, chi ℝ (U ∩ ρ₀.free) x * chi ℝ (U \ ρ₀.free) (ρ₀.fill fun _ ↦ false) *
          chi ℝ S x) = chi ℝ (U \ ρ₀.free) (ρ₀.fill fun _ ↦ false) *
          𝔼 x, chi ℝ (U ∩ ρ₀.free) x * chi ℝ S x by
        rw [mul_expect]; refine expect_congr rfl fun x _ ↦ by ring]
      rw [expect_chi_mul_chi]
      split_ifs <;> ring
    simp_rw [hinner, sum_mul, expect_sum_comm]
    rw [fourierCoeff]
    simp_rw [hrhs_inner, sum_mul, expect_sum_comm, mul_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    have h1 : 𝔼 x, fourierCoeff f U * p ^ #(U ∩ ρ₀.free) * chi ℝ U (ρ₀.fill x) * chi ℝ S x =
        fourierCoeff f U * p ^ #(U ∩ ρ₀.free) * 𝔼 x, chi ℝ U (ρ₀.fill x) * chi ℝ S x := by
      rw [mul_expect]; refine expect_congr rfl fun x _ ↦ by ring
    have h2 : 𝔼 x, fourierCoeff f U * chi ℝ U (ρ₀.fill x) * chi ℝ S x =
        fourierCoeff f U * 𝔼 x, chi ℝ U (ρ₀.fill x) * chi ℝ S x := by
      rw [mul_expect]; refine expect_congr rfl fun x _ ↦ by ring
    rw [h1, h2, hchi_eval]
    split_ifs with heq
    · rw [heq]; ring
    · ring
  · obtain ⟨i, hiS, hi₀⟩ := not_subset.1 hS
    have hfixed₀ : ∀ x b, f (ρ₀.fill (Function.update x i b)) = f (ρ₀.fill x) := by
      intro x b
      congr 1; funext j
      by_cases hji : j = i
      · subst hji
        cases hρ : ρ₀ j with
        | none => exact absurd (PartialAssignment.mem_free.2 hρ) hi₀
        | some c => simp [PartialAssignment.fill, hρ]
      · simp [PartialAssignment.fill, hji]
    rw [fourierCoeff_eq_zero_of_indep' hfixed₀ hiS, mul_zero]
    refine sum_eq_zero fun ρ _ ↦ ?_
    by_cases hext : ρ.Extends ρ₀
    · have hiρ : i ∉ ρ.free := fun h ↦ hi₀ (hext.free_subset h)
      have hfixed : ∀ x b, f (ρ.fill (Function.update x i b)) = f (ρ.fill x) := by
        intro x b
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          cases hρ : ρ j with
          | none => exact absurd (PartialAssignment.mem_free.2 hρ) hiρ
          | some c => simp [PartialAssignment.fill, hρ]
        · simp [PartialAssignment.fill, hji]
      rw [fourierCoeff_eq_zero_of_indep' hfixed hiS, mul_zero]
    · simp [randomRestrictionWeight, hext]

/-! ### Weighted single-DNF switching lemma -/

/-- Algebraic weight-ratio identity for shifting `#ρ.free = ℓ` to `ℓ - s`. -/
private lemma weight_ratio_mul {p q c : ℝ} (hq : 0 < q) {s ℓ m : ℕ}
    (hsℓ : s ≤ ℓ) (hℓm : ℓ ≤ m) :
    c ^ s * (p ^ ℓ * q ^ (m - ℓ)) = (p / q * c) ^ s * (p ^ (ℓ - s) * q ^ (m - (ℓ - s))) := by
  have hp : p ^ ℓ = p ^ s * p ^ (ℓ - s) := by rw [← pow_add, Nat.add_sub_cancel' hsℓ]
  have hq' : q ^ (m - (ℓ - s)) = q ^ s * q ^ (m - ℓ) := by
    rw [← pow_add]; congr 1; omega
  rw [hp, hq', mul_pow, div_pow]
  field_simp [hq.ne']

/-- Every canonical query path of a nodup DNF queries at most `#ρ.free` variables. -/
theorem pathLength_le_card_free {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ : PartialAssignment ι) (x : ι → Bool) :
    F.pathLength ρ x ≤ #ρ.free := by
  by_cases h : F.queried ρ = []
  · rw [DNF.pathLength_of_queried_eq_nil h]
    exact Nat.zero_le _
  · rw [DNF.pathLength_of_queried_ne_nil h]
    have hndq : (F.queried ρ).Nodup := by
      unfold DNF.queried
      cases ht : F.firstTerm ρ with
      | none => simp
      | some t =>
        simpa [Term.freeVars] using
          ((List.filter_sublist (l := t)).map Prod.fst).nodup (hnd t (List.mem_of_find?_eq_some ht))
    have hcard : #(ρ.assign (F.queried ρ).toFinset x).free =
        #ρ.free - (F.queried ρ).length := by
      rw [PartialAssignment.free_assign,
        card_sdiff_of_subset DNF.toFinset_queried_subset_free,
        List.toFinset_card_of_nodup hndq]
    have hlen : (F.queried ρ).length ≤ #ρ.free := by
      rw [← List.toFinset_card_of_nodup hndq]
      exact card_le_card DNF.toFinset_queried_subset_free
    have hrec := pathLength_le_card_free hnd (ρ.assign (F.queried ρ).toFinset x) x
    omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h x

/-- **Weighted single-DNF switching lemma**: for a width-`w` DNF `F` (`w ≥ 1`) with nodup terms and
`p = 1 / (32 * w)`, `∑_{ρ : ∃ x, s ≤ F.pathLength ρ x} randomRestrictionWeight p ρ₀ ρ ≤ 2^{-s}`. -/
theorem sum_randomRestrictionWeight_pathLength_ge_le {F : DNF ι} {w : ℕ} (hw : 1 ≤ w)
    (hk : ∀ t ∈ F, t.length ≤ w) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ₀ : PartialAssignment ι) (s : ℕ) :
    ∑ ρ : PartialAssignment ι with ∃ x, s ≤ F.pathLength ρ x,
        randomRestrictionWeight (1 / (32 * (w : ℝ))) ρ₀ ρ ≤ (1 / 2 : ℝ) ^ s := by
  set p : ℝ := 1 / (32 * (w : ℝ))
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 / 32 := by
    dsimp [p]
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp_le1 : p ≤ 1 := by linarith
  have h1mp_pos : 0 < (1 - p) / 2 := by linarith
  have hratio : p / ((1 - p) / 2) * (4 * (w : ℝ)) ≤ 1 / 2 := by
    have h1 : (1 / 4 : ℝ) ≤ (1 - p) / 2 := by linarith
    have h2 : p / ((1 - p) / 2) ≤ 4 * p := by
      rw [div_le_iff₀ h1mp_pos]; nlinarith
    have h3 : 4 * p * (4 * (w : ℝ)) = 1 / 2 := by
      dsimp [p]; field_simp [hw_pos.ne']; ring
    calc p / ((1 - p) / 2) * (4 * (w : ℝ))
        ≤ 4 * p * (4 * (w : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 / 2 := h3
  have hpart : ∑ ρ : PartialAssignment ι with ∃ x, s ≤ F.pathLength ρ x,
        randomRestrictionWeight p ρ₀ ρ =
      ∑ ℓ ∈ range (#ρ₀.free + 1),
        ∑ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x),
          randomRestrictionWeight p ρ₀ ρ := by
    symm
    rw [← sum_biUnion]
    · refine sum_subset (fun ρ hρ ↦ ?_) (fun ρ hρ hnot ↦ ?_)
      · obtain ⟨ℓ, _, hρℓ⟩ := mem_biUnion.1 hρ
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρℓ).2⟩
      · have hext : ¬ ρ.Extends ρ₀ := by
          intro he
          apply hnot
          refine mem_biUnion.2 ⟨#ρ.free,
            mem_range.2 (Nat.lt_succ_of_le (card_le_card he.free_subset)),
            mem_filter.2 ⟨PartialAssignment.mem_extensions.2 ⟨he, rfl⟩, (mem_filter.1 hρ).2⟩⟩
        simp [randomRestrictionWeight, hext]
    · intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro ρ h1 h2
      have c1 := (PartialAssignment.mem_extensions.1 (mem_filter.1 h1).1).2
      have c2 := (PartialAssignment.mem_extensions.1 (mem_filter.1 h2).1).2
      exact hne (c1.symm.trans c2)
  rw [hpart]
  have hlayer (ℓ : ℕ) (hℓ : ℓ ∈ range (#ρ₀.free + 1)) :
      ∑ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x),
          randomRestrictionWeight p ρ₀ ρ ≤
        if s ≤ ℓ then (1 / 2 : ℝ) ^ s *
          ∑ θ ∈ ρ₀.extensions (ℓ - s), randomRestrictionWeight p ρ₀ θ else 0 := by
    have hℓ_le : ℓ ≤ #ρ₀.free := Nat.lt_succ_iff.1 (mem_range.1 hℓ)
    split_ifs with hsℓ
    · have hconst_lhs : ∀ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x),
          randomRestrictionWeight p ρ₀ ρ = p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ) := by
        intro ρ hρ
        obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 (mem_filter.1 hρ).1
        simp [randomRestrictionWeight, hext, hcard]
      have hconst_rhs : ∀ θ ∈ ρ₀.extensions (ℓ - s),
          randomRestrictionWeight p ρ₀ θ = p ^ (ℓ - s) * ((1 - p) / 2) ^ (#ρ₀.free - (ℓ - s)) := by
        intro θ hθ
        obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hθ
        simp [randomRestrictionWeight, hext, hcard]
      rw [sum_congr rfl hconst_lhs, sum_const, nsmul_eq_mul,
        sum_congr rfl hconst_rhs, sum_const, nsmul_eq_mul]
      have hcard_le : (#((ρ₀.extensions ℓ).filter (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x)) : ℝ) ≤
          (#(ρ₀.extensions (ℓ - s)) : ℝ) * (4 * (w : ℝ)) ^ s := by
        exact_mod_cast DNF.card_filter_pathLength_le hk hnd ρ₀ ℓ s
      calc (#((ρ₀.extensions ℓ).filter (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x)) : ℝ) *
              (p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ))
          ≤ (#(ρ₀.extensions (ℓ - s)) : ℝ) * (4 * (w : ℝ)) ^ s *
              (p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (#(ρ₀.extensions (ℓ - s)) : ℝ) *
              ((4 * (w : ℝ)) ^ s * (p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ))) := by ring
        _ = (p / ((1 - p) / 2) * (4 * (w : ℝ))) ^ s *
              ((#(ρ₀.extensions (ℓ - s)) : ℝ) *
                (p ^ (ℓ - s) * ((1 - p) / 2) ^ (#ρ₀.free - (ℓ - s)))) := by
            rw [weight_ratio_mul h1mp_pos hsℓ hℓ_le]; ring
        _ ≤ (1 / 2 : ℝ) ^ s *
              ((#(ρ₀.extensions (ℓ - s)) : ℝ) *
                (p ^ (ℓ - s) * ((1 - p) / 2) ^ (#ρ₀.free - (ℓ - s)))) := by
            gcongr
    · refine (sum_eq_zero fun ρ hρ ↦ ?_).le
      obtain ⟨hρe, x, hx⟩ := mem_filter.1 hρ
      have hle := pathLength_le_card_free hnd ρ x
      rw [(PartialAssignment.mem_extensions.1 hρe).2] at hle
      omega
  calc ∑ ℓ ∈ range (#ρ₀.free + 1), _
      ≤ ∑ ℓ ∈ range (#ρ₀.free + 1),
          if s ≤ ℓ then (1 / 2 : ℝ) ^ s *
            ∑ θ ∈ ρ₀.extensions (ℓ - s), randomRestrictionWeight p ρ₀ θ else 0 :=
        sum_le_sum hlayer
    _ = (1 / 2 : ℝ) ^ s * ∑ ℓ ∈ (range (#ρ₀.free + 1)).filter (s ≤ ·),
          ∑ θ ∈ ρ₀.extensions (ℓ - s), randomRestrictionWeight p ρ₀ θ := by
        rw [← sum_filter, mul_sum]
    _ = (1 / 2 : ℝ) ^ s * ∑ θ ∈ ((range (#ρ₀.free + 1)).filter (s ≤ ·)).biUnion
          (fun ℓ ↦ ρ₀.extensions (ℓ - s)), randomRestrictionWeight p ρ₀ θ := by
        congr 1; symm
        refine sum_biUnion fun ℓ₁ h1 ℓ₂ h2 hne ↦ ?_
        change Disjoint _ _
        rw [disjoint_left]; intro θ ht1 ht2
        have c1 := (PartialAssignment.mem_extensions.1 ht1).2
        have c2 := (PartialAssignment.mem_extensions.1 ht2).2
        have s1 := (mem_filter.1 h1).2
        have s2 := (mem_filter.1 h2).2
        omega
    _ ≤ (1 / 2 : ℝ) ^ s * ∑ θ : PartialAssignment ι, randomRestrictionWeight p ρ₀ θ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun θ _ _ ↦ randomRestrictionWeight_nonneg hp_pos.le hp_le1 ρ₀ θ) (by positivity)
    _ = (1 / 2 : ℝ) ^ s := by rw [sum_randomRestrictionWeight, mul_one]

end RandomRestrictions

end PaperLib.Computability
