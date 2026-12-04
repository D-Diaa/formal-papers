module

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Computability.Circuit.RandomRestriction
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.MultiSwitching

/-!
# Fourier L1 spectrum bounds for bounded-depth Boolean circuits

This module establishes level-`k` Fourier `L₁` norm bounds for decision trees, bounded-width DNFs,
and bounded-depth unbounded fan-in Boolean circuits (`AC⁰`) under standard Lean axioms, building
on Håstad's multi-switching lemma in `PaperLib.Computability.Circuit.MultiSwitching`.

## Main definitions

* `PaperLib.Computability.fourierL1`: level-`k` Fourier `L₁` norm `∑_{|S|=k} |f̂(S)|`.

## Main results

* `PaperLib.Computability.fourierL1_eq_sum`: sum expansion `L_{1, k}(g) = ∑_{|S|=k} |ĝ(S)|`.
* `PaperLib.Computability.fourierL1_signVal_decisionTree_le`: `L_{1, k}(t) ≤ C(t.depth, k)`.
* `PaperLib.Computability.fourierL1_signVal_dnf_le`: `L_{1, k}(F) ≤ (32 * w)^k` for width-`w` DNFs.
* `PaperLib.Computability.fourierL1_signVal_le_of_circuit_andOrDepth`: explicit-constant Tal bound
  `L_{1, k}(f) ≤ (32 * (1536 * Real.log m)^(d - 1))^k` for depth-`d`, size-`m` circuits.
* `PaperLib.Computability.fourierL1_signVal_le_universal_of_circuit_andOrDepth`: universal-constant
  form `L_{1, k}(f) ≤ ((49152 * Real.log m)^(d - 1))^k` for `d ≥ 2`.
* `PaperLib.Computability.exists_const_fourierL1_signVal_le_of_circuit_andOrDepth`: fixed-depth
  form `L_{1, k}(f) ≤ 2 * (C * (Real.log m)^(d - 1))^k`.

## References

* A. Tal, *Tight Bounds on the Fourier Spectrum of AC⁰*, Proceedings of the 32nd Computational
  Complexity Conference (CCC 2017), LIPIcs 79, 2017, Theorem 1.1 & Theorem 37(3),
  doi:10.4230/LIPIcs.CCC.2017.15.
* J. Håstad, *On the correlation of parity and small-depth circuits*, SIAM Journal on Computing
  43(5), 2014, 1699–1708, doi:10.1137/120897432.
-/

public section

noncomputable section

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators

namespace PaperLib.Computability

/-! ### Level-`k` Fourier `L₁` norm and basic properties -/

/-- The **level-`k` Fourier `L₁` norm** of a real-valued function on the Boolean cube:
`L_{1, k}(g) = ∑_{|S| = k} |ĝ(S)|`. -/
@[expose] def fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, |fourierCoeff g S|

section BasicL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fourierL1_eq_sum (g : (ι → Bool) → ℝ) (k : ℕ) :
    fourierL1 g k = ∑ S : Finset ι with #S = k, |fourierCoeff g S| := by
  rfl

theorem fourierL1_nonneg (g : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ fourierL1 g k :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem fourierL1_congr {g₁ g₂ : (ι → Bool) → ℝ} (h : ∀ x, g₁ x = g₂ x) (k : ℕ) :
    fourierL1 g₁ k = fourierL1 g₂ k := by
  have heq : g₁ = g₂ := funext h
  rw [heq]

theorem fourierL1_neg (g : (ι → Bool) → ℝ) (k : ℕ) :
    fourierL1 (fun x ↦ -g x) k = fourierL1 g k := by
  unfold fourierL1
  refine sum_congr rfl fun S _ ↦ ?_
  have h : fourierCoeff (fun x ↦ -g x) S = -fourierCoeff g S := by
    simp only [fourierCoeff, neg_mul, Fintype.expect_eq_sum_div_card, sum_neg_distrib, neg_div]
  rw [h, abs_neg]

theorem fourierL1_signVal_not (f : (ι → Bool) → Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (!f x)) k = fourierL1 (fun x ↦ signVal (f x)) k := by
  have h : (fun x ↦ signVal (!f x)) = fun x ↦ -signVal (f x) := by
    funext x
    cases f x <;> simp [signVal]
  rw [h, fourierL1_neg]

theorem fourierL1_signVal_bne (f : (ι → Bool) → Bool) (b : Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x != b)) k = fourierL1 (fun x ↦ signVal (f x)) k := by
  cases b
  · simp only [Bool.bne_false]
  · simpa only [Bool.bne_true] using fourierL1_signVal_not f k

theorem fourierL1_zero_le_one_of_abs_le_one {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    fourierL1 g 0 ≤ 1 := by
  unfold fourierL1
  have hset : (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} := by
    ext S; simp [card_eq_zero]
  rw [hset, sum_singleton]
  exact abs_fourierCoeff_le_one_of_abs_le_one hg ∅

theorem fourierL1_const (c : ℝ) (k : ℕ) :
    fourierL1 (fun _ : ι → Bool ↦ c) k = if k = 0 then |c| else 0 := by
  unfold fourierL1
  split_ifs with hk
  · subst hk
    have hset : (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} := by
      ext S; simp [card_eq_zero]
    rw [hset, sum_singleton, fourierCoeff_const, ite_eq_left rfl]
  · refine sum_eq_zero fun S hS ↦ ?_
    have hne : S ≠ ∅ := by
      intro h0
      have hcard := (mem_filter.1 hS).2
      rw [h0, card_empty] at hcard
      exact hk hcard.symm
    rw [fourierCoeff_const, ite_eq_right hne, abs_zero]

/-! ### Partial decision tree recursion for `fourierL1` -/

private lemma fourierCoeff_eq_zero_of_indep {g : (ι → Bool) → ℝ} {i : ι}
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

private lemma fourierL1_cond_succ_le {i : ι} {f₀ f₁ : (ι → Bool) → ℝ}
    (hf₀ : ∀ x b, f₀ (Function.update x i b) = f₀ x)
    (hf₁ : ∀ x b, f₁ (Function.update x i b) = f₁ x) (k : ℕ) :
    fourierL1 (fun x ↦ cond (x i) (f₁ x) (f₀ x)) (k + 1) ≤
      (fourierL1 f₀ (k + 1) + fourierL1 f₁ (k + 1)) / 2 +
        (fourierL1 f₀ k + fourierL1 f₁ k) / 2 := by
  unfold fourierL1
  rw [← sum_filter_add_sum_filter_not (univ.filter fun S : Finset ι ↦ #S = k + 1) (fun S ↦ i ∈ S)]
  have hnot : ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∉ S),
      |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S| ≤
      (∑ S with #S = k + 1, |fourierCoeff f₀ S| + ∑ S with #S =
        k + 1, |fourierCoeff f₁ S|) / 2 := by
    have hpt : ∀ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∉ S),
        |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S| ≤
          (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 := by
      intro S hS
      have hiS : i ∉ S := (mem_filter.1 hS).2
      have hi_sym : i ∈ symmDiff {i} S := by simp [mem_symmDiff, hiS]
      rw [fourierCoeff_cond, fourierCoeff_eq_zero_of_indep hf₀ hi_sym,
        fourierCoeff_eq_zero_of_indep hf₁ hi_sym, sub_self, zero_div, add_zero,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    calc ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∉ S),
            |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S|
        ≤ ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∉ S),
            (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 := sum_le_sum hpt
      _ ≤ ∑ S with #S = k + 1, (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (∑ S with #S = k + 1, |fourierCoeff f₀ S| +
            ∑ S with #S = k + 1, |fourierCoeff f₁ S|) / 2 := by
            simp_rw [div_eq_mul_inv]
            rw [← sum_mul, sum_add_distrib]
  have hmem : ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
      |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S| ≤
      (∑ S with #S = k, |fourierCoeff f₀ S| + ∑ S with #S = k, |fourierCoeff f₁ S|) / 2 := by
    have hpt : ∀ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
        |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S| ≤
          (|fourierCoeff f₀ (S.erase i)| + |fourierCoeff f₁ (S.erase i)|) / 2 := by
      intro S hS
      have hiS : i ∈ S := (mem_filter.1 hS).2
      have hsym : symmDiff {i} S = S.erase i := by
        ext j
        simp only [mem_symmDiff, mem_singleton, mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hiS]
        · simp [hji]
      rw [fourierCoeff_cond, fourierCoeff_eq_zero_of_indep hf₀ hiS,
        fourierCoeff_eq_zero_of_indep hf₁ hiS, add_zero, zero_div, zero_add, hsym,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
    have hsub : ((univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S)).image
        (fun S ↦ S.erase i) ⊆ univ.filter fun T : Finset ι ↦ #T = k := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
      obtain ⟨hSc, hiS⟩ := mem_filter.1 hS
      rw [mem_filter] at hSc ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [card_erase_of_mem hiS, hSc.2]
      omega
    have hinj : ∀ S₁ ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
        ∀ S₂ ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
        S₁.erase i = S₂.erase i → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      rw [← insert_erase (mem_filter.1 hS₁).2, ← insert_erase (mem_filter.1 hS₂).2, heq]
    calc ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
            |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S|
        ≤ ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
            (|fourierCoeff f₀ (S.erase i)| + |fourierCoeff f₁ (S.erase i)|) / 2 := sum_le_sum hpt
      _ = ∑ T ∈ ((univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S)).image
            (fun S ↦ S.erase i), (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
            (sum_image (f := fun T ↦ (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2) hinj).symm
      _ ≤ ∑ T with #T = k, (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (∑ T with #T = k, |fourierCoeff f₀ T| + ∑ T with #T = k, |fourierCoeff f₁ T|) / 2 := by
            simp_rw [div_eq_mul_inv]
            rw [← sum_mul, sum_add_distrib]
  linarith

private lemma fourierL1_cond_zero_le {i : ι} {f₀ f₁ : (ι → Bool) → ℝ}
    (hf₀ : ∀ x b, f₀ (Function.update x i b) = f₀ x)
    (hf₁ : ∀ x b, f₁ (Function.update x i b) = f₁ x) :
    fourierL1 (fun x ↦ cond (x i) (f₁ x) (f₀ x)) 0 ≤
      (fourierL1 f₀ 0 + fourierL1 f₁ 0) / 2 := by
  unfold fourierL1
  have hset : (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} := by
    ext S; simp [card_eq_zero]
  rw [hset, sum_singleton, sum_singleton, sum_singleton, fourierCoeff_cond]
  have hi : i ∈ symmDiff ({i} : Finset ι) ∅ := by simp [mem_symmDiff]
  rw [fourierCoeff_eq_zero_of_indep hf₀ hi, fourierCoeff_eq_zero_of_indep hf₁ hi,
    sub_self, zero_div, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- **Partial decision tree `L_{1, k}` leaf-sum bound**: if a partial decision tree `t` of depth
`≤ D` starting from `ρ` only queries free coordinates and every leaf `ρ'` satisfies
`fourierL1 (f ∘ ρ'.fill) r ≤ M r`, then
`fourierL1 (f ∘ ρ.fill) k ≤ ∑_{j=0}^k C(D, j) * M (k - j)`. -/
theorem fourierL1_le_of_ptree {f : (ι → Bool) → ℝ} {M : ℕ → ℝ} (hM : ∀ r, 0 ≤ M r)
    {t : DecisionTree ι Unit} {ρ : PartialAssignment ι}
    (hv : PTreeValid (fun ρ' ↦ ∀ r, fourierL1 (fun x ↦ f (ρ'.fill x)) r ≤ M r) t ρ) :
    ∀ {D : ℕ}, t.depth ≤ D → ∀ k : ℕ,
      fourierL1 (fun x ↦ f (ρ.fill x)) k ≤
        ∑ j ∈ range (k + 1), (Nat.choose D j : ℝ) * M (k - j) := by
  induction t generalizing ρ with
  | leaf _ =>
    intro D _ k
    have h0 : (Nat.choose D 0 : ℝ) * M (k - 0) ≤
        ∑ j ∈ range (k + 1), (Nat.choose D j : ℝ) * M (k - j) :=
      single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM _))
        (mem_range.2 (Nat.zero_lt_succ k))
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0
    exact (hv k).trans h0
  | node i t₀ t₁ ih₀ ih₁ =>
    intro D hD k
    obtain ⟨hfree, hv₀, hv₁⟩ := hv
    have hD_pos : 1 ≤ D := by simp only [DecisionTree.depth] at hD; omega
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    have hd₀ : t₀.depth ≤ D' := by simp only [DecisionTree.depth] at hD; omega
    have hd₁ : t₁.depth ≤ D' := by simp only [DecisionTree.depth] at hD; omega
    let ρ₀ : PartialAssignment ι := Function.update ρ i (some false)
    let ρ₁ : PartialAssignment ι := Function.update ρ i (some true)
    have hind₀ : ∀ x b, f (ρ₀.fill (Function.update x i b)) = f (ρ₀.fill x) := by
      intro x b
      congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp [ρ₀, PartialAssignment.fill]
      · simp [ρ₀, PartialAssignment.fill, hji]
    have hind₁ : ∀ x b, f (ρ₁.fill (Function.update x i b)) = f (ρ₁.fill x) := by
      intro x b
      congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp [ρ₁, PartialAssignment.fill]
      · simp [ρ₁, PartialAssignment.fill, hji]
    have hcond : (fun x ↦ f (ρ.fill x)) =
        fun x ↦ cond (x i) (f (ρ₁.fill x)) (f (ρ₀.fill x)) := by
      funext x
      cases hx : x i
      · simp only [Bool.cond_false]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp [ρ₀, PartialAssignment.fill, hfree, hx]
        · simp [ρ₀, PartialAssignment.fill, hji]
      · simp only [Bool.cond_true]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp [ρ₁, PartialAssignment.fill, hfree, hx]
        · simp [ρ₁, PartialAssignment.fill, hji]
    rw [hcond]
    cases k with
    | zero =>
      have hstep := fourierL1_cond_zero_le (f₀ := fun x ↦ f (ρ₀.fill x))
        (f₁ := fun x ↦ f (ρ₁.fill x)) hind₀ hind₁
      have h0 := ih₀ hv₀ hd₀ 0
      have h1 := ih₁ hv₁ hd₁ 0
      simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero] at h0 h1 ⊢
      linarith
    | succ k =>
      have hstep := fourierL1_cond_succ_le (f₀ := fun x ↦ f (ρ₀.fill x))
        (f₁ := fun x ↦ f (ρ₁.fill x)) hind₀ hind₁ k
      have ha₀ := ih₀ hv₀ hd₀ (k + 1)
      have ha₁ := ih₁ hv₁ hd₁ (k + 1)
      have hb₀ := ih₀ hv₀ hd₀ k
      have hb₁ := ih₁ hv₁ hd₁ k
      have hsum_comb :
          (∑ j ∈ range (k + 2), (Nat.choose D' j : ℝ) * M (k + 1 - j)) +
          (∑ j ∈ range (k + 1), (Nat.choose D' j : ℝ) * M (k - j)) =
          ∑ j ∈ range (k + 2), (Nat.choose (D' + 1) j : ℝ) * M (k + 1 - j) := by
        rw [sum_range_succ' (f := fun j ↦ (Nat.choose D' j : ℝ) * M (k + 1 - j)) (k + 1),
          sum_range_succ' (f := fun j ↦ (Nat.choose (D' + 1) j : ℝ) * M (k + 1 - j)) (k + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        have hadd : (∑ j ∈ range (k + 1), (Nat.choose D' (j + 1) : ℝ) * M (k - j)) +
            (∑ j ∈ range (k + 1), (Nat.choose D' j : ℝ) * M (k - j)) =
            ∑ j ∈ range (k + 1), (Nat.choose (D' + 1) (j + 1) : ℝ) * M (k - j) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Nat.choose_succ_succ, Nat.cast_add]
          ring
        linarith
      linarith

private def restrictToPTree :
    DecisionTree ι Bool → PartialAssignment ι → DecisionTree ι Unit
  | .leaf _, _ => .leaf ()
  | .node i t₀ t₁, ρ =>
    match ρ i with
    | some false => restrictToPTree t₀ ρ
    | some true => restrictToPTree t₁ ρ
    | none =>
      .node i (restrictToPTree t₀ (Function.update ρ i (some false)))
        (restrictToPTree t₁ (Function.update ρ i (some true)))

omit [Fintype ι] in
private lemma depth_restrictToPTree_le (t : DecisionTree ι Bool) (ρ : PartialAssignment ι) :
    (restrictToPTree t ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf _ => simp [restrictToPTree]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictToPTree, DecisionTree.depth]
    cases ρ i with
    | none =>
      simp only [DecisionTree.depth]
      exact Nat.add_le_add_right (max_le_max (ih₀ _) (ih₁ _)) 1
    | some b =>
      cases b
      · exact (ih₀ ρ).trans ((le_max_left _ _).trans (Nat.le_succ _))
      · exact (ih₁ ρ).trans ((le_max_right _ _).trans (Nat.le_succ _))

omit [Fintype ι] in
private lemma ptreeValid_restrictToPTree (t : DecisionTree ι Bool) (ρ : PartialAssignment ι) :
    PTreeValid (fun ρ' ↦ ∃ c : Bool, ∀ x, t.eval (ρ'.fill x) = c) (restrictToPTree t ρ) ρ := by
  have hlift : ∀ (i : ι) (t₀ t₁ : DecisionTree ι Bool) (b : Bool)
      (pt : DecisionTree ι Unit) (σ : PartialAssignment ι),
      σ i = some b →
      PTreeValid (fun ρ' ↦ ∃ c, ∀ x, (cond b t₁ t₀).eval (ρ'.fill x) = c) pt σ →
      PTreeValid (fun ρ' ↦ ∃ c, ∀ x, (DecisionTree.node i t₀ t₁).eval (ρ'.fill x) = c) pt σ := by
    intro i t₀ t₁ b pt
    induction pt with
    | leaf _ =>
      rintro σ hσ ⟨c, hc⟩
      exact ⟨c, fun x ↦ by
        cases b <;> simpa [DecisionTree.eval, PartialAssignment.fill, hσ] using hc x⟩
    | node j p₀ p₁ jp₀ jp₁ =>
      rintro σ hσ ⟨hj, hp₀, hp₁⟩
      have hji : j ≠ i := fun h ↦ by subst h; simp [hσ] at hj
      exact ⟨hj, jp₀ _ (by simp [hji.symm, hσ]) hp₀, jp₁ _ (by simp [hji.symm, hσ]) hp₁⟩
  induction t generalizing ρ with
  | leaf b => exact ⟨b, fun _ ↦ rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictToPTree]
    cases hρ : ρ i with
    | none =>
      exact ⟨hρ,
        hlift i t₀ t₁ false _ _ (by simp) (ih₀ (Function.update ρ i (some false))),
        hlift i t₀ t₁ true _ _ (by simp) (ih₁ (Function.update ρ i (some true)))⟩
    | some b =>
      cases b
      · exact hlift i t₀ t₁ false _ _ hρ (ih₀ ρ)
      · exact hlift i t₀ t₁ true _ _ hρ (ih₁ ρ)

/-- **Decision tree level-`k` Fourier `L₁` bound**: for any Boolean decision tree `t`,
`fourierL1 (fun x ↦ signVal (t.eval x)) k ≤ Nat.choose t.depth k`. -/
theorem fourierL1_signVal_decisionTree_le (t : DecisionTree ι Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (t.eval x)) k ≤ (Nat.choose t.depth k : ℝ) := by
  let M : ℕ → ℝ := fun r ↦ if r = 0 then 1 else 0
  have hM : ∀ r, 0 ≤ M r := fun r ↦ by dsimp [M]; split_ifs <;> norm_num
  have hv : PTreeValid (fun ρ' ↦ ∀ r, fourierL1 (fun x ↦ signVal (t.eval (ρ'.fill x))) r ≤ M r)
      (restrictToPTree t PartialAssignment.empty) PartialAssignment.empty := by
    refine ptreeValid_mono (fun ρ' ⟨c, hc⟩ r ↦ ?_)
      (ptreeValid_restrictToPTree t PartialAssignment.empty)
    rw [fourierL1_congr (fun x ↦ congrArg signVal (hc x)), fourierL1_const, abs_signVal]
  have hbound := fourierL1_le_of_ptree (f := fun x ↦ signVal (t.eval x)) (M := M) hM hv
    (depth_restrictToPTree_le t PartialAssignment.empty) k
  have hemp : (fun x ↦ signVal (t.eval (PartialAssignment.empty.fill x))) =
      fun x ↦ signVal (t.eval x) := by
    funext x; simp [PartialAssignment.fill_empty]
  rw [hemp] at hbound
  refine hbound.trans_eq ?_
  rw [sum_eq_single k]
  · simp [M]
  · intro j hj hjk
    have hne : k - j ≠ 0 := by have := mem_range.1 hj; omega
    simp [M, hne]
  · intro hk; exact absurd (mem_range.2 (Nat.lt_succ_self k)) hk

theorem fourierL1_signVal_le_choose_complexity (f : (ι → Bool) → Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x)) k ≤ (Nat.choose (DecisionTree.complexity f) k : ℝ) := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.complexity_le_iff.1 (le_refl (DecisionTree.complexity f))
  rw [fourierL1_congr (fun x ↦ congrArg signVal (ht x).symm)]
  exact (fourierL1_signVal_decisionTree_le t k).trans
    (Nat.cast_le.2 (Nat.choose_le_choose k hd))

/-- **Random restriction upper bound on `fourierL1`**:
`p^k * fourierL1 (f ∘ ρ₀.fill) k ≤
  ∑ ρ, randomRestrictionWeight p ρ₀ ρ * fourierL1 (f ∘ ρ.fill) k`. -/
theorem pow_mul_fourierL1_le_sum_randomRestrictionWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ₀ : PartialAssignment ι) (f : (ι → Bool) → ℝ) (k : ℕ) :
    p ^ k * fourierL1 (fun x ↦ f (ρ₀.fill x)) k ≤
      ∑ ρ : PartialAssignment ι,
        randomRestrictionWeight p ρ₀ ρ * fourierL1 (fun x ↦ f (ρ.fill x)) k := by
  unfold fourierL1
  rw [mul_sum]
  calc ∑ S with #S = k, p ^ k * |fourierCoeff (fun x ↦ f (ρ₀.fill x)) S|
      = ∑ S with #S = k, |p ^ #S * fourierCoeff (fun x ↦ f (ρ₀.fill x)) S| := by
        refine sum_congr rfl fun S hS ↦ ?_
        rw [(mem_filter.1 hS).2, abs_mul, abs_of_nonneg (pow_nonneg hp0 k)]
    _ = ∑ S with #S = k,
          |∑ ρ, randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S| := by
        refine sum_congr rfl fun S _ ↦ by rw [sum_randomRestrictionWeight_mul_fourierCoeff]
    _ ≤ ∑ S with #S = k,
          ∑ ρ, |randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S| :=
        sum_le_sum fun S _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ ρ, randomRestrictionWeight p ρ₀ ρ *
          ∑ S with #S = k, |fourierCoeff (fun x ↦ f (ρ.fill x)) S| := by
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (randomRestrictionWeight_nonneg hp0 hp1 ρ₀ ρ)]

/-- **Level-`k` Fourier `L₁` bound for width-`w` DNFs**: for a width-`w` DNF `F` (`w ≥ 1`) with
nodup terms and any base restriction `ρ₀`,
`fourierL1 (fun x ↦ signVal (F.eval (ρ₀.fill x))) k ≤ (32 * w)^k`. -/
private lemma fourierL1_signVal_dnf_fill_le {F : DNF ι} {w : ℕ} (hw : 1 ≤ w)
    (hk : ∀ t ∈ F, t.length ≤ w) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ₀ : PartialAssignment ι) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (F.eval (ρ₀.fill x))) k ≤ (32 * (w : ℝ)) ^ k := by
  cases k with
  | zero =>
    simpa only [pow_zero] using
      fourierL1_zero_le_one_of_abs_le_one (g := fun x ↦ signVal (F.eval (ρ₀.fill x)))
        (fun x ↦ by simp [abs_signVal])
  | succ k =>
    set p : ℝ := 1 / (32 * (w : ℝ))
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hw_pos : (0 : ℝ) < w := by linarith
    have hp_pos : 0 < p := by positivity
    have hp_le : p ≤ 1 := by
      dsimp [p]; rw [div_le_one (by positivity)]; linarith
    have hstep := pow_mul_fourierL1_le_sum_randomRestrictionWeight hp_pos.le hp_le ρ₀
      (fun x ↦ signVal (F.eval x)) (k + 1)
    have hterm (ρ : PartialAssignment ι) :
        fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1) ≤
          ∑ t ∈ Icc (k + 1) (Fintype.card ι),
            if ∃ x, t ≤ F.pathLength ρ x then (Nat.choose (t - 1) k : ℝ) else 0 := by
      set D : ℕ := univ.sup (F.pathLength ρ)
      have hD_le : D ≤ Fintype.card ι :=
        Finset.sup_le fun x _ ↦ (pathLength_le_card_free hnd ρ x).trans (card_le_univ _)
      have htree : fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1) ≤
          (Nat.choose D (k + 1) : ℝ) := by
        rw [fourierL1_congr (fun x ↦ congrArg signVal (DNF.eval_canonicalTree ρ x).symm)]
        exact (fourierL1_signVal_decisionTree_le (F.canonicalTree ρ) (k + 1)).trans
          (Nat.cast_le.2 (Nat.choose_le_choose _ (DNF.depth_canonicalTree_le ρ)))
      refine htree.trans ?_
      rw [choose_eq_sum_Icc (Nat.succ_pos k), Nat.cast_sum]
      have hiff (t : ℕ) : t ≤ D ↔ ∃ x : ι → Bool, t ≤ F.pathLength ρ x := by
        constructor
        · intro hle
          obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (F.pathLength ρ)
          exact ⟨x, hle.trans_eq hx⟩
        · rintro ⟨x, hx⟩
          exact hx.trans (le_sup (f := F.pathLength ρ) (mem_univ x))
      rw [← sum_filter]
      have hsub : Icc (k + 1) D ⊆ (Icc (k + 1) (Fintype.card ι)).filter
          (fun t ↦ ∃ x, t ≤ F.pathLength ρ x) := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_Icc.1 ht
        exact mem_filter.2 ⟨mem_Icc.2 ⟨ht1, ht2.trans hD_le⟩, (hiff t).1 ht2⟩
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum_le : ∑ ρ : PartialAssignment ι,
          randomRestrictionWeight p ρ₀ ρ *
            fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1) ≤ 1 := by
      calc ∑ ρ, randomRestrictionWeight p ρ₀ ρ *
              fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1)
          ≤ ∑ ρ, randomRestrictionWeight p ρ₀ ρ * ∑ t ∈ Icc (k + 1) (Fintype.card ι),
              if ∃ x, t ≤ F.pathLength ρ x then (Nat.choose (t - 1) k : ℝ) else 0 :=
            sum_le_sum fun ρ _ ↦
              mul_le_mul_of_nonneg_left (hterm ρ)
                (randomRestrictionWeight_nonneg hp_pos.le hp_le ρ₀ ρ)
        _ = ∑ t ∈ Icc (k + 1) (Fintype.card ι), (Nat.choose (t - 1) k : ℝ) *
              ∑ ρ with ∃ x, t ≤ F.pathLength ρ x, randomRestrictionWeight p ρ₀ ρ := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun t _ ↦ ?_
            rw [sum_filter]
            refine sum_congr rfl fun ρ _ ↦ ?_
            split_ifs <;> ring
        _ ≤ ∑ t ∈ Icc (k + 1) (Fintype.card ι),
              (Nat.choose (t - 1) k : ℝ) * (1 / 2 : ℝ) ^ t := by
            refine sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left
                (sum_randomRestrictionWeight_pathLength_ge_le hw hk hnd ρ₀ t) (Nat.cast_nonneg _)
        _ ≤ 1 := sum_choose_mul_inv_two_pow_le (k + 1) (Fintype.card ι) (Nat.succ_pos k)
    have hfin := hstep.trans hsum_le
    have hpinv : p ^ (k + 1) * (32 * (w : ℝ)) ^ (k + 1) = 1 := by
      rw [← mul_pow]; dsimp [p]; rw [one_div_mul_cancel (by positivity), one_pow]
    have hpow_pos : 0 < p ^ (k + 1) := pow_pos hp_pos _
    nlinarith [hfin, hpinv]

/-- **Level-`k` Fourier `L₁` bound for width-`w` DNFs**: for a width-`w` DNF `F` (`w ≥ 1`) with
nodup terms, `fourierL1 (fun x ↦ signVal (F.eval x)) k ≤ (32 * w)^k`. -/
theorem fourierL1_signVal_dnf_le {F : DNF ι} {w : ℕ} (hw : 1 ≤ w)
    (hk : ∀ t ∈ F, t.length ≤ w) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (F.eval x)) k ≤ (32 * (w : ℝ)) ^ k := by
  simpa only [PartialAssignment.fill_empty] using
    fourierL1_signVal_dnf_fill_le hw hk hnd PartialAssignment.empty k

end BasicL1

/-! ### Induction on AND/OR depth for unbounded fan-in Boolean circuits -/

section CircuitBound

private lemma sum_pow_mul_pow_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∑ j ∈ range (k + 1), a ^ j * b ^ (k - j) ≤ (a + b) ^ k := by
  rw [add_pow]
  refine sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hc : (1 : ℝ) ≤ (Nat.choose k j : ℝ) := by exact_mod_cast Nat.choose_pos hj_le
  have hprod : 0 ≤ a ^ j * b ^ (k - j) := mul_nonneg (pow_nonneg ha j) (pow_nonneg hb (k - j))
  nlinarith

private lemma fourierL1_program_trace_induction {n g q : ℕ} (hq : 2 ≤ q)
    (p : Program Unbounded.signature n g)
    (hm : #{k : Fin g | (p.lines k).op ≠ .not} ≤ 2 ^ q) :
    ∀ (e b w : ℕ), 1 ≤ w → w ≤ q →
      ∀ (ρ₀ : PartialAssignment (Fin n)),
      (∀ u : Wire n g, p.wireDepthsWith andOrCost u ≤ b →
        DecisionTree.complexity (fun x ↦ p.trace interpretation (ρ₀.fill x) u) ≤ w) →
      ∀ (v : Wire n g), p.wireDepthsWith andOrCost v ≤ b + e + 1 →
      ∀ k : ℕ,
        fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ₀.fill x) v)) k ≤
          (32 * (w : ℝ) * (512 * (q : ℝ)) ^ e) ^ k := by
  intro e
  induction e with
  | zero =>
    intro b w hw _ ρ₀ hbase v hv k
    refine p.wire_induction
      (P := fun v ↦ p.wireDepthsWith andOrCost v ≤ b + 0 + 1 →
        fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ₀.fill x) v)) k ≤
          (32 * (w : ℝ) * (512 * (q : ℝ)) ^ 0) ^ k)
      (fun i _ ↦ ?_) (fun gi ih hgi ↦ ?_) v hv
    · have hdt : DecisionTree.complexity (fun x ↦ p.trace interpretation (ρ₀.fill x) (.input i)) ≤
      w :=
        hbase (.input i) (by simp)
      calc fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ₀.fill x) (.input i))) k
          ≤ (Nat.choose (DecisionTree.complexity
              (fun x ↦ p.trace interpretation (ρ₀.fill x) (.input i))) k : ℝ) :=
            fourierL1_signVal_le_choose_complexity _ k
        _ ≤ (Nat.choose w k : ℝ) := Nat.cast_le.2 (Nat.choose_le_choose k hdt)
        _ ≤ (w : ℝ) ^ k := by
            exact_mod_cast Nat.choose_le_pow w k
        _ ≤ (32 * (w : ℝ) * (512 * (q : ℝ)) ^ 0) ^ k := by
            rw [pow_zero, mul_one]
            exact pow_le_pow_left₀ (Nat.cast_nonneg w) (by linarith [Nat.cast_nonneg (α := ℝ) w]) k
    · by_cases hop : (p.lines gi).op = .not
      · have heq : (fun x ↦ p.trace interpretation (ρ₀.fill x) (.gate gi)) =
            fun x ↦ !p.trace interpretation (ρ₀.fill x) ((p.lines gi).wires ⟨0, by simp [hop]⟩) :=
          funext fun x ↦ (p.trace_gate interpretation (ρ₀.fill x) gi).trans
            (interpretation_of_op_eq_not hop (p.trace interpretation (ρ₀.fill x)))
        rw [fourierL1_congr (fun x ↦ congrArg signVal (congrFun heq x)), fourierL1_signVal_not]
        exact ih ⟨0, by simp [hop]⟩ ((Nat.le_add_right _ _).trans
          ((p.wireDepthsWith_lines_add_le andOrCost gi _).trans hgi))
      · have hargs : ∀ a : Fin (p.lines gi).op.arity,
            Shallow (w + 1) ρ₀ fun x ↦ p.trace interpretation x ((p.lines gi).wires a) := by
          intro a
          have hlt := p.wireDepthsWith_lines_add_le andOrCost gi a
          rw [andOrCost_eq_one_of_ne_not hop] at hlt
          have hdep : p.wireDepthsWith andOrCost ((p.lines gi).wires a) ≤ b := by
            change p.depthsWith andOrCost gi ≤ b + 0 + 1 at hgi
            omega
          exact Nat.lt_succ_of_le (hbase _ hdep)
        obtain ⟨D, negb, hD, heval⟩ := exists_dnf_of_shallow hop hargs
        have hfun : (fun x ↦ signVal (p.trace interpretation (ρ₀.fill x) (.gate gi))) =
            fun x ↦ signVal (DNF.eval x D != negb) := by
          funext x
          have h1 : p.trace interpretation (ρ₀.fill x) (.gate gi) =
              interpretation (p.lines gi).op
                (fun a ↦ p.trace interpretation (ρ₀.fill x) ((p.lines gi).wires a)) :=
            p.trace_gate interpretation (ρ₀.fill x) gi
          rw [h1, heval x]
          cases interpretation (p.lines gi).op
            (fun a ↦ p.trace interpretation (ρ₀.fill x) ((p.lines gi).wires a)) <;>
            cases negb <;> rfl
        rw [hfun, fourierL1_signVal_bne, pow_zero, mul_one]
        exact fourierL1_signVal_dnf_le hw (fun t ht ↦ Nat.lt_succ_iff.1 (hD t ht).1)
          (fun t ht ↦ (hD t ht).2) k
  | succ e ih =>
    intro b w hw hwq ρ₀ hbase v hv k
    let T : Finset (Fin g) :=
      univ.filter fun gi ↦ (p.lines gi).op ≠ .not ∧ p.depthsWith andOrCost gi = b + 1
    have hT_card : #T ≤ 2 ^ q :=
      (card_le_card fun gi hgi ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hgi).2.1⟩).trans hm
    let eT : Fin #T ≃ T := (equivFinOfCardEq rfl).symm
    have hDNF_ex : ∀ r : Fin #T, ∃ (D : DNF (Fin n)) (negb : Bool),
        (∀ t ∈ D, t.length ≤ w ∧ (t.map Prod.fst).Nodup) ∧
        ∀ y : BitString n,
          DNF.eval (ρ₀.fill y) D = (p.eval interpretation (ρ₀.fill y) (eT r).1 != negb) := by
      intro r
      obtain ⟨hop, hdep⟩ := (mem_filter.1 (eT r).2).2
      have hargs : ∀ a : Fin (p.lines (eT r).1).op.arity,
          Shallow (w + 1) ρ₀ fun x ↦ p.trace interpretation x ((p.lines (eT r).1).wires a) := by
        intro a
        have hlt := p.wireDepthsWith_lines_add_le andOrCost (eT r).1 a
        rw [andOrCost_eq_one_of_ne_not hop] at hlt
        exact Nat.lt_succ_of_le (hbase _ (by omega))
      obtain ⟨D, negb, hD, heval⟩ := exists_dnf_of_shallow hop hargs
      refine ⟨D, negb, fun t ht ↦ ⟨Nat.lt_succ_iff.1 (hD t ht).1, (hD t ht).2⟩, fun y ↦ ?_⟩
      rw [heval (ρ₀.fill y)]
      simp only [PartialAssignment.fill_fill_of_extends (PartialAssignment.Extends.refl ρ₀)]
      rw [← p.trace_gate interpretation (ρ₀.fill y) (eT r).1]
      rfl
    choose ℱ negb hℱ_prop hℱ_eval using hDNF_ex
    have hℱ_w : ∀ r, ∀ t ∈ ℱ r, t.length ≤ w := fun r t ht ↦ (hℱ_prop r t ht).1
    have hℱ_nd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup := fun r t ht ↦ (hℱ_prop r t ht).2
    have hq1 : 1 ≤ q := by omega
    set prob : ℝ := 1 / (256 * (w : ℝ))
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hw_pos : (0 : ℝ) < w := by linarith
    have hp_pos : 0 < prob := by positivity
    have hp_le : prob ≤ 1 := by
      dsimp [prob]; rw [div_le_one (by positivity)]; linarith
    have hstep := pow_mul_fourierL1_le_sum_randomRestrictionWeight hp_pos.le hp_le ρ₀
      (fun x ↦ signVal (p.trace interpretation x v)) k
    let M : ℕ → ℝ := fun r ↦ (32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ r
    have hM_nn : ∀ r, 0 ≤ M r := fun r ↦ by dsimp [M]; positivity
    have hρ_bound (ρ : PartialAssignment (Fin n)) (hext : ρ.Extends ρ₀) :
        fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ.fill x) v)) k ≤
          ∑ j ∈ range (k + 1),
            (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ) * M (k - j) := by
      have hvalid_ext :
          PTreeValid (fun ρ' ↦ ρ'.Extends ρ₀ ∧ ∀ r y, (ℱ r).pathLength ρ' y < q)
            (commonPartialTree ℱ q ρ) ρ := by
        have hcomb : ∀ (pt : DecisionTree (Fin n) Unit) (σ : PartialAssignment (Fin n)),
            σ.Extends ρ₀ → PTreeValid (fun ρ' ↦ ∀ r y, (ℱ r).pathLength ρ' y < q) pt σ →
            PTreeValid (fun ρ' ↦ ρ'.Extends ρ₀ ∧ ∀ r y, (ℱ r).pathLength ρ' y < q) pt σ := by
          intro pt
          induction pt with
          | leaf _ => intro σ hσ hP; exact ⟨hσ, hP⟩
          | node i t₀ t₁ ih₀ ih₁ =>
            rintro σ hσ ⟨hi, ht₀, ht₁⟩
            have hext_upd (c : Bool) :
                PartialAssignment.Extends (Function.update σ i (some c)) ρ₀ := by
              intro j b hb
              have hji : j ≠ i := fun h' ↦ by
                subst h'; have := hσ j b hb; simp [hi] at this
              rw [Function.update_of_ne hji]
              exact hσ j b hb
            exact ⟨hi, ih₀ _ (hext_upd false) ht₀, ih₁ _ (hext_upd true) ht₁⟩
        exact hcomb _ ρ hext (ptreeValid_commonPartialTree hℱ_nd hq1 ρ)
      have hvalid_M : PTreeValid
          (fun ρ' ↦ ∀ r, fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ'.fill x) v)) r ≤ M r)
          (commonPartialTree ℱ q ρ) ρ := by
        refine ptreeValid_mono (fun ρ' ⟨hext', hshort⟩ r ↦ ?_) hvalid_ext
        have hbase' : ∀ u : Wire n g, p.wireDepthsWith andOrCost u ≤ b + 1 →
            DecisionTree.complexity (fun x ↦ p.trace interpretation (ρ'.fill x) u) ≤ q := by
          intro u hu
          have hshal : Shallow (q + 1) ρ' fun x ↦ p.trace interpretation x u := by
            refine shallow_trace_of_forall_ne_not (by omega) (fun gi hop hdep ↦ ?_) u hu
            by_cases hleb : p.depthsWith andOrCost gi ≤ b
            · have h1 := hbase (.gate gi) hleb
              have h2 : Shallow (w + 1) ρ₀ fun x ↦ p.eval interpretation x gi :=
                Nat.lt_succ_of_le h1
              exact (h2.of_le (by omega)).mono hext'
            · have heqb : p.depthsWith andOrCost gi = b + 1 := by omega
              have hmemT : gi ∈ T := mem_filter.2 ⟨mem_univ _, hop, heqb⟩
              let idx : Fin #T := eT.symm ⟨gi, hmemT⟩
              have hgi_eq : (eT idx).1 = gi := by simp [idx]
              have hdt : DecisionTree.complexity (fun x ↦ DNF.eval (ρ'.fill x) (ℱ idx)) < q :=
                DNF.complexity_lt_of_forall_pathLength_lt (hshort idx)
              have hfun : (fun x ↦ DNF.eval (ρ'.fill x) (ℱ idx)) =
                  (· != negb idx) ∘ fun x ↦ p.eval interpretation (ρ'.fill x) gi := by
                funext x
                have hf := hℱ_eval idx (ρ'.fill x)
                rw [PartialAssignment.fill_fill_of_extends hext', hgi_eq] at hf
                exact hf
              rw [hfun, complexity_comp_of_injective (by cases negb idx <;> decide)] at hdt
              exact hdt.trans (Nat.lt_succ_self q)
          exact Nat.lt_succ_iff.1 hshal
        exact ih (b + 1) q hq1 le_rfl ρ' hbase' v (by omega) r
      exact fourierL1_le_of_ptree (f := fun x ↦ signVal (p.trace interpretation x v)) (M := M)
        hM_nn hvalid_M le_rfl k
    have hsum_le : ∑ ρ : PartialAssignment (Fin n),
          randomRestrictionWeight prob ρ₀ ρ *
            fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ.fill x) v)) k ≤
        (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ k := by
      calc ∑ ρ, randomRestrictionWeight prob ρ₀ ρ *
              fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ.fill x) v)) k
          ≤ ∑ ρ, randomRestrictionWeight prob ρ₀ ρ *
              ∑ j ∈ range (k + 1),
                (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ) * M (k - j) := by
            refine sum_le_sum fun ρ _ ↦ ?_
            by_cases hext : ρ.Extends ρ₀
            · exact mul_le_mul_of_nonneg_left (hρ_bound ρ hext)
                (randomRestrictionWeight_nonneg hp_pos.le hp_le ρ₀ ρ)
            · rw [randomRestrictionWeight_eq_zero_of_not_extends hext, zero_mul, zero_mul]
        _ = ∑ j ∈ range (k + 1),
              (∑ ρ, randomRestrictionWeight prob ρ₀ ρ *
                (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ)) * M (k - j) := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun ρ _ ↦ by ring
        _ ≤ ∑ j ∈ range (k + 1), (3 * (q : ℝ)) ^ j * M (k - j) := by
            refine sum_le_sum fun j _ ↦ ?_
            have hmom := sum_randomRestrictionWeight_choose_commonPartialTree_depth_le
              (ℱ := ℱ) hT_card hw hq1 hℱ_w hℱ_nd ρ₀ j
            exact mul_le_mul_of_nonneg_right hmom (hM_nn _)
        _ ≤ (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ k :=
            sum_pow_mul_pow_sub_le (by positivity) (by positivity) k
    have hfin := hstep.trans hsum_le
    have hpinv : prob ^ k * (256 * (w : ℝ)) ^ k = 1 := by
      rw [← mul_pow]; dsimp [prob]; rw [one_div_mul_cancel (by positivity), one_pow]
    have hmul_bound : (256 * (w : ℝ)) * (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ≤
        32 * (w : ℝ) * (512 * (q : ℝ)) ^ (e + 1) := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h512 : (1 : ℝ) ≤ (512 * (q : ℝ)) ^ e := one_le_pow₀ (by linarith)
      have hwq_nn : (0 : ℝ) ≤ (w : ℝ) * (q : ℝ) := by positivity
      have hprod : (w : ℝ) * (q : ℝ) ≤ (w : ℝ) * (q : ℝ) * (512 * (q : ℝ)) ^ e := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h512 hwq_nn
      rw [pow_succ']
      nlinarith
    have hpow_pos : 0 < prob ^ k := pow_pos hp_pos k
    have hstep2 : fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ₀.fill x) v)) k ≤
        ((256 * (w : ℝ)) * (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e)) ^ k := by
      rw [mul_pow]
      have h1 : prob ^ k * fourierL1 (fun x ↦ signVal (p.trace interpretation (ρ₀.fill x) v)) k ≤
          prob ^ k * ((256 * (w : ℝ)) ^ k *
            (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ k) := by
        rw [← mul_assoc, hpinv, one_mul]; exact hfin
      exact le_of_mul_le_mul_left h1 hpow_pos
    exact hstep2.trans (pow_le_pow_left₀ (by positivity) hmul_bound k)

private lemma max_two_clog_le_three_log {m : ℕ} (hm : 2 ≤ m) :
    ((max 2 (Nat.clog 2 m) : ℕ) : ℝ) ≤ 3 * Real.log (m : ℝ) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : (2 / 3 : ℝ) < Real.log (m : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hmR)
  rw [Nat.cast_max, Nat.cast_ofNat]
  refine max_le (by linarith) ?_
  by_cases hc : Nat.clog 2 m ≤ 1
  · have : (Nat.clog 2 m : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (m : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow] at h1
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub] at hlog_lt
    nlinarith

/-- **Tal's level-`k` Fourier `L₁` bound for restricted unbounded fan-in circuits**:
if `circ : Circuit Unbounded.signature n 1` computes `f` with AND/OR depth `d ≥ 1` and gate count
`m := circ.size ≥ 2`, then for every partial assignment `ρ₀ : PartialAssignment (Fin n)` and every
`k : ℕ`,
`fourierL1 (fun x ↦ signVal (f (ρ₀.fill x))) k ≤ (32 * (1536 * Real.log circ.size)^(d - 1))^k`. -/
theorem fourierL1_signVal_restrict_le_of_circuit_andOrDepth {n d : ℕ} (hd1 : 1 ≤ d)
    {f : BitString n → Bool} {circ : Circuit Unbounded.signature n 1}
    (hC : circ.Computes Unbounded.interpretation (single f))
    (hd : circ.depthWith Unbounded.andOrCost ≤ d) (hm : 2 ≤ circ.size)
    (ρ₀ : PartialAssignment (Fin n)) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f (ρ₀.fill x))) k ≤
      (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  set q : ℕ := max 2 (Nat.clog 2 circ.size)
  have hq2 : 2 ≤ q := le_max_left _ _
  have hm_pow : #{j : Fin circ.size | (circ.program.lines j).op ≠ .not} ≤ 2 ^ q := by
    calc #{j : Fin circ.size | (circ.program.lines j).op ≠ .not}
        ≤ circ.size := (card_filter_le _ _).trans (by simp)
      _ ≤ 2 ^ Nat.clog 2 circ.size := Nat.le_pow_clog (by norm_num) circ.size
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have hbase : ∀ u : Wire n circ.size, circ.program.wireDepthsWith andOrCost u ≤ 0 →
      DecisionTree.complexity
        (fun x ↦ circ.program.trace interpretation (ρ₀.fill x) u) ≤ 1 := by
    intro u hu
    exact Nat.lt_succ_iff.1
      (shallow_two_trace_of_wireDepthsWith_eq_zero ρ₀ u (Nat.le_zero.1 hu))
  have hv : circ.program.wireDepthsWith andOrCost (circ.outputs 0) ≤ 0 + (d - 1) + 1 := by
    have h1 := (circ.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hd
    omega
  have hind := fourierL1_program_trace_induction hq2 circ.program hm_pow (d - 1) 0 1 le_rfl
    (by omega) ρ₀ hbase (circ.outputs 0) hv k
  have hfun : (fun x ↦ signVal (circ.program.trace interpretation
        (ρ₀.fill x) (circ.outputs 0))) =
      fun x ↦ signVal (f (ρ₀.fill x)) := by
    funext x
    exact congrArg signVal (congrFun (hC (ρ₀.fill x)) 0)
  rw [hfun, Nat.cast_one] at hind
  refine hind.trans ?_
  have hq_le : (q : ℝ) ≤ 3 * Real.log (circ.size : ℝ) := max_two_clog_le_three_log hm
  have hbase_le : 32 * (1 : ℝ) * (512 * (q : ℝ)) ^ (d - 1) ≤
      32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) := by
    rw [mul_one]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by norm_num)
  exact pow_le_pow_left₀ (by positivity) hbase_le k

/-- **Tal's level-`k` Fourier `L₁` bound for bounded-depth unbounded fan-in circuits**
(explicit constants): if `circ : Circuit Unbounded.signature n 1` computes `f` with AND/OR depth
`d ≥ 1` (`circ.depthWith andOrCost ≤ d`) and gate count `m := circ.size ≥ 2`, for every `k : ℕ`,
`fourierL1 (fun x ↦ signVal (f x)) k ≤ (32 * (1536 * Real.log circ.size)^(d - 1))^k`. -/
theorem fourierL1_signVal_le_of_circuit_andOrDepth {n d : ℕ} (hd1 : 1 ≤ d)
    {f : BitString n → Bool} {circ : Circuit Unbounded.signature n 1}
    (hC : circ.Computes Unbounded.interpretation (single f))
    (hd : circ.depthWith Unbounded.andOrCost ≤ d) (hm : 2 ≤ circ.size) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x)) k ≤
      (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  simpa only [PartialAssignment.fill_empty] using
    fourierL1_signVal_restrict_le_of_circuit_andOrDepth hd1 hC hd hm PartialAssignment.empty k

/-- **Tal's level-`k` Fourier `L₁` bound (universal-constant form for `d ≥ 2`)**:
for any unbounded fan-in circuit of AND/OR depth `2 ≤ d` and size `m ≥ 2`,
`fourierL1 (fun x ↦ signVal (f x)) k ≤ ((49152 * Real.log m)^(d - 1))^k`. -/
theorem fourierL1_signVal_le_universal_of_circuit_andOrDepth {n d : ℕ} (hd2 : 2 ≤ d)
    {f : BitString n → Bool} {circ : Circuit Unbounded.signature n 1}
    (hC : circ.Computes Unbounded.interpretation (single f))
    (hd : circ.depthWith Unbounded.andOrCost ≤ d) (hm : 2 ≤ circ.size) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x)) k ≤
      ((49152 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  refine (fourierL1_signVal_le_of_circuit_andOrDepth (by omega) hC hd hm k).trans ?_
  have hlog_nn : 0 ≤ Real.log (circ.size : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ circ.size))
  have h32 : (32 : ℝ) ≤ (32 : ℝ) ^ (d - 1) := by
    calc (32 : ℝ) = 32 ^ 1 := (pow_one 32).symm
      _ ≤ 32 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbase : 32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) ≤
      (49152 * Real.log (circ.size : ℝ)) ^ (d - 1) := by
    calc 32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)
        ≤ 32 ^ (d - 1) * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = (32 * (1536 * Real.log (circ.size : ℝ))) ^ (d - 1) := (mul_pow _ _ _).symm
      _ = (49152 * Real.log (circ.size : ℝ)) ^ (d - 1) := by ring_nf
  exact pow_le_pow_left₀ (by positivity) hbase k

/-- **Tal's Theorem 37(3) (fixed-depth constant form)**: for every depth `d ≥ 1`, there exists
`C > 0` such that for every Boolean function `f : BitString n → Bool` computed by an unbounded
fan-in circuit of AND/OR depth at most `d` and size `m ≥ 2`, and every `k : ℕ`,
`fourierL1 (fun x ↦ signVal (f x)) k ≤ 2 * (C * (Real.log m)^(d - 1))^k`. -/
theorem exists_const_fourierL1_signVal_le_of_circuit_andOrDepth {d : ℕ} (hd1 : 1 ≤ d) :
    ∃ C > 0, ∀ {n : ℕ} {f : BitString n → Bool} {circ : Circuit Unbounded.signature n 1},
      circ.Computes Unbounded.interpretation (single f) →
      circ.depthWith Unbounded.andOrCost ≤ d → 2 ≤ circ.size → ∀ k : ℕ,
        fourierL1 (fun x ↦ signVal (f x)) k ≤
          2 * (C * (Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  refine ⟨32 * (1536 : ℝ) ^ (d - 1), by positivity, fun {n f circ} hC hd hm k ↦ ?_⟩
  have h := fourierL1_signVal_le_of_circuit_andOrDepth hd1 hC hd hm k
  have hlog_nn : 0 ≤ Real.log (circ.size : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ circ.size))
  have heq : 32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) =
      32 * (1536 : ℝ) ^ (d - 1) * (Real.log (circ.size : ℝ)) ^ (d - 1) := by
    rw [mul_pow]; ring
  rw [heq] at h
  have hnn : 0 ≤ (32 * (1536 : ℝ) ^ (d - 1) * (Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
    positivity
  linarith

end CircuitBound

end PaperLib.Computability
