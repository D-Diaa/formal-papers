module

public import PaperLib.Combinatorics.IPSet.NormDivergent
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Combinatorics.Ramsey.GrahamRothschild
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `VIP`-Polynomials, `VIP_{k,r}`, `VIP_{k,r}*`, and `VIP_0*` Sets

This module develops finite discrete set derivatives, $\mathrm{VIP}_r$-polynomials of bounded
degree, the $\mathrm{VIP}_{k,r}$ and $\mathrm{VIP}_{k,r}^*$ set families, and the
$\mathrm{VIP}_0^*$ family on additive commutative groups (Bergelson--Leibman 2018):

1. **Discrete derivatives and $\mathrm{VIP}_r$-polynomials (`PaperLib.Combinatorics`)**:
   - `PaperLib.Combinatorics.discreteDeriv` and `PaperLib.Combinatorics.iteratedDiscreteDeriv`,
     together with the exact alternating inclusion-exclusion sum identity
     `PaperLib.Combinatorics.iteratedDiscreteDeriv_eq_sum`, permutation invariance, empty-block
     vanishing, and evaluation-at-$\emptyset$ reduction
     `PaperLib.Combinatorics.iteratedDiscreteDeriv_eq_sub_empty`.
   - `PaperLib.Combinatorics.IsVIPPolynomial` on arbitrary `[DecidableEq α]` ground sets and its
     `Fin r` specialization `PaperLib.Combinatorics.IsVIPPoly`, equivalent empty-evaluation and
     alternating-sum characterizations, degree monotonicity, additive/module/homomorphism closure,
     pullback along pairwise disjoint set families
     (`PaperLib.Combinatorics.IsVIPPolynomial.comp_biUnion`), and the multivariate polynomial
     theorem `PaperLib.Combinatorics.isVIPPolynomial_mvPolynomial` showing that
     $\alpha \mapsto p(\sum_{i \in \alpha} v_i)$ has $\mathrm{VIP}$-degree at most
     $\mathrm{totalDegree}(p)$.
2. **`VIP_{k,r}`, `VIP_{k,r}*`, and `VIP_0*` families (`PaperLib.Set`)**:
   - `PaperLib.Set.IsVIPkrSet`, `PaperLib.Set.IsVIPkrStar`, and `PaperLib.Set.IsVIP0Star`,
     monotonicity/antitonicity in $(k, r)$, the $k = 0$ and $r = 0$ boundary characterizations, the
     unconditional implications `PaperLib.Set.IsVIP0Star` $\implies \mathrm{IP}_0^*$
     (`PaperLib.Set.IsVIP0Star.exists_isIPrStar`, `PaperLib.Set.IsVIP0Star.isDistinctIPrStar`) and
     `PaperLib.Set.IsVIP0Star` $\implies \mathrm{IP}^*$ (`PaperLib.Set.IsVIP0Star.isIPStar`,
     `PaperLib.Set.IsVIP0Star.isNormDivIPStar`, using
     `PaperLib.Combinatorics.IPSet.NormDivergent`), and the unconditional finite intersection
     property `PaperLib.Set.IsVIP0Star.inter` (with canonical proper filter
     `PaperLib.Set.vip0StarFilter`) proved via the Graham--Rothschild theorem
     (`Combinatorics.ParamWord.exists_mono_in_high_dimension`).
3. **Nontrivial witnesses and strict separations**:
   - Every nontrivial subgroup multiple $m \cdot \mathbb{Z}^d$ ($m \ge 1$) is $\mathrm{VIP}_0^*$
     (`PaperLib.Set.isVIP0Star_smul_univ`).
   - Strict separation of $\mathrm{VIP}_{1,2}$ from $\mathrm{VIP}_{2,2}$ on $\mathbb{Z}$ via
     `{1, 4}` (`PaperLib.Set.isVIPkrSet_pair_one_four_two` and
     `PaperLib.Set.not_isVIPkrSet_pair_one_four_one`).
   - Strict separation of $\mathrm{IP}_2^*$ / $\mathrm{VIP}_{1,2}^*$ / $\mathrm{IP}^*$ from
     $\mathrm{VIP}_0^*$ on $\mathbb{Z}^2$ via the parabola complement `PaperLib.Set.parabolaCompl`
     (`PaperLib.Set.isVIPkrStar_one_two_parabolaCompl`,
     `PaperLib.Set.not_isVIPkrStar_two_parabolaCompl`,
     `PaperLib.Set.exists_isIPrStar_and_isNormDivIPStar_not_isVIP0Star`).

## Main declarations

- `PaperLib.Combinatorics.discreteDeriv`, `PaperLib.Combinatorics.iteratedDiscreteDeriv`,
  `PaperLib.Combinatorics.iteratedDiscreteDeriv_eq_sum`, `PaperLib.Combinatorics.IsVIPPolynomial`,
  `PaperLib.Combinatorics.IsVIPPoly`, `PaperLib.Combinatorics.isVIPPolynomial_iff_eval_empty`,
  `PaperLib.Combinatorics.isVIPPolynomial_iff_sum_empty`,
  `PaperLib.Combinatorics.isVIPPolynomial_zero_iff`, `PaperLib.Combinatorics.IsVIPPolynomial.mono`,
  `PaperLib.Combinatorics.IsVIPPolynomial.comp_biUnion`,
  `PaperLib.Combinatorics.isVIPPolynomial_mvPolynomial`,
  `PaperLib.Combinatorics.isVIPPoly_mvPolynomial`,
  `PaperLib.Combinatorics.isVIPPoly_mvPolynomial_pi`.
- `PaperLib.Set.IsVIPkrSet`, `PaperLib.Set.IsVIPkrStar`, `PaperLib.Set.IsVIP0Star`,
  `PaperLib.Set.IsVIPkrStar.isIPrStar`, `PaperLib.Set.IsVIP0Star.exists_isIPrStar`,
  `PaperLib.Set.IsVIP0Star.isDistinctIPrStar`, `PaperLib.Set.IsVIP0Star.isIPStar`,
  `PaperLib.Set.IsVIP0Star.isNormDivIPStar`, `PaperLib.Set.exists_vipkrSet_ramsey`,
  `PaperLib.Set.IsVIP0Star.inter`, `PaperLib.Set.IsVIP0Star.biInter_finset`,
  `PaperLib.Set.vip0StarFilter`, `PaperLib.Set.vip0StarFilter_neBot`.
- `PaperLib.Set.isVIP0Star_smul_univ`, `PaperLib.Set.parabolaCompl`,
  `PaperLib.Set.isVIPkrStar_one_two_parabolaCompl`,
  `PaperLib.Set.exists_isIPrStar_and_isNormDivIPStar_not_isVIP0Star`.
-/

public section

open scoped Finset

/-! ### 1. Discrete Set Derivatives and `VIP`-Polynomials -/

namespace PaperLib.Combinatorics

section DiscreteDeriv

variable {α H : Type*} [DecidableEq α] [AddCommGroup H]

/-- The `β`-discrete derivative `(D_β φ)(γ) = φ(γ ∪ β) - φ(γ)` of a map `φ : Finset α → H`. -/
@[expose] def discreteDeriv (β : Finset α) (φ : Finset α → H) (γ : Finset α) : H :=
  φ (γ ∪ β) - φ γ

/-- Definitional equality for `PaperLib.Combinatorics.discreteDeriv`. -/
theorem discreteDeriv_def (β : Finset α) (φ : Finset α → H) :
    discreteDeriv β φ = fun γ ↦ φ (γ ∪ β) - φ γ := rfl

/-- Evaluation formula for `PaperLib.Combinatorics.discreteDeriv`. -/
@[simp, grind =] theorem discreteDeriv_apply (β : Finset α) (φ : Finset α → H) (γ : Finset α) :
    discreteDeriv β φ γ = φ (γ ∪ β) - φ γ := rfl

/-- The `∅`-derivative of any map vanishes identically. -/
@[simp] theorem discreteDeriv_empty (φ : Finset α → H) : discreteDeriv ∅ φ = 0 := by
  ext γ; simp

/-- The discrete derivative of a constant map vanishes identically. -/
@[simp] theorem discreteDeriv_const (β : Finset α) (c : H) :
    discreteDeriv β (fun _ : Finset α ↦ c) = 0 := by
  ext γ; simp

/-- Discrete differentiation commutes with pointwise addition. -/
theorem discreteDeriv_add (β : Finset α) (φ ψ : Finset α → H) :
    discreteDeriv β (φ + ψ) = discreteDeriv β φ + discreteDeriv β ψ := by
  ext γ; simp only [discreteDeriv_apply, Pi.add_apply]; abel

/-- Discrete differentiation commutes with pointwise negation. -/
theorem discreteDeriv_neg (β : Finset α) (φ : Finset α → H) :
    discreteDeriv β (-φ) = -discreteDeriv β φ := by
  ext γ; simp only [discreteDeriv_apply, Pi.neg_apply]; abel

/-- Discrete differentiation commutes with pointwise subtraction. -/
theorem discreteDeriv_sub (β : Finset α) (φ ψ : Finset α → H) :
    discreteDeriv β (φ - ψ) = discreteDeriv β φ - discreteDeriv β ψ := by
  ext γ; simp only [discreteDeriv_apply, Pi.sub_apply]; abel

/-- Discrete differentiation commutes with scalar multiplication. -/
theorem discreteDeriv_smul {R : Type*} [DistribSMul R H]
    (β : Finset α) (c : R) (φ : Finset α → H) :
    discreteDeriv β (c • φ) = c • discreteDeriv β φ := by
  ext γ; simp only [discreteDeriv_apply, Pi.smul_apply, smul_sub]

/-- Discrete differentiation commutes for any two sets `β₁, β₂ : Finset α`. -/
theorem discreteDeriv_comm (β₁ β₂ : Finset α) (φ : Finset α → H) (γ : Finset α) :
    discreteDeriv β₁ (discreteDeriv β₂ φ) γ = discreteDeriv β₂ (discreteDeriv β₁ φ) γ := by
  simp only [discreteDeriv_apply, Finset.union_assoc, Finset.union_comm β₁ β₂]
  abel

/-- The iterated discrete derivative `D_{β 0} ⋯ D_{β (m - 1)} φ` along a finite tuple
`β : Fin m → Finset α`. -/
@[expose] def iteratedDiscreteDeriv :
    {m : ℕ} → (Fin m → Finset α) → (Finset α → H) → Finset α → H
  | 0, _, φ => φ
  | _ + 1, β, φ => discreteDeriv (β 0) (iteratedDiscreteDeriv (Fin.tail β) φ)

/-- Zero-order iterated discrete derivative is the identity operator. -/
@[simp] theorem iteratedDiscreteDeriv_zero (β : Fin 0 → Finset α) (φ : Finset α → H) :
    iteratedDiscreteDeriv β φ = φ := rfl

/-- Step recurrence for `PaperLib.Combinatorics.iteratedDiscreteDeriv`. -/
theorem iteratedDiscreteDeriv_succ {m : ℕ} (β : Fin (m + 1) → Finset α) (φ : Finset α → H) :
    iteratedDiscreteDeriv β φ = discreteDeriv (β 0) (iteratedDiscreteDeriv (Fin.tail β) φ) := rfl

/-- First-order iterated discrete derivative coincides with `PaperLib.Combinatorics.discreteDeriv`.
-/
@[simp] theorem iteratedDiscreteDeriv_one (β : Fin 1 → Finset α) (φ : Finset α → H) :
    iteratedDiscreteDeriv β φ = discreteDeriv (β 0) φ := rfl

private lemma finset_fin_succ_sum_split {m : ℕ} {G : Type*} [AddCommGroup G]
    (f : Finset (Fin (m + 1)) → G) :
    ∑ J : Finset (Fin (m + 1)), f J =
      (∑ I : Finset (Fin m), f (insert (0 : Fin (m + 1)) (I.map (Fin.succEmb m)))) +
        ∑ I : Finset (Fin m), f (I.map (Fin.succEmb m)) := by
  classical
  have hpart :
      (Finset.univ : Finset (Finset (Fin (m + 1)))) =
        (Finset.univ.filter fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ J) ∪
          (Finset.univ.filter fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∉ J) := by
    ext J; simp [em]
  have hdisj : Disjoint
      (Finset.univ.filter fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ J)
      (Finset.univ.filter fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∉ J) := by
    rw [Finset.disjoint_left]
    intro J h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · symm
    refine Finset.sum_bij'
      (fun I _ ↦ insert (0 : Fin (m + 1)) (I.map (Fin.succEmb m)))
      (fun J _ ↦ Finset.univ.filter (fun k : Fin m ↦ k.succ ∈ J)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro I _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro _ _; exact Finset.mem_univ _
    · intro I _
      ext k
      simp [Fin.succ_ne_zero]
    · intro J hJ
      have h0 : (0 : Fin (m + 1)) ∈ J := (Finset.mem_filter.mp hJ).2
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp [h0]
      · simp [Fin.succ_ne_zero]
  · symm
    refine Finset.sum_bij'
      (fun I _ ↦ I.map (Fin.succEmb m))
      (fun J _ ↦ Finset.univ.filter (fun k : Fin m ↦ k.succ ∈ J)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro I _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro _ _; exact Finset.mem_univ _
    · intro I _; ext k; simp
    · intro J hJ
      have h0 : (0 : Fin (m + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp [h0]
      · simp

/-- Exact alternating inclusion-exclusion sum identity for `Combinatorics.iteratedDiscreteDeriv`:
`iteratedDiscreteDeriv β φ γ = ∑ I : Finset (Fin m), (-1 : ℤ) ^ (m + I.card) • φ (γ ∪ I.biUnion β)`.
-/
theorem iteratedDiscreteDeriv_eq_sum {m : ℕ} (β : Fin m → Finset α) (φ : Finset α → H)
    (γ : Finset α) :
    iteratedDiscreteDeriv β φ γ =
      ∑ I : Finset (Fin m), (-1 : ℤ) ^ (m + I.card) • φ (γ ∪ I.biUnion β) := by
  induction m generalizing γ with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv, Finset.sum_singleton]; simp
  | succ m ih =>
    rw [iteratedDiscreteDeriv_succ, discreteDeriv_apply, ih (Fin.tail β) (γ ∪ β 0),
      ih (Fin.tail β) γ, finset_fin_succ_sum_split, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      have h0not : (0 : Fin (m + 1)) ∉ I.map (Fin.succEmb m) := by simp
      have hcard : (insert 0 (I.map (Fin.succEmb m))).card = I.card + 1 := by
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
      have hsign : (-1 : ℤ) ^ (m + 1 + (I.card + 1)) = (-1 : ℤ) ^ (m + I.card) := by
        rw [show m + 1 + (I.card + 1) = (m + I.card) + 2 by omega, pow_add]; simp
      have hbi : (insert 0 (I.map (Fin.succEmb m))).biUnion β =
          β 0 ∪ I.biUnion (Fin.tail β) := by
        ext x; simp [Fin.tail]
      rw [hcard, hsign, hbi, Finset.union_assoc]
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hcard : (I.map (Fin.succEmb m)).card = I.card := Finset.card_map _
      have hsign : (-1 : ℤ) ^ (m + 1 + I.card) = -((-1 : ℤ) ^ (m + I.card)) := by
        rw [show m + 1 + I.card = (m + I.card) + 1 by omega, pow_succ, mul_neg_one]
      have hbi : (I.map (Fin.succEmb m)).biUnion β = I.biUnion (Fin.tail β) := by
        ext x; simp [Fin.tail]
      rw [hcard, hsign, neg_zsmul, hbi]

/-- Permuting the derivative blocks `β : Fin m → Finset α` preserves
`Combinatorics.iteratedDiscreteDeriv`. -/
theorem iteratedDiscreteDeriv_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (β : Fin m → Finset α)
    (φ : Finset α → H) (γ : Finset α) :
    iteratedDiscreteDeriv (β ∘ σ) φ γ = iteratedDiscreteDeriv β φ γ := by
  rw [iteratedDiscreteDeriv_eq_sum, iteratedDiscreteDeriv_eq_sum]
  refine Finset.sum_bij (fun I _ ↦ I.image σ) (fun _ _ ↦ Finset.mem_univ _)
    (fun I₁ _ I₂ _ heq ↦ Finset.image_injective σ.injective heq)
    (fun J _ ↦ ⟨J.image σ.symm, Finset.mem_univ _, by ext x; simp⟩) (fun I _ ↦ ?_)
  rw [Finset.card_image_of_injective _ σ.injective]
  have hbi : (I.image σ).biUnion β = I.biUnion (β ∘ σ) := by ext x; simp
  rw [hbi]

/-- If any block `β i` is empty, `Combinatorics.iteratedDiscreteDeriv β φ γ` vanishes. -/
theorem iteratedDiscreteDeriv_eq_zero_of_exists_empty {m : ℕ} {β : Fin m → Finset α}
    (h : ∃ i : Fin m, β i = ∅) (φ : Finset α → H) (γ : Finset α) :
    iteratedDiscreteDeriv β φ γ = 0 := by
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (Fin.pos i₀)).symm⟩
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
  rw [← iteratedDiscreteDeriv_perm σ β φ γ, iteratedDiscreteDeriv_succ]
  have h0 : (β ∘ σ) 0 = ∅ := by simp [σ, hi₀]
  rw [h0, discreteDeriv_empty]; rfl

/-- Additivity of `Combinatorics.iteratedDiscreteDeriv` in the map `φ`. -/
theorem iteratedDiscreteDeriv_add {m : ℕ} (β : Fin m → Finset α) (φ ψ : Finset α → H)
    (γ : Finset α) :
    iteratedDiscreteDeriv β (φ + ψ) γ =
      iteratedDiscreteDeriv β φ γ + iteratedDiscreteDeriv β ψ γ := by
  simp only [iteratedDiscreteDeriv_eq_sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `Combinatorics.iteratedDiscreteDeriv` in `φ`. -/
theorem iteratedDiscreteDeriv_neg {m : ℕ} (β : Fin m → Finset α) (φ : Finset α → H)
    (γ : Finset α) :
    iteratedDiscreteDeriv β (-φ) γ = -iteratedDiscreteDeriv β φ γ := by
  simp only [iteratedDiscreteDeriv_eq_sum, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Subtraction compatibility of `Combinatorics.iteratedDiscreteDeriv` in `φ`. -/
theorem iteratedDiscreteDeriv_sub {m : ℕ} (β : Fin m → Finset α) (φ ψ : Finset α → H)
    (γ : Finset α) :
    iteratedDiscreteDeriv β (φ - ψ) γ =
      iteratedDiscreteDeriv β φ γ - iteratedDiscreteDeriv β ψ γ := by
  simp only [iteratedDiscreteDeriv_eq_sum, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication compatibility of `Combinatorics.iteratedDiscreteDeriv`. -/
theorem iteratedDiscreteDeriv_smul {R : Type*} [DistribSMul R H]
    {m : ℕ} (β : Fin m → Finset α) (c : R) (φ : Finset α → H) (γ : Finset α) :
    iteratedDiscreteDeriv β (c • φ) γ = c • iteratedDiscreteDeriv β φ γ := by
  let f : H →+ H := DistribSMul.toAddMonoidHom H c
  rw [iteratedDiscreteDeriv_eq_sum, iteratedDiscreteDeriv_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ (map_zsmul f _ _).symm

/-- Finite-sum linearity of `Combinatorics.iteratedDiscreteDeriv` in `φ`. -/
theorem iteratedDiscreteDeriv_sum {ι : Type*} (s : Finset ι) {m : ℕ} (β : Fin m → Finset α)
    (φ : ι → Finset α → H) (γ : Finset α) :
    iteratedDiscreteDeriv β (∑ j ∈ s, φ j) γ =
      ∑ j ∈ s, iteratedDiscreteDeriv β (φ j) γ := by
  simp only [iteratedDiscreteDeriv_eq_sum, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- Evaluating an iterated derivative of positive order `k + 1` at `γ` reduces to a difference of
iterated derivatives evaluated at `∅`. -/
theorem iteratedDiscreteDeriv_eq_sub_empty {k : ℕ} (β : Fin (k + 1) → Finset α)
    (φ : Finset α → H) (γ : Finset α) :
    iteratedDiscreteDeriv β φ γ =
      iteratedDiscreteDeriv (Function.update β 0 (γ ∪ β 0)) φ ∅ -
        iteratedDiscreteDeriv (Function.update β 0 γ) φ ∅ := by
  have htail1 : Fin.tail (Function.update β 0 (γ ∪ β 0)) = Fin.tail β := by
    funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have htail2 : Fin.tail (Function.update β 0 γ) = Fin.tail β := by
    funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  rw [iteratedDiscreteDeriv_succ, iteratedDiscreteDeriv_succ, iteratedDiscreteDeriv_succ,
    htail1, htail2]
  simp only [discreteDeriv_apply, Function.update_self, Finset.empty_union]
  abel

end DiscreteDeriv

/-! ### 2. `VIP`-Polynomials and Multivariate Polynomial Degree Bounds -/

section VIPPolynomial

variable {α H : Type*} [DecidableEq α] [AddCommGroup H]

/-- A map `φ : Finset α → H` is a *`VIP`-polynomial of degree at most `k`* if every `(k + 1)`-fold
iterated discrete derivative along pairwise disjoint blocks `β_0, …, β_k` vanishes on all sets `γ`
disjoint from every `β_i`. -/
@[expose] def IsVIPPolynomial (k : ℕ) (φ : Finset α → H) : Prop :=
  ∀ (β : Fin (k + 1) → Finset α), Pairwise (fun i j ↦ Disjoint (β i) (β j)) →
    ∀ γ : Finset α, (∀ i : Fin (k + 1), Disjoint γ (β i)) →
      iteratedDiscreteDeriv β φ γ = 0

/-- Definitional equality for `PaperLib.Combinatorics.IsVIPPolynomial`. -/
theorem isVIPPolynomial_def (k : ℕ) (φ : Finset α → H) :
    IsVIPPolynomial k φ =
      (∀ (β : Fin (k + 1) → Finset α), Pairwise (fun i j ↦ Disjoint (β i) (β j)) →
        ∀ γ : Finset α, (∀ i : Fin (k + 1), Disjoint γ (β i)) →
          iteratedDiscreteDeriv β φ γ = 0) := rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsVIPPolynomial`. -/
@[grind =] theorem isVIPPolynomial_iff {k : ℕ} {φ : Finset α → H} :
    IsVIPPolynomial k φ ↔
      ∀ (β : Fin (k + 1) → Finset α), Pairwise (fun i j ↦ Disjoint (β i) (β j)) →
        ∀ γ : Finset α, (∀ i : Fin (k + 1), Disjoint γ (β i)) →
          iteratedDiscreteDeriv β φ γ = 0 := Iff.rfl

/-- Finite-domain specialization of `PaperLib.Combinatorics.IsVIPPolynomial`: a *`VIP_r`-polynomial
of degree at most `k`* is a map `φ : Finset (Fin r) → H` satisfying `IsVIPPolynomial k φ`. -/
@[expose] def IsVIPPoly (k r : ℕ) (φ : Finset (Fin r) → H) : Prop :=
  IsVIPPolynomial k φ

/-- Definitional equality for `PaperLib.Combinatorics.IsVIPPoly`. -/
theorem isVIPPoly_def (k r : ℕ) (φ : Finset (Fin r) → H) :
    IsVIPPoly k r φ = IsVIPPolynomial k φ := rfl

/-- Equivalence between `PaperLib.Combinatorics.IsVIPPoly` and
`PaperLib.Combinatorics.IsVIPPolynomial`. -/
theorem isVIPPoly_iff_isVIPPolynomial {k r : ℕ} {φ : Finset (Fin r) → H} :
    IsVIPPoly k r φ ↔ IsVIPPolynomial k φ := Iff.rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsVIPPoly`. -/
@[grind =] theorem isVIPPoly_iff {k r : ℕ} {φ : Finset (Fin r) → H} :
    IsVIPPoly k r φ ↔
      ∀ (β : Fin (k + 1) → Finset (Fin r)), Pairwise (fun i j ↦ Disjoint (β i) (β j)) →
        ∀ γ : Finset (Fin r), (∀ i : Fin (k + 1), Disjoint γ (β i)) →
          iteratedDiscreteDeriv β φ γ = 0 := Iff.rfl

/-- A map `φ : Finset α → H` is a `VIP`-polynomial of degree at most `k` if and only if all
`(k + 1)`-fold iterated discrete derivatives along pairwise disjoint blocks vanish at `∅`. -/
theorem isVIPPolynomial_iff_eval_empty {k : ℕ} {φ : Finset α → H} :
    IsVIPPolynomial k φ ↔
      ∀ (β : Fin (k + 1) → Finset α), Pairwise (fun i j ↦ Disjoint (β i) (β j)) →
        iteratedDiscreteDeriv β φ ∅ = 0 := by
  refine ⟨fun h β hβ ↦ h β hβ ∅ fun _ ↦ Finset.disjoint_empty_left _, fun h β hβ γ hγ ↦ ?_⟩
  rw [iteratedDiscreteDeriv_eq_sub_empty]
  have h1 : Pairwise (fun i j ↦
      Disjoint (Function.update β 0 (γ ∪ β 0) i) (Function.update β 0 (γ ∪ β 0) j)) := by
    intro i j hij
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · exact absurd rfl hij
    · simp only [Function.update_self, Function.update_of_ne hj]
      exact Finset.disjoint_union_left.mpr ⟨hγ j, hβ hij⟩
    · simp only [Function.update_of_ne hi, Function.update_self]
      exact Finset.disjoint_union_right.mpr ⟨(hγ i).symm, hβ hij⟩
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]; exact hβ hij
  have h2 : Pairwise (fun i j ↦
      Disjoint (Function.update β 0 γ i) (Function.update β 0 γ j)) := by
    intro i j hij
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · exact absurd rfl hij
    · simp only [Function.update_self, Function.update_of_ne hj]; exact hγ j
    · simp only [Function.update_of_ne hi, Function.update_self]; exact (hγ i).symm
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]; exact hβ hij
  rw [h _ h1, h _ h2, sub_self]

/-- Characterization of `Combinatorics.IsVIPPolynomial` using only nonempty pairwise disjoint
blocks evaluated at `∅`. -/
theorem isVIPPolynomial_iff_nonempty_eval_empty {k : ℕ} {φ : Finset α → H} :
    IsVIPPolynomial k φ ↔
      ∀ (β : Fin (k + 1) → Finset α), (∀ i, (β i).Nonempty) →
        Pairwise (fun i j ↦ Disjoint (β i) (β j)) → iteratedDiscreteDeriv β φ ∅ = 0 := by
  rw [isVIPPolynomial_iff_eval_empty]
  refine ⟨fun h β _ hβ ↦ h β hβ, fun h β hβ ↦ ?_⟩
  by_cases hne : ∀ i, (β i).Nonempty
  · exact h β hne hβ
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    exact iteratedDiscreteDeriv_eq_zero_of_exists_empty ⟨i, hi⟩ φ ∅

/-- Alternating inclusion-exclusion sum characterization of `Combinatorics.IsVIPPolynomial` at `∅`.
-/
theorem isVIPPolynomial_iff_sum_empty {k : ℕ} {φ : Finset α → H} :
    IsVIPPolynomial k φ ↔
      ∀ (β : Fin (k + 1) → Finset α), (∀ i, (β i).Nonempty) →
        Pairwise (fun i j ↦ Disjoint (β i) (β j)) →
          ∑ I : Finset (Fin (k + 1)), (-1 : ℤ) ^ (k + 1 + I.card) • φ (I.biUnion β) = 0 := by
  rw [isVIPPolynomial_iff_nonempty_eval_empty]
  refine forall₃_congr fun β _ _ ↦ ?_
  simp only [iteratedDiscreteDeriv_eq_sum, Finset.empty_union]

/-- A map `φ : Finset α → H` has `VIP`-degree at most `0` if and only if it is constant. -/
theorem isVIPPolynomial_zero_iff {φ : Finset α → H} :
    IsVIPPolynomial 0 φ ↔ ∀ γ : Finset α, φ γ = φ ∅ := by
  rw [isVIPPolynomial_iff_eval_empty]
  constructor
  · intro h γ
    have h0 := h (fun _ ↦ γ) fun i j hij ↦ absurd (Fin.ext (by omega)) hij
    rw [iteratedDiscreteDeriv_one, discreteDeriv_apply, Finset.empty_union] at h0
    exact sub_eq_zero.mp h0
  · intro h β _
    rw [iteratedDiscreteDeriv_one, discreteDeriv_apply, Finset.empty_union, h (β 0), sub_self]

/-- Coordinatewise characterization of `Combinatorics.IsVIPPolynomial` for maps into a product
`ι → H`. -/
theorem isVIPPolynomial_pi_iff {ι : Type*} {k : ℕ} {φ : Finset α → ι → H} :
    IsVIPPolynomial k φ ↔ ∀ j : ι, IsVIPPolynomial k (fun s ↦ φ s j) := by
  simp only [isVIPPolynomial_iff, funext_iff, Pi.zero_apply, iteratedDiscreteDeriv_eq_sum,
    Finset.sum_apply, Pi.smul_apply]
  exact ⟨fun h j β hβ γ hγ ↦ h β hβ γ hγ j, fun h β hβ γ hγ j ↦ h j β hβ γ hγ⟩

/-- Degree monotonicity for `Combinatorics.IsVIPPolynomial`: if `k₁ ≤ k₂`, every `VIP`-polynomial
of degree at most `k₁` has degree at most `k₂`. -/
theorem IsVIPPolynomial.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {φ : Finset α → H}
    (hφ : IsVIPPolynomial k₁ φ) : IsVIPPolynomial k₂ φ := by
  induction hk with
  | refl => exact hφ
  | @step m _ ih =>
    intro β hβ γ hγ
    rw [iteratedDiscreteDeriv_succ, discreteDeriv_apply]
    have htail : Pairwise (fun i j ↦ Disjoint (Fin.tail β i) (Fin.tail β j)) := fun i j hij ↦
      hβ (Fin.succ_injective _ |>.ne hij)
    have h1 : iteratedDiscreteDeriv (Fin.tail β) φ (γ ∪ β 0) = 0 :=
      ih (Fin.tail β) htail (γ ∪ β 0) fun i ↦
        Finset.disjoint_union_left.mpr ⟨hγ i.succ, hβ (Fin.succ_ne_zero i).symm⟩
    have h2 : iteratedDiscreteDeriv (Fin.tail β) φ γ = 0 :=
      ih (Fin.tail β) htail γ fun i ↦ hγ i.succ
    rw [h1, h2, sub_zero]

/-- Degree monotonicity for `Combinatorics.IsVIPPoly`. -/
theorem IsVIPPoly.mono {k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂) {φ : Finset (Fin r) → H}
    (hφ : IsVIPPoly k₁ r φ) : IsVIPPoly k₂ r φ :=
  IsVIPPolynomial.mono hk hφ

/-- Constant maps are `VIP`-polynomials of any degree `k`. -/
theorem isVIPPolynomial_const (k : ℕ) (c : H) : IsVIPPolynomial k (fun _ : Finset α ↦ c) :=
  (isVIPPolynomial_zero_iff.mpr fun _ ↦ rfl).mono (Nat.zero_le k)

/-- The zero map is a `VIP`-polynomial of any degree `k`. -/
theorem isVIPPolynomial_zero (k : ℕ) : IsVIPPolynomial k (0 : Finset α → H) :=
  isVIPPolynomial_const k 0

/-- Sum of `VIP`-polynomials of degree at most `k`. -/
theorem IsVIPPolynomial.add {k : ℕ} {φ ψ : Finset α → H} (hφ : IsVIPPolynomial k φ)
    (hψ : IsVIPPolynomial k ψ) : IsVIPPolynomial k (φ + ψ) := fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_add, hφ β hβ γ hγ, hψ β hβ γ hγ, add_zero]

/-- Negation of a `VIP`-polynomial of degree at most `k`. -/
theorem IsVIPPolynomial.neg {k : ℕ} {φ : Finset α → H} (hφ : IsVIPPolynomial k φ) :
    IsVIPPolynomial k (-φ) := fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_neg, hφ β hβ γ hγ, neg_zero]

/-- Difference of `VIP`-polynomials of degree at most `k`. -/
theorem IsVIPPolynomial.sub {k : ℕ} {φ ψ : Finset α → H} (hφ : IsVIPPolynomial k φ)
    (hψ : IsVIPPolynomial k ψ) : IsVIPPolynomial k (φ - ψ) := fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_sub, hφ β hβ γ hγ, hψ β hβ γ hγ, sub_zero]

/-- Scalar multiple of a `VIP`-polynomial of degree at most `k`. -/
theorem IsVIPPolynomial.smul {R : Type*} [DistribSMul R H]
    {k : ℕ} (c : R) {φ : Finset α → H} (hφ : IsVIPPolynomial k φ) :
    IsVIPPolynomial k (c • φ) := fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_smul, hφ β hβ γ hγ, smul_zero]

/-- Finite sum of `VIP`-polynomials of degree at most `k`. -/
theorem isVIPPolynomial_sum {ι : Type*} (s : Finset ι) {k : ℕ} (φ : ι → Finset α → H)
    (hφ : ∀ j ∈ s, IsVIPPolynomial k (φ j)) : IsVIPPolynomial k (∑ j ∈ s, φ j) :=
  fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_sum]
  exact Finset.sum_eq_zero fun j hj ↦ hφ j hj β hβ γ hγ

/-- Additive group homomorphisms preserve `VIP`-polynomial degree bounds. -/
theorem IsVIPPolynomial.map {H' : Type*} [AddCommGroup H'] (f : H →+ H') {k : ℕ}
    {φ : Finset α → H} (hφ : IsVIPPolynomial k φ) : IsVIPPolynomial k (f ∘ φ) :=
  fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_eq_sum]
  have hmap :
      (∑ I : Finset (Fin (k + 1)), (-1 : ℤ) ^ (k + 1 + I.card) • f (φ (γ ∪ I.biUnion β))) =
        f (iteratedDiscreteDeriv β φ γ) := by
    rw [iteratedDiscreteDeriv_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun I _ ↦ (map_zsmul f _ _).symm
  change (∑ I : Finset (Fin (k + 1)),
    (-1 : ℤ) ^ (k + 1 + I.card) • f (φ (γ ∪ I.biUnion β))) = 0
  rw [hmap, hφ β hβ γ hγ, map_zero]

/-- Pullback along any pairwise disjoint family `D : ι → Finset α` preserves `IsVIPPolynomial`. -/
theorem IsVIPPolynomial.comp_biUnion {ι : Type*} [DecidableEq ι] {k : ℕ} {φ : Finset α → H}
    (hφ : IsVIPPolynomial k φ) {D : ι → Finset α}
    (hD : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    IsVIPPolynomial k (fun s : Finset ι ↦ φ (s.biUnion D)) := fun β hβ γ hγ ↦ by
  rw [iteratedDiscreteDeriv_eq_sum]
  have hdisj_bi : ∀ {s t : Finset ι}, Disjoint s t → Disjoint (s.biUnion D) (t.biUnion D) := by
    intro s t hst
    rw [Finset.disjoint_left]
    intro x hxs hxt
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hxs
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxt
    have hab : a = b := by
      by_contra hne
      exact Finset.disjoint_left.mp (hD hne) hxa hxb
    exact Finset.disjoint_left.mp hst ha (hab ▸ hb)
  have h0 := hφ (fun i ↦ (β i).biUnion D) (fun i j hij ↦ hdisj_bi (hβ hij)) (γ.biUnion D)
    fun i ↦ hdisj_bi (hγ i)
  rw [iteratedDiscreteDeriv_eq_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 2
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, haγ | ⟨j, hj, haβ⟩, hxa⟩
    · exact Or.inl ⟨a, haγ, hxa⟩
    · exact Or.inr ⟨j, hj, a, haβ, hxa⟩
  · rintro (⟨a, haγ, hxa⟩ | ⟨j, hj, a, haβ, hxa⟩)
    · exact ⟨a, Or.inl haγ, hxa⟩
    · exact ⟨a, Or.inr ⟨j, hj, haβ⟩, hxa⟩

/-- Pullback along an embedding `e : ι ↪ α` preserves `IsVIPPolynomial`. -/
theorem IsVIPPolynomial.comp_map {ι : Type*} [DecidableEq ι] {k : ℕ} {φ : Finset α → H}
    (hφ : IsVIPPolynomial k φ) (e : ι ↪ α) :
    IsVIPPolynomial k (fun s : Finset ι ↦ φ (s.map e)) := by
  have hD : Pairwise (fun i j : ι ↦ Disjoint ({e i} : Finset α) {e j}) := fun i j hij ↦
    Finset.disjoint_singleton.mpr fun heq ↦ hij (e.injective heq)
  have heq : (fun s : Finset ι ↦ φ (s.map e)) = fun s ↦ φ (s.biUnion fun i ↦ {e i}) :=
    funext fun s ↦ congrArg φ (by ext x; simp [eq_comm])
  rw [heq]
  exact hφ.comp_biUnion hD

/-- Restriction along `Fin.castLE` preserves `Combinatorics.IsVIPPoly`. -/
theorem IsVIPPoly.castLE {k r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {φ : Finset (Fin r₂) → H}
    (hφ : IsVIPPoly k r₂ φ) :
    IsVIPPoly k r₁ (fun s : Finset (Fin r₁) ↦ φ (s.map (Fin.castLEEmb hle))) :=
  IsVIPPolynomial.comp_map hφ (Fin.castLEEmb hle)

section MvPolynomial

/-- Alternating subset sum over the entire powerset of a nonempty `Finset` vanishes. -/
lemma sum_powerset_neg_one_pow {ι : Type*} {A : Finset ι} (hA : A.Nonempty) :
    ∑ J ∈ A.powerset, (-1 : ℤ) ^ J.card = 0 := by
  classical
  obtain ⟨x, hx⟩ := hA
  let B : Finset ι := A.erase x
  have hAB : insert x B = A := Finset.insert_erase hx
  have hxB : x ∉ B := Finset.notMem_erase x A
  rw [← hAB, Finset.powerset_insert]
  have hdisj : Disjoint B.powerset (B.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro J hJ1 hJ2
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJ2
    exact Finset.notMem_mono (Finset.mem_powerset.mp hJ1) hxB (Finset.mem_insert_self _ _)
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · have hstep : ∑ K ∈ B.powerset, (-1 : ℤ) ^ (insert x K).card =
        -∑ K ∈ B.powerset, (-1 : ℤ) ^ K.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hxK : x ∉ K := Finset.notMem_mono (Finset.mem_powerset.mp hK) hxB
      rw [Finset.card_insert_of_notMem hxK, pow_succ, mul_neg_one]
    rw [hstep, add_neg_cancel]
  · intro K₁ hK₁ K₂ hK₂ heq
    have hx₁ : x ∉ K₁ := Finset.notMem_mono (Finset.mem_powerset.mp hK₁) hxB
    have hx₂ : x ∉ K₂ := Finset.notMem_mono (Finset.mem_powerset.mp hK₂) hxB
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using congrArg (fun S ↦ S.erase x) heq

/-- Alternating subset sum over all supersets of a proper subset `U ≠ Finset.univ` vanishes. -/
lemma sum_filter_subset_neg_one_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Finset ι}
    (hU : U ≠ Finset.univ) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset ι ↦ U ⊆ I), (-1 : ℤ) ^ I.card = 0 := by
  let A : Finset ι := Finset.univ \ U
  have hA : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hU (Finset.eq_univ_iff_forall.mpr fun x ↦ hemp (Finset.mem_univ x))
  have hsum :
      ∑ I ∈ Finset.univ.filter (fun I : Finset ι ↦ U ⊆ I), (-1 : ℤ) ^ I.card =
        ∑ J ∈ A.powerset, (-1 : ℤ) ^ (U.card + J.card) := by
    refine Finset.sum_bij' (fun I _ ↦ I \ U) (fun J _ ↦ U ∪ J) ?_ ?_ ?_ ?_ ?_
    · intro I _; rw [Finset.mem_powerset, Finset.subset_sdiff]
      exact ⟨Finset.subset_univ _, disjoint_sdiff_self_left⟩
    · intro J _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro I hI; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2
    · intro J hJ
      exact Finset.union_sdiff_cancel_left <| Finset.disjoint_left.mpr fun x hxU hxJ ↦
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hJ hxJ)).2 hxU
    · intro I hI
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2]
  rw [hsum]
  have hfact :
      ∑ J ∈ A.powerset, (-1 : ℤ) ^ (U.card + J.card) =
        (-1 : ℤ) ^ U.card * ∑ J ∈ A.powerset, (-1 : ℤ) ^ J.card := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ pow_add (-1 : ℤ) U.card J.card
  rw [hfact, sum_powerset_neg_one_pow hA, mul_zero]

private lemma prod_list_map_eq_prod_fin {σ R : Type*} [CommMonoid R] (l : List σ)
    (f : σ → R) :
    (l.map f).prod = ∏ r : Fin l.length, f l[r.1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun r : Fin (t.length + 1) ↦ f (a :: t)[r.1])

/-- A product of `t` additive set functions `s ↦ ∑ a ∈ s, L r a` is a `VIP`-polynomial of degree
at most `k` whenever `t ≤ k`. -/
theorem isVIPPolynomial_prod_linear {R : Type*} [CommRing R] {t k : ℕ} (htk : t ≤ k)
    (L : Fin t → α → R) :
    IsVIPPolynomial k (fun s : Finset α ↦ ∏ r : Fin t, ∑ a ∈ s, L r a) := by
  intro β hβ γ hγ
  rw [iteratedDiscreteDeriv_eq_sum]
  let g : Fin t → Option (Fin (k + 1)) → R := fun r o ↦ match o with
    | none => ∑ a ∈ γ, L r a
    | some i => ∑ a ∈ β i, L r a
  have hprod_I : ∀ I : Finset (Fin (k + 1)),
      (∏ r : Fin t, ∑ a ∈ γ ∪ I.biUnion β, L r a) =
        ∑ f : Fin t → Option (Fin (k + 1)),
          (if ∀ r : Fin t, ∀ i : Fin (k + 1), f r = some i → i ∈ I then
            ∏ r : Fin t, g r (f r) else 0) := by
    intro I
    let S_I : Finset (Option (Fin (k + 1))) :=
      insert none (I.map ⟨some, Option.some_injective _⟩)
    have hsum_r : ∀ r : Fin t,
        (∑ a ∈ γ ∪ I.biUnion β, L r a) = ∑ o ∈ S_I, g r o := by
      intro r
      have hdisj1 : Disjoint γ (I.biUnion β) :=
        Finset.disjoint_left.mpr fun a ha hbi ↦
          let ⟨i, _, hai⟩ := Finset.mem_biUnion.mp hbi
          Finset.disjoint_left.mp (hγ i) ha hai
      rw [Finset.sum_union hdisj1, Finset.sum_biUnion (fun i _ j _ hij ↦ hβ hij)]
      have hnone : none ∉ I.map ⟨some, Option.some_injective _⟩ := by simp
      dsimp only [S_I]
      rw [Finset.sum_insert hnone, Finset.sum_map]
      rfl
    calc
      (∏ r : Fin t, ∑ a ∈ γ ∪ I.biUnion β, L r a)
        = ∏ r : Fin t, ∑ o ∈ S_I, g r o := Finset.prod_congr rfl fun r _ ↦ hsum_r r
      _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin t ↦ S_I), ∏ r : Fin t, g r (f r) :=
          Finset.prod_univ_sum (fun _ : Fin t ↦ S_I) g
      _ = ∑ f : Fin t → Option (Fin (k + 1)),
            (if f ∈ Fintype.piFinset (fun _ : Fin t ↦ S_I) then
              ∏ r : Fin t, g r (f r) else 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext f; simp
      _ = ∑ f : Fin t → Option (Fin (k + 1)),
            (if ∀ r : Fin t, ∀ i : Fin (k + 1), f r = some i → i ∈ I then
              ∏ r : Fin t, g r (f r) else 0) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          congr 1; apply propext
          simp only [Fintype.mem_piFinset, S_I, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hf r i hfr
            rcases hf r with hnone | ⟨j, hj, hjeq⟩
            · rw [hfr] at hnone; cases hnone
            · rw [hfr] at hjeq; cases hjeq; exact hj
          · intro hf r
            cases hfr : f r with
            | none => exact Or.inl rfl
            | some i => exact Or.inr ⟨i, hf r i hfr, rfl⟩
  simp_rw [hprod_I, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  let tag : Fin t → Finset (Fin (k + 1)) := fun r ↦ match f r with
    | none => ∅
    | some i => {i}
  let active : Finset (Fin (k + 1)) := Finset.univ.biUnion tag
  have hact_iff : ∀ I : Finset (Fin (k + 1)),
      (∀ r : Fin t, ∀ i : Fin (k + 1), f r = some i → i ∈ I) ↔ active ⊆ I := by
    intro I
    simp only [active, Finset.biUnion_subset_iff_forall_subset, Finset.mem_univ, forall_true_left]
    constructor
    · intro h r
      cases hfr : f r
      · simp only [tag, hfr]; exact Finset.empty_subset I
      · simp only [tag, hfr]; exact Finset.singleton_subset_iff.mpr (h r _ hfr)
    · intro h r i hfr; have hr := h r; simp only [tag, hfr, Finset.singleton_subset_iff] at hr
      exact hr
  have hact_card : active.card ≤ t := by
    calc
      active.card ≤ ∑ r : Fin t, (tag r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin t, 1 := Finset.sum_le_sum fun r _ ↦ by
          cases hfr : f r <;> simp [tag, hfr]
      _ = t := by simp
  have hact_ne : active ≠ Finset.univ := fun heq ↦ by
    have : active.card = k + 1 := by rw [heq, Finset.card_univ, Fintype.card_fin]
    omega
  have hsplit :
      ∑ I : Finset (Fin (k + 1)), (-1 : ℤ) ^ (k + 1 + I.card) •
          (if ∀ r : Fin t, ∀ i : Fin (k + 1), f r = some i → i ∈ I then
            ∏ r : Fin t, g r (f r) else 0) =
        ((-1 : ℤ) ^ (k + 1) *
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k + 1)) ↦ active ⊆ I),
            (-1 : ℤ) ^ I.card) • (∏ r : Fin t, g r (f r)) := by
    simp_rw [hact_iff, smul_ite, smul_zero, ← Finset.sum_filter, ← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ ↦ pow_add (-1 : ℤ) (k + 1) I.card
  rw [hsplit, sum_filter_subset_neg_one_pow hact_ne, mul_zero, zero_zsmul]

private lemma finsupp_prod_pow_eq_multiset_prod {σ R : Type*} [CommMonoid R] (d : σ →₀ ℕ)
    (x : σ → R) :
    d.prod (fun i e ↦ x i ^ e) = (d.toMultiset.map x).prod := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i e d _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.toMultiset_add, Multiset.map_add,
      Multiset.prod_add, ih, Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_singleton, Multiset.prod_singleton]

/-- For any multivariate polynomial `p : MvPolynomial σ R` over a commutative ring `R` and any
`v : α → σ → R`, the finite-sum evaluation map `s ↦ MvPolynomial.eval (∑ a ∈ s, v a) p` is a
`VIP`-polynomial of degree at most `p.totalDegree`. -/
theorem isVIPPolynomial_mvPolynomial {σ R : Type*} [CommRing R] (p : MvPolynomial σ R)
    (v : α → σ → R) :
    IsVIPPolynomial p.totalDegree (fun s : Finset α ↦ MvPolynomial.eval (∑ a ∈ s, v a) p) := by
  have heval : (fun s : Finset α ↦ MvPolynomial.eval (∑ a ∈ s, v a) p) =
      ∑ d ∈ p.support, fun s : Finset α ↦ p.coeff d • ∏ i ∈ d.support, (∑ a ∈ s, v a i) ^ d i := by
    ext s
    rw [Finset.sum_apply, MvPolynomial.eval_eq]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [smul_eq_mul]
  rw [heval]
  refine isVIPPolynomial_sum p.support _ fun d hd ↦ ?_
  have hcard : d.toMultiset.card ≤ p.totalDegree := by
    rw [Finsupp.card_toMultiset]
    exact MvPolynomial.le_totalDegree hd
  refine IsVIPPolynomial.smul (p.coeff d) ?_
  obtain ⟨l, hl⟩ := Quotient.exists_rep d.toMultiset
  have hlen : l.length = d.toMultiset.card := by simp [← hl]
  have hfun :
      (fun s : Finset α ↦ ∏ i ∈ d.support, (∑ a ∈ s, v a i) ^ d i) =
        fun s : Finset α ↦ ∏ r : Fin l.length, ∑ a ∈ s, v a l[r.1] := by
    ext s
    have hprod : (∏ i ∈ d.support, (∑ a ∈ s, v a i) ^ d i) =
        (d.toMultiset.map fun i ↦ ∑ a ∈ s, v a i).prod :=
      finsupp_prod_pow_eq_multiset_prod d fun i ↦ ∑ a ∈ s, v a i
    rw [hprod, ← hl]
    change (l.map fun i ↦ ∑ a ∈ s, v a i).prod = _
    rw [prod_list_map_eq_prod_fin]
  rw [hfun]
  exact isVIPPolynomial_prod_linear (hlen ▸ hcard) (fun r a ↦ v a l[r.1])

/-- Finite-domain specialization of `Combinatorics.isVIPPolynomial_mvPolynomial`. -/
theorem isVIPPoly_mvPolynomial {σ R : Type*} [CommRing R] (r : ℕ) (p : MvPolynomial σ R)
    (v : Fin r → σ → R) :
    IsVIPPoly p.totalDegree r (fun s : Finset (Fin r) ↦ MvPolynomial.eval (∑ a ∈ s, v a) p) :=
  isVIPPolynomial_mvPolynomial p v

/-- Vector-valued multivariate polynomials yield `VIP_r`-polynomials of degree at most the
maximum total degree of their coordinate polynomials. -/
theorem isVIPPoly_mvPolynomial_pi {d' : ℕ} {σ R : Type*} [CommRing R] (r : ℕ)
    (p : Fin d' → MvPolynomial σ R) (v : Fin r → σ → R) :
    IsVIPPoly (Finset.univ.sup fun j ↦ (p j).totalDegree) r
      (fun s : Finset (Fin r) ↦ fun j ↦ MvPolynomial.eval (∑ a ∈ s, v a) (p j)) := by
  rw [isVIPPoly_iff_isVIPPolynomial, isVIPPolynomial_pi_iff]
  intro j
  exact (isVIPPolynomial_mvPolynomial (p j) v).mono
    (Finset.le_sup (f := fun j ↦ (p j).totalDegree) (Finset.mem_univ j))

end MvPolynomial

end VIPPolynomial

end PaperLib.Combinatorics

/-! ### 3. `VIP_{k,r}`, `VIP_{k,r}*`, and `VIP_0*` Families -/

namespace PaperLib.Set

open _root_.Set

section VIPFamilies

variable {H : Type*} [AddCommGroup H]

/-- A subset `D : Set H` is a *`VIP_{k,r}`-set* if it contains all nonempty image values
`{φ α | α : Finset (Fin r), α.Nonempty}` of some `VIP_r`-polynomial `φ` of degree at most `k`
with `φ ∅ = 0`. -/
@[expose] def IsVIPkrSet (k r : ℕ) (D : Set H) : Prop :=
  ∃ φ : Finset (Fin r) → H,
    PaperLib.Combinatorics.IsVIPPoly k r φ ∧ φ ∅ = 0 ∧
      {x : H | ∃ α : Finset (Fin r), α.Nonempty ∧ φ α = x} ⊆ D

/-- Definitional equality for `PaperLib.Set.IsVIPkrSet`. -/
theorem isVIPkrSet_def (k r : ℕ) (D : Set H) :
    IsVIPkrSet k r D =
      (∃ φ : Finset (Fin r) → H,
        PaperLib.Combinatorics.IsVIPPoly k r φ ∧ φ ∅ = 0 ∧
          {x : H | ∃ α : Finset (Fin r), α.Nonempty ∧ φ α = x} ⊆ D) := rfl

/-- Unfolding equivalence for `PaperLib.Set.IsVIPkrSet`. -/
@[grind =] theorem isVIPkrSet_iff {k r : ℕ} {D : Set H} :
    IsVIPkrSet k r D ↔
      ∃ φ : Finset (Fin r) → H,
        PaperLib.Combinatorics.IsVIPPoly k r φ ∧ φ ∅ = 0 ∧
          {x : H | ∃ α : Finset (Fin r), α.Nonempty ∧ φ α = x} ⊆ D := Iff.rfl

/-- Supersets of `VIP_{k,r}`-sets are `VIP_{k,r}`-sets. -/
theorem IsVIPkrSet.mono {k r : ℕ} {D₁ D₂ : Set H} (hD : IsVIPkrSet k r D₁) (hsub : D₁ ⊆ D₂) :
    IsVIPkrSet k r D₂ :=
  let ⟨φ, hpoly, h0, hφ⟩ := hD; ⟨φ, hpoly, h0, hφ.trans hsub⟩

/-- Monotonicity in `k`: every `VIP_{k₁,r}`-set is a `VIP_{k₂,r}`-set for `k₁ ≤ k₂`. -/
theorem IsVIPkrSet.mono_k {k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂) {D : Set H} (hD : IsVIPkrSet k₁ r D) :
    IsVIPkrSet k₂ r D :=
  let ⟨φ, hpoly, h0, hφ⟩ := hD; ⟨φ, hpoly.mono hk, h0, hφ⟩

/-- Antitonicity in `r`: every `VIP_{k,r₂}`-set is a `VIP_{k,r₁}`-set for `r₁ ≤ r₂`. -/
theorem IsVIPkrSet.anti_r {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {D : Set H} (hD : IsVIPkrSet k r₂ D) :
    IsVIPkrSet k r₁ D := by
  obtain ⟨φ, hpoly, h0, hφ⟩ := hD
  refine ⟨fun s ↦ φ (s.map (Fin.castLEEmb hr)), hpoly.castLE hr, by simp [h0], ?_⟩
  rintro x ⟨α, hα, rfl⟩
  exact hφ ⟨α.map (Fin.castLEEmb hr), hα.map, rfl⟩

/-- At `r = 0`, the empty set is a `VIP_{k,0}`-set. -/
theorem isVIPkrSet_empty_zero (k : ℕ) : IsVIPkrSet k 0 (∅ : Set H) := by
  refine ⟨fun _ ↦ 0, PaperLib.Combinatorics.isVIPPolynomial_zero k, rfl, ?_⟩
  rintro _ ⟨α, ⟨i, _⟩, _⟩
  exact Fin.elim0 i

/-- For `0 < r`, the empty set is not a `VIP_{k,r}`-set. -/
theorem not_isVIPkrSet_empty_of_pos (k : ℕ) {r : ℕ} (hr : 0 < r) :
    ¬ IsVIPkrSet k r (∅ : Set H) := by
  rintro ⟨_, _, _, hsub⟩
  exact _root_.Set.notMem_empty _ (hsub ⟨{⟨0, hr⟩}, Finset.singleton_nonempty _, rfl⟩)

/-- For `0 < r`, `IsVIPkrSet 0 r D` holds if and only if `(0 : H) ∈ D`. -/
theorem isVIPkrSet_zero_left_iff {r : ℕ} (hr : 0 < r) {D : Set H} :
    IsVIPkrSet 0 r D ↔ (0 : H) ∈ D := by
  constructor
  · rintro ⟨φ, hpoly, h0, hsub⟩
    rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial,
      PaperLib.Combinatorics.isVIPPolynomial_zero_iff] at hpoly
    have hval : φ {⟨0, hr⟩} = 0 := (hpoly {⟨0, hr⟩}).trans h0
    exact hval ▸ hsub ⟨{⟨0, hr⟩}, Finset.singleton_nonempty _, rfl⟩
  · intro h0D
    exact ⟨fun _ ↦ 0, PaperLib.Combinatorics.isVIPPolynomial_zero 0, rfl,
      fun _ ⟨_, _, h⟩ ↦ h ▸ h0D⟩

private lemma isVIPPoly_one_two_add {φ : Finset (Fin 2) → H}
    (hpoly : PaperLib.Combinatorics.IsVIPPoly 1 2 φ) (h0 : φ ∅ = 0) :
    φ ({0, 1} : Finset (Fin 2)) = φ {0} + φ {1} := by
  rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial] at hpoly
  let β : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hβ : Pairwise (fun i j ↦ Disjoint (β i) (β j)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [β]
  have hder := hpoly β hβ ∅ (fun _ ↦ Finset.disjoint_empty_left _)
  rw [PaperLib.Combinatorics.iteratedDiscreteDeriv_eq_sum] at hder
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hder
  simp only [Finset.empty_union, Finset.card_empty, add_zero, Finset.biUnion_empty, h0,
    Finset.card_singleton, Finset.singleton_biUnion, Finset.biUnion_insert, hcard01] at hder
  have hpow2 : (-1 : ℤ) ^ 2 = 1 := by decide
  have hpow3 : (-1 : ℤ) ^ 3 = -1 := by decide
  have hpow4 : (-1 : ℤ) ^ 4 = 1 := by decide
  have hβ0 : β 0 = {0} := rfl
  have hβ1 : β 1 = {1} := rfl
  rw [hpow2, hpow3, hpow4, hβ0, hβ1] at hder
  simp only [smul_zero, zero_add, neg_smul, one_zsmul, Finset.singleton_union] at hder
  exact eq_of_sub_eq_zero (by rw [← hder]; abel)

/-- Every `IP_r`-set in `H` (`_root_.Set.IsIPrSet`) is a `VIP_{1,r}`-set. -/
theorem IsIPrSet.isVIPkrSet_one {r : ℕ} {D : Set H} (hD : D.IsIPrSet r) :
    IsVIPkrSet 1 r D := by
  obtain ⟨x, hx⟩ := hD
  let φ : Finset (Fin r) → H := fun α ↦ ∑ i ∈ α, x i
  have hpoly : PaperLib.Combinatorics.IsVIPPoly 1 r φ := by
    rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial]
    intro β hβ γ hγ
    rw [PaperLib.Combinatorics.iteratedDiscreteDeriv_eq_sum]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, add_zero, Finset.biUnion_empty, Finset.union_empty,
      Finset.card_singleton, Finset.singleton_biUnion, Finset.biUnion_insert, hcard01]
    have hpow2 : (-1 : ℤ) ^ 2 = 1 := by decide
    have hpow3 : (-1 : ℤ) ^ 3 = -1 := by decide
    have hpow4 : (-1 : ℤ) ^ 4 = 1 := by decide
    rw [hpow2, hpow3, hpow4]
    have hdisj01 : Disjoint (β 0) (β 1) := hβ (by decide)
    have hdisj_g01 : Disjoint γ (β 0 ∪ β 1) := Finset.disjoint_union_right.mpr ⟨hγ 0, hγ 1⟩
    simp only [φ, neg_smul, one_zsmul]
    rw [Finset.sum_union (hγ 0), Finset.sum_union (hγ 1), Finset.sum_union hdisj_g01,
      Finset.sum_union hdisj01]
    abel
  exact ⟨φ, hpoly, Finset.sum_empty,
    fun _ ⟨α, hα, h⟩ ↦ h ▸ hx _ (Hindman.fsFin_iff_exists_finsetSum.mpr ⟨α, hα, rfl⟩)⟩

/-- Every `IP_r`-set in `H` is a `VIP_{k,r}`-set for all `1 ≤ k`. -/
theorem IsIPrSet.isVIPkrSet {k r : ℕ} (hk : 1 ≤ k) {D : Set H} (hD : D.IsIPrSet r) :
    IsVIPkrSet k r D :=
  (IsIPrSet.isVIPkrSet_one hD).mono_k hk

/-- A subset `E : Set H` is a *`VIP_{k,r}*`-set* if it intersects every `VIP_{k,r}`-set in `H`. -/
@[expose] def IsVIPkrStar (k r : ℕ) (E : Set H) : Prop :=
  ∀ ⦃D : Set H⦄, IsVIPkrSet k r D → (E ∩ D).Nonempty

/-- Definitional equality for `PaperLib.Set.IsVIPkrStar`. -/
theorem isVIPkrStar_def (k r : ℕ) (E : Set H) :
    IsVIPkrStar k r E = (∀ ⦃D : Set H⦄, IsVIPkrSet k r D → (E ∩ D).Nonempty) := rfl

/-- Unfolding equivalence for `PaperLib.Set.IsVIPkrStar`. -/
@[grind =] theorem isVIPkrStar_iff {k r : ℕ} {E : Set H} :
    IsVIPkrStar k r E ↔ ∀ ⦃D : Set H⦄, IsVIPkrSet k r D → (E ∩ D).Nonempty := Iff.rfl

/-- Supersets of `VIP_{k,r}*`-sets are `VIP_{k,r}*`-sets. -/
theorem IsVIPkrStar.mono {k r : ℕ} {E₁ E₂ : Set H} (hE : IsVIPkrStar k r E₁) (hsub : E₁ ⊆ E₂) :
    IsVIPkrStar k r E₂ :=
  fun _ hD ↦ (hE hD).mono (_root_.Set.inter_subset_inter_left _ hsub)

/-- Monotonicity in `r`: if `r₁ ≤ r₂`, every `VIP_{k,r₁}*`-set is a `VIP_{k,r₂}*`-set. -/
theorem IsVIPkrStar.mono_r {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {E : Set H} (hE : IsVIPkrStar k r₁ E) :
    IsVIPkrStar k r₂ E :=
  fun _ hD ↦ hE (hD.anti_r hr)

/-- Antitonicity in `k`: if `k₁ ≤ k₂`, every `VIP_{k₂,r}*`-set is a `VIP_{k₁,r}*`-set. -/
theorem IsVIPkrStar.anti_k {k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂) {E : Set H} (hE : IsVIPkrStar k₂ r E) :
    IsVIPkrStar k₁ r E :=
  fun _ hD ↦ hE (hD.mono_k hk)

/-- No set is a `VIP_{k,0}*`-set. -/
theorem not_isVIPkrStar_zero (k : ℕ) (E : Set H) : ¬ IsVIPkrStar k 0 E := fun h ↦
  let ⟨x, _, hx⟩ := h (isVIPkrSet_empty_zero k); _root_.Set.notMem_empty x hx

/-- Every `VIP_{k,r}*`-set has positive `r`. -/
theorem IsVIPkrStar.pos_r {k r : ℕ} {E : Set H} (hE : IsVIPkrStar k r E) : 0 < r := by
  by_contra hr; exact not_isVIPkrStar_zero k E (Nat.eq_zero_of_not_pos hr ▸ hE)

/-- Every `VIP_{k,r}*`-set contains `0`. -/
theorem IsVIPkrStar.zero_mem {k r : ℕ} {E : Set H} (hE : IsVIPkrStar k r E) : (0 : H) ∈ E := by
  have h0D : IsVIPkrSet k r ({(0 : H)} : Set H) :=
    ⟨fun _ ↦ 0, PaperLib.Combinatorics.isVIPPolynomial_zero k, rfl,
      fun _ ⟨_, _, h⟩ ↦ h ▸ _root_.Set.mem_singleton 0⟩
  obtain ⟨x, hxE, hx0⟩ := hE h0D
  exact (_root_.Set.mem_singleton_iff.mp hx0) ▸ hxE

/-- Exact characterization of `PaperLib.Set.IsVIPkrStar 0 r`. -/
theorem isVIPkrStar_zero_iff {r : ℕ} {E : Set H} :
    IsVIPkrStar 0 r E ↔ 0 < r ∧ (0 : H) ∈ E :=
  ⟨fun h ↦ ⟨h.pos_r, h.zero_mem⟩,
    fun ⟨hr, h0⟩ _ hD ↦ ⟨0, h0, (isVIPkrSet_zero_left_iff hr).mp hD⟩⟩

/-- Every `VIP_{k,r}*`-set with `1 ≤ k` is an `IP_r*`-set (`_root_.Set.IsIPrStar`). -/
theorem IsVIPkrStar.isIPrStar {k r : ℕ} (hk : 1 ≤ k) {E : Set H} (hE : IsVIPkrStar k r E) :
    E.IsIPrStar r :=
  fun _ hB ↦ hE (IsIPrSet.isVIPkrSet hk hB)

/-- A subset `E : Set H` is a *`VIP_0*`-set* if for every degree `k : ℕ`, there exists `r > 0`
such that `E` is a `VIP_{k,r}*`-set. -/
@[expose] def IsVIP0Star (E : Set H) : Prop :=
  ∀ k : ℕ, ∃ r : ℕ, 0 < r ∧ IsVIPkrStar k r E

/-- Definitional equality for `PaperLib.Set.IsVIP0Star`. -/
theorem isVIP0Star_def (E : Set H) :
    IsVIP0Star E = (∀ k : ℕ, ∃ r : ℕ, 0 < r ∧ IsVIPkrStar k r E) := rfl

/-- Unfolding equivalence for `PaperLib.Set.IsVIP0Star`. -/
@[grind =] theorem isVIP0Star_iff {E : Set H} :
    IsVIP0Star E ↔ ∀ k : ℕ, ∃ r : ℕ, 0 < r ∧ IsVIPkrStar k r E := Iff.rfl

/-- `0 < r` is redundant in the definition of `PaperLib.Set.IsVIP0Star`. -/
theorem isVIP0Star_iff_forall {E : Set H} :
    IsVIP0Star E ↔ ∀ k : ℕ, ∃ r : ℕ, IsVIPkrStar k r E :=
  ⟨fun h k ↦ let ⟨r, _, hr⟩ := h k; ⟨r, hr⟩, fun h k ↦ let ⟨r, hr⟩ := h k; ⟨r, hr.pos_r, hr⟩⟩

/-- Every `VIP_{k,r}*`-set (`k ≥ 1`) contains `0`, so quantifying over `k ≥ 1` is equivalent to
quantifying over all `k : ℕ`. -/
theorem isVIP0Star_iff_forall_pos {E : Set H} :
    IsVIP0Star E ↔ ∀ k : ℕ, 1 ≤ k → ∃ r : ℕ, 0 < r ∧ IsVIPkrStar k r E := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · obtain ⟨_, _, hE₁⟩ := h 1 le_rfl
    exact ⟨1, Nat.one_pos, isVIPkrStar_zero_iff.mpr ⟨Nat.one_pos, hE₁.zero_mem⟩⟩
  · exact h k (Nat.one_le_iff_ne_zero.mpr hk)

/-- Supersets of `VIP_0*`-sets are `VIP_0*`-sets. -/
theorem IsVIP0Star.mono {E₁ E₂ : Set H} (hE : IsVIP0Star E₁) (hsub : E₁ ⊆ E₂) :
    IsVIP0Star E₂ :=
  fun k ↦ let ⟨r, hr, hkr⟩ := hE k; ⟨r, hr, hkr.mono hsub⟩

/-- `_root_.Set.univ : Set H` is a `VIP_0*`-set. -/
theorem isVIP0Star_univ : IsVIP0Star (_root_.Set.univ : Set H) := fun _ ↦
  ⟨1, Nat.one_pos, fun _ ⟨φ, _, _, hsub⟩ ↦
    ⟨φ {0}, _root_.Set.mem_univ _, hsub ⟨{0}, Finset.singleton_nonempty _, rfl⟩⟩⟩

/-- The empty set is not a `VIP_0*`-set. -/
theorem not_isVIP0Star_empty : ¬ IsVIP0Star (∅ : Set H) := fun h ↦
  _root_.Set.notMem_empty _ (h 0).choose_spec.2.zero_mem

/-- Every `VIP_0*`-set contains `0`. -/
theorem IsVIP0Star.zero_mem {E : Set H} (hE : IsVIP0Star E) : (0 : H) ∈ E :=
  (hE 0).choose_spec.2.zero_mem

/-- Every `VIP_0*`-set is nonempty. -/
theorem IsVIP0Star.nonempty {E : Set H} (hE : IsVIP0Star E) : E.Nonempty := ⟨0, hE.zero_mem⟩

/-- Extracting `_root_.Set.IsIPrStar r` from any `k ≥ 1` witness of `PaperLib.Set.IsVIPkrStar k r`.
-/
theorem IsVIP0Star.isIPrStar_of_k_ge_one {E : Set H} {k r : ℕ} (hk : 1 ≤ k)
    (hE : IsVIPkrStar k r E) : E.IsIPrStar r :=
  hE.isIPrStar hk

/-- Every `VIP_0*`-set is an `IP_0*`-set: `∃ r > 0, E.IsIPrStar r`. -/
theorem IsVIP0Star.exists_isIPrStar {E : Set H} (hE : IsVIP0Star E) :
    ∃ r : ℕ, 0 < r ∧ E.IsIPrStar r :=
  let ⟨r, hr, hkr⟩ := hE 1; ⟨r, hr, hkr.isIPrStar le_rfl⟩

/-- Every `VIP_0*`-set is a distinct-generator `IP_r*`-set for some `r > 0`. -/
theorem IsVIP0Star.isDistinctIPrStar {E : Set H} (hE : IsVIP0Star E) :
    ∃ r : ℕ, 0 < r ∧ E.IsDistinctIPrStar r :=
  let ⟨r, hr, hkr⟩ := hE.exists_isIPrStar; ⟨r, hr, hkr.isDistinctIPrStar⟩

/-- Every `VIP_0*`-set is an `IP*`-set (`_root_.Set.IsIPStar`). -/
theorem IsVIP0Star.isIPStar {E : Set H} (hE : IsVIP0Star E) : E.IsIPStar :=
  (hE.exists_isIPrStar).choose_spec.2.isIPStar

/-- Every `VIP_0*`-set in `Fin d → ℤ` is a norm-divergent `IP*`-set
(`_root_.Set.IsNormDivIPStar`). -/
theorem IsVIP0Star.isNormDivIPStar {d : ℕ} {E : Set (Fin d → ℤ)} (hE : IsVIP0Star E) :
    E.IsNormDivIPStar :=
  hE.isIPStar.isNormDivIPStar

private def paramWordUnitOneEquiv (N : ℕ) :
    _root_.Combinatorics.ParamWord Unit 1 N ≃ {α : Finset (Fin N) // α.Nonempty} where
  toFun w := ⟨Finset.univ.filter fun i : Fin N ↦ w.idxFun i = Sum.inr 0,
    let ⟨i, hi⟩ := w.surj 0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  invFun α :=
    { idxFun := fun i ↦ if i ∈ α.1 then Sum.inr 0 else Sum.inl ()
      surj := fun j ↦ let ⟨i, hi⟩ := α.2; ⟨i, by rw [Fin.eq_zero j]; simp [hi]⟩
      asc := fun {_ _ _} hj _ ↦ absurd hj (by omega) }
  left_inv w := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases w.idxFun i with ⟨⟩ | j
    · simp
    · simp [Fin.eq_zero j]
  right_inv α := by ext i; simp

private lemma paramWord_disjoint_blocks {r₀ N : ℕ} (v : _root_.Combinatorics.ParamWord Unit r₀ N) :
    let B : Fin r₀ → Finset (Fin N) := fun j ↦ Finset.univ.filter fun i ↦ v.idxFun i = Sum.inr j
    (∀ j : Fin r₀, (B j).Nonempty) ∧ Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) ∧
      ∀ s : Finset (Fin r₀), ∀ hs : s.Nonempty,
        (paramWordUnitOneEquiv N (v.comp ((paramWordUnitOneEquiv r₀).symm ⟨s, hs⟩))).1 =
          s.biUnion B := by
  intro B
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨i, hi⟩ := v.surj j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · exact hne (Sum.inr.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  · ext i
    simp only [paramWordUnitOneEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, _root_.Combinatorics.ParamWord.comp_idxFun, Finset.mem_biUnion, B]
    rcases v.idxFun i with ⟨⟩ | j
    · simp
    · simp only [Sum.elim_inr, Sum.inr.injEq]
      split_ifs with hjs
      · exact ⟨fun _ ↦ ⟨j, hjs, rfl⟩, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ absurd h0 (by simp), fun ⟨j', hj', heq⟩ ↦ absurd (heq ▸ hj') hjs⟩

/-- **Graham--Rothschild Partition Theorem for `VIP_{k,r}`-Sets**: for every `k, r₀ : ℕ` with
`0 < r₀`, there exists `R > 0` such that for any `VIP_{k,R}`-set `D : Set H` and any two-coloring
`(E, Eᶜ)` of `H`, at least one of `D ∩ E` or `D \ E` is a `VIP_{k,r₀}`-set. -/
theorem exists_vipkrSet_ramsey (k : ℕ) {r₀ : ℕ} (hr₀ : 0 < r₀) :
    ∃ R : ℕ, 0 < R ∧ ∀ {D E : Set H}, IsVIPkrSet k R D →
      IsVIPkrSet k r₀ (D ∩ E) ∨ IsVIPkrSet k r₀ (D \ E) := by
  classical
  obtain ⟨R, hR⟩ := _root_.Combinatorics.ParamWord.exists_mono_in_high_dimension Unit Bool 1 r₀
  have hR_pos : 0 < R := by
    by_contra h0
    have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    subst hR0
    obtain ⟨v, _⟩ := hR fun _ ↦ false
    obtain ⟨i, _⟩ := v.surj ⟨0, hr₀⟩
    exact Fin.elim0 i
  refine ⟨R, hR_pos, fun {D E} ⟨φ, hpoly, h0, hsub⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hR fun w ↦ decide (φ (paramWordUnitOneEquiv R w).1 ∈ E)
  rw [_root_.Combinatorics.ParamWord.isMono_iff] at hv
  obtain ⟨c, hv⟩ := hv
  let B : Fin r₀ → Finset (Fin R) := fun j ↦ Finset.univ.filter fun i ↦ v.idxFun i = Sum.inr j
  obtain ⟨hB_ne, hB_disj, hB_comp⟩ := paramWord_disjoint_blocks v
  let ψ : Finset (Fin r₀) → H := fun s ↦ φ (s.biUnion B)
  have hψ_poly : PaperLib.Combinatorics.IsVIPPoly k r₀ ψ := by
    rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial] at hpoly ⊢
    exact hpoly.comp_biUnion hB_disj
  have hψ_0 : ψ ∅ = 0 := by simp [ψ, h0]
  have hψ_D : ∀ s : Finset (Fin r₀), s.Nonempty → ψ s ∈ D := fun s ⟨j, hj⟩ ↦
    let ⟨x, hx⟩ := hB_ne j; hsub ⟨s.biUnion B, ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩, rfl⟩
  have hψ_col : ∀ s : Finset (Fin r₀), s.Nonempty → decide (ψ s ∈ E) = c := fun s hs ↦ by
    have hcol := hv ((paramWordUnitOneEquiv r₀).symm ⟨s, hs⟩)
    have hmem : ψ s = φ (paramWordUnitOneEquiv R
        (v.comp ((paramWordUnitOneEquiv r₀).symm ⟨s, hs⟩))).1 :=
      congrArg φ (hB_comp s hs).symm
    simp only [hmem]; exact hcol
  cases hc : c with
  | true =>
    exact Or.inl ⟨ψ, hψ_poly, hψ_0, fun _ ⟨s, hs, h⟩ ↦
      h ▸ ⟨hψ_D s hs, decide_eq_true_iff.mp ((hψ_col s hs).trans hc)⟩⟩
  | false =>
    exact Or.inr ⟨ψ, hψ_poly, hψ_0, fun _ ⟨s, hs, h⟩ ↦
      h ▸ ⟨hψ_D s hs, decide_eq_false_iff_not.mp ((hψ_col s hs).trans hc)⟩⟩

/-- **Finite Intersection Property for `VIP_0*`-Sets**: the intersection of two `VIP_0*`-sets in
`H` is a `VIP_0*`-set. -/
theorem IsVIP0Star.inter {E F : Set H} (hE : IsVIP0Star E) (hF : IsVIP0Star F) :
    IsVIP0Star (E ∩ F) := by
  intro k
  obtain ⟨rE, hrE, hEr⟩ := hE k
  obtain ⟨rF, _, hFr⟩ := hF k
  let r₀ : ℕ := max rE rF
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hrE (le_max_left _ _)
  have hEr₀ : IsVIPkrStar k r₀ E := hEr.mono_r (le_max_left _ _)
  have hFr₀ : IsVIPkrStar k r₀ F := hFr.mono_r (le_max_right _ _)
  obtain ⟨R, hR_pos, hRamsey⟩ := exists_vipkrSet_ramsey (H := H) k hr₀
  refine ⟨R, hR_pos, fun D hD ↦ ?_⟩
  rcases hRamsey (D := D) (E := E) hD with hDE | hDEc
  · obtain ⟨x, hxF, hxD, hxE⟩ := hFr₀ hDE; exact ⟨x, ⟨hxE, hxF⟩, hxD⟩
  · obtain ⟨x, hxE, _, hnxE⟩ := hEr₀ hDEc; exact absurd hxE hnxE

/-- Finite indexed intersection closure of `VIP_0*`-sets anchored at `E₀`. -/
theorem IsVIP0Star.biInter_finset {ι : Type*} {I : Finset ι} {F : ι → Set H} {E₀ : Set H}
    (hE₀ : IsVIP0Star E₀) (hF : ∀ i ∈ I, IsVIP0Star (F i)) :
    IsVIP0Star (E₀ ∩ ⋂ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hE₀
  | @insert a s _ ih =>
    have hrec := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfa := hF a (Finset.mem_insert_self a s)
    have heq : E₀ ∩ ⋂ i ∈ insert a s, F i = F a ∩ (E₀ ∩ ⋂ i ∈ s, F i) := by
      rw [Finset.set_biInter_insert]; ext x; simp only [_root_.Set.mem_inter_iff]; tauto
    rw [heq]; exact hfa.inter hrec

end VIPFamilies

/-- The canonical proper filter on any additive commutative group `H` whose members are the
`VIP_0*`-sets. -/
@[expose] def vip0StarFilter (H : Type*) [AddCommGroup H] : Filter H where
  sets := {E : Set H | IsVIP0Star E}
  univ_sets := isVIP0Star_univ
  sets_of_superset hE hsub := hE.mono hsub
  inter_sets hE hF := hE.inter hF

/-- Membership characterization for `PaperLib.Set.vip0StarFilter`. -/
@[simp, grind =] theorem mem_vip0StarFilter_iff {H : Type*} [AddCommGroup H] {E : Set H} :
    E ∈ vip0StarFilter H ↔ IsVIP0Star E := Iff.rfl

/-- `PaperLib.Set.vip0StarFilter H` is a proper (`NeBot`) filter for every additive commutative
group `H`. -/
theorem vip0StarFilter_neBot (H : Type*) [AddCommGroup H] :
    (vip0StarFilter H).NeBot :=
  ⟨fun hbot ↦ not_isVIP0Star_empty (Filter.empty_mem_iff_bot.mpr hbot)⟩

/-! ### 4. Nontrivial Witnesses and Strict Hierarchy Separations -/

section Witnesses

/-- For every `m : ℕ` with `0 < m` and `d : ℕ`, the subgroup `m • ℤ^d`
(`_root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y)`) is a `VIP_0*`-set (which is proper whenever
`2 ≤ m` and `1 ≤ d`). -/
theorem isVIP0Star_smul_univ {m d : ℕ} (hm : 0 < m) :
    IsVIP0Star (_root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y)) := by
  intro k
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨R, hR⟩ := _root_.Combinatorics.ParamWord.exists_mono_in_high_dimension Unit
    (Fin d → ZMod m) 1 (k + 1)
  have hR_pos : 0 < R := by
    by_contra h0
    have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    subst hR0
    obtain ⟨v, _⟩ := hR fun _ ↦ 0
    obtain ⟨i, _⟩ := v.surj 0
    exact Fin.elim0 i
  refine ⟨R, hR_pos, fun D ⟨φ, hpoly, h0, hsub⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hR fun w j ↦ (φ (paramWordUnitOneEquiv R w).1 j : ZMod m)
  rw [_root_.Combinatorics.ParamWord.isMono_iff] at hv
  obtain ⟨c, hv⟩ := hv
  let B : Fin (k + 1) → Finset (Fin R) := fun i ↦ Finset.univ.filter fun x ↦ v.idxFun x = Sum.inr i
  obtain ⟨hB_ne, hB_disj, hB_comp⟩ := paramWord_disjoint_blocks v
  have hsum_zero :
      ∑ I : Finset (Fin (k + 1)), (-1 : ℤ) ^ (k + 1 + I.card) • φ (I.biUnion B) = 0 := by
    rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial,
      PaperLib.Combinatorics.isVIPPolynomial_iff_sum_empty] at hpoly
    exact hpoly B hB_ne hB_disj
  have hcol_const : ∀ I : Finset (Fin (k + 1)), I.Nonempty →
      ∀ j : Fin d, (φ (I.biUnion B) j : ZMod m) = c j := by
    intro I hI j
    have hmem : I.biUnion B = (paramWordUnitOneEquiv R
        (v.comp ((paramWordUnitOneEquiv (k + 1)).symm ⟨I, hI⟩))).1 := (hB_comp I hI).symm
    rw [hmem]
    exact congrFun (hv ((paramWordUnitOneEquiv (k + 1)).symm ⟨I, hI⟩)) j
  have hc_zero : ∀ j : Fin d, c j = 0 := by
    intro j
    have hj0 := congrArg (fun x : Fin d → ℤ ↦ (x j : ZMod m)) hsum_zero
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Int.cast_sum,
      Int.cast_zero] at hj0
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hj0
    have hpart :
        (Finset.univ : Finset (Finset (Fin (k + 1)))) =
          insert ∅ ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty) := by
      ext I; by_cases hI : I = ∅ <;> simp [hI, Finset.nonempty_iff_ne_empty]
    have hnot : (∅ : Finset (Fin (k + 1))) ∉
        (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty := by simp
    have hsplit :
        (∑ I : Finset (Fin (k + 1)),
            (-1 : ZMod m) ^ (k + 1 + I.card) * (φ (I.biUnion B) j : ZMod m)) =
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
            (-1 : ZMod m) ^ (k + 1 + I.card) * c j := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hnot, Finset.biUnion_empty, h0, Pi.zero_apply,
        Int.cast_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun I hI ↦ by rw [hcol_const I (Finset.mem_filter.mp hI).2 j]
    rw [hsplit] at hj0
    have hpow_sum :
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
          (-1 : ZMod m) ^ (k + 1 + I.card)) = -((-1 : ZMod m) ^ (k + 1)) := by
      have hne_univ : (∅ : Finset (Fin (k + 1))) ≠ Finset.univ := fun h ↦
        Finset.notMem_empty 0 (h.symm ▸ Finset.mem_univ 0)
      have htot := PaperLib.Combinatorics.sum_filter_subset_neg_one_pow
        (U := (∅ : Finset (Fin (k + 1)))) hne_univ
      have hfilt : Finset.univ.filter (fun I : Finset (Fin (k + 1)) ↦ ∅ ⊆ I) = Finset.univ := by
        ext I; simp
      rw [hfilt] at htot
      have hcast := congrArg (fun z : ℤ ↦ (z : ZMod m)) htot
      conv_lhs at hcast => rw [hpart]
      rw [Finset.sum_insert hnot, Finset.card_empty, pow_zero, Int.cast_add,
        Int.cast_one, Int.cast_sum, Int.cast_zero] at hcast
      have hsum_neg :
          (∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
            (-1 : ZMod m) ^ I.card) = -1 := by
        have h1 : (1 : ZMod m) +
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
              (-1 : ZMod m) ^ I.card = 0 := by
          simpa using hcast
        exact eq_neg_of_add_eq_zero_right h1
      calc
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
            (-1 : ZMod m) ^ (k + 1 + I.card)
          = (-1 : ZMod m) ^ (k + 1) *
              ∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
                (-1 : ZMod m) ^ I.card := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ ↦ pow_add _ _ _
        _ = (-1 : ZMod m) ^ (k + 1) * (-1 : ZMod m) := by rw [hsum_neg]
        _ = -((-1 : ZMod m) ^ (k + 1)) := by ring
    rw [← Finset.sum_mul, hpow_sum] at hj0
    have hneg_pow : (-((-1 : ZMod m) ^ (k + 1))) ^ 2 = 1 := by
      rw [neg_sq, ← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      c j = ((-((-1 : ZMod m) ^ (k + 1))) ^ 2) * c j := by rw [hneg_pow, one_mul]
      _ = (-((-1 : ZMod m) ^ (k + 1))) * ((-((-1 : ZMod m) ^ (k + 1))) * c j) := by ring
      _ = 0 := by rw [hj0, mul_zero]
  have hmem_E : φ (B 0) ∈ _root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y) := by
    have hdvd : ∀ j : Fin d, (m : ℤ) ∣ φ (B 0) j := fun j ↦ by
      have hmod0 : (φ (B 0) j : ZMod m) = 0 := by
        simpa using (hcol_const {0} (Finset.singleton_nonempty 0) j).trans (hc_zero j)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod0
    refine ⟨fun j ↦ φ (B 0) j / (m : ℤ), funext fun j ↦ ?_⟩
    exact Int.mul_ediv_cancel' (hdvd j)
  exact ⟨φ (B 0), hmem_E, hsub ⟨B 0, hB_ne 0, rfl⟩⟩

/-- The two-element set `{1, 4} ⊆ ℤ` is a `VIP_{2,2}`-set. -/
theorem isVIPkrSet_pair_one_four_two : IsVIPkrSet 2 2 ({(1 : ℤ), 4} : Set ℤ) := by
  let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 ^ 2
  have hdeg : p.totalDegree ≤ 2 := by simp [p]
  let φ : Finset (Fin 2) → ℤ := fun s ↦ MvPolynomial.eval (∑ _a ∈ s, fun _ ↦ (1 : ℤ)) p
  have hpoly : PaperLib.Combinatorics.IsVIPPoly 2 2 φ :=
    (PaperLib.Combinatorics.isVIPPoly_mvPolynomial 2 p (fun _ _ ↦ (1 : ℤ))).mono hdeg
  refine ⟨φ, hpoly, by simp [φ, p], ?_⟩
  rintro x ⟨α, hα, rfl⟩
  have hcard : α.card = 1 ∨ α.card = 2 := by
    have h1 : 1 ≤ α.card := Finset.card_pos.mpr hα
    have h2 : α.card ≤ 2 := by simpa using Finset.card_le_univ α
    omega
  have hval : φ α = ((α.card : ℤ) ^ 2) := by simp [φ, p]
  rw [hval]
  rcases hcard with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Strict separation of `VIP_{1,2}` from `VIP_{2,2}`: `{1, 4} ⊆ ℤ` is not a `VIP_{1,2}`-set. -/
theorem not_isVIPkrSet_pair_one_four_one : ¬ IsVIPkrSet 1 2 ({(1 : ℤ), 4} : Set ℤ) := by
  rintro ⟨φ, hpoly, h0, hsub⟩
  have hadd := isVIPPoly_one_two_add hpoly h0
  have hm0 : φ {0} = 1 ∨ φ {0} = 4 := hsub ⟨{0}, Finset.singleton_nonempty _, rfl⟩
  have hm1 : φ {1} = 1 ∨ φ {1} = 4 := hsub ⟨{1}, Finset.singleton_nonempty _, rfl⟩
  have hm01 : φ ({0, 1} : Finset (Fin 2)) = 1 ∨ φ ({0, 1} : Finset (Fin 2)) = 4 :=
    hsub ⟨{0, 1}, Finset.insert_nonempty _ _, rfl⟩
  omega

/-- The complement of the positive integer parabola `{(m, m^2) | m ≥ 1}` in `Fin 2 → ℤ`, witnessing
strict separation between `IP_2*` (`VIP_{1,2}*`) and `VIP_0*`. -/
@[expose] def parabolaCompl : Set (Fin 2 → ℤ) :=
  {x : Fin 2 → ℤ | ¬ ∃ m : ℤ, 1 ≤ m ∧ x 0 = m ∧ x 1 = m ^ 2}

/-- Definitional equality for `PaperLib.Set.parabolaCompl`. -/
theorem parabolaCompl_def :
    parabolaCompl = {x : Fin 2 → ℤ | ¬ ∃ m : ℤ, 1 ≤ m ∧ x 0 = m ∧ x 1 = m ^ 2} := rfl

/-- Membership characterization for `PaperLib.Set.parabolaCompl`. -/
@[grind =] theorem mem_parabolaCompl_iff {x : Fin 2 → ℤ} :
    x ∈ parabolaCompl ↔ ¬ ∃ m : ℤ, 1 ≤ m ∧ x 0 = m ∧ x 1 = m ^ 2 := Iff.rfl

/-- `PaperLib.Set.parabolaCompl` is a `VIP_{1,2}*`-set (and hence `IP_2*`, `IP*`, and
norm-divergent `IP*`). -/
theorem isVIPkrStar_one_two_parabolaCompl : IsVIPkrStar 1 2 parabolaCompl := by
  intro D ⟨φ, hpoly, h0, hsub⟩
  by_contra hemp
  rw [_root_.Set.not_nonempty_iff_eq_empty] at hemp
  have hnot_mem : ∀ s : Finset (Fin 2), s.Nonempty → φ s ∉ parabolaCompl := fun s hs hmem ↦
    _root_.Set.notMem_empty (φ s) (hemp ▸ ⟨hmem, hsub ⟨s, hs, rfl⟩⟩)
  have hadd := isVIPPoly_one_two_add hpoly h0
  have h0_mem := hnot_mem {0} (Finset.singleton_nonempty 0)
  have h1_mem := hnot_mem {1} (Finset.singleton_nonempty 1)
  have h01_mem := hnot_mem {0, 1} (Finset.insert_nonempty 0 {1})
  simp only [mem_parabolaCompl_iff, not_not] at h0_mem h1_mem h01_mem
  obtain ⟨a, ha, ha0, ha1⟩ := h0_mem
  obtain ⟨b, hb, hb0, hb1⟩ := h1_mem
  obtain ⟨c, _, hc0, hc1⟩ := h01_mem
  have hc0' : c = a + b := by have h := congrFun hadd 0; simp only [Pi.add_apply] at h; linarith
  have hc1' : c ^ 2 = a ^ 2 + b ^ 2 := by
    have h := congrFun hadd 1; simp only [Pi.add_apply] at h; linarith
  rw [hc0'] at hc1'
  nlinarith

/-- For every `r : ℕ`, `PaperLib.Set.parabolaCompl` is not a `VIP_{2,r}*`-set. -/
theorem not_isVIPkrStar_two_parabolaCompl (r : ℕ) : ¬ IsVIPkrStar 2 r parabolaCompl := by
  by_cases hr : r = 0
  · subst hr; exact not_isVIPkrStar_zero 2 parabolaCompl
  · intro h
    let p : Fin 2 → MvPolynomial (Fin 1) ℤ := ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2]
    have hdeg : (Finset.univ.sup fun j : Fin 2 ↦ (p j).totalDegree) ≤ 2 :=
      Finset.sup_le fun j _ ↦ by fin_cases j <;> simp [p]
    let φ : Finset (Fin r) → Fin 2 → ℤ :=
      fun s j ↦ MvPolynomial.eval (∑ _a ∈ s, fun _ ↦ (1 : ℤ)) (p j)
    have hpoly : PaperLib.Combinatorics.IsVIPPoly 2 r φ :=
      (PaperLib.Combinatorics.isVIPPoly_mvPolynomial_pi r p (fun _ _ ↦ (1 : ℤ))).mono hdeg
    have h0 : φ ∅ = 0 := by ext j; fin_cases j <;> simp [φ, p]
    obtain ⟨_, hxP, α, hα, rfl⟩ := h ⟨φ, hpoly, h0, Subset.rfl⟩
    exact hxP ⟨(α.card : ℤ), Int.ofNat_le.mpr (Finset.card_pos.mpr hα),
      by simp [φ, p], by simp [φ, p]⟩

/-- Strict separation of `IP_2*` (`VIP_{1,2}*`, `IP*`, norm-divergent `IP*`) from `VIP_0*`:
`PaperLib.Set.parabolaCompl` is `IP_2*`, `IP*`, and norm-divergent `IP*`, yet not `VIP_0*`. -/
theorem exists_isIPrStar_and_isNormDivIPStar_not_isVIP0Star :
    ∃ E : Set (Fin 2 → ℤ),
      IsVIPkrStar 1 2 E ∧ E.IsIPrStar 2 ∧ E.IsDistinctIPrStar 2 ∧
        E.IsIPStar ∧ E.IsNormDivIPStar ∧ ¬ IsVIP0Star E := by
  refine ⟨parabolaCompl, isVIPkrStar_one_two_parabolaCompl,
    isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl,
    (isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl).isDistinctIPrStar,
    (isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl).isIPStar,
    (isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl).isIPStar.isNormDivIPStar,
    fun h ↦ let ⟨r, _, hr⟩ := h 2; not_isVIPkrStar_two_parabolaCompl r hr⟩

end Witnesses

end PaperLib.Set
