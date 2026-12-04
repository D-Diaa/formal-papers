/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.WeylLatticeDifference

/-!
# Weyl Root Systems, Dimension Polynomial Bounds, Weyl-Orbit Harmonicity, and Brauer–Klimyk Calculus

This module develops positive root systems, Weyl-alternating and reduced root-reflection
orthogonal actions, integral Weyl root-weight lattices, dominant and strict interior chamber cones,
the Weyl dimension polynomial, higher-order forward-difference decay bounds on strict interior
cones, Weyl-orbit harmonicity (mean-value theorem), Brauer–Klimyk character product and central
second-difference identities, and canonical realizations on $\mathbb{T}^n$, $\mathrm{SU}(2)$, and
$A_2$ (with chamber-wall non-decay) on real inner product spaces:

1. *Positive root systems (`PaperLib.finsetWeylVector`, `PaperLib.IsPositiveRoots`)*:
   Half-sum Weyl vector and positive root systems with positive coroot integrality.
2. *Weyl group actions (`PaperLib.IsWeylAlternating`, `PaperLib.IsReducedRootReflection`,
   `PaperLib.IsWeylRootLattice`)*: Vandermonde–Weyl alternation, reduced root reflections, and
   integral Weyl root-weight lattices.
3. *Chamber cones and difference decay (`PaperLib.IsDominant`, `PaperLib.InInteriorCone`,
   `PaperLib.weylDim`)*: vanishing of `TauCeti.fwdDiffList` beyond `|Δ⁺|`, global polynomial
   difference bounds, and strict interior-cone relative decay.
4. *Weyl-orbit harmonicity (`PaperLib.sum_prod_inner_act_add`,
   `PaperLib.sum_weylDim_add_act_weylVector`)*: mean-value identities on root-hyperplane products
   and `PaperLib.weylDim`.
5. *Brauer–Klimyk character calculus (`PaperLib.weylNumerator`, `PaperLib.weylCharQuot`,
   `PaperLib.normWeylCharQuot`, `PaperLib.fourierChar`)*: character quotient product and central
   second-difference identities over finite Weyl groups.
6. *Canonical realizations and wall non-decay*: witnesses on $\mathbb{T}^n$, $\mathrm{SU}(2)$, and
   $A_2$ (including failure of uniform $(1 + \|\xi\|)^{-1}$ decay along the $A_2$ dominant wall).

## Main declarations

* `PaperLib.finsetWeylVector`, `PaperLib.IsPositiveRoots`, `PaperLib.IsWeylAlternating`,
  `PaperLib.IsReducedRootReflection`, `PaperLib.IsWeylRootLattice`: Weyl vector and mixin classes.
* `PaperLib.IsDominant`, `PaperLib.InInteriorCone`, `PaperLib.weylDim`: chamber cones and the Weyl
  dimension polynomial.
* `PaperLib.inner_weylVector_pos`, `PaperLib.card_posRoots_union_neg`, `PaperLib.weylDim_zero`,
  `PaperLib.one_le_weylDim_of_isDominant`, `PaperLib.weylDim_act_sub_weylVector`: positivity, root
  cardinality, dominant lower bound, and shifted Weyl alternation.
* `PaperLib.fwdDiffList_weylDim_eq_zero_of_card_lt`, `PaperLib.exists_abs_fwdDiffList_weylDim_le`,
  `PaperLib.exists_weylDim_ge_of_inInteriorCone`,
  `PaperLib.exists_abs_fwdDiffList_weylDim_div_le_of_inInteriorCone`,
  `PaperLib.exists_abs_weylDim_add_div_sub_one_le_of_inInteriorCone`: forward-difference bounds and
  interior-cone relative decay.
* `PaperLib.sum_prod_inner_act_add`, `PaperLib.sum_weylDim_add_act_weylVector`: Weyl-orbit
  harmonicity of the root-hyperplane product and `PaperLib.weylDim`.
* `PaperLib.weylExp`, `PaperLib.weylNumerator`, `PaperLib.weylDenominator`, `PaperLib.weylCharQuot`,
  `PaperLib.normWeylCharQuot`, `PaperLib.fourierChar`, `PaperLib.IsWeylInvariantWeightFamily`,
  `PaperLib.fourierChar_mul_weylNumerator`, `PaperLib.fourierChar_zero_sub_mul_weylNumerator`,
  `PaperLib.fourierChar_mul_weylCharQuot`, `PaperLib.fourierChar_zero_sub_mul_weylCharQuot`,
  `PaperLib.fourierChar_zero_sub_mul_normWeylCharQuot`: Brauer–Klimyk character calculus.
* `PaperLib.euclidIntLattice`, `PaperLib.a2PosRoots`, `PaperLib.a2WeightLattice`,
  `PaperLib.a2PermAct`, `PaperLib.not_exists_abs_weylDim_a2_div_sub_one_le`: canonical
  $\mathbb{T}^n$ and $A_2$ realizations and chamber-wall non-decay.
-/

public section

namespace PaperLib

open Finset TauCeti
open scoped fwdDiff RealInnerProductSpace

section PositiveRootSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Half-sum `ρ(Δ⁺) := (1 / 2) • ∑ α ∈ Δ⁺, α` (the Weyl vector) of a finite root set `Δ⁺ ⊆ V`. -/
@[expose] noncomputable def finsetWeylVector (posRoots : Finset V) : V :=
  (1 / 2 : ℝ) • ∑ α ∈ posRoots, α

/-- Definitional unfolding of `PaperLib.finsetWeylVector`. -/
theorem finsetWeylVector_def (posRoots : Finset V) :
    finsetWeylVector posRoots = (1 / 2 : ℝ) • ∑ α ∈ posRoots, α := rfl

/-- The Weyl vector of the empty root set is `0`. -/
@[simp, grind =] theorem finsetWeylVector_empty : finsetWeylVector (∅ : Finset V) = 0 := by
  simp [finsetWeylVector]

/-- The Weyl vector of a singleton root set `{α}` is `(1 / 2 : ℝ) • α`. -/
@[simp, grind =] theorem finsetWeylVector_singleton (α : V) :
    finsetWeylVector ({α} : Finset V) = (1 / 2 : ℝ) • α := by simp [finsetWeylVector]

/-- Mixin class asserting that `posRoots ⊆ V` is a *positive root system*: `0 ∉ posRoots`,
`posRoots` and `-posRoots` are disjoint, and every `α ∈ posRoots` satisfies
`2 * ⟪α, finsetWeylVector posRoots⟫_ℝ = (k : ℝ) * ‖α‖ ^ 2` for some `k : ℕ` with `1 ≤ k`. -/
class IsPositiveRoots (posRoots : Finset V) : Prop where
  /-- The zero vector is not a positive root. -/
  zero_notMem : (0 : V) ∉ posRoots
  /-- Positive and negative roots are disjoint (`α ∈ posRoots → -α ∉ posRoots`). -/
  neg_notMem : ∀ α ∈ posRoots, -α ∉ posRoots
  /-- Positive coroot integrality of `PaperLib.finsetWeylVector` on `posRoots`. -/
  exists_pos_nat_inner_weylVector :
    ∀ α ∈ posRoots, ∃ k : ℕ, 1 ≤ k ∧ 2 * ⟪α, finsetWeylVector posRoots⟫ = (k : ℝ) * ‖α‖ ^ 2

/-- Characterization of `PaperLib.IsPositiveRoots`. -/
@[grind =] theorem isPositiveRoots_iff {posRoots : Finset V} : IsPositiveRoots posRoots ↔
      (0 : V) ∉ posRoots ∧ (∀ α ∈ posRoots, -α ∉ posRoots) ∧
      ∀ α ∈ posRoots, ∃ k : ℕ, 1 ≤ k ∧ 2 * ⟪α, finsetWeylVector posRoots⟫ = (k : ℝ) * ‖α‖ ^ 2 :=
  ⟨fun h ↦ ⟨h.zero_notMem, h.neg_notMem, h.exists_pos_nat_inner_weylVector⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every root in `PaperLib.IsPositiveRoots` is nonzero. -/
theorem IsPositiveRoots.ne_zero {posRoots : Finset V} [IsPositiveRoots posRoots] {α : V}
    (hα : α ∈ posRoots) : α ≠ 0 := fun h0 ↦ IsPositiveRoots.zero_notMem (h0 ▸ hα)

/-- Dominant Weyl chamber predicate `∀ α ∈ posRoots, 0 ≤ ⟪α, x⟫_ℝ`. -/
@[expose] def IsDominant (posRoots : Finset V) (x : V) : Prop :=
  ∀ α ∈ posRoots, 0 ≤ ⟪α, x⟫

/-- Characterization of `PaperLib.IsDominant`. -/
@[grind =] theorem isDominant_iff {posRoots : Finset V} {x : V} :
    IsDominant posRoots x ↔ ∀ α ∈ posRoots, 0 ≤ ⟪α, x⟫ := Iff.rfl

/-- The zero vector is dominant for every finite root set. -/
theorem isDominant_zero (posRoots : Finset V) : IsDominant posRoots 0 := by simp [IsDominant]

/-- Strict interior Weyl chamber cone `∀ α ∈ posRoots, c * ‖x‖ ≤ ⟪α, x⟫_ℝ` of aperture `c`. -/
@[expose] def InInteriorCone (posRoots : Finset V) (c : ℝ) (x : V) : Prop :=
  ∀ α ∈ posRoots, c * ‖x‖ ≤ ⟪α, x⟫

/-- Characterization of `PaperLib.InInteriorCone`. -/
@[grind =] theorem inInteriorCone_iff {posRoots : Finset V} {c : ℝ} {x : V} :
    InInteriorCone posRoots c x ↔ ∀ α ∈ posRoots, c * ‖x‖ ≤ ⟪α, x⟫ := Iff.rfl

/-- Every vector in an interior chamber cone of nonnegative aperture `0 ≤ c` is dominant. -/
theorem InInteriorCone.isDominant {posRoots : Finset V} {c : ℝ} {x : V}
    (hc : 0 ≤ c) (hx : InInteriorCone posRoots c x) : IsDominant posRoots x :=
  fun α hα ↦ (mul_nonneg hc (norm_nonneg x)).trans (hx α hα)

/-- The Weyl dimension polynomial `d_{Δ⁺}(x) := ∏ α ∈ Δ⁺, (⟪α, x + ρ(Δ⁺)⟫_ℝ / ⟪α, ρ(Δ⁺)⟫_ℝ)`. -/
@[expose] noncomputable def weylDim (posRoots : Finset V) (x : V) : ℝ :=
  ∏ α ∈ posRoots, (⟪α, x + finsetWeylVector posRoots⟫ / ⟪α, finsetWeylVector posRoots⟫)

/-- Definitional unfolding of `PaperLib.weylDim`. -/
theorem weylDim_def (posRoots : Finset V) :
    weylDim posRoots = fun x ↦ ∏ α ∈ posRoots,
      (⟪α, x + finsetWeylVector posRoots⟫ / ⟪α, finsetWeylVector posRoots⟫) := rfl

/-- Pointwise evaluation formula for `PaperLib.weylDim`. -/
@[grind =] theorem weylDim_apply (posRoots : Finset V) (x : V) :
    weylDim posRoots x = ∏ α ∈ posRoots,
      (⟪α, x + finsetWeylVector posRoots⟫ / ⟪α, finsetWeylVector posRoots⟫) := rfl

/-- On the empty positive root set, `PaperLib.weylDim` evaluates identically to `1`. -/
@[simp, grind =] theorem weylDim_empty (x : V) : weylDim (∅ : Finset V) x = 1 := by simp [weylDim]

/-- Every positive root in `PaperLib.IsPositiveRoots` has strictly positive inner product with
`PaperLib.finsetWeylVector`. -/
theorem inner_weylVector_pos {posRoots : Finset V} [IsPositiveRoots posRoots] {α : V}
    (hα : α ∈ posRoots) : 0 < ⟪α, finsetWeylVector posRoots⟫ := by
  obtain ⟨k, hk1, hk_eq⟩ := IsPositiveRoots.exists_pos_nat_inner_weylVector α hα
  have hnorm_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (IsPositiveRoots.ne_zero hα))
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  nlinarith

/-- For any positive root system `posRoots`, `(posRoots ∪ posRoots.image Neg.neg).card =
2 * posRoots.card`. -/
theorem card_posRoots_union_neg [DecidableEq V] {posRoots : Finset V} [IsPositiveRoots posRoots] :
    (posRoots ∪ posRoots.image Neg.neg).card = 2 * posRoots.card := by
  have hdisj : Disjoint posRoots (posRoots.image Neg.neg) := by
    rw [disjoint_left]; rintro α hα hneg
    obtain ⟨β, hβ, rfl⟩ := mem_image.mp hneg; exact IsPositiveRoots.neg_notMem β hβ hα
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective, two_mul]

/-- At the origin `0 ∈ V`, `PaperLib.weylDim` evaluates to `1`. -/
theorem weylDim_zero {posRoots : Finset V} [IsPositiveRoots posRoots] : weylDim posRoots 0 = 1 :=
  prod_eq_one fun α hα ↦ by rw [zero_add, div_self (inner_weylVector_pos hα).ne']

/-- For every dominant vector `x ∈ V`, `1 ≤ weylDim posRoots x`. -/
theorem one_le_weylDim_of_isDominant {posRoots : Finset V} [IsPositiveRoots posRoots]
    {x : V} (hx : IsDominant posRoots x) : 1 ≤ weylDim posRoots x := by
  rw [weylDim, ← prod_const_one (s := posRoots)]
  gcongr with α hα; have hρ := inner_weylVector_pos hα; have hxα := hx α hα
  rw [inner_add_right, one_le_div hρ]; linarith

/-- Global polynomial upper bound `|weylDim posRoots x| ≤ C * (1 + ‖x‖) ^ posRoots.card` on `V`. -/
theorem exists_abs_weylDim_le {posRoots : Finset V} [IsPositiveRoots posRoots] :
    ∃ C > 0, ∀ x : V, |weylDim posRoots x| ≤ C * (1 + ‖x‖) ^ posRoots.card := by
  let cFactor : V → ℝ := fun α ↦
    ‖α‖ * (1 + ‖finsetWeylVector posRoots‖) / ⟪α, finsetWeylVector posRoots⟫
  have hc_pos : ∀ α ∈ posRoots, 0 < cFactor α := fun α hα ↦
    div_pos (mul_pos (norm_pos_iff.mpr (IsPositiveRoots.ne_zero hα)) (by positivity))
      (inner_weylVector_pos hα)
  refine ⟨∏ α ∈ posRoots, cFactor α, prod_pos hc_pos, fun x ↦ ?_⟩
  rw [weylDim, abs_prod, ← Finset.prod_const, ← prod_mul_distrib]
  gcongr with α hα; have hρ := inner_weylVector_pos hα; rw [abs_div, abs_of_pos hρ]
  have hprod : ‖x + finsetWeylVector posRoots‖ ≤
      (1 + ‖finsetWeylVector posRoots‖) * (1 + ‖x‖) := by
    nlinarith [norm_add_le x (finsetWeylVector posRoots), norm_nonneg x,
      norm_nonneg (finsetWeylVector posRoots)]
  have hnum : |⟪α, x + finsetWeylVector posRoots⟫| ≤
      ‖α‖ * (1 + ‖finsetWeylVector posRoots‖) * (1 + ‖x‖) :=
    (abs_real_inner_le_norm α (x + finsetWeylVector posRoots)).trans
      ((mul_le_mul_of_nonneg_left hprod (norm_nonneg α)).trans_eq (by ring))
  simpa only [cFactor, div_mul_eq_mul_div] using div_le_div_of_nonneg_right hnum hρ.le

private lemma fwdDiff_affine (a : V) (b : ℝ) (v y : V) :
    Δ_[v] (fun x : V ↦ ⟪a, x⟫ + b) y = ⟪a, v⟫ := by simp only [fwdDiff_apply, inner_add_right]; ring

private lemma fwdDiffList_affine_eq_zero (a : V) (b : ℝ) (τ : List V) (h2 : 2 ≤ τ.length) :
    fwdDiffList τ (fun x : V ↦ ⟪a, x⟫ + b) = 0 := by
  induction τ with
  | nil => simp at h2
  | cons v₁ rest ih => cases rest with
    | nil => simp at h2
    | cons v₂ r => cases r with
      | nil =>
        rw [fwdDiffList_cons, fwdDiffList_cons, fwdDiffList_nil, funext (fwdDiff_affine a b v₂)]
        exact fwdDiff_const v₁ _
      | cons v₃ r' => rw [fwdDiffList_cons, ih (by simp), fwdDiff_zero_right]

private lemma fwdDiffList_prod_affine_eq_zero (S : Finset V) (a : V → V) (b : V → ℝ)
    (τ : List V) (hlen : S.card < τ.length) :
    fwdDiffList τ (fun x : V ↦ ∏ α ∈ S, (⟪a α, x⟫ + b α)) = 0 := by
  classical
  induction S using Finset.induction generalizing τ with
  | empty =>
    simp only [prod_empty]; exact fwdDiffList_const_of_ne_nil (List.ne_nil_of_length_pos hlen) 1
  | @insert α S hαS ih =>
    let fα : V → ℝ := fun y ↦ ⟪a α, y⟫ + b α; let P : V → ℝ := fun y ↦ ∏ β ∈ S, (⟪a β, y⟫ + b β)
    have hprod_eq : (fun y : V ↦ ∏ β ∈ insert α S, (⟪a β, y⟫ + b β)) = fα * P := by
      ext y; simp [fα, P, prod_insert hαS]
    rw [hprod_eq]; ext x; rw [Pi.zero_apply, fwdDiffList_mul]; refine sum_eq_zero fun I _ ↦ ?_
    by_cases hI : 2 ≤ I.card
    · simp [fα, fwdDiffList_affine_eq_zero (a α) (b α) (finSubsteps τ.get I)
        (by rw [length_finSubsteps]; exact hI)]
    · have htot := card_add_card_compl I; rw [Fintype.card_fin] at htot
      rw [card_insert_of_notMem hαS] at hlen
      simp [P, ih (finSubsteps τ.get Iᶜ) (by rw [length_finSubsteps]; omega)]

private lemma exists_abs_fwdDiffList_prod_affine_le (S : Finset V) (a : V → V) (b : V → ℝ)
    {k : ℕ} (τ : Fin k → V) :
    ∃ C > 0, ∀ x : V,
      |fwdDiffList (List.ofFn τ) (fun y : V ↦ ∏ α ∈ S, (⟪a α, y⟫ + b α)) x| ≤
        C * (1 + ‖x‖) ^ ((S.card : ℝ) - (k : ℝ)) := by
  classical
  induction S using Finset.induction generalizing k with
  | empty =>
    refine ⟨1, one_pos, fun x ↦ ?_⟩; cases k with
    | zero => simp
    | succ k =>
      have hc : (fun y : V ↦ ∏ α ∈ (∅ : Finset V), (⟪a α, y⟫ + b α)) = fun _ ↦ 1 := by ext; simp
      have hz := fwdDiffList_const_of_ne_nil
        (List.ofFn_succ (f := τ) ▸ List.cons_ne_nil _ _) (1 : ℝ)
      rw [hc, hz, Pi.zero_apply, abs_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)
  | @insert α S hαS ih =>
    let fα : V → ℝ := fun y ↦ ⟪a α, y⟫ + b α; let P : V → ℝ := fun y ↦ ∏ β ∈ S, (⟪a β, y⟫ + b β)
    have hprod_eq : (fun y : V ↦ ∏ β ∈ insert α S, (⟪a β, y⟫ + b β)) = fα * P := by
      ext y; simp [fα, P, prod_insert hαS]
    rw [hprod_eq]
    have hsub (I : Finset (Fin k)) : ∃ CI > 0, ∀ x : V,
        |fwdDiffList (finSubsteps τ I) fα (x + ∑ j ∈ Iᶜ, τ j) *
            fwdDiffList (finSubsteps τ Iᶜ) P x| ≤
          CI * (1 + ‖x‖) ^ (((insert α S).card : ℝ) - (k : ℝ)) := by
      obtain ⟨CP, hCP_pos, hCP⟩ := ih (finSubsteps τ Iᶜ).get
      have hCP_bound (x : V) : |fwdDiffList (finSubsteps τ Iᶜ) P x| ≤
          CP * (1 + ‖x‖) ^ ((S.card : ℝ) - (Iᶜ.card : ℝ)) := by
        have h := hCP x; rw [List.ofFn_get, length_finSubsteps] at h; exact h
      by_cases hI2 : 2 ≤ I.card
      · refine ⟨1, one_pos, fun x ↦ ?_⟩
        simpa [fα, fwdDiffList_affine_eq_zero (a α) (b α) (finSubsteps τ I)
          (by rw [length_finSubsteps]; exact hI2)] using
          (by positivity : 0 ≤ 1 * (1 + ‖x‖) ^ (((insert α S).card : ℝ) - (k : ℝ)))
      · interval_cases hIcard : I.card
        · have hIempty : I = ∅ := card_eq_zero.mp hIcard
          have hIc_card : Iᶜ.card = k := by
            have htot := card_add_card_compl I; rw [hIcard, zero_add, Fintype.card_fin] at htot
            exact htot
          set w : V := ∑ j ∈ Iᶜ, τ j; let Cf : ℝ := (‖a α‖ + |b α| + 1) * (1 + ‖w‖)
          refine ⟨Cf * CP, mul_pos (by positivity) hCP_pos, fun x ↦ ?_⟩
          have hf_le : |fwdDiffList (finSubsteps τ I) fα (x + w)| ≤ Cf * (1 + ‖x‖) := by
            rw [hIempty, finSubsteps_empty, fwdDiffList_nil]
            have habs : |fα (x + w)| ≤ ‖a α‖ * (‖x‖ + ‖w‖) + |b α| :=
              (abs_add_le _ _).trans (add_le_add_left ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_add_le x w) (norm_nonneg _))) _)
            have hw1 : 0 ≤ ‖a α‖ * (‖w‖ * ‖x‖) := by positivity
            have hw2 : 0 ≤ |b α| * (‖w‖ + ‖x‖ + ‖w‖ * ‖x‖) := by positivity
            dsimp [Cf]; nlinarith [habs, hw1, hw2, norm_nonneg x, norm_nonneg w,
              norm_nonneg (a α), abs_nonneg (b α)]
          have hexp0 : (S.card : ℝ) + 1 - (k : ℝ) = 1 + ((S.card : ℝ) - (k : ℝ)) := by ring
          rw [abs_mul, card_insert_of_notMem hαS, Nat.cast_add, Nat.cast_one]
          calc |fwdDiffList (finSubsteps τ I) fα (x + w)| * |fwdDiffList (finSubsteps τ Iᶜ) P x|
              ≤ (Cf * (1 + ‖x‖)) * (CP * (1 + ‖x‖) ^ ((S.card : ℝ) - (k : ℝ))) := by
                gcongr; simpa only [hIc_card] using hCP_bound x
            _ = (Cf * CP) * (1 + ‖x‖) ^ ((S.card : ℝ) + 1 - (k : ℝ)) := by
                rw [hexp0, Real.rpow_add (by positivity), Real.rpow_one]; ring
        · obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp
            (by rw [length_finSubsteps, hIcard] : (finSubsteps τ I).length = 1)
          have htot := card_add_card_compl I; rw [hIcard, Fintype.card_fin] at htot
          let Cf : ℝ := |⟪a α, v⟫| + 1
          refine ⟨Cf * CP, mul_pos (by positivity) hCP_pos, fun x ↦ ?_⟩
          have hf_eq : fwdDiffList (finSubsteps τ I) fα (x + ∑ j ∈ Iᶜ, τ j) = ⟪a α, v⟫ := by
            rw [hv, fwdDiffList_cons, fwdDiffList_nil, fwdDiff_affine]
          have hexp : (S.card : ℝ) - (Iᶜ.card : ℝ) = ((insert α S).card : ℝ) - (k : ℝ) := by
            have hIc : Iᶜ.card = k - 1 := by omega
            rw [hIc, Nat.cast_sub (by omega : 1 ≤ k), card_insert_of_notMem hαS,
              Nat.cast_add, Nat.cast_one]; ring
          rw [abs_mul, hf_eq]
          exact (mul_le_mul (b := Cf) (by dsimp [Cf]; linarith)
            (by simpa only [hexp] using hCP_bound x) (abs_nonneg _) (by positivity)).trans_eq
            (by ring)
    choose CI hCI_pos hCI using hsub
    refine ⟨(∑ I : Finset (Fin k), CI I) + 1, by
      have := sum_nonneg fun I (_ : I ∈ univ) ↦ (hCI_pos I).le; linarith, fun x ↦ ?_⟩
    rw [fwdDiffList_ofFn_mul]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ ↦ hCI I x).trans ?_)
    rw [← sum_mul]; gcongr; linarith

private lemma weylDim_eq_prod_affine (posRoots : Finset V) :
    weylDim posRoots = fun x : V ↦ ∏ α ∈ posRoots,
      (⟪(⟪α, finsetWeylVector posRoots⟫)⁻¹ • α, x⟫ +
        ⟪α, finsetWeylVector posRoots⟫ / ⟪α, finsetWeylVector posRoots⟫) := by
  ext x; rw [weylDim]; refine prod_congr rfl fun α _ ↦ ?_
  rw [inner_add_right, inner_smul_left, RCLike.conj_to_real]; ring

/-- Forward differences of `PaperLib.weylDim` of order strictly exceeding `posRoots.card` vanish. -/
theorem fwdDiffList_weylDim_eq_zero_of_card_lt (posRoots : Finset V) (τ : List V)
    (hlen : posRoots.card < τ.length) : fwdDiffList τ (weylDim posRoots) = 0 := by
  rw [weylDim_eq_prod_affine]; exact fwdDiffList_prod_affine_eq_zero posRoots _ _ τ hlen

/-- Global `k`-th order forward-difference bound for `PaperLib.weylDim`:
`|fwdDiffList τ (weylDim posRoots) x| ≤ C * (1 + ‖x‖) ^ (posRoots.card - τ.length)` on `V`. -/
theorem exists_abs_fwdDiffList_weylDim_le (posRoots : Finset V) (τ : List V) :
    ∃ C > 0, ∀ x : V, |fwdDiffList τ (weylDim posRoots) x| ≤
      C * (1 + ‖x‖) ^ ((posRoots.card : ℝ) - τ.length) := by
  rw [weylDim_eq_prod_affine]
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_fwdDiffList_prod_affine_le posRoots _ _ τ.get
  exact ⟨C, hC_pos, fun x ↦ by have h := hC x; rw [List.ofFn_get] at h; exact h⟩

/-- Strict interior Weyl chamber cone lower bound: if `0 < c`, then
`c₀ * (1 + ‖x‖) ^ posRoots.card ≤ weylDim posRoots x` throughout `InInteriorCone posRoots c`. -/
theorem exists_weylDim_ge_of_inInteriorCone {posRoots : Finset V} [IsPositiveRoots posRoots]
    {c : ℝ} (hc : 0 < c) : ∃ c₀ > 0, ∀ x : V, InInteriorCone posRoots c x →
      c₀ * (1 + ‖x‖) ^ posRoots.card ≤ weylDim posRoots x := by
  let lFactor : V → ℝ := fun α ↦
    min c ⟪α, finsetWeylVector posRoots⟫ / ⟪α, finsetWeylVector posRoots⟫
  have hl_pos : ∀ α ∈ posRoots, 0 < lFactor α := fun α hα ↦
    div_pos (lt_min hc (inner_weylVector_pos hα)) (inner_weylVector_pos hα)
  refine ⟨∏ α ∈ posRoots, lFactor α, prod_pos hl_pos, fun x hx ↦ ?_⟩
  rw [weylDim, ← Finset.prod_const, ← prod_mul_distrib]; gcongr with α hα
  · intro α hα; exact mul_nonneg (hl_pos α hα).le (by positivity)
  · have hρ := inner_weylVector_pos hα; have hxα := hx α hα; rw [inner_add_right]
    have hnum : min c ⟪α, finsetWeylVector posRoots⟫ * (1 + ‖x‖) ≤
        ⟪α, x⟫ + ⟪α, finsetWeylVector posRoots⟫ := by
      nlinarith [min_le_left c ⟪α, finsetWeylVector posRoots⟫,
        min_le_right c ⟪α, finsetWeylVector posRoots⟫, norm_nonneg x]
    simpa only [lFactor, div_mul_eq_mul_div] using div_le_div_of_nonneg_right hnum hρ.le

/-- Interior-cone relative Weyl dimension difference decay: on any strict interior chamber cone of
aperture `0 < c`, `|fwdDiffList τ (weylDim posRoots) x| / weylDim posRoots x ≤
C * (1 + ‖x‖) ^ (-τ.length)`. -/
theorem exists_abs_fwdDiffList_weylDim_div_le_of_inInteriorCone {posRoots : Finset V}
    [IsPositiveRoots posRoots] {c : ℝ} (hc : 0 < c) (τ : List V) : ∃ C > 0, ∀ x : V,
      InInteriorCone posRoots c x → |fwdDiffList τ (weylDim posRoots) x| / weylDim posRoots x ≤
        C * (1 + ‖x‖) ^ (-(τ.length : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_fwdDiffList_weylDim_le posRoots τ
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_weylDim_ge_of_inInteriorCone (posRoots := posRoots) hc
  refine ⟨C₁ / c₀, div_pos hC₁_pos hc₀_pos, fun x hx ↦ ?_⟩
  have hd_pos : 0 < weylDim posRoots x :=
    lt_of_lt_of_le zero_lt_one (one_le_weylDim_of_isDominant (hx.isDominant hc.le))
  rw [div_le_iff₀ hd_pos]
  have hident : C₁ * (1 + ‖x‖) ^ ((posRoots.card : ℝ) - (τ.length : ℝ)) =
      (C₁ / c₀) * (1 + ‖x‖) ^ (-(τ.length : ℝ)) * (c₀ * (1 + ‖x‖) ^ posRoots.card) := by
    rw [← Real.rpow_natCast (1 + ‖x‖) posRoots.card]
    have hmul : (C₁ / c₀) * (1 + ‖x‖) ^ (-(τ.length : ℝ)) *
        (c₀ * (1 + ‖x‖) ^ (posRoots.card : ℝ)) = ((C₁ / c₀) * c₀) *
          ((1 + ‖x‖) ^ (-(τ.length : ℝ)) * (1 + ‖x‖) ^ (posRoots.card : ℝ)) := by ring
    rw [hmul, div_mul_cancel₀ C₁ hc₀_pos.ne', ← Real.rpow_add (by positivity)]; ring_nf
  exact (hC₁ x).trans (hident.trans_le (mul_le_mul_of_nonneg_left (hc₀ x hx) (by positivity)))

/-- Single-step interior-cone Weyl dimension shift ratio bound: for `0 < c` and `μ ∈ V`,
`|weylDim posRoots (x + μ) / weylDim posRoots x - 1| ≤ C * (1 + ‖x‖)⁻¹`. -/
theorem exists_abs_weylDim_add_div_sub_one_le_of_inInteriorCone {posRoots : Finset V}
    [IsPositiveRoots posRoots] {c : ℝ} (hc : 0 < c) (μ : V) :
    ∃ C > 0, ∀ x : V, InInteriorCone posRoots c x →
      |weylDim posRoots (x + μ) / weylDim posRoots x - 1| ≤ C * (1 + ‖x‖)⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_fwdDiffList_weylDim_div_le_of_inInteriorCone (posRoots := posRoots) hc [μ]
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hd_pos : 0 < weylDim posRoots x :=
    lt_of_lt_of_le zero_lt_one (one_le_weylDim_of_isDominant (hx.isDominant hc.le))
  have heq : weylDim posRoots (x + μ) / weylDim posRoots x - 1 =
      fwdDiffList [μ] (weylDim posRoots) x / weylDim posRoots x := by
    simp only [fwdDiffList_cons, fwdDiffList_nil, fwdDiff_apply]
    rw [sub_div, div_self hd_pos.ne']
  rw [heq, abs_div, abs_of_pos hd_pos, ← Real.rpow_neg_one]; simpa using hC x hx

end PositiveRootSystem

section WeylGroupAction

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]

private lemma act_inv_apply (act : W →* (V ≃ₗᵢ[ℝ] V)) (w : W) (v : V) :
    act w⁻¹ (act w v) = v := by
  have h := LinearIsometryEquiv.congr_fun (act.map_mul w⁻¹ w) v
  rw [inv_mul_cancel, map_one] at h; exact h.symm

/-- Mixin class asserting Vandermonde–Weyl alternation
`∏ α ∈ posRoots, ⟪act w α, x⟫_ℝ = ((ε w : ℤ) : ℝ) * ∏ α ∈ posRoots, ⟪α, x⟫_ℝ`. -/
class IsWeylAlternating (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : outParam (W →* Units ℤ)) : Prop where
  /-- Vandermonde–Weyl alternation of the root-hyperplane product under `ε`. -/
  prod_inner_act : ∀ (w : W) (x : V),
    (∏ α ∈ posRoots, ⟪act w α, x⟫) = ((ε w : ℤ) : ℝ) * ∏ α ∈ posRoots, ⟪α, x⟫

/-- Characterization of `PaperLib.IsWeylAlternating`. -/
@[grind =] theorem isWeylAlternating_iff {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} : IsWeylAlternating posRoots act ε ↔ ∀ (w : W) (x : V),
      (∏ α ∈ posRoots, ⟪act w α, x⟫) = ((ε w : ℤ) : ℝ) * ∏ α ∈ posRoots, ⟪α, x⟫ :=
  ⟨fun h ↦ h.prod_inner_act, fun h ↦ ⟨h⟩⟩

/-- Shifted Weyl transformation law `weylDim posRoots (act w (x + finsetWeylVector posRoots) -
finsetWeylVector posRoots) = ((ε w : ℤ) : ℝ) * weylDim posRoots x`. -/
theorem weylDim_act_sub_weylVector {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} [IsWeylAlternating posRoots act ε] (w : W) (x : V) :
    weylDim posRoots (act w (x + finsetWeylVector posRoots) - finsetWeylVector posRoots) =
      ((ε w : ℤ) : ℝ) * weylDim posRoots x := by
  have hiso (α : V) : ⟪α, act w (x + finsetWeylVector posRoots)⟫ =
      ⟪act w⁻¹ α, x + finsetWeylVector posRoots⟫ := by
    have h1 := (act w⁻¹).inner_map_map α (act w (x + finsetWeylVector posRoots))
    rw [act_inv_apply] at h1; exact h1.symm
  have hsign : ((ε w⁻¹ : ℤ) : ℝ) = (ε w : ℤ) := by
    rcases Int.units_eq_one_or (ε w) with hs | hs <;> simp [map_inv, hs]
  simp only [weylDim, sub_add_cancel, prod_div_distrib, hiso,
    IsWeylAlternating.prod_inner_act (posRoots := posRoots) (act := act) w⁻¹, hsign, mul_div_assoc]

/-- Mixin class for a *reduced root-reflection action* `(posRoots, act, ε)`, extending
`PaperLib.IsWeylAlternating` with pairwise `ℝ`-non-collinearity and odd root reflections. -/
class IsReducedRootReflection (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : outParam (W →* Units ℤ)) : Prop extends IsWeylAlternating posRoots act ε where
  /-- Pairwise `ℝ`-non-collinearity of distinct positive roots. -/
  not_collinear : ∀ α ∈ posRoots, ∀ β ∈ posRoots, α ≠ β → ∀ c : ℝ, β ≠ c • α
  /-- Existence of an odd orthogonal reflection `s ∈ W` across `α^⊥` for each `α ∈ posRoots`. -/
  exists_reflection : ∀ α ∈ posRoots, ∃ s : W, ε s = -1 ∧
    ∀ x : V, act s x = x - (2 * ⟪α, x⟫ / ‖α‖ ^ 2) • α

/-- Characterization of `PaperLib.IsReducedRootReflection`. -/
@[grind =] theorem isReducedRootReflection_iff {posRoots : Finset V}
    {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ} : IsReducedRootReflection posRoots act ε ↔
      (∀ w x, (∏ α ∈ posRoots, ⟪act w α, x⟫) = ((ε w : ℤ) : ℝ) * ∏ α ∈ posRoots, ⟪α, x⟫) ∧
      (∀ α ∈ posRoots, ∀ β ∈ posRoots, α ≠ β → ∀ c : ℝ, β ≠ c • α) ∧
      ∀ α ∈ posRoots, ∃ s : W, ε s = -1 ∧ ∀ x : V, act s x = x - (2 * ⟪α, x⟫ / ‖α‖ ^ 2) • α :=
  ⟨fun h ↦ ⟨h.prod_inner_act, h.not_collinear, h.exists_reflection⟩, fun ⟨h1, h2, h3⟩ ↦
    { toIsWeylAlternating := ⟨h1⟩, not_collinear := h2, exists_reflection := h3 }⟩

/-- Mixin class for an *integral Weyl root-weight lattice* `(Λ, posRoots, act, ε)` on `(V, W)`. -/
class IsWeylRootLattice (Λ : AddSubgroup V) (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : outParam (W →* Units ℤ)) : Prop
    extends IsPositiveRoots posRoots, IsWeylAlternating posRoots act ε where
  /-- Faithfulness of the orthogonal Weyl action on `V`. -/
  act_injective : Function.Injective act
  /-- Weyl-group invariance of the weight lattice `Λ`. -/
  act_mem : ∀ w : W, ∀ ξ ∈ Λ, act w ξ ∈ Λ
  /-- Weyl-group invariance of the full root system `posRoots ∪ (-posRoots)`. -/
  act_mem_or_neg_mem : ∀ w : W, ∀ α ∈ posRoots, act w α ∈ posRoots ∨ -act w α ∈ posRoots
  /-- Coroot integrality `2 * ⟪α, ξ⟫_ℝ = k * ‖α‖ ^ 2` (`k : ℤ`) for `ξ ∈ Λ` and `α ∈ posRoots`. -/
  exists_int_inner : ∀ ξ ∈ Λ, ∀ α ∈ posRoots, ∃ k : ℤ, 2 * ⟪α, ξ⟫ = (k : ℝ) * ‖α‖ ^ 2

/-- Characterization of `PaperLib.IsWeylRootLattice`. -/
@[grind =] theorem isWeylRootLattice_iff {Λ : AddSubgroup V} {posRoots : Finset V}
    {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ} : IsWeylRootLattice Λ posRoots act ε ↔
      IsPositiveRoots posRoots ∧ Function.Injective act ∧ (∀ w : W, ∀ ξ ∈ Λ, act w ξ ∈ Λ) ∧
      (∀ w : W, ∀ α ∈ posRoots, act w α ∈ posRoots ∨ -act w α ∈ posRoots) ∧
      IsWeylAlternating posRoots act ε ∧
      ∀ ξ ∈ Λ, ∀ α ∈ posRoots, ∃ k : ℤ, 2 * ⟪α, ξ⟫ = (k : ℝ) * ‖α‖ ^ 2 :=
  ⟨fun h ↦ ⟨h.toIsPositiveRoots, h.act_injective, h.act_mem, h.act_mem_or_neg_mem,
      h.toIsWeylAlternating, h.exists_int_inner⟩,
    fun ⟨hpos, hinj, hΛ, hroots, halt, hint⟩ ↦
      { toIsPositiveRoots := hpos, toIsWeylAlternating := halt, act_injective := hinj,
        act_mem := hΛ, act_mem_or_neg_mem := hroots, exists_int_inner := hint }⟩

/-- Under `PaperLib.IsWeylRootLattice`, `posRoots ∪ posRoots.image Neg.neg` is `W`-invariant. -/
theorem IsWeylRootLattice.mem_union_image_neg {Λ : AddSubgroup V} {posRoots : Finset V}
    {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ} [DecidableEq V]
    [hL : IsWeylRootLattice Λ posRoots act ε] (w : W) {α : V}
    (hα : α ∈ posRoots ∪ posRoots.image Neg.neg) :
    act w α ∈ posRoots ∪ posRoots.image Neg.neg := by
  simp only [mem_union, mem_image] at hα ⊢
  rcases hα with hα | ⟨β, hβ, rfl⟩
  · exact (hL.act_mem_or_neg_mem w α hα).imp id fun hneg ↦ ⟨-act w α, hneg, neg_neg _⟩
  · rw [map_neg]; exact (hL.act_mem_or_neg_mem w β hβ).symm.imp id fun hpos ↦ ⟨act w β, hpos, rfl⟩

private lemma exists_inner_ne_zero_of_finset (T : Finset V) (hT : ∀ a ∈ T, a ≠ 0) :
    ∃ x : V, ∀ a ∈ T, ⟪a, x⟫ ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert b S hbS ih =>
    obtain ⟨x, hx⟩ := ih (fun a ha ↦ hT a (mem_insert_of_mem ha))
    have hb0 : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr (hT b (mem_insert_self b S))
    let bad : Finset ℝ := insert (-⟪b, x⟫ / ⟪b, b⟫) (S.image fun a ↦ -⟪a, x⟫ / ⟪a, b⟫)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨x + t • b, fun a ha ↦ ?_⟩; rw [inner_add_right, inner_smul_right]
    rcases mem_insert.mp ha with rfl | haS
    · intro h0; apply ht; rw [mem_insert]; left; exact eq_div_of_mul_eq hb0 (by linarith)
    · by_cases hab : ⟪a, b⟫ = 0
      · rw [hab, mul_zero, add_zero]; exact hx a haS
      · intro h0; apply ht; rw [mem_insert]; right
        exact mem_image.mpr ⟨a, haS, (eq_div_of_mul_eq hab (by linarith)).symm⟩

section FiniteWeylGroup

variable [Fintype W]

omit [Group W] in
private lemma poly_orbit_eq_zero {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (c : W → ι → ℝ) (ha : ∀ i ∈ S, a i ≠ 0) (hinj : Set.InjOn (fun i ↦ -b i / a i) S)
    (hroot : ∀ i ∈ S, (∑ w : W, ∏ j ∈ S, (b j + c w j + a j * (-b i / a i))) = 0) :
    (∑ w : W, ∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i + c w i))) -
      Polynomial.C (Fintype.card W : ℝ) *
        ∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) = 0 := by
  classical
  let p := (∑ w : W, ∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i + c w i))) -
    Polynomial.C (Fintype.card W : ℝ) *
      ∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))
  have hdeg_lt : p.degree < (S.card : WithBot ℕ) := by
    have heq : p = ∑ w : W, ((∏ i ∈ S,
        (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i + c w i))) -
          ∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))) := by
      dsimp only [p]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
    rw [heq]
    have hdeg (d : ι → ℝ) :
        (∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (d i))).degree =
          (S.card : WithBot ℕ) := by
      rw [Polynomial.degree_prod]
      simp [sum_congr rfl fun i hi ↦ Polynomial.degree_linear (ha i hi)]
    have hlc (d : ι → ℝ) :
        (∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (d i))).leadingCoeff =
          ∏ i ∈ S, a i := by
      rw [Polynomial.leadingCoeff_prod]
      exact prod_congr rfl fun i hi ↦ Polynomial.leadingCoeff_linear (ha i hi)
    refine (Polynomial.degree_sum_le univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe S.card)).mpr fun w _ ↦ ?_)
    have hw_ne : (∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i + c w i))) ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (by rw [hlc]; exact prod_ne_zero_iff.mpr ha)
    exact (Polynomial.degree_sub_lt_left ((hdeg _).trans (hdeg b).symm) hw_ne
      ((hlc _).trans (hlc b).symm)).trans_eq (hdeg _)
  by_contra hp
  have hlt : p.natDegree < (S.image fun i ↦ -b i / a i).card := by
    rw [card_image_of_injOn hinj]
    exact WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hp).symm.trans_lt hdeg_lt)
  refine hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p _ (fun r hr ↦ ?_) hlt)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
  simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  have h1 : (∑ w : W, ∏ x ∈ S, (a x * (-b i / a i) + (b x + c w x))) = 0 := by
    simpa only [add_comm] using hroot i hi
  have h2 : (∏ x ∈ S, (a x * (-b i / a i) + b x)) = 0 :=
    prod_eq_zero hi (by rw [mul_div_cancel₀ _ (ha i hi)]; ring)
  rw [h1, h2, mul_zero, sub_zero]

private lemma sum_orbit_prod_inner_eq_zero_of_ortho {posRoots : Finset V}
    {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ} [IsReducedRootReflection posRoots act ε]
    {α : V} (hα : α ∈ posRoots) (v z : V) (hz : ⟪α, z⟫ = 0) :
    (∑ w : W, ∏ β ∈ posRoots, ⟪β, act w v + z⟫) = 0 := by
  obtain ⟨s, hs_sign, hs_act⟩ := IsReducedRootReflection.exists_reflection (act := act) α hα
  have hfix : act s z = z := by rw [hs_act z, hz, mul_zero, zero_div, zero_smul, sub_zero]
  have hterm (w : W) : (∏ β ∈ posRoots, ⟪β, act (s * w) v + z⟫) =
      -(∏ β ∈ posRoots, ⟪β, act w v + z⟫) := by
    have hsw : act (s * w) v + z = act s (act w v + z) := by
      have hm : act (s * w) v = act s (act w v) := by rw [map_mul]; rfl
      rw [hm, map_add, hfix]
    have hiso (β : V) : ⟪β, act s (act w v + z)⟫ = ⟪act s⁻¹ β, act w v + z⟫ := by
      have h1 := (act s⁻¹).inner_map_map β (act s (act w v + z))
      rw [act_inv_apply] at h1; exact h1.symm
    have hs_inv : ((ε s⁻¹ : ℤ) : ℝ) = -1 := by simp [map_inv, hs_sign]
    simp_rw [hsw, hiso]
    rw [IsWeylAlternating.prod_inner_act (posRoots := posRoots) (act := act) s⁻¹,
      hs_inv, neg_one_mul]
  have hneg : (∑ w : W, ∏ β ∈ posRoots, ⟪β, act w v + z⟫) =
      -(∑ w : W, ∏ β ∈ posRoots, ⟪β, act w v + z⟫) := by
    rw [← sum_neg_distrib]
    exact (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun w ↦ (hterm w).symm).symm
  linarith

private lemma sum_prod_inner_act_add_of_not_two_ortho {posRoots : Finset V}
    {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ} [IsPositiveRoots posRoots]
    [IsReducedRootReflection posRoots act ε] (v z : V)
    (hnot2 : ∀ α ∈ posRoots, ∀ β ∈ posRoots, α ≠ β → ¬ (⟪α, z⟫ = 0 ∧ ⟪β, z⟫ = 0)) :
    (∑ w : W, ∏ α ∈ posRoots, ⟪α, act w v + z⟫) =
      (Fintype.card W : ℝ) * ∏ α ∈ posRoots, ⟪α, z⟫ := by
  classical
  obtain ⟨u, hu⟩ := exists_inner_ne_zero_of_finset
    (posRoots ∪ (posRoots ×ˢ posRoots).biUnion fun p ↦
      if p.1 ≠ p.2 then {⟪p.2, z⟫ • p.1 - ⟪p.1, z⟫ • p.2} else ∅)
    (fun a ha ↦ by
      rcases mem_union.mp ha with ha1 | ha2
      · exact IsPositiveRoots.ne_zero ha1
      · obtain ⟨⟨α, β⟩, hp, ha_mem⟩ := mem_biUnion.mp ha2
        rcases mem_product.mp hp with ⟨hα, hβ⟩
        split_ifs at ha_mem with hne
        · rw [mem_singleton] at ha_mem; subst ha_mem; intro hzero
          have heq : ⟪β, z⟫ • α = ⟪α, z⟫ • β := sub_eq_zero.mp hzero
          by_cases hαz : ⟪α, z⟫ = 0
          · rw [hαz, zero_smul] at heq
            exact hnot2 α hα β hβ hne
              ⟨hαz, (smul_eq_zero.mp heq).resolve_right (IsPositiveRoots.ne_zero hα)⟩
          · refine IsReducedRootReflection.not_collinear (posRoots := posRoots) (act := act)
              α hα β hβ hne (⟪β, z⟫ / ⟪α, z⟫) ?_
            have h2 := congr_arg (⟪α, z⟫⁻¹ • ·) heq.symm
            rwa [inv_smul_smul₀ hαz, smul_smul, inv_mul_eq_div] at h2
        · simp at ha_mem)
  have hu_pos (α : V) (hα : α ∈ posRoots) : ⟪α, u⟫ ≠ 0 := hu α (mem_union_left _ hα)
  have poly0 := poly_orbit_eq_zero (W := W) posRoots
    (fun α ↦ ⟪α, u⟫) (fun α ↦ ⟪α, z⟫) (fun w α ↦ ⟪α, act w v⟫) hu_pos
    (fun α hα β hβ hquot ↦ by
      by_contra hne
      have hmem : ⟪β, z⟫ • α - ⟪α, z⟫ • β ∈
          (posRoots ×ˢ posRoots).biUnion fun p ↦
            if p.1 ≠ p.2 then {⟪p.2, z⟫ • p.1 - ⟪p.1, z⟫ • p.2} else ∅ :=
        mem_biUnion.mpr ⟨(α, β), mem_product.mpr ⟨hα, hβ⟩, by simp [hne]⟩
      have hne0 := hu _ (mem_union_right _ hmem)
      rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real] at hne0
      have hmul := (div_eq_div_iff (hu_pos α hα) (hu_pos β hβ)).mp hquot
      apply hne0; linarith)
    (fun α hα ↦ by
      have hz : ⟪α, z + (-⟪α, z⟫ / ⟪α, u⟫) • u⟫ = 0 := by
        rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ (hu_pos α hα)]; ring
      have hsum0 := sum_orbit_prod_inner_eq_zero_of_ortho (act := act) hα v _ hz
      convert hsum0 using 2 with w; refine prod_congr rfl fun β _ ↦ ?_
      rw [inner_add_right, inner_add_right, inner_smul_right]; ring)
  have hev := congr_arg (Polynomial.eval 0) poly0
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_zero, mul_zero, zero_add] at hev
  have hrew : (∑ w : W, ∏ α ∈ posRoots, (⟪α, z⟫ + ⟪α, act w v⟫)) =
      ∑ w : W, ∏ α ∈ posRoots, ⟪α, act w v + z⟫ :=
    sum_congr rfl fun w _ ↦ prod_congr rfl fun α _ ↦ by rw [inner_add_right, add_comm]
  linarith

/-- Weyl-orbit harmonicity of the root-hyperplane product polynomial: for any positive root system
`posRoots` equipped with a reduced root-reflection action of a finite group `W`,
`∑ w : W, ∏ α ∈ posRoots, ⟪α, act w v + y⟫_ℝ = (Fintype.card W : ℝ) * ∏ α ∈ posRoots, ⟪α, y⟫_ℝ`
for all `v, y : V`. -/
theorem sum_prod_inner_act_add {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} [IsPositiveRoots posRoots]
    [IsReducedRootReflection posRoots act ε] (v y : V) :
    (∑ w : W, ∏ α ∈ posRoots, ⟪α, act w v + y⟫) =
      (Fintype.card W : ℝ) * ∏ α ∈ posRoots, ⟪α, y⟫ := by
  classical
  obtain ⟨u₀, hu₀⟩ :=
    exists_inner_ne_zero_of_finset posRoots (fun _ hα ↦ IsPositiveRoots.ne_zero hα)
  let badS : Finset ℝ := insert 0 (posRoots.image fun α ↦ -⟪α, y⟫ / ⟪α, u₀⟫)
  let q : Polynomial ℝ :=
    (∑ w : W, ∏ α ∈ posRoots,
      (Polynomial.C ⟪α, u₀⟫ * Polynomial.X + Polynomial.C (⟪α, y⟫ + ⟪α, act w v⟫))) -
    Polynomial.C (Fintype.card W : ℝ) *
      ∏ α ∈ posRoots, (Polynomial.C ⟪α, u₀⟫ * Polynomial.X + Polynomial.C ⟪α, y⟫)
  have hq_eval (s : ℝ) (hs : s ∉ badS) : q.eval s = 0 := by
    have hno_orth : ∀ α ∈ posRoots, ⟪α, y + s • u₀⟫ ≠ 0 := by
      intro α hα h0; rw [inner_add_right, inner_smul_right] at h0; apply hs; rw [mem_insert]; right
      exact mem_image.mpr ⟨α, hα, (eq_div_of_mul_eq (hu₀ α hα) (by linarith)).symm⟩
    have hline := sum_prod_inner_act_add_of_not_two_ortho (posRoots := posRoots) (act := act)
      v (y + s • u₀) (fun α hα _ _ _ ⟨h1, _⟩ ↦ hno_orth α hα h1)
    simp only [q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    have h1 : (∑ w : W, ∏ α ∈ posRoots, (⟪α, u₀⟫ * s + (⟪α, y⟫ + ⟪α, act w v⟫))) =
        ∑ w : W, ∏ α ∈ posRoots, ⟪α, act w v + (y + s • u₀)⟫ :=
      sum_congr rfl fun w _ ↦ prod_congr rfl fun α _ ↦ by
        rw [inner_add_right, inner_add_right, inner_smul_right]; ring
    have h2 : (∏ α ∈ posRoots, (⟪α, u₀⟫ * s + ⟪α, y⟫)) =
        ∏ α ∈ posRoots, ⟪α, y + s • u₀⟫ :=
      prod_congr rfl fun α _ ↦ by rw [inner_add_right, inner_smul_right]; ring
    rw [h1, h2, hline, sub_self]
  have hq0 : q = 0 := by
    by_contra hq_ne
    obtain ⟨T, hT_sub, _⟩ :=
      (Set.infinite_univ.sdiff badS.finite_toSet).exists_subset_card_eq (q.natDegree + 1)
    exact hq_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q T
      (fun s hs ↦ hq_eval s (hT_sub hs).2) (by omega))
  have hev := congr_arg (Polynomial.eval 0) hq0
  simp only [q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_zero, mul_zero, zero_add] at hev
  have hrew : (∑ w : W, ∏ α ∈ posRoots, (⟪α, y⟫ + ⟪α, act w v⟫)) =
      ∑ w : W, ∏ α ∈ posRoots, ⟪α, act w v + y⟫ :=
    sum_congr rfl fun w _ ↦ prod_congr rfl fun α _ ↦ by rw [inner_add_right, add_comm]
  linarith

/-- Weyl-orbit harmonicity (mean-value theorem) of `PaperLib.weylDim`: for any positive root system
`posRoots` equipped with a reduced root-reflection action of a finite group `W`,
`∑ w : W, weylDim posRoots (x + act w (finsetWeylVector posRoots)) =
(Fintype.card W : ℝ) * weylDim posRoots x` for all `x : V`. -/
theorem sum_weylDim_add_act_weylVector {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} [IsPositiveRoots posRoots]
    [IsReducedRootReflection posRoots act ε] (x : V) :
    (∑ w : W, weylDim posRoots (x + act w (finsetWeylVector posRoots))) =
      (Fintype.card W : ℝ) * weylDim posRoots x := by
  simp_rw [weylDim_apply, prod_div_distrib]; rw [← sum_div, ← mul_div_assoc]; congr 1
  have hshift (w : W) : x + act w (finsetWeylVector posRoots) + finsetWeylVector posRoots =
      act w (finsetWeylVector posRoots) + (x + finsetWeylVector posRoots) := by abel
  simp_rw [hshift]
  exact sum_prod_inner_act_add (posRoots := posRoots) (act := act)
    (finsetWeylVector posRoots) (x + finsetWeylVector posRoots)

end FiniteWeylGroup

end WeylGroupAction

section RealWitnesses

/-- The empty positive root set forms a `PaperLib.IsPositiveRoots` on any real inner product
space `V`. -/
instance instIsPositiveRootsEmpty {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsPositiveRoots (∅ : Finset V) where
  zero_notMem := by simp
  neg_notMem := by simp
  exists_pos_nat_inner_weylVector := by simp

/-- Orthogonal sign-reflection action of `Units ℤ` (`{±1}`) on `ℝ`. -/
@[expose] noncomputable def signReflectAct : Units ℤ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun u := if u = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
  map_one' := rfl
  map_mul' u v := by
    ext x; rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp

/-- Definitional unfolding of `PaperLib.signReflectAct`. -/
theorem signReflectAct_def (u : Units ℤ) :
    signReflectAct u =
      if u = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ := rfl

/-- Pointwise evaluation formula for `PaperLib.signReflectAct`. -/
@[simp, grind =] theorem signReflectAct_apply (u : Units ℤ) (x : ℝ) :
    signReflectAct u x = if u = 1 then x else -x := by
  by_cases hu : u = 1 <;> simp [signReflectAct, hu]

/-- The Weyl vector of `{2} ⊆ ℝ` is `1`. -/
@[grind =] theorem weylVector_real_singleton_two : finsetWeylVector ({2} : Finset ℝ) = 1 := by
  rw [finsetWeylVector_singleton]; norm_num

/-- Positive `[Nontrivial]` witness for `PaperLib.IsPositiveRoots` on `ℝ` with `posRoots = {2}`. -/
instance instIsPositiveRootsRealTwo : IsPositiveRoots ({2} : Finset ℝ) where
  zero_notMem := by norm_num
  neg_notMem α hα := by rw [mem_singleton.mp hα]; norm_num
  exists_pos_nat_inner_weylVector α hα := by
    rw [mem_singleton.mp hα, weylVector_real_singleton_two]; exact ⟨1, le_rfl, by simp; norm_num⟩

/-- Negative `[Nontrivial]` witness for `PaperLib.IsPositiveRoots` on `ℝ` (`{-2, 2}`). -/
theorem not_isPositiveRoots_real_neg_two_two : ¬ IsPositiveRoots ({-2, 2} : Finset ℝ) :=
  fun h ↦ h.neg_notMem 2 (by simp) (by simp)

/-- Positive `[Nontrivial]` witness for `PaperLib.IsWeylRootLattice` on `ℝ`. -/
instance instIsWeylRootLatticeRealTwo :
    IsWeylRootLattice (Int.castAddHom ℝ).range ({2} : Finset ℝ)
      signReflectAct (MonoidHom.id (Units ℤ)) where
  act_injective u v huv := by
    have h1 := LinearIsometryEquiv.congr_fun huv (1 : ℝ)
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [signReflectAct] at h1 ⊢ <;> norm_num at h1
  act_mem := by
    rintro w _ ⟨k, rfl⟩; rcases Int.units_eq_one_or w with rfl | rfl
    · exact ⟨k, by simp [signReflectAct]⟩
    · exact ⟨-k, by simp [signReflectAct]⟩
  act_mem_or_neg_mem w α hα := by
    rw [mem_singleton.mp hα]; rcases Int.units_eq_one_or w with rfl | rfl <;> simp [signReflectAct]
  prod_inner_act w x := by rcases Int.units_eq_one_or w with rfl | rfl <;> simp [signReflectAct]
  exists_int_inner := by rintro _ ⟨k, rfl⟩ α hα; rw [mem_singleton.mp hα]; exact ⟨k, by simp; ring⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.IsReducedRootReflection` on `ℝ`. -/
instance instIsReducedRootReflectionRealTwo :
    IsReducedRootReflection ({2} : Finset ℝ) signReflectAct (MonoidHom.id (Units ℤ)) where
  prod_inner_act := IsWeylAlternating.prod_inner_act
  not_collinear α hα β hβ hne :=
    absurd ((mem_singleton.mp hα).trans (mem_singleton.mp hβ).symm) hne
  exists_reflection α hα := by
    rw [mem_singleton.mp hα]; exact ⟨-1, rfl, fun x ↦ by simp [RCLike.inner_apply]; ring⟩

/-- Negative `[Nontrivial]` witness for `PaperLib.IsWeylAlternating` on `ℝ` with trivial sign
`1`. -/
theorem not_isWeylAlternating_real_two_one :
    ¬ IsWeylAlternating ({2} : Finset ℝ) signReflectAct (1 : Units ℤ →* Units ℤ) := by
  intro h; have halt := h.prod_inner_act (-1 : Units ℤ) (1 : ℝ)
  simp [signReflectAct] at halt; norm_num at halt

/-- Negative `[Nontrivial]` witness for `PaperLib.IsReducedRootReflection` on `ℝ` with sign `1`. -/
theorem not_isReducedRootReflection_real_two_one :
    ¬ IsReducedRootReflection ({2} : Finset ℝ) signReflectAct (1 : Units ℤ →* Units ℤ) :=
  fun h ↦ not_isWeylAlternating_real_two_one h.toIsWeylAlternating

/-- Negative `[Nontrivial]` witness for `PaperLib.IsWeylRootLattice` on `ℝ` with sign `1`. -/
theorem not_isWeylRootLattice_real_two_one :
    ¬ IsWeylRootLattice (Int.castAddHom ℝ).range ({2} : Finset ℝ)
      signReflectAct (1 : Units ℤ →* Units ℤ) :=
  fun h ↦ not_isWeylAlternating_real_two_one h.toIsWeylAlternating

/-- Positive `[Nontrivial]` witness for `PaperLib.InInteriorCone` on `ℝ` at `x = 1`. -/
theorem inInteriorCone_real_two_one : InInteriorCone ({2} : Finset ℝ) 1 1 := by
  simp [InInteriorCone]

/-- Negative `[Nontrivial]` witness for `PaperLib.InInteriorCone` on `ℝ` at `x = -1`. -/
theorem not_inInteriorCone_real_two_neg_one : ¬ InInteriorCone ({2} : Finset ℝ) 1 (-1) := by
  simp [InInteriorCone]; norm_num

/-- Positive `[Nontrivial]` witness for `PaperLib.IsDominant` on `ℝ` at `x = 1`. -/
theorem isDominant_real_two_one : IsDominant ({2} : Finset ℝ) 1 := by simp [IsDominant]

/-- Negative `[Nontrivial]` witness for `PaperLib.IsDominant` on `ℝ` at `x = -1`. -/
theorem not_isDominant_real_two_neg_one : ¬ IsDominant ({2} : Finset ℝ) (-1) := by
  simp [IsDominant]

/-- Closed-form evaluation `weylDim {2} x = x + 1` on `ℝ`. -/
@[simp, grind =] theorem weylDim_real_singleton_two (x : ℝ) :
    weylDim ({2} : Finset ℝ) x = x + 1 := by simp [weylDim]

end RealWitnesses

section BrauerKlimyk

section WeylCharacters

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exponential character `e_ν(t) = exp(i * ⟪ν, t⟫_ℝ)` on a real inner product space `V`. -/
@[expose] noncomputable def weylExp (ν t : V) : ℂ :=
  Complex.exp (Complex.I * (⟪ν, t⟫ : ℂ))

/-- Definitional unfolding of `PaperLib.weylExp`. -/
theorem weylExp_def (ν t : V) : weylExp ν t = Complex.exp (Complex.I * (⟪ν, t⟫ : ℂ)) := rfl

/-- At `ν = 0`, `PaperLib.weylExp` evaluates to `1`. -/
@[simp, grind =] theorem weylExp_zero_left (t : V) : weylExp 0 t = 1 := by
  simp [weylExp]

/-- At `t = 0`, `PaperLib.weylExp` evaluates to `1`. -/
@[simp, grind =] theorem weylExp_zero_right (ν : V) : weylExp ν 0 = 1 := by
  simp [weylExp]

/-- Multiplicative law `weylExp (ν₁ + ν₂) t = weylExp ν₁ t * weylExp ν₂ t`. -/
theorem weylExp_add_left (ν₁ ν₂ t : V) : weylExp (ν₁ + ν₂) t = weylExp ν₁ t * weylExp ν₂ t := by
  simp only [weylExp, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

variable [Group W] [Fintype W]

/-- Weyl alternating numerator `A_ν(t) = ∑ w : W, (ε w : ℂ) * weylExp (act w ν) t`. -/
@[expose] noncomputable def weylNumerator (act : W →* (V ≃ₗᵢ[ℝ] V)) (ε : W →* Units ℤ)
    (ν t : V) : ℂ :=
  ∑ w : W, ((ε w : ℤ) : ℂ) * weylExp (act w ν) t

/-- Definitional unfolding of `PaperLib.weylNumerator`. -/
theorem weylNumerator_def (act : W →* (V ≃ₗᵢ[ℝ] V)) (ε : W →* Units ℤ) (ν t : V) :
    weylNumerator act ε ν t = ∑ w : W, ((ε w : ℤ) : ℂ) * weylExp (act w ν) t := rfl

/-- Weyl denominator `A_{ρ(posRoots)}(t) = weylNumerator act ε (finsetWeylVector posRoots) t`. -/
@[expose] noncomputable def weylDenominator (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : W →* Units ℤ) (t : V) : ℂ :=
  weylNumerator act ε (finsetWeylVector posRoots) t

/-- Definitional unfolding of `PaperLib.weylDenominator`. -/
theorem weylDenominator_def (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : W →* Units ℤ) (t : V) :
    weylDenominator posRoots act ε t = weylNumerator act ε (finsetWeylVector posRoots) t := rfl

/-- Weyl character quotient `χ_ξ(t) = A_{ξ + ρ(posRoots)}(t) / A_{ρ(posRoots)}(t)`
(on the regular locus `weylDenominator posRoots act ε t ≠ 0`). -/
@[expose] noncomputable def weylCharQuot (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : W →* Units ℤ) (ξ t : V) : ℂ :=
  weylNumerator act ε (ξ + finsetWeylVector posRoots) t / weylDenominator posRoots act ε t

/-- Definitional unfolding of `PaperLib.weylCharQuot`. -/
theorem weylCharQuot_def (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : W →* Units ℤ) (ξ t : V) :
    weylCharQuot posRoots act ε ξ t =
      weylNumerator act ε (ξ + finsetWeylVector posRoots) t / weylDenominator posRoots act ε t :=
  rfl

/-- Dimension-normalized Weyl character quotient `χ̃_ξ(t) = χ_ξ(t) / (weylDim posRoots ξ : ℂ)`. -/
@[expose] noncomputable def normWeylCharQuot (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : W →* Units ℤ) (ξ t : V) : ℂ :=
  weylCharQuot posRoots act ε ξ t / (weylDim posRoots ξ : ℂ)

/-- Definitional unfolding of `PaperLib.normWeylCharQuot`. -/
theorem normWeylCharQuot_def (posRoots : Finset V) (act : W →* (V ≃ₗᵢ[ℝ] V))
    (ε : W →* Units ℤ) (ξ t : V) :
    normWeylCharQuot posRoots act ε ξ t =
      weylCharQuot posRoots act ε ξ t / (weylDim posRoots ξ : ℂ) := rfl

end WeylCharacters

section FourierAndBrauerKlimyk

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Fourier character `ψ_{S, m}(t) = ∑ μ ∈ S, (m μ : ℂ) * weylExp μ t` of a finite weight family
`(S, m)`. -/
@[expose] noncomputable def fourierChar (S : Finset V) (m : V → ℝ) (t : V) : ℂ :=
  ∑ μ ∈ S, (m μ : ℂ) * weylExp μ t

/-- Definitional unfolding of `PaperLib.fourierChar`. -/
theorem fourierChar_def (S : Finset V) (m : V → ℝ) (t : V) :
    fourierChar S m t = ∑ μ ∈ S, (m μ : ℂ) * weylExp μ t := rfl

/-- At `t = 0`, `PaperLib.fourierChar S m 0 = ∑ μ ∈ S, (m μ : ℂ)`. -/
@[simp, grind =] theorem fourierChar_zero (S : Finset V) (m : V → ℝ) :
    fourierChar S m 0 = ∑ μ ∈ S, (m μ : ℂ) := by
  simp [fourierChar]

variable [Group W]

/-- Predicate asserting that a finite weight family `(S, m)` is invariant under the Weyl action
`act : W →* (V ≃ₗᵢ[ℝ] V)`. -/
@[expose] def IsWeylInvariantWeightFamily (act : W →* (V ≃ₗᵢ[ℝ] V)) (S : Finset V) (m : V → ℝ) :
    Prop :=
  ∀ w : W, ∀ μ ∈ S, act w μ ∈ S ∧ m (act w μ) = m μ

/-- Characterization of `PaperLib.IsWeylInvariantWeightFamily`. -/
@[grind =] theorem isWeylInvariantWeightFamily_iff {act : W →* (V ≃ₗᵢ[ℝ] V)} {S : Finset V}
    {m : V → ℝ} : IsWeylInvariantWeightFamily act S m ↔
      ∀ w : W, ∀ μ ∈ S, act w μ ∈ S ∧ m (act w μ) = m μ := Iff.rfl

/-- Weight-set invariance projection for `PaperLib.IsWeylInvariantWeightFamily`. -/
theorem IsWeylInvariantWeightFamily.act_mem {act : W →* (V ≃ₗᵢ[ℝ] V)} {S : Finset V} {m : V → ℝ}
    (hm : IsWeylInvariantWeightFamily act S m) (w : W) {μ : V} (hμ : μ ∈ S) : act w μ ∈ S :=
  (hm w μ hμ).1

/-- Multiplicity invariance projection for `PaperLib.IsWeylInvariantWeightFamily`. -/
theorem IsWeylInvariantWeightFamily.apply_act {act : W →* (V ≃ₗᵢ[ℝ] V)} {S : Finset V} {m : V → ℝ}
    (hm : IsWeylInvariantWeightFamily act S m) (w : W) {μ : V} (hμ : μ ∈ S) :
    m (act w μ) = m μ :=
  (hm w μ hμ).2

variable [Fintype W]

/-- Brauer–Klimyk numerator product formula: for any `W`-invariant weight family `(S, m)` and
`ξ, ρ₀, t : V`, `ψ_{S, m}(t) * A_{ξ + ρ₀}(t) = ∑ μ ∈ S, m μ * A_{ξ + μ + ρ₀}(t)`. -/
theorem fourierChar_mul_weylNumerator {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ}
    {S : Finset V} {m : V → ℝ} (hm : IsWeylInvariantWeightFamily act S m) (ξ ρ₀ t : V) :
    fourierChar S m t * weylNumerator act ε (ξ + ρ₀) t =
      ∑ μ ∈ S, (m μ : ℂ) * weylNumerator act ε (ξ + μ + ρ₀) t := by
  simp only [fourierChar, weylNumerator, sum_mul, mul_sum]
  have hinner : ∀ w : W,
      (∑ μ ∈ S, (m μ : ℂ) * weylExp μ t * (((ε w : ℤ) : ℂ) * weylExp (act w (ξ + ρ₀)) t)) =
        ∑ μ ∈ S, (m μ : ℂ) * (((ε w : ℤ) : ℂ) * weylExp (act w (ξ + μ + ρ₀)) t) := by
    intro w
    refine (sum_bij (fun μ _ ↦ act w μ) (fun μ hμ ↦ hm.act_mem w hμ)
      (fun _ _ _ _ h ↦ (act w).injective h)
      (fun ν hν ↦ ⟨act w⁻¹ ν, hm.act_mem w⁻¹ hν, by
        have h1 := LinearIsometryEquiv.congr_fun (act.map_mul w w⁻¹) ν
        rw [mul_inv_cancel, map_one] at h1; exact h1.symm⟩)
      fun μ hμ ↦ ?_).symm
    rw [hm.apply_act w hμ, show ξ + μ + ρ₀ = μ + (ξ + ρ₀) by abel, map_add, weylExp_add_left]
    ring
  simp_rw [hinner]
  exact sum_comm

/-- Brauer–Klimyk numerator central second-difference identity:
`(ψ_{S, m}(0) - ψ_{S, m}(t)) * A_{ξ + ρ₀}(t) = (centeredDiff2 S m (fun η ↦ A_{η + ρ₀}(t))) ξ`. -/
theorem fourierChar_zero_sub_mul_weylNumerator {act : W →* (V ≃ₗᵢ[ℝ] V)} {ε : W →* Units ℤ}
    {S : Finset V} {m : V → ℝ} (hm : IsWeylInvariantWeightFamily act S m) (ξ ρ₀ t : V) :
    (fourierChar S m 0 - fourierChar S m t) * weylNumerator act ε (ξ + ρ₀) t =
      centeredDiff2 S m (fun η ↦ weylNumerator act ε (η + ρ₀) t) ξ := by
  rw [sub_mul, fourierChar_zero, sum_mul, fourierChar_mul_weylNumerator hm, ← sum_sub_distrib,
    centeredDiff2_apply]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Complex.real_smul, mul_sub]

/-- Brauer–Klimyk Weyl character quotient product formula on the regular locus
`weylDenominator posRoots act ε t ≠ 0`. -/
theorem fourierChar_mul_weylCharQuot {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} {S : Finset V} {m : V → ℝ} (hm : IsWeylInvariantWeightFamily act S m)
    {ξ t : V} (hden : weylDenominator posRoots act ε t ≠ 0) :
    fourierChar S m t * weylCharQuot posRoots act ε ξ t =
      ∑ μ ∈ S, (m μ : ℂ) * weylCharQuot posRoots act ε (ξ + μ) t := by
  simp only [weylCharQuot_def]
  rw [← mul_div_assoc, div_eq_iff hden, sum_mul]
  have hterm : ∀ μ ∈ S,
      (m μ : ℂ) * (weylNumerator act ε (ξ + μ + finsetWeylVector posRoots) t /
        weylDenominator posRoots act ε t) * weylDenominator posRoots act ε t =
      (m μ : ℂ) * weylNumerator act ε (ξ + μ + finsetWeylVector posRoots) t := fun μ _ ↦ by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  rw [sum_congr rfl hterm]
  exact fourierChar_mul_weylNumerator hm ξ (finsetWeylVector posRoots) t

/-- Brauer–Klimyk Weyl character quotient central second-difference identity on the regular locus
`weylDenominator posRoots act ε t ≠ 0`. -/
theorem fourierChar_zero_sub_mul_weylCharQuot {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} {S : Finset V} {m : V → ℝ} (hm : IsWeylInvariantWeightFamily act S m)
    {ξ t : V} (hden : weylDenominator posRoots act ε t ≠ 0) :
    (fourierChar S m 0 - fourierChar S m t) * weylCharQuot posRoots act ε ξ t =
      centeredDiff2 S m (fun η ↦ weylCharQuot posRoots act ε η t) ξ := by
  rw [sub_mul, fourierChar_zero, sum_mul, fourierChar_mul_weylCharQuot hm hden, ← sum_sub_distrib,
    centeredDiff2_apply]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Complex.real_smul, mul_sub]

/-- Brauer–Klimyk dimension-normalized character quotient central second-difference identity when
`weylDenominator posRoots act ε t ≠ 0`, `weylDim posRoots ξ ≠ 0`, and
`∀ μ ∈ S, weylDim posRoots (ξ + μ) ≠ 0`. -/
theorem fourierChar_zero_sub_mul_normWeylCharQuot {posRoots : Finset V} {act : W →* (V ≃ₗᵢ[ℝ] V)}
    {ε : W →* Units ℤ} {S : Finset V} {m : V → ℝ} (hm : IsWeylInvariantWeightFamily act S m)
    {ξ t : V} (hden : weylDenominator posRoots act ε t ≠ 0) (hξ : weylDim posRoots ξ ≠ 0)
    (hξμ : ∀ μ ∈ S, weylDim posRoots (ξ + μ) ≠ 0) :
    (fourierChar S m 0 - fourierChar S m t) * normWeylCharQuot posRoots act ε ξ t =
      centeredDiff2 S m (fun η ↦ normWeylCharQuot posRoots act ε η t) ξ -
        ∑ μ ∈ S, (m μ : ℂ) * ((weylDim posRoots (ξ + μ) / weylDim posRoots ξ - 1 : ℝ) : ℂ) *
          normWeylCharQuot posRoots act ε (ξ + μ) t := by
  have hξC : (weylDim posRoots ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hbk := fourierChar_zero_sub_mul_weylCharQuot hm (posRoots := posRoots) (ξ := ξ) hden
  have hlhs : (fourierChar S m 0 - fourierChar S m t) * normWeylCharQuot posRoots act ε ξ t =
      ((fourierChar S m 0 - fourierChar S m t) * weylCharQuot posRoots act ε ξ t) /
        (weylDim posRoots ξ : ℂ) := by
    rw [normWeylCharQuot_def, mul_div_assoc]
  rw [hlhs, hbk, centeredDiff2_apply, sum_div, centeredDiff2_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμC : (weylDim posRoots (ξ + μ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hξμ μ hμ)
  simp only [Complex.real_smul, normWeylCharQuot_def, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one]
  field_simp [hξC, hμC]
  ring

end FourierAndBrauerKlimyk

end BrauerKlimyk

section CanonicalRealizations

section TorusAndSU2

/-- Standard integer lattice `ℤⁿ ≤ EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def euclidIntLattice (n : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i : Fin n, ∃ k : ℤ, x i = k}
  add_mem' {x y} hx hy i := by
    obtain ⟨kx, hkx⟩ := hx i; obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx + ky, by simp [hkx, hky]⟩
  zero_mem' i := ⟨0, by simp⟩
  neg_mem' {x} hx i := by
    obtain ⟨kx, hkx⟩ := hx i
    exact ⟨-kx, by simp [hkx]⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.IsWeylRootLattice` on `ℝⁿ` (`𝕋ⁿ` realization
with `Λ = ℤⁿ`, `Δ⁺ = ∅`, and `W = Unit`). -/
instance instIsWeylRootLatticeEuclidEmpty (n : ℕ) :
    IsWeylRootLattice (euclidIntLattice n) (∅ : Finset (EuclideanSpace ℝ (Fin n)))
      (1 : Unit →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
      (1 : Unit →* Units ℤ) where
  prod_inner_act _ _ := by simp
  act_injective u v _ := Subsingleton.elim u v
  act_mem _ _ hξ := hξ
  act_mem_or_neg_mem _ _ hα := by simp at hα
  exists_int_inner _ _ _ hα := by simp at hα

/-- Positive `[Nontrivial]` witness for `PaperLib.IsReducedRootReflection` on `ℝⁿ` (`𝕋ⁿ`
realization with `Δ⁺ = ∅` and `W = Unit`). -/
instance instIsReducedRootReflectionEuclidEmpty (n : ℕ) :
    IsReducedRootReflection (∅ : Finset (EuclideanSpace ℝ (Fin n)))
      (1 : Unit →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
      (1 : Unit →* Units ℤ) where
  prod_inner_act _ _ := by simp
  not_collinear _ hα := by simp at hα
  exists_reflection _ hα := by simp at hα

/-- Closed-form Weyl denominator `A_ρ(t) = 2 * i * sin t` on `ℝ` (`SU(2)` realization with
`Δ⁺ = {2}` and `W = {±1}`). -/
theorem weylDenominator_real_singleton_two (t : ℝ) :
    weylDenominator ({2} : Finset ℝ) signReflectAct (MonoidHom.id (Units ℤ)) t =
      2 * Complex.I * Complex.sin (t : ℂ) := by
  have huniv : (univ : Finset (Units ℤ)) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or u]
  rw [weylDenominator_def, weylNumerator_def, weylVector_real_singleton_two, huniv,
    sum_pair (by decide)]
  simp only [MonoidHom.id_apply, Units.val_one, Int.cast_one, one_mul, Units.val_neg,
    Int.cast_neg, neg_mul, signReflectAct_apply, ↓reduceIte, show (-1 : Units ℤ) ≠ 1 by decide,
    weylExp_def, RCLike.inner_apply, conj_trivial, mul_one, mul_neg, Complex.ofReal_neg,
    Complex.sin]
  have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hsq]
  ring

/-- Closed-form Weyl character quotient `χ_n(t) = sin((n + 1) * t) / sin t` on `ℝ` (`SU(2)`
realization) whenever `Real.sin t ≠ 0`. -/
theorem weylCharQuot_real_singleton_two (n t : ℝ) (ht : Real.sin t ≠ 0) :
    weylCharQuot ({2} : Finset ℝ) signReflectAct (MonoidHom.id (Units ℤ)) n t =
      Complex.sin (((n + 1 : ℝ) : ℂ) * (t : ℂ)) / Complex.sin (t : ℂ) := by
  have huniv : (univ : Finset (Units ℤ)) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or u]
  have hnum : weylNumerator signReflectAct (MonoidHom.id (Units ℤ))
      (n + finsetWeylVector ({2} : Finset ℝ)) t =
      2 * Complex.I * Complex.sin (((n + 1 : ℝ) : ℂ) * (t : ℂ)) := by
    rw [weylNumerator_def, weylVector_real_singleton_two, huniv, sum_pair (by decide)]
    simp only [MonoidHom.id_apply, Units.val_one, Int.cast_one, one_mul, Units.val_neg,
      Int.cast_neg, neg_mul, signReflectAct_apply, ↓reduceIte, show (-1 : Units ℤ) ≠ 1 by decide,
      weylExp_def, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.sin]
    have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hsq]
    ring
  have hsinC : Complex.sin (t : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr ht
  rw [weylCharQuot_def, hnum, weylDenominator_real_singleton_two]
  field_simp [hsinC, Complex.I_ne_zero]

end TorusAndSU2

section A2Realization

private lemma inner_euclidSingle_sub (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ), x⟫ = x i - x j := by
  simp [inner_sub_left, EuclideanSpace.inner_single_left]

private lemma norm_sq_euclidSingle_sub {i j : Fin 3} (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_euclidSingle_sub,
    inner_euclidSingle_sub]
  simp [hij, hij.symm]
  ring

/-- Positive root set `Δ⁺(A₂) = {e₀ - e₁, e₁ - e₂, e₀ - e₂}` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def a2PosRoots : Finset (EuclideanSpace ℝ (Fin 3)) :=
  {EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 1 1,
   EuclideanSpace.single (1 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1,
   EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1}

private lemma a2Root_01_ne_12 :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 1 1 ≠
      EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1 := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp at h0

private lemma a2Root_01_ne_02 :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 1 1 ≠
      EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1 := by
  intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  simp at h1

private lemma a2Root_12_ne_02 :
    EuclideanSpace.single (1 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1 ≠
      EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1 := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp at h0

private lemma a2Root_01_notMem_pair :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 1 1 ∉
      ({EuclideanSpace.single (1 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1,
        EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1} :
          Finset (EuclideanSpace ℝ (Fin 3))) := by
  simp only [mem_insert, mem_singleton]
  exact not_or.mpr ⟨a2Root_01_ne_12, a2Root_01_ne_02⟩

/-- The Weyl vector `finsetWeylVector a2PosRoots` equals `e₀ - e₂`. -/
theorem a2PosRoots_weylVector :
    finsetWeylVector a2PosRoots =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1 := by
  rw [finsetWeylVector_def, a2PosRoots, sum_insert a2Root_01_notMem_pair,
    sum_pair a2Root_12_ne_02]
  ext i
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp <;> ring

private lemma one_le_inner_a2_rho {α : EuclideanSpace ℝ (Fin 3)} (hα : α ∈ a2PosRoots) :
    1 ≤ ⟪α, EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1⟫ := by
  simp only [a2PosRoots, mem_insert, mem_singleton] at hα
  rcases hα with rfl | rfl | rfl <;>
    · rw [inner_euclidSingle_sub]; simp

/-- Positive `[Nontrivial]` witness for `PaperLib.IsPositiveRoots` on `A₂`. -/
instance instIsPositiveRootsA2 : IsPositiveRoots a2PosRoots where
  zero_notMem h := by
    have h1 := one_le_inner_a2_rho h
    simp at h1; linarith
  neg_notMem α hα hneg := by
    have h1 := one_le_inner_a2_rho hα
    have h2 := one_le_inner_a2_rho hneg
    rw [inner_neg_left] at h2
    linarith
  exists_pos_nat_inner_weylVector α hα := by
    rw [a2PosRoots_weylVector]
    simp only [a2PosRoots, mem_insert, mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · refine ⟨1, le_rfl, ?_⟩
      rw [inner_euclidSingle_sub, norm_sq_euclidSingle_sub (by decide)]; simp
    · refine ⟨1, le_rfl, ?_⟩
      rw [inner_euclidSingle_sub, norm_sq_euclidSingle_sub (by decide)]; simp
    · refine ⟨2, by omega, ?_⟩
      rw [inner_euclidSingle_sub, norm_sq_euclidSingle_sub (by decide)]; simp; norm_num

/-- Weight lattice `Λ_{A₂} = {x ∈ ℝ³ | x₀ + x₁ + x₂ = 0, x₀ - x₁ ∈ ℤ, x₁ - x₂ ∈ ℤ}`. -/
@[expose] noncomputable def a2WeightLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 + x 1 + x 2 = 0 ∧ (∃ k₀ : ℤ, x 0 - x 1 = k₀) ∧
    (∃ k₁ : ℤ, x 1 - x 2 = k₁)}
  add_mem' {x y} hx hy := by
    obtain ⟨hxs, ⟨kx0, hkx0⟩, ⟨kx1, hkx1⟩⟩ := hx
    obtain ⟨hys, ⟨ky0, hky0⟩, ⟨ky1, hky1⟩⟩ := hy
    refine ⟨?_, ⟨kx0 + ky0, ?_⟩, ⟨kx1 + ky1, ?_⟩⟩
    · simp only [PiLp.add_apply]; linarith
    · simp only [PiLp.add_apply, Int.cast_add]; linarith
    · simp only [PiLp.add_apply, Int.cast_add]; linarith
  zero_mem' := ⟨by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' {x} hx := by
    obtain ⟨hxs, ⟨kx0, hkx0⟩, ⟨kx1, hkx1⟩⟩ := hx
    refine ⟨?_, ⟨-kx0, ?_⟩, ⟨-kx1, ?_⟩⟩
    · simp only [PiLp.neg_apply]; linarith
    · simp only [PiLp.neg_apply, Int.cast_neg]; linarith
    · simp only [PiLp.neg_apply, Int.cast_neg]; linarith

private lemma a2WeightLattice_diff_int {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ a2WeightLattice)
    (i j : Fin 3) : ∃ k : ℤ, x i - x j = k := by
  obtain ⟨_, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := hx
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j
  · exact ⟨0, by simp⟩
  · exact ⟨k0, hk0⟩
  · exact ⟨k0 + k1, by push_cast; linarith⟩
  · exact ⟨-k0, by push_cast; linarith⟩
  · exact ⟨0, by simp⟩
  · exact ⟨k1, hk1⟩
  · exact ⟨-(k0 + k1), by push_cast; linarith⟩
  · exact ⟨-k1, by push_cast; linarith⟩
  · exact ⟨0, by simp⟩

/-- Coordinate-permutation orthogonal action of `Equiv.Perm (Fin 3)` on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def a2PermAct :
    Equiv.Perm (Fin 3) →* (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun w := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ w
  map_one' := by
    apply LinearIsometryEquiv.ext; intro x; ext i
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.one_def]
  map_mul' u v := by
    apply LinearIsometryEquiv.ext; intro x; ext i
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.mul_def]

private lemma a2PermAct_apply (w : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : a2PermAct w x i = x (w.symm i) := by
  simp [a2PermAct, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma a2PermAct_single (w : Equiv.Perm (Fin 3)) (i : Fin 3) :
    a2PermAct w (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (w i) (1 : ℝ) := by
  ext j
  rw [a2PermAct_apply]
  simp [Equiv.symm_apply_eq]

private lemma prod_inner_a2PosRoots (x : EuclideanSpace ℝ (Fin 3)) :
    (∏ α ∈ a2PosRoots, ⟪α, x⟫) = (x 0 - x 1) * (x 1 - x 2) * (x 0 - x 2) := by
  rw [a2PosRoots, prod_insert a2Root_01_notMem_pair, prod_pair a2Root_12_ne_02,
    inner_euclidSingle_sub, inner_euclidSingle_sub, inner_euclidSingle_sub]
  ring

private lemma a2PermAct_inner_inv (w : Equiv.Perm (Fin 3)) (α x : EuclideanSpace ℝ (Fin 3)) :
    ⟪a2PermAct w α, x⟫ = ⟪α, a2PermAct w⁻¹ x⟫ := by
  have h1 := (a2PermAct w⁻¹).inner_map_map (a2PermAct w α) x
  rw [act_inv_apply a2PermAct w α] at h1
  exact h1.symm

private lemma prod_inner_a2PermAct_swap {a b : Fin 3} (hab : a ≠ b)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∏ α ∈ a2PosRoots, ⟪a2PermAct (Equiv.swap a b) α, x⟫) =
      ((Equiv.Perm.sign (Equiv.swap a b) : ℤ) : ℝ) * ∏ α ∈ a2PosRoots, ⟪α, x⟫ := by
  simp_rw [a2PermAct_inner_inv, prod_inner_a2PosRoots, a2PermAct_apply, Equiv.Perm.inv_def,
    Equiv.symm_symm]
  rw [Equiv.Perm.sign_swap hab]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;> first
      | exact absurd rfl hab
      | (simp [Equiv.swap_apply_def]; ring)

/-- Positive `[Nontrivial]` witness for `PaperLib.IsWeylRootLattice` on `A₂`. -/
instance instIsWeylRootLatticeA2 :
    IsWeylRootLattice a2WeightLattice a2PosRoots a2PermAct Equiv.Perm.sign where
  prod_inner_act w x := by
    induction w using Equiv.Perm.swap_induction_on generalizing x with
    | one => simp
    | swap_mul f a b hab ih =>
      have hmul (α : EuclideanSpace ℝ (Fin 3)) :
          a2PermAct (Equiv.swap a b * f) α = a2PermAct (Equiv.swap a b) (a2PermAct f α) := by
        rw [map_mul]; rfl
      simp_rw [hmul, a2PermAct_inner_inv (Equiv.swap a b)]
      rw [ih (a2PermAct (Equiv.swap a b)⁻¹ x)]
      simp_rw [← a2PermAct_inner_inv (Equiv.swap a b)]
      rw [prod_inner_a2PermAct_swap hab x, map_mul, Units.val_mul, Int.cast_mul]
      ring
  act_injective u v huv := by
    ext i
    have h1 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      T (EuclideanSpace.single i (1 : ℝ))) huv
    rw [a2PermAct_single, a2PermAct_single] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (u i)) h1
    have h3 : u i = v i := by simpa using h2
    exact congrArg Fin.val h3
  act_mem w x hx := by
    have hx_mem := hx
    obtain ⟨hsum, _, _⟩ := hx
    refine ⟨?_, a2WeightLattice_diff_int hx_mem (w.symm 0) (w.symm 1),
      a2WeightLattice_diff_int hx_mem (w.symm 1) (w.symm 2)⟩
    have hperm : x (w.symm 0) + x (w.symm 1) + x (w.symm 2) = x 0 + x 1 + x 2 := by
      have hs := Equiv.sum_comp w.symm (fun i : Fin 3 ↦ x i)
      simpa [Fin.sum_univ_three] using hs
    simpa [a2PermAct_apply] using hperm.trans hsum
  act_mem_or_neg_mem w α hα := by
    have hlt_mem (a b : Fin 3) (hab : a < b) :
        EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1 ∈ a2PosRoots := by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have hab' : a < b := hab
      interval_cases a <;> interval_cases b <;> first | omega | simp [a2PosRoots]
    have hpair (i j : Fin 3) (hij : i ≠ j) :
        a2PermAct w (EuclideanSpace.single i 1 - EuclideanSpace.single j 1) ∈ a2PosRoots ∨
          -a2PermAct w (EuclideanSpace.single i 1 - EuclideanSpace.single j 1) ∈ a2PosRoots := by
      rw [map_sub, a2PermAct_single, a2PermAct_single]
      rcases lt_or_gt_of_ne (w.injective.ne hij) with hlt | hgt
      · exact Or.inl (hlt_mem (w i) (w j) hlt)
      · rw [neg_sub]; exact Or.inr (hlt_mem (w j) (w i) hgt)
    simp only [a2PosRoots, mem_insert, mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact hpair 0 1 (by decide)
    · exact hpair 1 2 (by decide)
    · exact hpair 0 2 (by decide)
  exists_int_inner x hx α hα := by
    simp only [a2PosRoots, mem_insert, mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := a2WeightLattice_diff_int hx 0 1
      exact ⟨k, by rw [inner_euclidSingle_sub, norm_sq_euclidSingle_sub (by decide), hk]; ring⟩
    · obtain ⟨k, hk⟩ := a2WeightLattice_diff_int hx 1 2
      exact ⟨k, by rw [inner_euclidSingle_sub, norm_sq_euclidSingle_sub (by decide), hk]; ring⟩
    · obtain ⟨k, hk⟩ := a2WeightLattice_diff_int hx 0 2
      exact ⟨k, by rw [inner_euclidSingle_sub, norm_sq_euclidSingle_sub (by decide), hk]; ring⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.IsReducedRootReflection` on `A₂`. -/
instance instIsReducedRootReflectionA2 :
    IsReducedRootReflection a2PosRoots a2PermAct Equiv.Perm.sign where
  prod_inner_act := IsWeylAlternating.prod_inner_act
  not_collinear α hα β hβ hne c hc := by
    simp only [a2PosRoots, mem_insert, mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;> first
      | exact hne rfl
      | (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
         have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
         have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
         simp at h0 h1 h2)
  exists_reflection α hα := by
    have hrefl (a b : Fin 3) (hab : a ≠ b) :
        ∃ s : Equiv.Perm (Fin 3), Equiv.Perm.sign s = -1 ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
          a2PermAct s x = x - (2 * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            x⟫ / ‖EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1‖ ^ 2) •
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1) := by
      refine ⟨Equiv.swap a b, Equiv.Perm.sign_swap hab, fun x ↦ ?_⟩
      ext i
      rw [a2PermAct_apply, inner_euclidSingle_sub, norm_sq_euclidSingle_sub hab]
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;> first
          | exact absurd rfl hab
          | (rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
              simp [Equiv.swap_apply_def])
    simp only [a2PosRoots, mem_insert, mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact hrefl 0 1 (by decide)
    · exact hrefl 1 2 (by decide)
    · exact hrefl 0 2 (by decide)

/-- First fundamental weight `ϖ₁ = (1 / 3) • (2 e₀ - e₁ - e₂)` of `A₂`. -/
@[expose] noncomputable def a2FundWeight1 : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) -
    EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1)

/-- Second fundamental weight `ϖ₂ = (1 / 3) • (e₀ + e₁ - 2 e₂)` of `A₂`. -/
@[expose] noncomputable def a2FundWeight2 : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) +
    EuclideanSpace.single 1 1 - (2 : ℝ) • EuclideanSpace.single 2 1)

/-- Dominant chamber-wall ray `ξ_M = M • ϖ₂` (`M : ℕ`) of `A₂`. -/
@[expose] noncomputable def a2WallWeight (M : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (M : ℝ) • a2FundWeight2

private lemma a2FundWeight1_apply (i : Fin 3) :
    a2FundWeight1 i = if i = 0 then 2 / 3 else -1 / 3 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp [a2FundWeight1] <;> ring

private lemma a2FundWeight2_apply (i : Fin 3) :
    a2FundWeight2 i = if i = 2 then -2 / 3 else 1 / 3 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp [a2FundWeight2]; ring

/-- Every wall-ray weight `a2WallWeight M` belongs to `a2WeightLattice`. -/
theorem mem_a2WeightLattice_a2WallWeight (M : ℕ) : a2WallWeight M ∈ a2WeightLattice := by
  refine ⟨?_, ⟨0, ?_⟩, ⟨M, ?_⟩⟩
  · simp [a2WallWeight, a2FundWeight2_apply]; ring
  · simp [a2WallWeight, a2FundWeight2_apply]
  · simp [a2WallWeight, a2FundWeight2_apply]; ring

/-- Every wall-ray weight `a2WallWeight M` is dominant for `a2PosRoots`. -/
theorem isDominant_a2WallWeight (M : ℕ) : IsDominant a2PosRoots (a2WallWeight M) := by
  intro α hα
  simp only [a2PosRoots, mem_insert, mem_singleton] at hα
  rcases hα with rfl | rfl | rfl <;> rw [inner_euclidSingle_sub]
  · simp [a2WallWeight, a2FundWeight2_apply]
  · simp only [a2WallWeight, PiLp.smul_apply, smul_eq_mul, a2FundWeight2_apply]
    norm_num; positivity
  · simp only [a2WallWeight, PiLp.smul_apply, smul_eq_mul, a2FundWeight2_apply]
    norm_num; positivity

/-- Closed-form Weyl dimension `weylDim a2PosRoots (a2WallWeight M) = (M + 1)(M + 2) / 2`. -/
theorem weylDim_a2WallWeight (M : ℕ) :
    weylDim a2PosRoots (a2WallWeight M) = ((M : ℝ) + 1) * ((M : ℝ) + 2) / 2 := by
  rw [weylDim_apply, a2PosRoots_weylVector, a2PosRoots, prod_insert a2Root_01_notMem_pair,
    prod_pair a2Root_12_ne_02]
  simp only [inner_add_right, inner_euclidSingle_sub, a2WallWeight, PiLp.smul_apply, smul_eq_mul,
    a2FundWeight2_apply]
  norm_num; ring

/-- Closed-form Weyl dimension `weylDim a2PosRoots (a2WallWeight M + a2FundWeight1) =
(M + 1)(M + 3)`. -/
theorem weylDim_a2WallWeight_add_fundWeight1 (M : ℕ) :
    weylDim a2PosRoots (a2WallWeight M + a2FundWeight1) = ((M : ℝ) + 1) * ((M : ℝ) + 3) := by
  rw [weylDim_apply, a2PosRoots_weylVector, a2PosRoots, prod_insert a2Root_01_notMem_pair,
    prod_pair a2Root_12_ne_02]
  simp only [inner_add_right, inner_euclidSingle_sub, a2WallWeight, PiLp.smul_apply, smul_eq_mul,
    a2FundWeight2_apply, a2FundWeight1_apply]
  norm_num; ring

/-- Exact wall-ray dimension shift ratio `weylDim a2PosRoots (ξ_M + ϖ₁) / weylDim a2PosRoots ξ_M -
1 = (M + 4) / (M + 2)`. -/
theorem weylDim_a2WallWeight_ratio_sub_one (M : ℕ) :
    weylDim a2PosRoots (a2WallWeight M + a2FundWeight1) / weylDim a2PosRoots (a2WallWeight M) - 1 =
      ((M : ℝ) + 4) / ((M : ℝ) + 2) := by
  rw [weylDim_a2WallWeight_add_fundWeight1, weylDim_a2WallWeight]
  have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Chamber-wall non-decay on `A₂`: no constant `C > 0` satisfies
`|weylDim a2PosRoots (ξ + ϖ₁) / weylDim a2PosRoots ξ - 1| ≤ C * (1 + ‖ξ‖)⁻¹` across all
dominant integral weights `ξ ∈ a2WeightLattice`. -/
theorem not_exists_abs_weylDim_a2_div_sub_one_le :
    ¬ ∃ C > 0, ∀ ξ ∈ a2WeightLattice, IsDominant a2PosRoots ξ →
      |weylDim a2PosRoots (ξ + a2FundWeight1) / weylDim a2PosRoots ξ - 1| ≤ C * (1 + ‖ξ‖)⁻¹ := by
  rintro ⟨C, _, hC⟩
  have hnorm_pos : 0 < ‖a2FundWeight2‖ := by
    rw [norm_pos_iff]; intro h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    rw [a2FundWeight2_apply] at h2; norm_num at h2
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ‖a2FundWeight2‖)
  have hbound := hC (a2WallWeight M) (mem_a2WeightLattice_a2WallWeight M)
    (isDominant_a2WallWeight M)
  rw [weylDim_a2WallWeight_ratio_sub_one] at hbound
  have hpos_lhs : (1 : ℝ) < ((M : ℝ) + 4) / ((M : ℝ) + 2) := by
    rw [one_lt_div (by positivity)]; linarith
  have hnorm_ξ : ‖a2WallWeight M‖ = (M : ℝ) * ‖a2FundWeight2‖ := by
    rw [a2WallWeight, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg M)]
  have hCM : C < 1 + ‖a2WallWeight M‖ := by
    have h1 : C < (M : ℝ) * ‖a2FundWeight2‖ := (div_lt_iff₀ hnorm_pos).mp hM
    linarith
  have hle_one : C * (1 + ‖a2WallWeight M‖)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hCM.le
  have hge : 1 < |((M : ℝ) + 4) / ((M : ℝ) + 2)| :=
    hpos_lhs.trans_le (le_abs_self _)
  linarith

end A2Realization

end CanonicalRealizations

end PaperLib
