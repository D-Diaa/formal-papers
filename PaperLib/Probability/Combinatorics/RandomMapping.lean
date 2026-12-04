/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.Birthday.Occupancy
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Mappings: Square-Image Density, Exact Moments, and Concentration

This module develops exact finite-sample combinatorics, asymptotic expectation, variance bounds, and
exponential concentration for the image cardinality `distinctCount (f ∘ f)` of the square `f ∘ f` of
a uniformly chosen self-map `f : α → α` under `ProbabilityTheory.uniformOn Set.univ`.

For a finite nonempty type `α` of cardinality `N = Fintype.card α`, partitioning maps `f : α → α`
according to the preimage fiber `A = f⁻¹({x})` avoids double counting when computing the probability
that a fixed point `x : α` is missed by `f ∘ f`: `x ∉ Set.range (f ∘ f)` if and only if
`A ⊆ Finset.univ.erase x` and `f` sends every `u ∉ A` outside `{x} ∪ A`. Summing over
`k = |A| < N` yields the exact miss probability
`N⁻ᴺ * ∑ k < N, choose (N - 1) k * (N - k - 1) ^ (N - k)` and exact expectation
`N * (1 - N⁻ᴺ * ∑ k < N, choose (N - 1) k * (N - k - 1) ^ (N - k))`. By Tannery's dominated
convergence theorem with majorant `1 / k!`, the normalized expectation converges to the Flajolet–
Odlyzko constant `1 - exp (-1 + exp (-1)) > 0.466`.

Because changing a single coordinate `f u` alters `Set.range (f ∘ f)` inside `{f u, f (f u)}` and at
most two values can enter or leave the square image, `f ↦ (distinctCount (f ∘ f) : ℝ)` satisfies
`HasBoundedDifferences _ (fun _ ↦ 2)` with respect to the product decomposition
`uniformOn Set.univ = Measure.pi (fun _ ↦ uniformOn Set.univ)`. Applying the Efron–Stein–Popoviciu
variance inequality and McDiarmid's concentration inequality yields `Var[|range(f ∘ f)|] ≤ N`,
sub-Gaussian lower and upper tails with exponent `-ε ^ 2 / (2 * N)`, asymptotic probability-one
lower-tail concentration below any density `c < 1 - exp (-1 + exp (-1))`, and polymorphic
equivalence and cardinality-threshold transfer theorems for arbitrary finite carriers.

## Main definitions

- `ProbabilityTheory.randomMappingAsympDensity`: asymptotic square-image density
  `1 - Real.exp (-1 + Real.exp (-1))`.
- `ProbabilityTheory.squareImageMissTerm`: `k`-th preimage-fiber contribution to the fixed-element
  miss probability on an `N`-element domain.

## Main results

- `ProbabilityTheory.uniformOn_univ_fun_eq_pi`: product decomposition of `uniformOn` on `ι → α`.
- `ProbabilityTheory.randomMappingAsympDensity_gt`,
  `ProbabilityTheory.randomMappingAsympDensity_pos`,
  `ProbabilityTheory.randomMappingAsympDensity_lt_one`: bounds on the limiting square-image density.
- `ProbabilityTheory.squareImageMissTerm_nonneg`,
  `ProbabilityTheory.squareImageMissTerm_le_inv_factorial`,
  `ProbabilityTheory.sum_range_squareImageMissTerm`,
  `ProbabilityTheory.tsum_squareImageMissTerm`: bounds and summations of fiber miss terms.
- `ProbabilityTheory.uniformOn_not_mem_range_comp_self_real`,
  `ProbabilityTheory.integral_distinctCount_comp_self_uniformOn`: exact miss probability and mean.
- `ProbabilityTheory.tendsto_squareImageMissTerm`,
  `ProbabilityTheory.tsum_exp_neg_succ_div_factorial`,
  `ProbabilityTheory.tendsto_sum_squareImageMissTerm`,
  `ProbabilityTheory.tendsto_expectation_distinctCount_comp_self_div_card`: asymptotic expectation.
- `ProbabilityTheory.distinctCount_comp_self_equiv`,
  `ProbabilityTheory.uniformOn_distinctCount_comp_self_equiv`: bijection invariance.
- `ProbabilityTheory.hasBoundedDifferences_distinctCount_comp_self`,
  `ProbabilityTheory.variance_distinctCount_comp_self_le`,
  `ProbabilityTheory.uniformOn_distinctCount_comp_self_sub_integral_le_neg_le`,
  `ProbabilityTheory.uniformOn_distinctCount_comp_self_sub_integral_ge_le`,
  `ProbabilityTheory.uniformOn_abs_distinctCount_comp_self_sub_integral_ge_le`: variance and tails.
- `ProbabilityTheory.tendsto_uniformOn_distinctCount_comp_self_ge`,
  `ProbabilityTheory.exists_card_threshold_uniformOn_distinctCount_comp_self`,
  `ProbabilityTheory.tendsto_uniformOn_distinctCount_comp_self_ge_of_card_atTop`: concentration.
- `ProbabilityTheory.witness_sharp_boundedDifferences_fin3`: sharpness of the bounded-differences
  constant `2` on `Fin 3 → Fin 3`.

## References

- P. Flajolet and A. M. Odlyzko, *Random mapping statistics*, Advances in Cryptology — EUROCRYPT
  '89, Lecture Notes in Comput. Sci. 434, Springer, 1990, 329–354.
- C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, London Math. Soc.
  Lecture Note Ser. 141, Cambridge Univ. Press, 1989, 148–188.
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory
open scoped ENNReal Nat

namespace ProbabilityTheory

/-! ### 1. Product Decomposition, Asymptotic Density, and Miss Terms -/

section BasicDefs

/-- On a finite function space `ι → α`, the uniform measure `uniformOn Set.univ` factors as the
independent product measure `Measure.pi (fun _ ↦ uniformOn Set.univ)`. -/
theorem uniformOn_univ_fun_eq_pi {ι α : Type*} [Fintype ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    uniformOn (Set.univ : Set (ι → α)) =
      Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set α)) := by
  have hpi : (Set.univ : Set (ι → α)) = Set.univ.pi (fun _ : ι ↦ (Set.univ : Set α)) := by
    ext f; simp
  rw [hpi, uniformOn_pi]

/-- Asymptotic limiting density `1 - exp (-1 + exp (-1))` of the image of a uniform random
self-map composed once with itself. -/
@[expose]
noncomputable def randomMappingAsympDensity : ℝ :=
  1 - Real.exp (-1 + Real.exp (-1))

/-- Definitional unfolding of `ProbabilityTheory.randomMappingAsympDensity`. -/
theorem randomMappingAsympDensity_def :
    randomMappingAsympDensity = 1 - Real.exp (-1 + Real.exp (-1)) :=
  rfl

/-- Certified numeric lower bound: `0.466 < 1 - exp (-1 + exp (-1))`. -/
theorem randomMappingAsympDensity_gt :
    (0.466 : ℝ) < 1 - Real.exp (-1 + Real.exp (-1)) := by
  have hneg : Real.exp (-1) < (0.3678794412 : ℝ) := Real.exp_neg_one_lt_d9
  have hy : (0.63212 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
  have hsum :
      ∑ i ∈ Finset.range 4, (0.63212 : ℝ) ^ i / (i ! : ℝ) ≤ Real.exp (0.63212 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hsum_gt : (1.874 : ℝ) < ∑ i ∈ Finset.range 4, (0.63212 : ℝ) ^ i / (i ! : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_pos_gt : (1.874 : ℝ) < Real.exp (1 - Real.exp (-1)) :=
    (hsum_gt.trans_le hsum).trans_le (Real.exp_le_exp.mpr hy)
  have hinv_lt : Real.exp (-1 + Real.exp (-1)) < (1 : ℝ) / 1.874 := by
    have heq : -1 + Real.exp (-1) = -(1 - Real.exp (-1)) := by ring
    rw [heq, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp_pos_gt
  linarith

/-- `randomMappingAsympDensity` exceeds `0.466`. -/
theorem randomMappingAsympDensity_gt_const : (0.466 : ℝ) < randomMappingAsympDensity :=
  randomMappingAsympDensity_gt

/-- `randomMappingAsympDensity` is strictly positive. -/
theorem randomMappingAsympDensity_pos : 0 < randomMappingAsympDensity :=
  lt_trans (by norm_num) randomMappingAsympDensity_gt

/-- `randomMappingAsympDensity` is strictly less than `1`. -/
theorem randomMappingAsympDensity_lt_one : randomMappingAsympDensity < 1 := by
  rw [randomMappingAsympDensity_def, sub_lt_self_iff]
  exact Real.exp_pos _

/-- The `k`-th preimage-fiber contribution to the probability that a fixed element is missed by
`f ∘ f` on an `N`-element domain: `choose (N - 1) k * (N - k - 1) ^ (N - k) / N ^ N` for
`k < N`, and `0` for `N ≤ k`. -/
@[expose]
noncomputable def squareImageMissTerm (N k : ℕ) : ℝ :=
  if k < N then
    (((N - 1).choose k * (N - k - 1) ^ (N - k) : ℕ) : ℝ) / (N : ℝ) ^ N
  else 0

/-- Definitional unfolding of `ProbabilityTheory.squareImageMissTerm`. -/
theorem squareImageMissTerm_def (N k : ℕ) :
    squareImageMissTerm N k =
      if k < N then
        (((N - 1).choose k * (N - k - 1) ^ (N - k) : ℕ) : ℝ) / (N : ℝ) ^ N
      else 0 :=
  rfl

@[simp, grind =]
theorem squareImageMissTerm_of_lt {N k : ℕ} (hk : k < N) :
    squareImageMissTerm N k =
      (((N - 1).choose k * (N - k - 1) ^ (N - k) : ℕ) : ℝ) / (N : ℝ) ^ N := by
  simp [squareImageMissTerm_def, hk]

@[simp, grind =]
theorem squareImageMissTerm_of_le {N k : ℕ} (hk : N ≤ k) :
    squareImageMissTerm N k = 0 := by
  simp [squareImageMissTerm_def, not_lt.mpr hk]

/-- Evaluating `squareImageMissTerm N (N - 1)` yields `0` for `0 < N`. -/
theorem squareImageMissTerm_pred_self {N : ℕ} (hN : 0 < N) :
    squareImageMissTerm N (N - 1) = 0 := by
  rw [squareImageMissTerm_of_lt (Nat.sub_lt hN Nat.zero_lt_one)]
  have hzero : N - (N - 1) - 1 = 0 := by omega
  have hexp : N - (N - 1) = 1 := by omega
  rw [hzero, hexp, zero_pow Nat.one_ne_zero, mul_zero, Nat.cast_zero, zero_div]

/-- Every `squareImageMissTerm N k` is nonnegative. -/
theorem squareImageMissTerm_nonneg (N k : ℕ) : 0 ≤ squareImageMissTerm N k := by
  rw [squareImageMissTerm_def]
  split_ifs <;> positivity

/-- Sum of `squareImageMissTerm N k` over `k ∈ Finset.range N`. -/
theorem sum_range_squareImageMissTerm (N : ℕ) :
    ∑ k ∈ Finset.range N, squareImageMissTerm N k =
      (∑ k ∈ Finset.range N, (((N - 1).choose k * (N - k - 1) ^ (N - k) : ℕ) : ℝ)) /
        (N : ℝ) ^ N := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [squareImageMissTerm_of_lt (Finset.mem_range.mp hk)]

/-- The infinite series `∑' k, squareImageMissTerm N k` reduces to the finite sum over
`Finset.range N`. -/
theorem tsum_squareImageMissTerm (N : ℕ) :
    ∑' k : ℕ, squareImageMissTerm N k = ∑ k ∈ Finset.range N, squareImageMissTerm N k := by
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact squareImageMissTerm_of_le hk

end BasicDefs

/-! ### 2. Exact Miss Probability and Expected Square-Image Size -/

section ExactMoments

private noncomputable def fiberSquareMissEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) {A : Finset α} (hA : A ⊆ Finset.univ.erase x) :
    {f : α → α // x ∉ Set.range (f ∘ f) ∧ ∀ v : α, f v = x ↔ v ∈ A} ≃
      ({u : α // u ∉ A} → {y : α // y ∈ Finset.univ \ insert x A}) := by
  have hxA : x ∉ A := fun hx ↦ (Finset.mem_erase.mp (hA hx)).1 rfl
  exact
    { toFun := fun ⟨f, hf, hfilt⟩ ⟨u, hu⟩ ↦
        ⟨f u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with hux | huA
          · exact hu ((hfilt u).mp hux)
          · exact hf ⟨u, (hfilt (f u)).mpr huA⟩⟩⟩
      invFun := fun g ↦
        ⟨fun u ↦ if hu : u ∈ A then x else (g ⟨u, hu⟩).1,
          by
            rintro ⟨u, hu⟩
            dsimp only [Function.comp_apply] at hu
            by_cases huA : u ∈ A
            · simp only [dite_eq_left huA, dite_eq_right hxA] at hu
              have hmem := (g ⟨x, hxA⟩).2
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hmem
              exact hmem.2.1 hu
            · simp only [dite_eq_right huA] at hu
              have hmem := (g ⟨u, huA⟩).2
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hmem
              simp only [dite_eq_right hmem.2.2] at hu
              have hmem2 := (g ⟨(g ⟨u, huA⟩).1, hmem.2.2⟩).2
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hmem2
              exact hmem2.2.1 hu,
          fun v ↦ by
            by_cases hv : v ∈ A
            · simp [hv]
            · have hmem := (g ⟨v, hv⟩).2
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hmem
              simp [hv, hmem.2.1]⟩
      left_inv := fun ⟨f, _, hfilt⟩ ↦ Subtype.ext <| funext fun u ↦ by
        by_cases hu : u ∈ A
        · simp only [dite_eq_left hu]; exact ((hfilt u).mpr hu).symm
        · simp only [dite_eq_right hu]
      right_inv := fun g ↦ funext fun ⟨u, hu⟩ ↦ Subtype.ext <| by simp [hu] }

private theorem card_fiberSquareMiss {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) {A : Finset α} (hA : A ⊆ Finset.univ.erase x) :
    Nat.card {f : α → α // x ∉ Set.range (f ∘ f) ∧ ∀ v : α, f v = x ↔ v ∈ A} =
      (Fintype.card α - A.card - 1) ^ (Fintype.card α - A.card) := by
  have hxA : x ∉ A := fun hx ↦ (Finset.mem_erase.mp (hA hx)).1 rfl
  rw [Nat.card_congr (fiberSquareMissEquiv x hA), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe]
  have hdom : Fintype.card {u : α // u ∉ A} = Fintype.card α - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcod : (Finset.univ \ insert x A).card = Fintype.card α - A.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_insert_of_notMem hxA]
    omega
  rw [hdom, hcod]

private theorem ncard_squareMiss_eq_sum {α : Type*} [Fintype α] [Nonempty α] (x : α) :
    Set.ncard {f : α → α | x ∉ Set.range (f ∘ f)} =
      ∑ k ∈ Finset.range (Fintype.card α),
        (Fintype.card α - 1).choose k * (Fintype.card α - k - 1) ^ (Fintype.card α - k) := by
  classical
  let S : Finset (α → α) := Finset.univ.filter fun f : α → α ↦ x ∉ Set.range (f ∘ f)
  let fiber : Finset α → Finset (α → α) := fun A ↦
    Finset.univ.filter fun f : α → α ↦
      x ∉ Set.range (f ∘ f) ∧ Finset.univ.filter (fun v ↦ f v = x) = A
  -- Step 1: Rewrite `Set.ncard` as `Finset.card` and partition `S` by the fiber `f⁻¹({x})`.
  have hS_ncard : Set.ncard {f : α → α | x ∉ Set.range (f ∘ f)} = S.card := by
    have hcoe : {f : α → α | x ∉ Set.range (f ∘ f)} = (S : Set (α → α)) := by
      ext f; simp [S]
    rw [hcoe, Set.ncard_coe_finset]
  have hS_eq : S = (Finset.univ.erase x).powerset.biUnion fiber := by
    ext f
    simp only [S, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset]
    constructor
    · intro hf
      refine ⟨Finset.univ.filter (fun v ↦ f v = x), ?_, hf, rfl⟩
      intro v hv
      rw [Finset.mem_filter] at hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hf ⟨v, by simp [hv.2]⟩
    · rintro ⟨A, -, hf, -⟩
      exact hf
  have hdisj : Set.PairwiseDisjoint ((Finset.univ.erase x).powerset : Set (Finset α)) fiber := by
    intro A _ B _ hAB
    exact Finset.disjoint_left.mpr fun f hfA hfB ↦ by
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hfA hfB
      exact hAB (hfA.2.symm.trans hfB.2)
  -- Step 2: Count each fiber via `card_fiberSquareMiss`.
  have hfiber_card : ∀ A ∈ (Finset.univ.erase x).powerset,
      (fiber A).card = (Fintype.card α - A.card - 1) ^ (Fintype.card α - A.card) := by
    intro A hA
    let ePred :
        {f : α → α // f ∈ fiber A} ≃
          {f : α → α // x ∉ Set.range (f ∘ f) ∧ ∀ v : α, f v = x ↔ v ∈ A} :=
      Equiv.subtypeEquivRight fun f ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr ePred]
    exact card_fiberSquareMiss x (Finset.mem_powerset.mp hA)
  have hsum_powerset :
      S.card = ∑ A ∈ (Finset.univ.erase x).powerset,
        (Fintype.card α - A.card - 1) ^ (Fintype.card α - A.card) := by
    rw [hS_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hfiber_card
  -- Step 3: Group the powerset sum by fiber size `k = A.card < |α|`.
  have hmaps : ∀ A ∈ (Finset.univ.erase x).powerset, A.card ∈ Finset.range (Fintype.card α) := by
    intro A hA
    rw [Finset.mem_range]
    have hle : A.card ≤ (Finset.univ.erase x).card :=
      Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hcard_erase : (Finset.univ.erase x).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    omega
  rw [hS_ncard, hsum_powerset,
    ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun A : Finset α ↦ (Fintype.card α - A.card - 1) ^ (Fintype.card α - A.card))]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  have hcongr :
      ∑ A ∈ (Finset.univ.erase x).powerset with A.card = k,
          (Fintype.card α - A.card - 1) ^ (Fintype.card α - A.card) =
        ∑ _A ∈ (Finset.univ.erase x).powerset with _A.card = k,
          (Fintype.card α - k - 1) ^ (Fintype.card α - k) :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  have hfilter_eq :
      ((Finset.univ.erase x).powerset.filter fun A ↦ A.card = k) =
        (Finset.univ.erase x).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [hcongr, Finset.sum_const, smul_eq_mul, hfilter_eq, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- Exact probability that a given element `x : α` does not lie in `Set.range (f ∘ f)` when
`f : α → α` is chosen uniformly at random:
`ℙ(x ∉ range (f ∘ f)) = N⁻ᴺ * ∑ k < N, choose (N - 1) k * (N - k - 1) ^ (N - k)`. -/
theorem uniformOn_not_mem_range_comp_self_real {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α) :
    (uniformOn (Set.univ : Set (α → α))).real {f | x ∉ Set.range (f ∘ f)} =
      (∑ k ∈ Finset.range (Fintype.card α),
        (((Fintype.card α - 1).choose k * (Fintype.card α - k - 1) ^ (Fintype.card α - k) :
          ℕ) : ℝ)) / (Fintype.card α : ℝ) ^ Fintype.card α := by
  classical
  rw [Measure.real_def, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_squareMiss_eq_sum x,
    Fintype.card_fun, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_sum]

/-- Exact miss probability for `f ∘ f` expressed as the finite sum of `squareImageMissTerm`. -/
theorem uniformOn_not_mem_range_comp_self_real_eq_sum {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α) :
    (uniformOn (Set.univ : Set (α → α))).real {f | x ∉ Set.range (f ∘ f)} =
      ∑ k ∈ Finset.range (Fintype.card α), squareImageMissTerm (Fintype.card α) k := by
  rw [uniformOn_not_mem_range_comp_self_real x, sum_range_squareImageMissTerm]

/-- Exact expected cardinality of `Set.range (f ∘ f)` for a uniform random self-map `f : α → α`. -/
theorem integral_distinctCount_comp_self_uniformOn {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∫ f : α → α, (distinctCount (f ∘ f) : ℝ) ∂(uniformOn (Set.univ : Set (α → α))) =
      (Fintype.card α : ℝ) * (1 -
        (∑ k ∈ Finset.range (Fintype.card α),
          (((Fintype.card α - 1).choose k * (Fintype.card α - k - 1) ^ (Fintype.card α - k) :
            ℕ) : ℝ)) / (Fintype.card α : ℝ) ^ Fintype.card α) := by
  have hdecomp : (fun f : α → α ↦ (distinctCount (f ∘ f) : ℝ)) =
      fun f ↦ ∑ x : α, if x ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0 := by
    ext f; exact distinctCount_cast_eq_sum_indicator (f ∘ f)
  have hint_pt : ∀ a : α, Integrable
      (fun f : α → α ↦ if a ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0)
      (uniformOn (Set.univ : Set (α → α))) := fun a ↦
    (MemLp.of_bound (Measurable.aestronglyMeasurable fun _ _ ↦ (Set.toFinite _).measurableSet) 1
      (Filter.Eventually.of_forall fun f ↦ by split_ifs <;> norm_num)).integrable one_le_two
  have hsum_int : ∀ s : Finset α,
      Integrable (fun f : α → α ↦ ∑ x ∈ s, if x ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0)
        (uniformOn (Set.univ : Set (α → α))) ∧
      ∫ f : α → α, ∑ x ∈ s, (if x ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0)
          ∂(uniformOn (Set.univ : Set (α → α))) =
        ∑ x ∈ s, ∫ f : α → α, (if x ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0)
          ∂(uniformOn (Set.univ : Set (α → α))) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_pt a).add ih.1, (integral_add (hint_pt a) ih.1).trans (congrArg _ ih.2)⟩
  have hsum := (hsum_int Finset.univ).2
  have hterm : ∀ x : α,
      ∫ f : α → α, (if x ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0)
          ∂(uniformOn (Set.univ : Set (α → α))) =
        1 - (∑ k ∈ Finset.range (Fintype.card α),
          (((Fintype.card α - 1).choose k * (Fintype.card α - k - 1) ^ (Fintype.card α - k) :
            ℕ) : ℝ)) / (Fintype.card α : ℝ) ^ Fintype.card α := by
    intro x
    have hind : (fun f : α → α ↦ if x ∈ Finset.univ.image (f ∘ f) then (1 : ℝ) else 0) =
        Set.indicator {f : α → α | x ∈ Set.range (f ∘ f)} (fun _ ↦ (1 : ℝ)) := by
      classical
      ext f
      simp [Set.indicator]
    have hcompl :
        {f : α → α | x ∈ Set.range (f ∘ f)} = {f : α → α | x ∉ Set.range (f ∘ f)}ᶜ := by
      ext f
      simp
    rw [hind, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
      hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      uniformOn_not_mem_range_comp_self_real x]
  rw [hdecomp, hsum]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact expected square-image cardinality expressed via `squareImageMissTerm`. -/
theorem integral_distinctCount_comp_self_uniformOn_eq_sum {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∫ f : α → α, (distinctCount (f ∘ f) : ℝ) ∂(uniformOn (Set.univ : Set (α → α))) =
      (Fintype.card α : ℝ) *
        (1 - ∑ k ∈ Finset.range (Fintype.card α), squareImageMissTerm (Fintype.card α) k) := by
  rw [integral_distinctCount_comp_self_uniformOn, sum_range_squareImageMissTerm]

end ExactMoments

/-! ### 3. Asymptotic Expectation Limit via Dominated Convergence -/

section AsymptoticExpectation

/-- Uniform factorial majorant: `squareImageMissTerm N k ≤ 1 / k!` for all `N, k : ℕ`. -/
theorem squareImageMissTerm_le_inv_factorial (N k : ℕ) :
    squareImageMissTerm N k ≤ (1 : ℝ) / (k ! : ℝ) := by
  by_cases hk : k < N
  · rw [squareImageMissTerm_of_lt hk]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hchoose : ((N - 1).choose k : ℝ) ≤ (N : ℝ) ^ k / (k ! : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      have hdesc : ((N - 1).choose k * k ! : ℕ) = (N - 1).descFactorial k := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast hdesc ▸
        (Nat.descFactorial_le_pow (N - 1) k).trans (Nat.pow_le_pow_left (Nat.sub_le N 1) k)
    have hrem : (((N - k - 1 : ℕ) : ℝ)) ^ (N - k) ≤ (N : ℝ) ^ (N - k) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega : N - k - 1 ≤ N) (N - k)
    rw [div_le_iff₀ (pow_pos hNpos N)]
    push_cast
    calc ((N - 1).choose k : ℝ) * ((N - k - 1 : ℕ) : ℝ) ^ (N - k)
        ≤ ((N : ℝ) ^ k / (k ! : ℝ)) * (N : ℝ) ^ (N - k) :=
          mul_le_mul hchoose hrem (by positivity) (by positivity)
      _ = (1 : ℝ) / (k ! : ℝ) * ((N : ℝ) ^ k * (N : ℝ) ^ (N - k)) := by ring
      _ = (1 : ℝ) / (k ! : ℝ) * (N : ℝ) ^ N := by rw [← pow_add, Nat.add_sub_of_le hk.le]
  · rw [squareImageMissTerm_of_le (not_lt.mp hk)]; positivity

private theorem tendsto_descFactorial_sub_one_div_pow (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (((N - 1).descFactorial k : ℝ)) / (N : ℝ) ^ k)
      Filter.atTop (nhds 1) := by
  have hprod : ∀ᶠ N : ℕ in Filter.atTop,
      (((N - 1).descFactorial k : ℝ)) / (N : ℝ) ^ k =
        ∏ j ∈ Finset.range k, (1 - (j + 1 : ℝ) / (N : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨k + 1, fun N hN ↦ ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdesc : (N - 1).descFactorial k = ∏ j ∈ Finset.range k, (N - 1 - j) := by
      clear hN0
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih (by omega), mul_comm]
    have hpow : (N : ℝ) ^ k = ∏ _j ∈ Finset.range k, (N : ℝ) := by simp
    rw [hdesc, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    rw [show N - 1 - j = N - (j + 1) by omega, Nat.cast_sub (by omega : j + 1 ≤ N)]
    push_cast; field_simp [hN0]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range k, (1 - (j + 1 : ℝ) / (N : ℝ)))
      Filter.atTop (nhds 1) := by
    have h1 : (∏ _j ∈ Finset.range k, (1 : ℝ)) = 1 := Finset.prod_const_one
    rw [← h1]
    refine tendsto_finsetProd _ fun j _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  exact hlim.congr' (hprod.mono fun _ h ↦ h.symm)

/-- Pointwise convergence of the `k`-th fiber term:
`squareImageMissTerm N k → exp (-(k + 1)) / k!` as `N → ∞`. -/
theorem tendsto_squareImageMissTerm (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ squareImageMissTerm N k) Filter.atTop
      (nhds (Real.exp (-(k + 1 : ℝ)) / (k ! : ℝ))) := by
  have heq : ∀ᶠ N : ℕ in Filter.atTop, squareImageMissTerm N k =
      (1 / (k ! : ℝ)) * (((N - 1).descFactorial k : ℝ) / (N : ℝ) ^ k) *
        ((1 + (-(k + 1 : ℝ)) / (N : ℝ)) ^ N / (1 + (-(k + 1 : ℝ)) / (N : ℝ)) ^ k) := by
    rw [Filter.eventually_atTop]
    refine ⟨k + 2, fun N hN ↦ ?_⟩
    have hkN : k < N := by omega
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase_pos : 0 < 1 + (-(k + 1 : ℝ)) / (N : ℝ) := by
      have hlt : (k + 1 : ℝ) / (N : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega : k + 1 < N))
      rw [neg_div]; linarith
    have hpow_split :
        (1 + (-(k + 1 : ℝ)) / (N : ℝ)) ^ N / (1 + (-(k + 1 : ℝ)) / (N : ℝ)) ^ k =
          (1 + (-(k + 1 : ℝ)) / (N : ℝ)) ^ (N - k) := by
      rw [div_eq_iff (pow_ne_zero k hbase_pos.ne'), ← pow_add, Nat.sub_add_cancel hkN.le]
    have hbase_eq : 1 + (-(k + 1 : ℝ)) / (N : ℝ) = ((N - k - 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [show N - k - 1 = N - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ N)]
      push_cast; field_simp [hN0]; ring
    have hchoose : ((N - 1).choose k : ℝ) = ((N - 1).descFactorial k : ℝ) / (k ! : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose] :
        (N - 1).choose k * k ! = (N - 1).descFactorial k)
    rw [squareImageMissTerm_of_lt hkN, hpow_split, hbase_eq]
    push_cast
    rw [hchoose, div_pow, show (N : ℝ) ^ N = (N : ℝ) ^ k * (N : ℝ) ^ (N - k) by
      rw [← pow_add, Nat.add_sub_of_le hkN.le]]
    ring
  have h1 := tendsto_descFactorial_sub_one_div_pow k
  have h2 := Real.tendsto_one_add_div_pow_exp (-(k + 1 : ℝ))
  have h3 : Filter.Tendsto (fun N : ℕ ↦ (1 + (-(k + 1 : ℝ)) / (N : ℝ)) ^ k)
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun N : ℕ ↦ (-(k + 1 : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0))).pow k
  have htarget :
      (1 / (k ! : ℝ)) * 1 * (Real.exp (-(k + 1 : ℝ)) / 1) =
        Real.exp (-(k + 1 : ℝ)) / (k ! : ℝ) := by ring
  have hlim := htarget ▸ (tendsto_const_nhds.mul h1).mul (h2.div h3 one_ne_zero)
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Evaluation of the limiting series:
`∑' k, exp (-(k + 1)) / k! = exp (-1 + exp (-1))`. -/
theorem tsum_exp_neg_succ_div_factorial :
    ∑' k : ℕ, Real.exp (-(k + 1 : ℝ)) / (k ! : ℝ) = Real.exp (-1 + Real.exp (-1)) := by
  have hterm : (fun k : ℕ ↦ Real.exp (-(k + 1 : ℝ)) / (k ! : ℝ)) =
      fun k : ℕ ↦ Real.exp (-1) * ((Real.exp (-1)) ^ k / (k ! : ℝ)) := funext fun k ↦ by
    have hexp : Real.exp (-(k + 1 : ℝ)) = Real.exp (-1) * (Real.exp (-1)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp, mul_div_assoc]
  have htsum : ∑' k : ℕ, (Real.exp (-1)) ^ k / (k ! : ℝ) = Real.exp (Real.exp (-1)) := by
    have h := congrFun Real.exp_eq_exp_ℝ (Real.exp (-1))
    rw [NormedSpace.exp_eq_tsum_div] at h
    exact h.symm
  rw [hterm, tsum_mul_left, htsum, ← Real.exp_add]

/-- Convergence of the finite miss-probability sums to `exp (-1 + exp (-1))` via Tannery's
dominated convergence theorem. -/
theorem tendsto_sum_squareImageMissTerm :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, squareImageMissTerm N k)
      Filter.atTop (nhds (Real.exp (-1 + Real.exp (-1)))) := by
  have hsum_bound : Summable (fun k : ℕ ↦ (1 : ℝ) / (k ! : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  have hdom : ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ, ‖squareImageMissTerm N k‖ ≤ (1 : ℝ) / (k ! : ℝ) :=
    Filter.Eventually.of_forall fun N k ↦ by
      rw [Real.norm_of_nonneg (squareImageMissTerm_nonneg N k)]
      exact squareImageMissTerm_le_inv_factorial N k
  have htsum := tendsto_tsum_of_dominated_convergence hsum_bound tendsto_squareImageMissTerm hdom
  rw [tsum_exp_neg_succ_div_factorial] at htsum
  exact htsum.congr fun N ↦ tsum_squareImageMissTerm N

/-- Asymptotic limit of the normalized expected square-image cardinality:
`(∫ f : Fin N → Fin N, (distinctCount (f ∘ f) : ℝ) ∂(uniformOn Set.univ)) / N →`
`1 - exp (-1 + exp (-1))` as `N → ∞`. -/
theorem tendsto_expectation_distinctCount_comp_self_div_card :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∫ f : Fin N → Fin N, (distinctCount (f ∘ f) : ℝ)
            ∂(uniformOn (Set.univ : Set (Fin N → Fin N)))) / (N : ℝ))
      Filter.atTop (nhds (1 - Real.exp (-1 + Real.exp (-1)))) := by
  have heq :
      ∀ᶠ N : ℕ in Filter.atTop,
        (∫ f : Fin N → Fin N, (distinctCount (f ∘ f) : ℝ)
            ∂(uniformOn (Set.univ : Set (Fin N → Fin N)))) / (N : ℝ) =
          1 - ∑ k ∈ Finset.range N, squareImageMissTerm N k := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN ↦ ?_⟩
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_distinctCount_comp_self_uniformOn_eq_sum]
    simp only [Fintype.card_fin]
    field_simp [hN0]
  have hlim :
      Filter.Tendsto (fun N : ℕ ↦ 1 - ∑ k ∈ Finset.range N, squareImageMissTerm N k)
        Filter.atTop (nhds (1 - Real.exp (-1 + Real.exp (-1)))) :=
    tendsto_const_nhds.sub tendsto_sum_squareImageMissTerm
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

end AsymptoticExpectation

/-! ### 4. Bounded Differences, Variance Bound, Concentration, and Transfer -/

section BoundedDiffAndConcentration

/-- Conjugating a self-map `f : α → α` by an equivalence `e : α ≃ β` preserves
`distinctCount (f ∘ f)`. -/
theorem distinctCount_comp_self_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (f : α → α) :
    distinctCount ((e ∘ f ∘ e.symm) ∘ (e ∘ f ∘ e.symm)) = distinctCount (f ∘ f) := by
  have hcomp : (e ∘ f ∘ e.symm) ∘ (e ∘ f ∘ e.symm) = (e ∘ (f ∘ f)) ∘ e.symm := by
    ext b
    simp
  rw [hcomp, distinctCount_comp_equiv _ e.symm, distinctCount_comp_injective e.injective]

/-- Under `uniformOn Set.univ`, the law of `distinctCount (f ∘ f)` is invariant under bijections
`e : α ≃ β`. -/
theorem uniformOn_distinctCount_comp_self_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ β) (P : ℕ → Prop) :
    (uniformOn (Set.univ : Set (β → β))).real {g | P (distinctCount (g ∘ g))} =
      (uniformOn (Set.univ : Set (α → α))).real {f | P (distinctCount (f ∘ f))} := by
  let eFun : (α → α) ≃ (β → β) :=
    { toFun := fun f ↦ e ∘ f ∘ e.symm
      invFun := fun g ↦ e.symm ∘ g ∘ e
      left_inv := fun f ↦ by ext a; simp
      right_inv := fun g ↦ by ext b; simp }
  have hmap :
      (uniformOn (Set.univ : Set (α → α))).map eFun = uniformOn (Set.univ : Set (β → β)) :=
    eFun.map_uniformOn_univ
  have hpre :
      eFun ⁻¹' {g : β → β | P (distinctCount (g ∘ g))} =
        {f : α → α | P (distinctCount (f ∘ f))} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have he : eFun f = e ∘ f ∘ e.symm := rfl
    rw [he, distinctCount_comp_self_equiv e f]
  have hmeas_eFun : Measurable eFun := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [Measure.real_def, ← hmap, Measure.map_apply hmeas_eFun (Set.toFinite _).measurableSet, hpre,
    ← Measure.real_def]

/-- **Coordinatewise bounded-differences property for `distinctCount (f ∘ f)`.** Modifying a single
value `f u` of `f : α → α` changes `|range (f ∘ f)|` by at most `2`. -/
theorem hasBoundedDifferences_distinctCount_comp_self {α : Type*} [Fintype α] [DecidableEq α] :
    HasBoundedDifferences (fun f : α → α ↦ (distinctCount (f ∘ f) : ℝ)) (fun _ ↦ 2) := by
  have hle : ∀ (u : α) (f g : α → α), (∀ v, v ≠ u → f v = g v) →
      distinctCount (f ∘ f) ≤ distinctCount (g ∘ g) + 2 := by
    intro u f g hfg
    rw [distinctCount_def, distinctCount_def]
    have hsub :
        Finset.univ.image (f ∘ f) ⊆
          insert (f u) (insert (f (f u)) (Finset.univ.image (g ∘ g))) := by
      intro y hy
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hvu : v = u
      · subst hvu
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hfv : f v = g v := hfg v hvu
        by_cases hfu : f v = u
        · simp only [Function.comp_apply, hfu]
          exact Finset.mem_insert_self _ _
        · have heq : f (f v) = g (g v) := by
            rw [← hfv]
            exact hfg (f v) hfu
          rw [Function.comp_apply, heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem (g ∘ g) (Finset.mem_univ v)))
    calc
      (Finset.univ.image (f ∘ f)).card
        ≤ (insert (f u) (insert (f (f u)) (Finset.univ.image (g ∘ g)))).card :=
          Finset.card_le_card hsub
      _ ≤ (insert (f (f u)) (Finset.univ.image (g ∘ g))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((Finset.univ.image (g ∘ g)).card + 1) + 1 := by
          gcongr
          exact Finset.card_insert_le _ _
      _ = (Finset.univ.image (g ∘ g)).card + 2 := by ring
  rw [hasBoundedDifferences_iff]
  intro u f g hfg
  have h1 : (distinctCount (f ∘ f) : ℝ) - (distinctCount (g ∘ g) : ℝ) ≤ 2 := by
    have hnat : (distinctCount (f ∘ f) : ℝ) ≤ (distinctCount (g ∘ g) : ℝ) + 2 := by
      exact_mod_cast hle u f g hfg
    linarith
  have h2 : (distinctCount (g ∘ g) : ℝ) - (distinctCount (f ∘ f) : ℝ) ≤ 2 := by
    have hnat : (distinctCount (g ∘ g) : ℝ) ≤ (distinctCount (f ∘ f) : ℝ) + 2 := by
      exact_mod_cast hle u g f (fun v hv ↦ (hfg v hv).symm)
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

private theorem measurable_distinctCount_comp_self {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    Measurable (fun f : α → α ↦ (distinctCount (f ∘ f) : ℝ)) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- **Efron–Stein–Popoviciu variance bound for the square image.** For a uniform random self-map
`f : α → α` on a finite nonempty domain of size `N = Fintype.card α`,
`Var[|range(f ∘ f)|] ≤ N`. -/
theorem variance_distinctCount_comp_self_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    Var[fun f : α → α ↦ (distinctCount (f ∘ f) : ℝ); uniformOn (Set.univ : Set (α → α))] ≤
      (Fintype.card α : ℝ) := by
  rw [uniformOn_univ_fun_eq_pi]
  refine (hasBoundedDifferences_distinctCount_comp_self.variance_le
    (fun _ : α ↦ uniformOn (Set.univ : Set α)) measurable_distinctCount_comp_self).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem mcdiarmid_exp_eq {α : Type*} [Fintype α] [Nonempty α] (ε : ℝ) :
    Real.exp (-2 * ε ^ 2 / ∑ _i : α, (2 : ℝ) ^ 2) =
      Real.exp (-ε ^ 2 / (2 * (Fintype.card α : ℝ))) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- **Lower-tail McDiarmid concentration for `distinctCount (f ∘ f)`.** For `0 ≤ ε`,
`ℙ(distinctCount (f ∘ f) - 𝔼[distinctCount (f ∘ f)] ≤ -ε) ≤ exp (-ε ^ 2 / (2 * |α|))`. -/
theorem uniformOn_distinctCount_comp_self_sub_integral_le_neg_le {α : Type*} [Fintype α]
    [Nonempty α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformOn (Set.univ : Set (α → α))).real
        {f | (distinctCount (f ∘ f) : ℝ) -
          ∫ g : α → α, (distinctCount (g ∘ g) : ℝ) ∂(uniformOn (Set.univ : Set (α → α))) ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * (Fintype.card α : ℝ))) := by
  rw [uniformOn_univ_fun_eq_pi]
  exact (hasBoundedDifferences_distinctCount_comp_self.measureReal_sub_integral_le_neg_le
    (fun _ : α ↦ uniformOn (Set.univ : Set α)) measurable_distinctCount_comp_self hε).trans_eq
    (mcdiarmid_exp_eq ε)

/-- **Upper-tail McDiarmid concentration for `distinctCount (f ∘ f)`.** For `0 ≤ ε`,
`ℙ(ε ≤ distinctCount (f ∘ f) - 𝔼[distinctCount (f ∘ f)]) ≤ exp (-ε ^ 2 / (2 * |α|))`. -/
theorem uniformOn_distinctCount_comp_self_sub_integral_ge_le {α : Type*} [Fintype α]
    [Nonempty α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformOn (Set.univ : Set (α → α))).real
        {f | ε ≤ (distinctCount (f ∘ f) : ℝ) -
          ∫ g : α → α, (distinctCount (g ∘ g) : ℝ) ∂(uniformOn (Set.univ : Set (α → α)))} ≤
      Real.exp (-ε ^ 2 / (2 * (Fintype.card α : ℝ))) := by
  rw [uniformOn_univ_fun_eq_pi]
  exact (hasBoundedDifferences_distinctCount_comp_self.measureReal_sub_integral_ge_le
    (fun _ : α ↦ uniformOn (Set.univ : Set α)) measurable_distinctCount_comp_self hε).trans_eq
    (mcdiarmid_exp_eq ε)

/-- **Two-sided McDiarmid concentration for `distinctCount (f ∘ f)`.** For `0 ≤ ε`,
`ℙ(ε ≤ |distinctCount (f ∘ f) - 𝔼[distinctCount (f ∘ f)]|) ≤ 2 * exp (-ε ^ 2 / (2 * |α|))`. -/
theorem uniformOn_abs_distinctCount_comp_self_sub_integral_ge_le {α : Type*} [Fintype α]
    [Nonempty α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformOn (Set.univ : Set (α → α))).real
        {f | ε ≤ |(distinctCount (f ∘ f) : ℝ) -
          ∫ g : α → α, (distinctCount (g ∘ g) : ℝ) ∂(uniformOn (Set.univ : Set (α → α)))|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (Fintype.card α : ℝ))) := by
  rw [uniformOn_univ_fun_eq_pi]
  exact (hasBoundedDifferences_distinctCount_comp_self.measureReal_abs_sub_integral_ge_le
    (fun _ : α ↦ uniformOn (Set.univ : Set α)) measurable_distinctCount_comp_self hε).trans_eq
    (congrArg (2 * ·) (mcdiarmid_exp_eq ε))

private theorem one_sub_exp_le_uniformOn_distinctCount_comp_self_ge {c : ℝ}
    (hc : c < 1 - Real.exp (-1 + Real.exp (-1))) :
    let δ : ℝ := (1 - Real.exp (-1 + Real.exp (-1)) - c) / 2
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], N₁ ≤ Fintype.card α →
      1 - Real.exp (-(δ ^ 2 / 2) * (Fintype.card α : ℝ)) ≤
        (uniformOn (Set.univ : Set (α → α))).real
          {f | c * (Fintype.card α : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)} := by
  intro δ
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 - ∑ k ∈ Finset.range N, squareImageMissTerm N k)
      Filter.atTop (nhds (1 - Real.exp (-1 + Real.exp (-1)))) :=
    tendsto_const_nhds.sub tendsto_sum_squareImageMissTerm
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim (Metric.ball_mem_nhds _ hδpos))
  refine ⟨max N₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun {α} _ _ _ _ hcard ↦ ?_⟩
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hball := hN₀ (Fintype.card α) ((le_max_left _ _).trans hcard)
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hball
  have hmean_ge : (c + δ) * (Fintype.card α : ℝ) ≤
      ∫ g : α → α, (distinctCount (g ∘ g) : ℝ) ∂(uniformOn (Set.univ : Set (α → α))) := by
    rw [integral_distinctCount_comp_self_uniformOn_eq_sum, mul_comm (Fintype.card α : ℝ)]
    have hlow : c + δ ≤ 1 - ∑ k ∈ Finset.range (Fintype.card α),
        squareImageMissTerm (Fintype.card α) k := by dsimp only [δ] at hball ⊢; linarith [hball.2]
    exact mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg _)
  set ε : ℝ := δ * (Fintype.card α : ℝ)
  have hε : 0 ≤ ε := mul_nonneg hδpos.le (Nat.cast_nonneg _)
  have hsub : {f : α → α | ¬ (c * (Fintype.card α : ℝ) ≤ (distinctCount (f ∘ f) : ℝ))} ⊆
      {f : α → α | (distinctCount (f ∘ f) : ℝ) -
        ∫ g : α → α, (distinctCount (g ∘ g) : ℝ)
          ∂(uniformOn (Set.univ : Set (α → α))) ≤ -ε} := by
    intro f hf
    simp only [Set.mem_ofPred_eq, not_le] at hf ⊢
    linarith
  have htail : (uniformOn (Set.univ : Set (α → α))).real
        {f | ¬ (c * (Fintype.card α : ℝ) ≤ (distinctCount (f ∘ f) : ℝ))} ≤
      Real.exp (-(δ ^ 2 / 2) * (Fintype.card α : ℝ)) := by
    have h2 := uniformOn_distinctCount_comp_self_sub_integral_le_neg_le (α := α) hε
    have hexp_eq : -ε ^ 2 / (2 * (Fintype.card α : ℝ)) = -(δ ^ 2 / 2) * (Fintype.card α : ℝ) := by
      have hcard0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      dsimp only [ε]; field_simp [hcard0]
    rw [hexp_eq] at h2
    exact (measureReal_mono hsub).trans h2
  have hcompl : {f : α → α | c * (Fintype.card α : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)} =
      {f : α → α | ¬ (c * (Fintype.card α : ℝ) ≤ (distinctCount (f ∘ f) : ℝ))}ᶜ := by ext f; simp
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith

private theorem tendsto_exp_neg_sq_div_two_mul {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ Real.exp (-(δ ^ 2 / 2) * (N : ℝ))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <|
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
      tendsto_natCast_atTop_atTop

/-- **Asymptotic probability-one lower-tail concentration for `distinctCount (f ∘ f)` on
`Fin N → Fin N`.** For every `c < 1 - exp (-1 + exp (-1))`,
`ℙ(c * N ≤ distinctCount (f ∘ f)) → 1` as `N → ∞`. -/
theorem tendsto_uniformOn_distinctCount_comp_self_ge {c : ℝ}
    (hc : c < 1 - Real.exp (-1 + Real.exp (-1))) :
    Filter.Tendsto
      (fun N : ℕ ↦ (uniformOn (Set.univ : Set (Fin N → Fin N))).real
        {f | c * (N : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)})
      Filter.atTop (nhds 1) := by
  let δ : ℝ := (1 - Real.exp (-1 + Real.exp (-1)) - c) / 2
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N₁, -, hN₁⟩ := one_sub_exp_le_uniformOn_distinctCount_comp_self_ge hc
  have hlow_lim : Filter.Tendsto (fun N : ℕ ↦ 1 - Real.exp (-(δ ^ 2 / 2) * (N : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_exp_neg_sq_div_two_mul hδpos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    exact ⟨N₁, fun N hN ↦ by
      simpa only [Fintype.card_fin] using hN₁ (α := Fin N) (by simpa using hN)⟩
  · exact Filter.Eventually.of_forall fun N ↦ measureReal_le_one

/-- **Polymorphic finite-carrier threshold concentration for `distinctCount (f ∘ f)`.** For any
density `c < 1 - exp (-1 + exp (-1))` and target probability `p < 1`, there exists `N₀ > 0` such
that every finite type `α` of cardinality `|α| ≥ N₀` satisfies
`p ≤ ℙ(c * |α| ≤ distinctCount (f ∘ f))`. -/
theorem exists_card_threshold_uniformOn_distinctCount_comp_self {c p : ℝ}
    (hc : c < 1 - Real.exp (-1 + Real.exp (-1))) (hp : p < 1) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {α : Type*} [Fintype α] [DecidableEq α]
      [MeasurableSpace α] [MeasurableSingletonClass α],
      N₀ ≤ Fintype.card α →
      p ≤ (uniformOn (Set.univ : Set (α → α))).real
        {f | c * (Fintype.card α : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)} := by
  let δ : ℝ := (1 - Real.exp (-1 + Real.exp (-1)) - c) / 2
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := one_sub_exp_le_uniformOn_distinctCount_comp_self_ge hc
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_exp_neg_sq_div_two_mul hδpos) (Iio_mem_nhds (sub_pos.mpr hp)))
  refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁_pos (le_max_left _ _), fun {α} _ _ _ _ hcard ↦ ?_⟩
  have hexp_lt : Real.exp (-(δ ^ 2 / 2) * (Fintype.card α : ℝ)) < 1 - p :=
    hN₂ _ ((le_max_right _ _).trans hcard)
  dsimp only [δ] at hexp_lt
  have hlow := hN₁ (α := α) ((le_max_left _ _).trans hcard)
  linarith

/-- **Asymptotic probability-one lower-tail concentration along arbitrary growing finite carriers.**
If `α : ℕ → Type*` has `Fintype.card (α n) → ∞`, then for every `c < 1 - exp (-1 + exp (-1))`,
`ℙ(c * |α n| ≤ distinctCount (f ∘ f)) → 1` as `n → ∞`. -/
theorem tendsto_uniformOn_distinctCount_comp_self_ge_of_card_atTop
    {α : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSingletonClass (α n)]
    (hcard : Filter.Tendsto (fun n ↦ Fintype.card (α n)) Filter.atTop Filter.atTop)
    {c : ℝ} (hc : c < 1 - Real.exp (-1 + Real.exp (-1))) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOn (Set.univ : Set (α n → α n))).real
        {f | c * (Fintype.card (α n) : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)})
      Filter.atTop (nhds 1) := by
  have hprob :
      (fun n : ℕ ↦ (uniformOn (Set.univ : Set (α n → α n))).real
        {f | c * (Fintype.card (α n) : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)}) =
        fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (Fintype.card (α n)) →
          Fin (Fintype.card (α n))))).real
          {f | c * (Fintype.card (α n) : ℝ) ≤ (distinctCount (f ∘ f) : ℝ)} := by
    ext n
    exact uniformOn_distinctCount_comp_self_equiv (Fintype.equivFin (α n)).symm
      (fun m ↦ c * (Fintype.card (α n) : ℝ) ≤ (m : ℝ))
  rw [hprob]
  exact (tendsto_uniformOn_distinctCount_comp_self_ge hc).comp hcard

end BoundedDiffAndConcentration

/-! ### 5. Sharpness of the Bounded-Differences Constant -/

section Sharpness

/-- Sharpness of the bounded-differences constant `2` on `Fin 3 → Fin 3`: changing the
3-cycle `0 ↦ 1 ↦ 2 ↦ 0` only at `0` (to `0 ↦ 0`) drops `distinctCount (f ∘ f)` from `3` to `1`,
so no constant `c < 2` satisfies `HasBoundedDifferences`. -/
theorem witness_sharp_boundedDifferences_fin3 :
    ∃ (f g : Fin 3 → Fin 3), (∀ v ≠ (0 : Fin 3), f v = g v) ∧
      |(distinctCount (f ∘ f) : ℝ) - (distinctCount (g ∘ g) : ℝ)| = 2 ∧
      ∀ c : ℝ, c < 2 →
        ¬ HasBoundedDifferences (fun h : Fin 3 → Fin 3 ↦ (distinctCount (h ∘ h) : ℝ))
          (fun _ ↦ c) := by
  let f : Fin 3 → Fin 3 := ![1, 2, 0]
  let g : Fin 3 → Fin 3 := ![0, 2, 0]
  have hfg : ∀ v ≠ (0 : Fin 3), f v = g v := by
    intro v hv; fin_cases v <;> [exact absurd rfl hv; rfl; rfl]
  have hf_inj : Function.Injective (f ∘ f) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hf_cnt : distinctCount (f ∘ f) = 3 := by
    rw [(distinctCount_eq_card_domain_iff (f ∘ f)).mpr hf_inj, Fintype.card_fin]
  have hg_const : g ∘ g = fun _ : Fin 3 ↦ (0 : Fin 3) := by ext x; fin_cases x <;> rfl
  have hg_cnt : distinctCount (g ∘ g) = 1 := by rw [hg_const, distinctCount_const]
  have hdiff : |(distinctCount (f ∘ f) : ℝ) - (distinctCount (g ∘ g) : ℝ)| = 2 := by
    rw [hf_cnt, hg_cnt]; norm_num
  refine ⟨f, g, hfg, hdiff, fun c hc hbd ↦ ?_⟩
  have hbd0 := hasBoundedDifferences_iff.mp hbd 0 f g hfg
  linarith

end Sharpness

end ProbabilityTheory
