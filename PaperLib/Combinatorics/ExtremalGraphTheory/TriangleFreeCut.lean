module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraph
public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph

import Mathlib.Data.Nat.Choose.Cast

/-!
# Arbitrarily Small Relative Max-Cut in Connected Triangle-Free Graphs

This module proves unconditionally that for every `ε > 0` there exist finite connected
triangle-free simple graphs with at least one edge whose maximum cut size is strictly less than
`(1 / 2 + ε)` times the number of edges:

1. **Moment generating function and Chernoff tail bounds for `Finset.bernoulliWeight`**:
   exact MGF identity `Finset.sum_bernoulliWeight_exp_card_inter` for `#(A ∩ S)` (`S ⊆ E`),
   together with MGF and quadratic Chernoff tail bounds `Finset.sum_bernoulliWeight_filter_ge_le`,
   `Finset.sum_bernoulliWeight_filter_le_le`, `Finset.sum_bernoulliWeight_filter_ge_le_exp`, and
   `Finset.sum_bernoulliWeight_filter_le_le_exp`.
2. **Max-cut monotonicity and connected-component decomposition**:
   `SimpleGraph.maxCutSize_mono`, `SimpleGraph.sum_connectedComponent_card_edgeFinset`,
   `SimpleGraph.maxCutSize_eq_sum_connectedComponent`, and
   `SimpleGraph.exists_connectedComponent_maxCutSize_lt` (reusing `SimpleGraph.Iso.maxCutSize_eq`
   from `BipartiteSubgraph`).
3. **Probabilistic construction with triangle alteration**:
   sampling `G(n, p)` with `n = k ^ 3` and `p = 1 / k ^ 2` via `Finset.bernoulliWeight`, applying
   Chernoff concentration for total edges and all `2 ^ n` vertex cuts alongside Markov's inequality
   for triangle counts, and deleting one edge per triangle yields
   `SimpleGraph.exists_triangleFree_maxCutSize_lt`; passing to a connected component and
   transporting to `Fin m` yields `SimpleGraph.exists_triangleFree_connected_maxCutSize_lt`.
4. **Concrete witness**: `SimpleGraph.cycleGraph 5` is a connected triangle-free graph on `Fin 5`
   with `5` edges and `maxCutSize = 4 < (1 / 2 + 1 / 3) * 5`.

## Main declarations

- `Finset.sum_bernoulliWeight_exp_card_inter`: exact MGF of `#(A ∩ S)` under
  `Finset.bernoulliWeight p E`.
- `Finset.sum_bernoulliWeight_filter_ge_le`, `Finset.sum_bernoulliWeight_filter_le_le`,
  `Finset.sum_bernoulliWeight_filter_ge_le_exp`, `Finset.sum_bernoulliWeight_filter_le_le_exp`:
  upper and lower Chernoff tail bounds for `Finset.bernoulliWeight`.
- `SimpleGraph.maxCutSize_mono`: monotonicity of `SimpleGraph.maxCutSize`.
- `SimpleGraph.sum_connectedComponent_card_edgeFinset`,
  `SimpleGraph.maxCutSize_eq_sum_connectedComponent`,
  `SimpleGraph.exists_connectedComponent_maxCutSize_lt`: additivity of edge count and max-cut size
  over connected components and component extraction.
- `SimpleGraph.exists_triangleFree_maxCutSize_lt`: existence of finite non-empty triangle-free
  graphs with `maxCutSize < (1 / 2 + ε) * #edgeFinset`.
- `SimpleGraph.exists_triangleFree_connected_maxCutSize_lt`: connected version of
  `SimpleGraph.exists_triangleFree_maxCutSize_lt`.
- `SimpleGraph.cycleGraph_five_connected_triangleFree_maxCutSize`: concrete connected
  triangle-free witness on `Fin 5` with `maxCutSize = 4 < (1 / 2 + 1 / 3) * 5`.
-/

@[expose] public section

open Finset

/-! ### 1. MGF and Chernoff Tail Bounds for `Finset.bernoulliWeight` -/

namespace Finset

section BernoulliChernoff

private lemma bernoulliWeight_union_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hdF : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      bernoulliWeight p F₁ A₁ * bernoulliWeight p F₂ A₂ := by
  have hdA : Disjoint A₁ A₂ := Disjoint.mono hA₁ hA₂ hdF
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x; simp only [mem_sdiff, mem_union]
    have hne : ¬ (x ∈ F₁ ∧ x ∈ F₂) := fun ⟨hx₁, hx₂⟩ ↦ disjoint_left.mp hdF hx₁ hx₂
    grind
  have hdsdiff : Disjoint (F₁ \ A₁) (F₂ \ A₂) := Disjoint.mono sdiff_subset sdiff_subset hdF
  rw [bernoulliWeight_def, bernoulliWeight_def, bernoulliWeight_def, hsdiff,
    card_union_of_disjoint hdA, card_union_of_disjoint hdsdiff, pow_add, pow_add]
  ring

private lemma sum_bernoulliWeight_exp_card {α : Type*} [DecidableEq α] (p t : ℝ) (S : Finset α) :
    ∑ A ∈ S.powerset, bernoulliWeight p S A * Real.exp (t * (#A : ℝ)) =
      (1 - p + p * Real.exp t) ^ #S := by
  induction S using Finset.induction with
  | empty => simp [bernoulliWeight_def]
  | insert x s hxs ih =>
    have hdisj : Disjoint ({x} : Finset α) s := disjoint_singleton_left.mpr hxs
    have hdisj_ps : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [disjoint_left]; intro A hA hA'
      rcases mem_image.mp hA' with ⟨C, _, rfl⟩
      exact hxs (mem_powerset.mp hA (mem_insert_self x C))
    rw [powerset_insert, sum_union hdisj_ps, sum_image]
    · have h1 : ∑ A ∈ s.powerset, bernoulliWeight p (insert x s) A * Real.exp (t * (#A : ℝ)) =
          (1 - p) * ∑ A ∈ s.powerset, bernoulliWeight p s A * Real.exp (t * (#A : ℝ)) := by
        rw [mul_sum]; refine sum_congr rfl fun A hA ↦ ?_
        have hw := bernoulliWeight_union_disjoint p hdisj (empty_subset _) (mem_powerset.mp hA)
        simp only [singleton_union, empty_union, bernoulliWeight_empty_right, card_singleton,
          pow_one] at hw
        rw [hw]; ring
      have h2 : ∑ A ∈ s.powerset,
            bernoulliWeight p (insert x s) (insert x A) * Real.exp (t * (#(insert x A) : ℝ)) =
          (p * Real.exp t) *
            ∑ A ∈ s.powerset, bernoulliWeight p s A * Real.exp (t * (#A : ℝ)) := by
        rw [mul_sum]; refine sum_congr rfl fun A hA ↦ ?_
        have hxA : x ∉ A := notMem_mono (mem_powerset.mp hA) hxs
        have hw := bernoulliWeight_union_disjoint p hdisj (Subset.refl {x}) (mem_powerset.mp hA)
        simp only [singleton_union, bernoulliWeight_self, card_singleton, pow_one] at hw
        rw [hw, card_insert_of_notMem hxA, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          Real.exp_add]; ring
      rw [h1, h2, ih, card_insert_of_notMem hxs, pow_succ]; ring
    · intro C hC D hD hCD
      exact insert_erase_invOn.2.injOn
        (notMem_mono (mem_powerset.mp hC) hxs) (notMem_mono (mem_powerset.mp hD) hxs) hCD

/-- **Exact moment generating function for `Finset.bernoulliWeight`**: for any `p t : ℝ` and
`S ⊆ E`, the Bernoulli-weighted expectation of `Real.exp (t * #(A ∩ S))` over `A ∈ E.powerset`
equals `(1 - p + p * Real.exp t) ^ #S`. -/
theorem sum_bernoulliWeight_exp_card_inter {α : Type*} [DecidableEq α] (p t : ℝ)
    {E S : Finset α} (hSE : S ⊆ E) :
    ∑ A ∈ E.powerset, bernoulliWeight p E A * Real.exp (t * (#(A ∩ S) : ℝ)) =
      (1 - p + p * Real.exp t) ^ #S := by
  have hd : Disjoint S (E \ S) := disjoint_sdiff_self_right
  have hunion : S ∪ (E \ S) = E := union_sdiff_of_subset hSE
  have hsplit : ∀ A : Finset α, (A ∩ S) ∪ (A \ S) = A := fun A ↦ by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hbij : ∑ A ∈ E.powerset, bernoulliWeight p E A * Real.exp (t * (#(A ∩ S) : ℝ)) =
      ∑ P ∈ S.powerset ×ˢ (E \ S).powerset,
        bernoulliWeight p E (P.1 ∪ P.2) * Real.exp (t * (#P.1 : ℝ)) := by
    refine sum_bij (fun A _ ↦ (A ∩ S, A \ S)) ?_ ?_ ?_ (fun A _ ↦ by rw [hsplit A])
    · intro A hA
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hA) Subset.rfl)⟩
    · intro A₁ _ A₂ _ hEq
      have h1 : A₁ ∩ S = A₂ ∩ S := congrArg Prod.fst hEq
      have h2 : A₁ \ S = A₂ \ S := congrArg Prod.snd hEq
      rw [← hsplit A₁, ← hsplit A₂, h1, h2]
    · intro ⟨B, C⟩ hBC
      rcases mem_product.mp hBC with ⟨hB, hC⟩
      have hBS : B ⊆ S := mem_powerset.mp hB
      have hCES : C ⊆ E \ S := mem_powerset.mp hC
      have hdCS : Disjoint C S := Disjoint.mono_left hCES hd.symm
      refine ⟨B ∪ C, mem_powerset.mpr (union_subset (hBS.trans hSE) (hCES.trans sdiff_subset)), ?_⟩
      ext x <;> simp only [mem_inter, mem_union, mem_sdiff]
      · exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id (fun hxC ↦ (disjoint_left.mp hdCS hxC hxS).elim),
          fun hxB ↦ ⟨Or.inl hxB, hBS hxB⟩⟩
      · exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxB ↦ (hxS (hBS hxB)).elim) id,
          fun hxC ↦ ⟨Or.inr hxC, disjoint_left.mp hdCS hxC⟩⟩
  rw [hbij, sum_product]
  have hinner : ∀ B ∈ S.powerset,
      ∑ C ∈ (E \ S).powerset, bernoulliWeight p E (B ∪ C) * Real.exp (t * (#B : ℝ)) =
        bernoulliWeight p S B * Real.exp (t * (#B : ℝ)) := by
    intro B hB
    have hterm : ∀ C ∈ (E \ S).powerset,
        bernoulliWeight p E (B ∪ C) * Real.exp (t * (#B : ℝ)) =
          (bernoulliWeight p S B * Real.exp (t * (#B : ℝ))) * bernoulliWeight p (E \ S) C := by
      intro C hC; nth_rw 1 [← hunion]
      rw [bernoulliWeight_union_disjoint p hd (mem_powerset.mp hB) (mem_powerset.mp hC)]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_bernoulliWeight_powerset, mul_one]
  rw [sum_congr rfl hinner, sum_bernoulliWeight_exp_card]

private lemma sum_bernoulliWeight_chernoff {α : Type*} [DecidableEq α] {p s c : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {E S : Finset α} (hSE : S ⊆ E) {P : Finset α → Prop}
    [DecidablePred P] (hP : ∀ A ∈ E.powerset, P A → c ≤ s * (#(A ∩ S) : ℝ)) :
    ∑ A ∈ E.powerset with P A, bernoulliWeight p E A ≤
      Real.exp (-c) * (1 - p + p * Real.exp s) ^ #S := by
  have hmul : Real.exp c * ∑ A ∈ E.powerset with P A, bernoulliWeight p E A ≤
      (1 - p + p * Real.exp s) ^ #S := calc
    _ = ∑ A ∈ E.powerset with P A, bernoulliWeight p E A * Real.exp c := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ A ∈ E.powerset with P A, bernoulliWeight p E A * Real.exp (s * (#(A ∩ S) : ℝ)) :=
        sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (hP A (mem_filter.mp hA).1 (mem_filter.mp hA).2))
          (bernoulliWeight_nonneg hp₀ hp₁ E A)
    _ ≤ ∑ A ∈ E.powerset, bernoulliWeight p E A * Real.exp (s * (#(A ∩ S) : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ ↦
          mul_nonneg (bernoulliWeight_nonneg hp₀ hp₁ E A) (Real.exp_pos _).le
    _ = (1 - p + p * Real.exp s) ^ #S := sum_bernoulliWeight_exp_card_inter p s hSE
  have h := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-c)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h

/-- **Upper Chernoff bound (MGF form) for `Finset.bernoulliWeight`**: for `0 ≤ p ≤ 1`, `0 ≤ t`,
`S ⊆ E`, and `a : ℝ`, the total Bernoulli weight of subsets `A ⊆ E` with `a ≤ #(A ∩ S)` is at
most `Real.exp (-t * a) * (1 - p + p * Real.exp t) ^ #S`. -/
theorem sum_bernoulliWeight_filter_ge_le {α : Type*} [DecidableEq α] {p t : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ht : 0 ≤ t) {E S : Finset α} (hSE : S ⊆ E) (a : ℝ) :
    ∑ A ∈ E.powerset with a ≤ (#(A ∩ S) : ℝ), bernoulliWeight p E A ≤
      Real.exp (-t * a) * (1 - p + p * Real.exp t) ^ #S := by
  simpa [neg_mul] using sum_bernoulliWeight_chernoff (c := t * a) hp₀ hp₁ hSE
    fun _ _ hA ↦ mul_le_mul_of_nonneg_left hA ht

/-- **Lower Chernoff bound (MGF form) for `Finset.bernoulliWeight`**: for `0 ≤ p ≤ 1`, `0 ≤ t`,
`S ⊆ E`, and `a : ℝ`, the total Bernoulli weight of subsets `A ⊆ E` with `#(A ∩ S) ≤ a` is at
most `Real.exp (t * a) * (1 - p + p * Real.exp (-t)) ^ #S`. -/
theorem sum_bernoulliWeight_filter_le_le {α : Type*} [DecidableEq α] {p t : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ht : 0 ≤ t) {E S : Finset α} (hSE : S ⊆ E) (a : ℝ) :
    ∑ A ∈ E.powerset with (#(A ∩ S) : ℝ) ≤ a, bernoulliWeight p E A ≤
      Real.exp (t * a) * (1 - p + p * Real.exp (-t)) ^ #S := by
  simpa using sum_bernoulliWeight_chernoff (s := -t) (c := -(t * a)) hp₀ hp₁ hSE
    fun _ _ hA ↦ by nlinarith

private lemma pow_one_sub_add_mul_exp_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s : ℝ) (m : ℕ) :
    (1 - p + p * Real.exp s) ^ m ≤ Real.exp ((m : ℝ) * p * (Real.exp s - 1)) := by
  have hnn : 0 ≤ 1 - p + p * Real.exp s := by linarith [mul_nonneg hp₀ (Real.exp_pos s).le]
  have h1 : 1 - p + p * Real.exp s ≤ Real.exp (p * (Real.exp s - 1)) := by
    linarith [Real.add_one_le_exp (p * (Real.exp s - 1))]
  calc
    _ ≤ (Real.exp (p * (Real.exp s - 1))) ^ m := pow_le_pow_left₀ hnn h1 m
    _ = Real.exp ((m : ℝ) * (p * (Real.exp s - 1))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp ((m : ℝ) * p * (Real.exp s - 1)) := by ring_nf

private lemma exp_sub_one_le_quad {t : ℝ} (ht₁ : t ≤ 1 / 2) : Real.exp t - 1 ≤ t + 2 * t ^ 2 := by
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-t)] : 1 - t ≤ Real.exp (-t)) (Real.exp_pos t).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith [le_of_mul_le_mul_left (by nlinarith [sq_nonneg t] :
    (1 - t) * Real.exp t ≤ (1 - t) * (1 + t + 2 * t ^ 2)) (by linarith : 0 < 1 - t)]

private lemma exp_neg_sub_one_le_quad {t : ℝ} (ht₀ : 0 ≤ t) : Real.exp (-t) - 1 ≤ -t + t ^ 2 := by
  have h2 : (1 + t) * Real.exp (-t) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp t] : 1 + t ≤ Real.exp t) (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith [le_of_mul_le_mul_left (by nlinarith [sq_nonneg t] :
    (1 + t) * Real.exp (-t) ≤ (1 + t) * (1 - t + t ^ 2)) (by linarith : 0 < 1 + t)]

/-- **Quadratic upper Chernoff tail bound for `Finset.bernoulliWeight`**: for `0 ≤ p ≤ 1`,
`0 ≤ t ≤ 1 / 2`, `S ⊆ E`, and `a : ℝ`, the total Bernoulli weight of subsets `A ⊆ E` with
`a ≤ #(A ∩ S)` is at most `Real.exp (-t * (a - #S * p) + 2 * #S * p * t ^ 2)`. -/
theorem sum_bernoulliWeight_filter_ge_le_exp {α : Type*} [DecidableEq α] {p t : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2)
    {E S : Finset α} (hSE : S ⊆ E) (a : ℝ) :
    ∑ A ∈ E.powerset with a ≤ (#(A ∩ S) : ℝ), bernoulliWeight p E A ≤
      Real.exp (-t * (a - (#S : ℝ) * p) + 2 * (#S : ℝ) * p * t ^ 2) := calc
  _ ≤ Real.exp (-t * a) * (1 - p + p * Real.exp t) ^ #S :=
      sum_bernoulliWeight_filter_ge_le hp₀ hp₁ ht₀ hSE a
  _ ≤ Real.exp (-t * a) * Real.exp ((#S : ℝ) * p * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left (pow_one_sub_add_mul_exp_le hp₀ hp₁ t #S) (Real.exp_pos _).le
  _ = Real.exp (-t * a + (#S : ℝ) * p * (Real.exp t - 1)) := (Real.exp_add _ _).symm
  _ ≤ Real.exp (-t * (a - (#S : ℝ) * p) + 2 * (#S : ℝ) * p * t ^ 2) := Real.exp_le_exp.mpr
      (by nlinarith [exp_sub_one_le_quad ht₁, mul_nonneg (Nat.cast_nonneg #S) hp₀])

/-- **Quadratic lower Chernoff tail bound for `Finset.bernoulliWeight`**: for `0 ≤ p ≤ 1`,
`0 ≤ t`, `S ⊆ E`, and `a : ℝ`, the total Bernoulli weight of subsets `A ⊆ E` with
`#(A ∩ S) ≤ a` is at most `Real.exp (-t * (#S * p - a) + #S * p * t ^ 2)`. -/
theorem sum_bernoulliWeight_filter_le_le_exp {α : Type*} [DecidableEq α] {p t : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ht₀ : 0 ≤ t) {E S : Finset α} (hSE : S ⊆ E) (a : ℝ) :
    ∑ A ∈ E.powerset with (#(A ∩ S) : ℝ) ≤ a, bernoulliWeight p E A ≤
      Real.exp (-t * ((#S : ℝ) * p - a) + (#S : ℝ) * p * t ^ 2) := calc
  _ ≤ Real.exp (t * a) * (1 - p + p * Real.exp (-t)) ^ #S :=
      sum_bernoulliWeight_filter_le_le hp₀ hp₁ ht₀ hSE a
  _ ≤ Real.exp (t * a) * Real.exp ((#S : ℝ) * p * (Real.exp (-t) - 1)) :=
      mul_le_mul_of_nonneg_left (pow_one_sub_add_mul_exp_le hp₀ hp₁ (-t) #S) (Real.exp_pos _).le
  _ = Real.exp (t * a + (#S : ℝ) * p * (Real.exp (-t) - 1)) := (Real.exp_add _ _).symm
  _ ≤ Real.exp (-t * ((#S : ℝ) * p - a) + (#S : ℝ) * p * t ^ 2) := Real.exp_le_exp.mpr
      (by nlinarith [exp_neg_sub_one_le_quad ht₀, mul_nonneg (Nat.cast_nonneg #S) hp₀])

end BernoulliChernoff

end Finset

/-! ### 2. Max-Cut Monotonicity, Isomorphism Invariance, and Component Decomposition -/

namespace SimpleGraph

section MaxCutComponents

/-- Maximum cut size is monotone under the subgraph order. -/
theorem maxCutSize_mono {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) : G.maxCutSize ≤ H.maxCutSize := by
  rw [maxCutSize_def, maxCutSize_def]
  refine Finset.sup_le fun X _ ↦ le_trans ?_
    (Finset.le_sup (f := fun S : Finset V ↦ H.cutEdgeCount S Sᶜ) (Finset.mem_univ X))
  rw [G.cutEdgeCount_eq_sum_degreeIn_left, H.cutEdgeCount_eq_sum_degreeIn_left]
  refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card fun w hw ↦ ?_
  rw [mem_neighborFinsetIn] at hw ⊢; exact ⟨hw.1, h hw.2⟩

/-- The total number of edges of a finite graph equals the sum of edge counts of the induced
subgraphs on its connected components. -/
theorem sum_connectedComponent_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ c : G.ConnectedComponent, (G.induce c.supp).edgeFinset.card = G.edgeFinset.card := by
  have hG : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hc : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard = (G.induce c.supp).edgeFinset.card := fun c ↦ by
    change (G.induce c.supp).edgeSet.ncard = _
    rw [← (G.induce c.supp).coe_edgeFinset, Set.ncard_coe_finset]
  simpa only [hc, hG] using G.sum_connectedComponent_ncard_edgeSet

private lemma cutEdgeCount_compl_eq_sum_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    G.cutEdgeCount X Xᶜ =
      ∑ c : G.ConnectedComponent,
        (G.induce c.supp).cutEdgeCount
          (Finset.univ.filter fun u : c.supp ↦ u.val ∈ X)
          (Finset.univ.filter fun u : c.supp ↦ u.val ∈ X)ᶜ := by
  let Xc : (c : G.ConnectedComponent) → Finset c.supp :=
    fun c ↦ Finset.univ.filter fun u : c.supp ↦ u.val ∈ X
  have hdeg : ∀ (c : G.ConnectedComponent) (u : c.supp),
      G.degreeIn Xᶜ u.val = (G.induce c.supp).degreeIn (Xc c)ᶜ u := by
    intro c u; rw [degreeIn_def, degreeIn_def]
    refine Finset.card_bij
      (fun w hw ↦ ⟨w, (c.mem_supp_congr_adj (mem_neighborFinsetIn.mp hw).2).mp u.2⟩)
      ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro w hw; rw [mem_neighborFinsetIn, Finset.mem_compl] at hw ⊢
      exact ⟨fun hmem ↦ hw.1 (Finset.mem_filter.mp hmem).2, hw.2⟩
    · intro v hv; rw [mem_neighborFinsetIn, Finset.mem_compl] at hv
      refine ⟨v.val, ?_, Subtype.ext rfl⟩; rw [mem_neighborFinsetIn, Finset.mem_compl]
      exact ⟨fun hvX ↦ hv.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvX⟩), hv.2⟩
  let eV : (Σ c : G.ConnectedComponent, c.supp) ≃ V :=
    { toFun := fun p ↦ p.2.val
      invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by cases hv; rfl
      right_inv := fun _ ↦ rfl }
  rw [G.cutEdgeCount_eq_sum_degreeIn_left]
  have hLHS : ∑ v ∈ X, G.degreeIn Xᶜ v = ∑ v : V, if v ∈ X then G.degreeIn Xᶜ v else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hLHS, ← Equiv.sum_comp eV, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [(G.induce c.supp).cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by
    change (if u.val ∈ X then G.degreeIn Xᶜ u.val else 0) = _; rw [hdeg c u]

/-- The maximum cut size of a finite graph equals the sum of the maximum cut sizes of the induced
subgraphs on its connected components. -/
theorem maxCutSize_eq_sum_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxCutSize = ∑ c : G.ConnectedComponent, (G.induce c.supp).maxCutSize := by
  refine le_antisymm ?_ ?_
  · rw [maxCutSize_def]
    refine Finset.sup_le fun X _ ↦ ?_
    rw [cutEdgeCount_compl_eq_sum_connectedComponent G X]
    exact Finset.sum_le_sum fun c _ ↦ (G.induce c.supp).cutEdgeCount_compl_le_maxCutSize _
  · have hmax : ∀ c : G.ConnectedComponent, ∃ Y : Finset c.supp,
        (G.induce c.supp).cutEdgeCount Y Yᶜ = (G.induce c.supp).maxCutSize := fun c ↦ by
      obtain ⟨Y, Z, hYZ⟩ := (G.induce c.supp).exists_isMaxCut
      exact ⟨Y, hYZ.1.compl_eq ▸
        (((G.induce c.supp).isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hYZ).2⟩
    choose Y hY using hmax
    let X : Finset V := Finset.univ.biUnion fun c : G.ConnectedComponent ↦
      (Y c).map (Function.Embedding.subtype _)
    have hX_eq : ∀ c : G.ConnectedComponent,
        (Finset.univ.filter fun u : c.supp ↦ u.val ∈ X) = Y c := by
      intro c; ext u
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coe_subtype]
      refine ⟨fun ⟨c', v, hvY, hvEq⟩ ↦ ?_, fun huY ↦ ⟨c, u, huY, rfl⟩⟩
      have hc'c : c' = c :=
        ((ConnectedComponent.mem_supp_iff c' u.val).mp (hvEq ▸ v.2)).symm.trans
          ((ConnectedComponent.mem_supp_iff c u.val).mp u.2)
      subst hc'c; exact Subtype.ext hvEq ▸ hvY
    calc
      ∑ c : G.ConnectedComponent, (G.induce c.supp).maxCutSize
        = ∑ c : G.ConnectedComponent, (G.induce c.supp).cutEdgeCount (Y c) (Y c)ᶜ :=
          Finset.sum_congr rfl fun c _ ↦ (hY c).symm
      _ = G.cutEdgeCount X Xᶜ := by
          rw [cutEdgeCount_compl_eq_sum_connectedComponent G X]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [hX_eq c]
      _ ≤ G.maxCutSize := G.cutEdgeCount_compl_le_maxCutSize X

/-- If `G.maxCutSize < α * #G.edgeFinset`, then at least one connected component `c` of `G` has
strictly positive edge count and satisfies
`(G.induce c.supp).maxCutSize < α * #(G.induce c.supp).edgeFinset`. -/
theorem exists_connectedComponent_maxCutSize_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (h : (G.maxCutSize : ℝ) < α * (G.edgeFinset.card : ℝ)) :
    ∃ c : G.ConnectedComponent,
      0 < (G.induce c.supp).edgeFinset.card ∧
        ((G.induce c.supp).maxCutSize : ℝ) < α * ((G.induce c.supp).edgeFinset.card : ℝ) := by
  by_contra! hall
  have hle : ∀ c : G.ConnectedComponent,
      α * ((G.induce c.supp).edgeFinset.card : ℝ) ≤ ((G.induce c.supp).maxCutSize : ℝ) := by
    intro c
    by_cases hpos : 0 < (G.induce c.supp).edgeFinset.card
    · exact hall c hpos
    · have hzero : (G.induce c.supp).edgeFinset.card = 0 := by omega
      simp [hzero]
  have hsum : α * (G.edgeFinset.card : ℝ) ≤ (G.maxCutSize : ℝ) := by
    rw [← sum_connectedComponent_card_edgeFinset G, maxCutSize_eq_sum_connectedComponent G,
      Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ hle c
  linarith

end MaxCutComponents

/-! ### 3. Probabilistic Construction with Triangle Alteration -/

section TriangleFreeMaxCutConstruction

private def cutEdgeFinset (n : ℕ) (X : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((⊤ : SimpleGraph (Fin n)).between (X : Set (Fin n))
    ((Xᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset

private lemma card_cutEdgeFinset_le (n : ℕ) (X : Finset (Fin n)) :
    (#(cutEdgeFinset n X) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  have heq : #(cutEdgeFinset n X) = (⊤ : SimpleGraph (Fin n)).cutEdgeCount X Xᶜ :=
    ((⊤ : SimpleGraph (Fin n)).cutEdgeCount_eq_card_edgeFinset_between disjoint_compl_right).symm
  have hmul : (⊤ : SimpleGraph (Fin n)).cutEdgeCount X Xᶜ ≤ X.card * Xᶜ.card :=
    (⊤ : SimpleGraph (Fin n)).card_interedges_le_mul X Xᶜ
  have hsum : (X.card : ℝ) + (Xᶜ.card : ℝ) = (n : ℝ) := by
    have hnat : X.card + Xᶜ.card = n := by
      have := (isBipartition_compl X).card_add_card; rwa [Fintype.card_fin] at this
    exact_mod_cast hnat
  have hle_real : (#(cutEdgeFinset n X) : ℝ) ≤ (X.card : ℝ) * (Xᶜ.card : ℝ) := by
    rw [heq]; exact_mod_cast hmul
  nlinarith [sq_nonneg ((X.card : ℝ) - (Xᶜ.card : ℝ))]

private lemma cutEdgeCount_edgeSampleGraph_eq_card_inter {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (X : Finset (Fin n)) :
    (edgeSampleGraph A).cutEdgeCount X Xᶜ = #(A ∩ cutEdgeFinset n X) := by
  rw [(edgeSampleGraph A).cutEdgeCount_eq_card_edgeFinset_between disjoint_compl_right]
  congr 1; ext e; induction e using Sym2.ind with | _ u v =>
  simp only [cutEdgeFinset, mem_edgeFinset, mem_edgeSet, between_adj, edgeSampleGraph_adj,
    top_adj, Finset.mem_inter, Finset.mem_coe]
  tauto

private lemma edgeFinset_edgeSampleGraph_of_subset_top {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : A ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    (edgeSampleGraph A).edgeFinset = A := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeFinset, mem_edgeSet, edgeSampleGraph_adj]
  refine ⟨And.left, fun hmem ↦ ⟨hmem, ?_⟩⟩
  have htop := hA hmem; rwa [mem_edgeFinset, mem_edgeSet, top_adj] at htop

private lemma card_top_edgeFinset_inter_sym2 {n : ℕ} (s : Finset (Fin n)) :
    #((⊤ : SimpleGraph (Fin n)).edgeFinset ∩ s.sym2) = (#s).choose 2 := by
  have h := card_filter_edgeFinset_toFinset_subset (G := (⊤ : SimpleGraph (Fin n))) s
  rw [filter_edgeFinset_toFinset_subset] at h
  have hiso : ((⊤ : SimpleGraph (Fin n)).induce (s : Set (Fin n))) ≃g (⊤ : SimpleGraph s) :=
    ⟨Equiv.refl s, by intro x y; simp⟩
  rw [h, Iso.card_edgeFinset_eq hiso, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma isClique_edgeSampleGraph_iff_subset {n : ℕ} {A : Finset (Sym2 (Fin n))}
    {s : Finset (Fin n)} :
    (edgeSampleGraph A).IsClique (s : Set (Fin n)) ↔
      (⊤ : SimpleGraph (Fin n)).edgeFinset ∩ s.sym2 ⊆ A := by
  rw [isClique_iff]; constructor
  · intro hcl e he; induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, top_adj, Finset.mem_sym2_iff] at he
    exact (edgeSampleGraph_adj.mp (hcl (he.2 u (Sym2.mem_mk_left u v))
      (he.2 v (Sym2.mem_mk_right u v)) he.1)).1
  · intro hsub u hu v hv huv
    refine edgeSampleGraph_adj.mpr ⟨hsub ?_, huv⟩
    rw [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, top_adj, Finset.mem_sym2_iff]
    exact ⟨huv, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩

private lemma sum_bernoulliWeight_triangleCount_eq (n : ℕ) (p : ℝ) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        (#((edgeSampleGraph A).cliqueFinset 3) : ℝ) =
      (n.choose 3 : ℝ) * p ^ 3 := by
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  set P := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hcard : ∀ A : Finset (Sym2 (Fin n)),
      (#((edgeSampleGraph A).cliqueFinset 3) : ℝ) =
        ∑ s ∈ P, if E ∩ s.sym2 ⊆ A then (1 : ℝ) else 0 := by
    intro A
    have hfilt : (edgeSampleGraph A).cliqueFinset 3 = P.filter fun s ↦ E ∩ s.sym2 ⊆ A := by
      ext s; simp only [P, E, mem_cliqueFinset_iff, isNClique_iff, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and,
        isClique_edgeSampleGraph_iff_subset, and_comm]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
  have hs_eq : ∀ s ∈ P,
      ∑ A ∈ E.powerset,
        Finset.bernoulliWeight p E A * (if E ∩ s.sym2 ⊆ A then (1 : ℝ) else 0) = p ^ 3 := by
    intro s hs
    have hterm : ∀ A ∈ E.powerset,
        Finset.bernoulliWeight p E A * (if E ∩ s.sym2 ⊆ A then (1 : ℝ) else 0) =
          if E ∩ s.sym2 ⊆ A then Finset.bernoulliWeight p E A else 0 :=
      fun _ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p Finset.inter_subset_left,
      card_top_edgeFinset_inter_sym2, (Finset.mem_powersetCard.mp hs).2]
    norm_num [Nat.choose]
  rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma exp_neg_four_lt_quarter : Real.exp (-4 : ℝ) < 1 / 4 := by
  rw [Real.exp_neg]
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 5) (by linarith [Real.add_one_le_exp (4 : ℝ)])]

private lemma bad_edgeCount_lt_quarter {δ : ℝ} {k : ℕ}
    (hδ₀ : 0 < δ) (hk_ge2 : (2 : ℝ) ≤ (k : ℝ))
    (hδ2k : 2 ≤ (1 / 2 : ℝ) * δ ^ 2 * (k : ℝ)) (hδk : 1 ≤ δ * (k : ℝ)) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset.powerset with
        (#A : ℝ) ≤ (1 / 2 - 2 * δ) * (k : ℝ) ^ 4,
      Finset.bernoulliWeight (1 / (k : ℝ) ^ 2) (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset A <
        1 / 4 := by
  set n : ℕ := k ^ 3; set E := (⊤ : SimpleGraph (Fin n)).edgeFinset; set p : ℝ := 1 / (k : ℝ) ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := (div_le_one (pow_pos hk_pos 2)).mpr (by nlinarith)
  have hEq : ∑ A ∈ E.powerset with (#A : ℝ) ≤ (1 / 2 - 2 * δ) * (k : ℝ) ^ 4,
        Finset.bernoulliWeight p E A =
      ∑ A ∈ E.powerset with (#(A ∩ E) : ℝ) ≤ (1 / 2 - 2 * δ) * (k : ℝ) ^ 4,
        Finset.bernoulliWeight p E A := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hAE, hle⟩ ↦ ⟨hAE, by rwa [Finset.inter_eq_left.mpr hAE]⟩,
      fun ⟨hAE, hle⟩ ↦ ⟨hAE, by rwa [Finset.inter_eq_left.mpr hAE] at hle⟩⟩
  rw [hEq]
  have hμ : (#E : ℝ) * p = (1 / 2 : ℝ) * (k : ℝ) ^ 4 - (1 / 2 : ℝ) * (k : ℝ) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
    push_cast [n]; dsimp only [p]; field_simp [hk_pos.ne']
  have hk3_ge8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 :=
    (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hk_ge2 3)
  have hexp : -δ * ((#E : ℝ) * p - (1 / 2 - 2 * δ) * (k : ℝ) ^ 4) +
      (#E : ℝ) * p * δ ^ 2 ≤ -4 := by
    rw [hμ]
    have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h1 : (k : ℝ) ^ 3 ≤ δ * (k : ℝ) ^ 4 := by
      convert mul_le_mul_of_nonneg_right hδk (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3) using 1 <;>
        ring
    have h2 : 2 * (k : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4 := by
      convert mul_le_mul_of_nonneg_right hδ2k (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3) using 1; ring
    nlinarith
  exact (Finset.sum_bernoulliWeight_filter_le_le_exp hp₀ hp₁ hδ₀.le Subset.rfl _).trans_lt
    ((Real.exp_le_exp.mpr hexp).trans_lt exp_neg_four_lt_quarter)

private lemma bad_triangleCount_le_sixth {k : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hp₁ : 1 / (k : ℝ) ^ 2 ≤ 1) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset.powerset with
        (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ),
      Finset.bernoulliWeight (1 / (k : ℝ) ^ 2) (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset A ≤
        1 / 6 := by
  set n : ℕ := k ^ 3; set E := (⊤ : SimpleGraph (Fin n)).edgeFinset; set p : ℝ := 1 / (k : ℝ) ^ 2
  have hp₀ : 0 ≤ p := by positivity
  have hmarkov : (k : ℝ) ^ 3 *
      ∑ A ∈ E.powerset with (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ),
        Finset.bernoulliWeight p E A ≤ (k : ℝ) ^ 3 / 6 := calc
    _ = ∑ A ∈ E.powerset with (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ),
          Finset.bernoulliWeight p E A * (k : ℝ) ^ 3 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ A ∈ E.powerset with (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ),
          Finset.bernoulliWeight p E A * (#((edgeSampleGraph A).cliqueFinset 3) : ℝ) :=
        Finset.sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hA).2
          (Finset.bernoulliWeight_nonneg hp₀ hp₁ E A)
    _ ≤ ∑ A ∈ E.powerset,
          Finset.bernoulliWeight p E A * (#((edgeSampleGraph A).cliqueFinset 3) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
          mul_nonneg (Finset.bernoulliWeight_nonneg hp₀ hp₁ E A) (Nat.cast_nonneg _)
    _ = (n.choose 3 : ℝ) * p ^ 3 := sum_bernoulliWeight_triangleCount_eq n p
    _ ≤ ((n : ℝ) ^ 3 / 6) * p ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp₀ 3)
        have hnat : 6 * n.choose 3 ≤ n ^ 3 := by
          have hfac : 6 * n.choose 3 = n.descFactorial 3 := by
            simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
          exact hfac ▸ Nat.descFactorial_le_pow n 3
        linarith [show (6 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hnat]
    _ = (k : ℝ) ^ 3 / 6 := by push_cast [n]; dsimp only [p]; field_simp [hk_pos.ne']
  nlinarith [pow_pos hk_pos 3]

private lemma bad_cuts_lt_quarter {δ : ℝ} {k : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 12) (hk_ge2 : (2 : ℝ) ≤ (k : ℝ))
    (hδ2k : 2 ≤ (1 / 2 : ℝ) * δ ^ 2 * (k : ℝ)) :
    ∑ X : Finset (Fin (k ^ 3)),
      ∑ A ∈ (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset.powerset with
          (1 / 4 + δ) * (k : ℝ) ^ 4 ≤ (#(A ∩ cutEdgeFinset (k ^ 3) X) : ℝ),
        Finset.bernoulliWeight (1 / (k : ℝ) ^ 2) (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset A <
          1 / 4 := by
  set n : ℕ := k ^ 3; set E := (⊤ : SimpleGraph (Fin n)).edgeFinset; set p : ℝ := 1 / (k : ℝ) ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := (div_le_one (pow_pos hk_pos 2)).mpr (by nlinarith)
  have h_each : ∀ X : Finset (Fin n),
      ∑ A ∈ E.powerset with (1 / 4 + δ) * (k : ℝ) ^ 4 ≤ (#(A ∩ cutEdgeFinset n X) : ℝ),
        Finset.bernoulliWeight p E A ≤
      Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4) := by
    intro X
    have hSX_p : (#(cutEdgeFinset n X) : ℝ) * p ≤ (1 / 4 : ℝ) * (k : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right (card_cutEdgeFinset_le n X) hp₀
      have hrhs : ((n : ℝ) ^ 2 / 4) * p = (1 / 4 : ℝ) * (k : ℝ) ^ 4 := by
        push_cast [n]; dsimp only [p]; field_simp [hk_pos.ne']
      linarith
    have hSX_sub : cutEdgeFinset n X ⊆ E := edgeFinset_mono between_le
    exact (Finset.sum_bernoulliWeight_filter_ge_le_exp hp₀ hp₁ hδ₀.le (by linarith)
      hSX_sub _).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ]))
  have h2_le_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := calc
    _ ≤ (Real.exp 1) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hk3_ge8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 :=
    (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hk_ge2 3)
  have hexp_le : (n : ℝ) + -(1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4 ≤ -4 := by
    have hstep' : 2 * (k : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4 := by
      convert mul_le_mul_of_nonneg_right hδ2k (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3) using 1; ring
    have hn_cast : (n : ℝ) = (k : ℝ) ^ 3 := by push_cast [n]; rfl
    linarith
  calc
    _ ≤ ∑ _X : Finset (Fin n), Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4) :=
        Finset.sum_le_sum fun X _ ↦ h_each X
    _ = (2 : ℝ) ^ n * Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) + -(1 / 2 : ℝ) * δ ^ 2 * (k : ℝ) ^ 4) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr hexp_le
    _ < 1 / 4 := exp_neg_four_lt_quarter

private lemma exists_good_edgeSampleGraph {δ : ℝ} {k : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 12) (hk : 4 / δ ^ 2 ≤ (k : ℝ)) :
    ∃ A ∈ (⊤ : SimpleGraph (Fin (k ^ 3))).edgeFinset.powerset,
      (1 / 2 - 2 * δ) * (k : ℝ) ^ 4 < (#A : ℝ) ∧
        (#((edgeSampleGraph A).cliqueFinset 3) : ℝ) < (k : ℝ) ^ 3 ∧
        ∀ X : Finset (Fin (k ^ 3)),
          (#(A ∩ cutEdgeFinset (k ^ 3) X) : ℝ) < (1 / 4 + δ) * (k : ℝ) ^ 4 := by
  set n : ℕ := k ^ 3; set E := (⊤ : SimpleGraph (Fin n)).edgeFinset; set p : ℝ := 1 / (k : ℝ) ^ 2
  have hmul : 4 ≤ (k : ℝ) * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ₀)).mp hk
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : δ ^ 2 ≤ 1 / 144 := by nlinarith
    have : (576 : ℝ) ≤ (k : ℝ) := by nlinarith
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := (div_le_one (pow_pos hk_pos 2)).mpr (by nlinarith)
  have hB1 := bad_edgeCount_lt_quarter hδ₀ hk_ge2 (by linarith) (by nlinarith)
  have hB2 := bad_triangleCount_le_sixth hk_pos hp₁
  have hB3 := bad_cuts_lt_quarter hδ₀ hδ₁ hk_ge2 (by linarith)
  let φ : Finset (Sym2 (Fin n)) → ℝ := fun A ↦
    (if (#A : ℝ) ≤ (1 / 2 - 2 * δ) * (k : ℝ) ^ 4 then (1 : ℝ) else 0) +
    (if (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ) then (1 : ℝ) else 0) +
    ∑ X : Finset (Fin n),
      if (1 / 4 + δ) * (k : ℝ) ^ 4 ≤ (#(A ∩ cutEdgeFinset n X) : ℝ) then (1 : ℝ) else 0
  have hsum_ind : ∀ (P : Finset (Sym2 (Fin n)) → Prop) [DecidablePred P],
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (if P A then (1 : ℝ) else 0) =
        ∑ A ∈ E.powerset with P A, Finset.bernoulliWeight p E A := fun P _ ↦ by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hsum_φ : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A < 1 := by
    have hsplit : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A =
        (∑ A ∈ E.powerset with (#A : ℝ) ≤ (1 / 2 - 2 * δ) * (k : ℝ) ^ 4,
            Finset.bernoulliWeight p E A) +
        (∑ A ∈ E.powerset with (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ),
            Finset.bernoulliWeight p E A) +
        ∑ X : Finset (Fin n),
          ∑ A ∈ E.powerset with (1 / 4 + δ) * (k : ℝ) ^ 4 ≤ (#(A ∩ cutEdgeFinset n X) : ℝ),
            Finset.bernoulliWeight p E A := by
      simp_rw [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, hsum_ind]
      congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun X _ ↦ hsum_ind _
    rw [hsplit]; linarith
  obtain ⟨A, hA_mem, hφA⟩ :=
    Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ E hsum_φ
  have h1_nn : 0 ≤ if (#A : ℝ) ≤ (1 / 2 - 2 * δ) * (k : ℝ) ^ 4 then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  have h2_nn : 0 ≤ if (k : ℝ) ^ 3 ≤ (#((edgeSampleGraph A).cliqueFinset 3) : ℝ)
      then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  have h3_nn : 0 ≤ ∑ X : Finset (Fin n),
      if (1 / 4 + δ) * (k : ℝ) ^ 4 ≤ (#(A ∩ cutEdgeFinset n X) : ℝ) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  refine ⟨A, hA_mem, ?_, ?_, fun X ↦ ?_⟩
  · by_contra hle; push Not at hle
    dsimp only [φ] at hφA; simp only [hle, ↓reduceIte] at hφA; linarith
  · by_contra hle; push Not at hle
    dsimp only [φ] at hφA; simp only [hle, ↓reduceIte] at hφA; linarith
  · by_contra hle; push Not at hle
    have hmem := Finset.single_le_sum
      (f := fun Y : Finset (Fin n) ↦
        if (1 / 4 + δ) * (k : ℝ) ^ 4 ≤ (#(A ∩ cutEdgeFinset n Y) : ℝ) then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ X)
    simp only [hle, ↓reduceIte] at hmem; dsimp only [φ] at hφA; linarith

/-- **Triangle-free graphs with arbitrarily small relative Max-Cut excess**: for every `ε > 0`,
there exists a finite triangle-free simple graph `G` with strictly positive edge count satisfying
`(G.maxCutSize : ℝ) < (1 / 2 + ε) * (G.edgeFinset.card : ℝ)`. -/
theorem exists_triangleFree_maxCutSize_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ 0 < G.edgeFinset.card ∧
        (G.maxCutSize : ℝ) < (1 / 2 + ε) * (G.edgeFinset.card : ℝ) := by
  let δ : ℝ := min (ε / 12) (1 / 12)
  have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ 1 / 12 := min_le_right _ _
  have h12δ : 12 * δ ≤ ε := by linarith [min_le_left (ε / 12) (1 / 12)]
  let k : ℕ := ⌈4 / δ ^ 2⌉₊
  have hk : 4 / δ ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hδk : 1 ≤ δ * (k : ℝ) := by
    have : 4 ≤ (k : ℝ) * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ₀)).mp hk; nlinarith
  set n : ℕ := k ^ 3; set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  obtain ⟨A, hA_mem, hA_edges, hA_tri, hA_cuts⟩ := exists_good_edgeSampleGraph hδ₀ hδ₁ hk
  have hA_sub : A ⊆ E := Finset.mem_powerset.mp hA_mem
  set T := (edgeSampleGraph A).cliqueFinset 3
  have hT_props : ∀ t ∈ T, E ∩ t.sym2 ⊆ A ∧ (E ∩ t.sym2).Nonempty := by
    intro t ht; have hcl := mem_cliqueFinset_iff.mp ht
    refine ⟨isClique_edgeSampleGraph_iff_subset.mp hcl.1, Finset.card_pos.mp ?_⟩
    rw [card_top_edgeFinset_inter_sym2, hcl.2]; decide
  let D : Finset (Sym2 (Fin n)) := T.attach.image fun t ↦ (hT_props t.1 t.2).2.choose
  have hD_sub : D ⊆ A := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨⟨t, ht⟩, -, rfl⟩
    exact (hT_props t ht).1 (hT_props t ht).2.choose_spec
  have hD_card : #D ≤ #T := Finset.card_image_le.trans (by rw [Finset.card_attach])
  let G : SimpleGraph (Fin n) := edgeSampleGraph (A \ D)
  have hG_le : G ≤ edgeSampleGraph A := fun _ _ huv ↦
    edgeSampleGraph_adj.mpr ⟨Finset.sdiff_subset (edgeSampleGraph_adj.mp huv).1,
      (edgeSampleGraph_adj.mp huv).2⟩
  have hG_cf : G.CliqueFree 3 := by
    intro t ht; have ht_T : t ∈ T := mem_cliqueFinset_iff.mpr (ht.mono hG_le)
    have he_D : (hT_props t ht_T).2.choose ∈ D :=
      Finset.mem_image.mpr ⟨⟨t, ht_T⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp
      (isClique_edgeSampleGraph_iff_subset.mp ht.1 (hT_props t ht_T).2.choose_spec)).2 he_D
  have hG_edges : G.edgeFinset = A \ D :=
    edgeFinset_edgeSampleGraph_of_subset_top (Finset.sdiff_subset.trans hA_sub)
  have hG_card_gt : (1 / 2 - 3 * δ) * (k : ℝ) ^ 4 < (G.edgeFinset.card : ℝ) := by
    rw [hG_edges, Finset.card_sdiff_of_subset hD_sub, Nat.cast_sub (Finset.card_le_card hD_sub)]
    have hD_real : (#D : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hD_card
    have hk3_le : (k : ℝ) ^ 3 ≤ δ * (k : ℝ) ^ 4 := by
      convert mul_le_mul_of_nonneg_right hδk (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3) using 1 <;>
        ring
    linarith
  have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := pow_pos hk_pos 4
  have hG_pos : 0 < G.edgeFinset.card := by
    exact_mod_cast (show (0 : ℝ) < (G.edgeFinset.card : ℝ) by nlinarith)
  have hG_cut_lt : (G.maxCutSize : ℝ) < (1 / 4 + δ) * (k : ℝ) ^ 4 := by
    obtain ⟨X, Y, hXY⟩ := (edgeSampleGraph A).exists_isMaxCut
    have hmax_eq : (edgeSampleGraph A).maxCutSize = (edgeSampleGraph A).cutEdgeCount X Xᶜ := by
      rw [hXY.1.compl_eq]
      exact (((edgeSampleGraph A).isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY).2.symm
    have hcast_le : (G.maxCutSize : ℝ) ≤ (#(A ∩ cutEdgeFinset n X) : ℝ) := by
      rw [← cutEdgeCount_edgeSampleGraph_eq_card_inter, ← hmax_eq]
      exact_mod_cast maxCutSize_mono hG_le
    exact hcast_le.trans_lt (hA_cuts X)
  have hfinal : (G.maxCutSize : ℝ) < (1 / 2 + ε) * (G.edgeFinset.card : ℝ) := by
    have hcoef : 1 / 4 + δ ≤ (1 / 2 + ε) * (1 / 2 - 3 * δ) := by nlinarith
    have hratio : (1 / 4 + δ) * (k : ℝ) ^ 4 ≤
        (1 / 2 + ε) * ((1 / 2 - 3 * δ) * (k : ℝ) ^ 4) := by nlinarith
    linarith [mul_lt_mul_of_pos_left hG_card_gt (by linarith : (0 : ℝ) < 1 / 2 + ε)]
  exact ⟨n, G, inferInstance, hG_cf, hG_pos, hfinal⟩

/-- **Connected triangle-free graphs with arbitrarily small relative Max-Cut excess**: for every
`ε > 0`, there exists a finite connected triangle-free simple graph `G` on `Fin n` with strictly
positive edge count satisfying `(G.maxCutSize : ℝ) < (1 / 2 + ε) * (G.edgeFinset.card : ℝ)`. -/
theorem exists_triangleFree_connected_maxCutSize_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.CliqueFree 3 ∧ 0 < G.edgeFinset.card ∧
        (G.maxCutSize : ℝ) < (1 / 2 + ε) * (G.edgeFinset.card : ℝ) := by
  obtain ⟨n₀, G₀, hdec₀, hcf₀, -, hcut₀⟩ := exists_triangleFree_maxCutSize_lt hε
  obtain ⟨c, hc_pos, hc_cut⟩ := exists_connectedComponent_maxCutSize_lt G₀ hcut₀
  let m : ℕ := Fintype.card c.supp
  let e : c.supp ≃ Fin m := Fintype.equivFin c.supp
  let G : SimpleGraph (Fin m) := (G₀.induce c.supp).comap e.symm
  let hdec : DecidableRel G.Adj := fun u v ↦ hdec₀ (e.symm u).val (e.symm v).val
  let φ : G ≃g G₀.induce c.supp := Iso.comap e.symm (G₀.induce c.supp)
  refine ⟨m, G, hdec, φ.connected_iff.mpr c.maximal_connected_induce_supp.prop, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨a, b, d, hab, had, hbd, -⟩ := is3Clique_iff.mp ht
    exact hcf₀ {(e.symm a).val, (e.symm b).val, (e.symm d).val}
      (is3Clique_iff.mpr ⟨(e.symm a).val, (e.symm b).val, (e.symm d).val, hab, had, hbd, rfl⟩)
  · rwa [φ.card_edgeFinset_eq]
  · rwa [φ.maxCutSize_eq, φ.card_edgeFinset_eq]

end TriangleFreeMaxCutConstruction

/-! ### 4. Concrete Connected Triangle-Free Witness -/

section ConcreteWitness

/-- Concrete connected triangle-free witness on `Fin 5`: `SimpleGraph.cycleGraph 5` is connected,
triangle-free, has `5` edges, and satisfies `maxCutSize = 4 < (1 / 2 + 1 / 3) * 5`. -/
theorem cycleGraph_five_connected_triangleFree_maxCutSize :
    Nontrivial (Fin 5) ∧ (cycleGraph 5).Connected ∧ (cycleGraph 5).CliqueFree 3 ∧
      (cycleGraph 5).edgeFinset.card = 5 ∧ (cycleGraph 5).maxCutSize = 4 ∧
      ((cycleGraph 5).maxCutSize : ℝ) <
        (1 / 2 + 1 / 3) * ((cycleGraph 5).edgeFinset.card : ℝ) := by
  have hconn : (cycleGraph 5).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 5, (cycleGraph 5).Reachable 0 x := by
      have h01 : (cycleGraph 5).Adj 0 1 := by decide
      have h12 : (cycleGraph 5).Adj 1 2 := by decide
      have h23 : (cycleGraph 5).Adj 2 3 := by decide
      have h04 : (cycleGraph 5).Adj 0 4 := by decide
      intro x; fin_cases x
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · exact h04.reachable
    exact (h0 u).symm.trans (h0 v)
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    intro s hs; obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    revert a b c hab hac hbc; decide
  have hedge : (cycleGraph 5).edgeFinset.card = 5 := by decide
  have hcut : (cycleGraph 5).maxCutSize = 4 := by
    have hle : (cycleGraph 5).bipartiteDist ≤ 1 :=
      ((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 1).mp isCloseToBipartite_witness_pos
    have hgt : ¬ (cycleGraph 5).bipartiteDist ≤ 0 := fun h0 ↦
      isCloseToBipartite_witness_neg
        (((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 0).mpr h0)
    have hadd := (cycleGraph 5).bipartiteDist_add_maxCutSize; omega
  refine ⟨inferInstance, hconn, hcf, hedge, hcut, ?_⟩
  rw [hcut, hedge]; norm_num

end ConcreteWitness

end SimpleGraph

end
