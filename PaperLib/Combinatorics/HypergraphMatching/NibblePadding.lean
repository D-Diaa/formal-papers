/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Card

import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteNibbleTail

/-!
# Single-Round Nibble Selection and Symmetrized `k`-Partite Degree-Padding Gadgets

Provides two reusable local building blocks for semi-random hypergraph matching arguments under
standard Lean axioms:
1. `exists_nibble_deficit_step`: combines `SimpleGraph.nibble_deg_tail` with finite Bernoulli
   product first-moment bounds on vertex survival and edge collisions to extract a deterministic
   single-round nibble matching `ℳ`, surviving set `X'`, and low-degree deficit set `Def`.
2. `GadgetVert`, `GadgetIdx`, `gadgetEdge`, `gadgetWeight`, `gadget_basic_and_degrees`,
   `gadget_codegree_le`: symmetrized `k`-partite degree-padding hypergraph gadget restoring any
   deficit vertex with residual weight `1 - Δ ∈ [0, 1]` to exact weighted degree `1` while keeping
   all dummy degrees equal to `1` and all edge weights and pair codegrees bounded by `2 / M_pad`.

## Main definitions

* `PaperLib.Combinatorics.HypergraphMatching.GadgetVert`,
  `PaperLib.Combinatorics.HypergraphMatching.GadgetIdx`: vertex and edge-index types of the
  symmetrized `k`-partite padding gadget.
* `PaperLib.Combinatorics.HypergraphMatching.gadgetEdge`,
  `PaperLib.Combinatorics.HypergraphMatching.gadgetWeight`: hyperedges and edge weights of the
  padding gadget.

## Main results

* `PaperLib.Combinatorics.HypergraphMatching.exists_nibble_deficit_step`: single-round weighted
  Rödl nibble selection step with bounded surviving degree deficit.
* `PaperLib.Combinatorics.HypergraphMatching.gadget_basic_and_degrees`,
  `PaperLib.Combinatorics.HypergraphMatching.gadget_codegree_le`: uniformity, weight bounds,
  exact weighted degrees, and pair codegree bounds for the padding gadget.
* `PaperLib.Combinatorics.HypergraphMatching.gadgetWeight_inl`,
  `PaperLib.Combinatorics.HypergraphMatching.gadgetWeight_inr`: explicit weight formulas on bridge
  and transversal gadget hyperedges.

## References

* P. Frankl and V. Rödl, *Near perfect coverings in graphs and hypergraphs*, European J. Combin.
  **6** (1985), 317–326, `doi:10.1016/s0195-6698(85)80045-7`.
* N. Pippenger and J. Spencer, *Asymptotic behavior of the chromatic index for hypergraphs*,
  J. Combin. Theory Ser. A **51** (1989), 24–42, `doi:10.1016/0097-3165(89)90074-5`.
* V. Rödl and L. Thoma, *Asymptotic packing and the random greedy algorithm*, Random Structures &
  Algorithms **8** (1996), 161–177,
  `doi:10.1002/(sici)1098-2418(199605)8:3<161::aid-rsa1>3.0.co;2-w`.
-/

public section

namespace PaperLib.Combinatorics.HypergraphMatching

open Finset

/-! ### Section 1: Finite Bernoulli Product First-Moment Helpers -/

section FirstMomentHelpers

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {t : ι → Finset β} {f : β → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s := t a) (t := s.biUnion t) (f := f)
      (fun x hx ↦ hf x (by rwa [Finset.biUnion_insert]))
    have h2 := ih fun x hx ↦
      hf x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx)
    linarith

private lemma sum_prodDistWeight_all_false {M : ℕ} (q : Fin M → ℝ) (A : Finset (Fin M)) :
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    ∑ ω : Fin M → Bool, prodDistWeight bw ω * (if ∀ e ∈ A, ω e = false then (1 : ℝ) else 0) =
      ∏ e ∈ A, (1 - q e) := by
  intro bw
  let g (e : Fin M) (b : Bool) : ℝ :=
    if e ∈ A then (if b = false then 1 - q e else 0) else bw e b
  have hterm : ∀ ω : Fin M → Bool,
      prodDistWeight bw ω * (if ∀ e ∈ A, ω e = false then (1 : ℝ) else 0) =
        ∏ e : Fin M, g e (ω e) := fun ω ↦ by
    split_ifs with hall
    · rw [mul_one, prodDistWeight_def]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      dsimp only [g, bw]
      split_ifs with heA hbf
      · simp [bernoulliBoolWeight_def, hbf]
      · exact (hbf (hall e heA)).elim
      · rfl
    · rw [mul_zero]
      by_contra hne_prod
      refine hall fun e₀ he₀A ↦ ?_
      by_contra hne
      exact hne_prod (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [g, he₀A, hne])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hval : ∀ e : Fin M, ∑ b : Bool, g e b = if e ∈ A then 1 - q e else 1 := fun e ↦ by
    by_cases heA : e ∈ A
    · simp [g, heA]
    · have h1 : (∑ b : Bool, g e b) = ∑ b : Bool, bernoulliBoolWeight (q e) b :=
        Finset.sum_congr rfl fun b _ ↦ by simp [g, heA, bw]
      rw [h1, sum_bernoulliBoolWeight]; simp [heA]
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1; ext e; simp

private lemma prod_one_sub_le_exp_neg_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp1 : ∀ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, (1 - p i) ≤ Real.exp (-∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, Real.exp_add]
    have hexp : 1 - p a ≤ Real.exp (-p a) := by linarith [Real.add_one_le_exp (-p a)]
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - p i) :=
      Finset.prod_nonneg fun i hi ↦ by linarith [hp1 i (Finset.mem_insert_of_mem hi)]
    exact mul_le_mul hexp (ih fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi))
      hprod_nn (Real.exp_pos _).le

private lemma sum_prodDistWeight_both_true {M : ℕ} (q : Fin M → ℝ) {e₁ e₂ : Fin M}
    (hne : e₁ ≠ e₂) :
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Bool ↦ ω e₁ = true ∧ ω e₂ = true),
        prodDistWeight bw ω = q e₁ * q e₂ := by
  intro bw
  let g (e : Fin M) (b : Bool) : ℝ :=
    if e = e₁ ∨ e = e₂ then (if b = true then q e else 0) else bw e b
  have hterm : ∀ ω : Fin M → Bool,
      (if ω e₁ = true ∧ ω e₂ = true then prodDistWeight bw ω else 0) =
        ∏ e : Fin M, g e (ω e) := fun ω ↦ by
    split_ifs with h12
    · rw [prodDistWeight_def]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      dsimp only [g, bw]
      rcases eq_or_ne e e₁ with rfl | h1
      · simp [bernoulliBoolWeight_def, h12.1]
      · rcases eq_or_ne e e₂ with rfl | h2
        · simp [bernoulliBoolWeight_def, h12.2]
        · simp [h1, h2]
    · by_cases h1 : ω e₁ = true
      · have h2 : ω e₂ ≠ true := fun h ↦ h12 ⟨h1, h⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ e₂) (by simp [g, h2])).symm
      · exact (Finset.prod_eq_zero (Finset.mem_univ e₁) (by simp [g, h1])).symm
  have hrew : ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Bool ↦ ω e₁ = true ∧ ω e₂ = true),
      prodDistWeight bw ω =
      ∑ ω : Fin M → Bool, (if ω e₁ = true ∧ ω e₂ = true then prodDistWeight bw ω else 0) := by
    rw [Finset.sum_filter]
  rw [hrew]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hval : ∀ e : Fin M, ∑ b : Bool, g e b = if e = e₁ ∨ e = e₂ then q e else 1 := fun e ↦ by
    by_cases he : e = e₁ ∨ e = e₂
    · simp [g, he]
    · have h1 : (∑ b : Bool, g e b) = ∑ b : Bool, bernoulliBoolWeight (q e) b :=
        Finset.sum_congr rfl fun b _ ↦ by simp [g, he, bw]
      rw [h1, sum_bernoulliBoolWeight]; simp [he]
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hpair : Finset.univ.filter (fun e : Fin M ↦ e = e₁ ∨ e = e₂) = {e₁, e₂} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hpair, Finset.prod_pair hne]

private lemma sum_prodDistWeight_waste_le {α : Type*} [DecidableEq α] {k M : ℕ}
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hq1 : ∀ e, δ * w e ≤ 1)
    (hdeg_le : ∀ y ∈ X, ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e), w e ≤ 2)
    (x : α) (hx : x ∈ X) :
    let q : Fin M → ℝ := fun e ↦ δ * w e
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    let waste (ω : Fin M → Bool) : Prop :=
      ∃ e : Fin M, ω e = true ∧ x ∈ inc e ∧
        ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
    ∑ ω ∈ Finset.univ.filter waste, prodDistWeight bw ω ≤ 4 * (k : ℝ) * δ ^ 2 := by
  intro q bw waste
  have hbw_nn : ∀ ω, 0 ≤ prodDistWeight bw ω := fun ω ↦
    prodDistWeight_nonneg
      (fun e b ↦ bernoulliBoolWeight_nonneg (mul_nonneg hδ0 (hw0 e)) (hq1 e) b) ω
  let Ex : Finset (Fin M) := Finset.univ.filter (fun e ↦ x ∈ inc e)
  let Pairs : Finset (Fin M × Fin M) :=
    Ex.biUnion fun e ↦
      (Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (inc e) (inc f))).map
        ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hcov : Finset.univ.filter waste ⊆
      Pairs.biUnion (fun p ↦ Finset.univ.filter (fun ω ↦ ω p.1 = true ∧ ω p.2 = true)) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨e, hωe, hxe, f, hfe, hωf, hnd⟩
    refine Finset.mem_biUnion.mpr ⟨(e, f), ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωe, hωf⟩⟩
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfe, hnd⟩, rfl⟩
  have hle1 : ∑ ω ∈ Finset.univ.filter waste, prodDistWeight bw ω ≤
      ∑ p ∈ Pairs, ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω p.1 = true ∧ ω p.2 = true),
        prodDistWeight bw ω :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ ↦ hbw_nn ω).trans
      (sum_biUnion_le_of_nonneg fun ω _ ↦ hbw_nn ω)
  have hp_eval : ∀ p ∈ Pairs,
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω p.1 = true ∧ ω p.2 = true), prodDistWeight bw ω =
        q p.1 * q p.2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, _, hpm⟩
    rcases Finset.mem_map.mp hpm with ⟨f, hf, rfl⟩
    exact sum_prodDistWeight_both_true q (Finset.mem_filter.mp hf).2.1.symm
  rw [Finset.sum_congr rfl hp_eval] at hle1
  have hinner : ∀ e ∈ Ex,
      ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (inc e) (inc f)), w f ≤
        2 * (k : ℝ) := by
    intro e _
    have hsub : Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (inc e) (inc f)) ⊆
        (inc e).biUnion (fun y ↦ Finset.univ.filter (fun f ↦ y ∈ inc f)) := fun f hf ↦ by
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2.2 with ⟨y, hye, hyf⟩
      exact Finset.mem_biUnion.mpr ⟨y, hye, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyf⟩⟩
    calc ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (inc e) (inc f)), w f
        ≤ ∑ f ∈ (inc e).biUnion (fun y ↦ Finset.univ.filter (fun f ↦ y ∈ inc f)), w f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ hw0 f
      _ ≤ ∑ y ∈ inc e, ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f :=
          sum_biUnion_le_of_nonneg fun f _ ↦ hw0 f
      _ ≤ ∑ _ ∈ inc e, (2 : ℝ) := Finset.sum_le_sum fun y hy ↦ hdeg_le y (hinc_sub e hy)
      _ = 2 * (k : ℝ) := by rw [Finset.sum_const, hinc_card e, nsmul_eq_mul]; ring
  have hsum_pairs : ∑ p ∈ Pairs, q p.1 * q p.2 ≤ 4 * (k : ℝ) * δ ^ 2 := by
    rw [Finset.sum_biUnion]
    · calc ∑ e ∈ Ex, ∑ p ∈ (Finset.univ.filter
              (fun f ↦ f ≠ e ∧ ¬ Disjoint (inc e) (inc f))).map
                ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩, q p.1 * q p.2
          = ∑ e ∈ Ex, δ ^ 2 * w e *
              (∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (inc e) (inc f)), w f) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_map, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            change (δ * w e) * (δ * w f) = δ ^ 2 * w e * w f
            ring
        _ ≤ ∑ e ∈ Ex, δ ^ 2 * w e * (2 * (k : ℝ)) :=
            Finset.sum_le_sum fun e he ↦
              mul_le_mul_of_nonneg_left (hinner e he) (mul_nonneg (sq_nonneg δ) (hw0 e))
        _ = (2 * (k : ℝ) * δ ^ 2) * ∑ e ∈ Ex, w e := by
            have : ∀ e, δ ^ 2 * w e * (2 * (k : ℝ)) = (2 * (k : ℝ) * δ ^ 2) * w e :=
              fun _ ↦ by ring
            simp_rw [this, ← Finset.mul_sum]
        _ ≤ (2 * (k : ℝ) * δ ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (hdeg_le x hx) (by positivity)
        _ = 4 * (k : ℝ) * δ ^ 2 := by ring
    · intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
      rcases Finset.mem_map.mp hp1 with ⟨f₁, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨f₂, _, hp_eq⟩
      exact (Prod.mk.inj hp_eq).1.symm
  exact hle1.trans hsum_pairs

private lemma exists_le_of_sum_prodDistWeight {M : ℕ} {q : Fin M → ℝ}
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) (f : (Fin M → Bool) → ℝ) {B : ℝ}
    (hB : ∑ ω : Fin M → Bool, prodDistWeight (fun e ↦ bernoulliBoolWeight (q e)) ω * f ω ≤ B) :
    ∃ ω₀ : Fin M → Bool, f ω₀ ≤ B := by
  by_contra! hgt
  let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
  have hsum1 : ∑ ω : Fin M → Bool, prodDistWeight bw ω = 1 :=
    sum_prodDistWeight fun e ↦ sum_bernoulliBoolWeight (q e)
  have hnn : ∀ ω, 0 ≤ prodDistWeight bw ω := fun ω ↦
    prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
  obtain ⟨ω₁, _, hpos⟩ :
      ∃ ω₁ ∈ (Finset.univ : Finset (Fin M → Bool)), 0 < prodDistWeight bw ω₁ := by
    by_contra! hall0
    have : ∑ ω : Fin M → Bool, prodDistWeight bw ω = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ le_antisymm (hall0 ω hω) (hnn ω)
    linarith
  have hstrict : B * ∑ ω : Fin M → Bool, prodDistWeight bw ω <
      ∑ ω : Fin M → Bool, prodDistWeight bw ω * f ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun ω _ ↦ ?_) ⟨ω₁, Finset.mem_univ _, ?_⟩
    · rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hgt ω).le (hnn ω)
    · rw [mul_comm B]; exact mul_lt_mul_of_pos_left (hgt ω₁) hpos
  rw [hsum1, mul_one] at hstrict
  linarith

private lemma sum_swap_indicator {α : Type*} {M : ℕ} (bw : (Fin M → Bool) → ℝ)
    (S : Finset α) (P : (Fin M → Bool) → α → Prop) [∀ ω x, Decidable (P ω x)] :
    ∑ ω : Fin M → Bool, bw ω * ((S.filter (P ω)).card : ℝ) =
      ∑ x ∈ S, ∑ ω ∈ Finset.univ.filter (fun ω ↦ P ω x), bw ω := by
  have hcard : ∀ ω : Fin M → Bool,
      ((S.filter (P ω)).card : ℝ) = ∑ x ∈ S, if P ω x then (1 : ℝ) else 0 := fun ω ↦ by
    rw [Finset.sum_boole]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> ring

end FirstMomentHelpers

/-! ### Section 2: Single-Round Nibble and Deficit Extraction -/

section SingleRoundStep

private lemma exp_neg_seven_eighths_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 8) :
    Real.exp (-(7 / 8 : ℝ) * δ) ≤ 1 - (3 / 4 : ℝ) * δ := by
  have h1 : 1 + (7 / 8 : ℝ) * δ ≤ Real.exp ((7 / 8 : ℝ) * δ) := by
    linarith [Real.add_one_le_exp ((7 / 8 : ℝ) * δ)]
  have hprod : 1 ≤ (1 - (3 / 4 : ℝ) * δ) * Real.exp ((7 / 8 : ℝ) * δ) := by
    have hpoly : 1 ≤ (1 - (3 / 4 : ℝ) * δ) * (1 + (7 / 8 : ℝ) * δ) := by nlinarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hpos : 0 < Real.exp ((7 / 8 : ℝ) * δ) := Real.exp_pos _
  have hdiv : 1 / Real.exp ((7 / 8 : ℝ) * δ) ≤ 1 - (3 / 4 : ℝ) * δ :=
    (div_le_iff₀ hpos).mpr (by linarith)
  rw [show -(7 / 8 : ℝ) * δ = -((7 / 8 : ℝ) * δ) by ring, Real.exp_neg, ← one_div]
  exact hdiv

private lemma deficit_card_le_bad {α : Type*} [DecidableEq α] {k M : ℕ}
    (X : Finset α) (inc : Fin M → Finset α) (hinc_card : ∀ e, (inc e).card = k)
    (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    (hdeg_le : ∀ y ∈ X, ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e), w e ≤ 2)
    {S_scale ε' : ℝ} (hS0 : 0 ≤ S_scale) (hS2 : S_scale ≤ 2) (hε'0 : 0 < ε')
    (Surv Bad : Finset α) (hBadX : Bad ⊆ X)
    (hd_surv : ∀ z ∈ Surv \ Bad,
      1 - ε' ≤ S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ Surv ∧ z ∈ inc e), w e) :
    let X' := Surv \ Bad
    let deg' (z : α) : ℝ :=
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e
    let Def := X'.filter (fun z ↦ deg' z < 1 - 2 * ε')
    (Def.card : ℝ) ≤ (4 * (k : ℝ) / ε') * (Bad.card : ℝ) := by
  classical
  intro X' deg' Def
  let E_bad : Finset (Fin M) := Finset.univ.filter (fun e ↦ ∃ y ∈ Bad, y ∈ inc e)
  have hloss : ∀ z ∈ Def, ε' ≤ S_scale * ∑ e ∈ E_bad.filter (fun e ↦ z ∈ inc e), w e := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzX', hlt⟩
    have hge := hd_surv z hzX'
    have hsub : Finset.univ.filter (fun e ↦ inc e ⊆ Surv ∧ z ∈ inc e) ⊆
        Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e) ∪
          E_bad.filter (fun e ↦ z ∈ inc e) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨_, hsubS, hze⟩
      by_cases hsubX' : inc e ⊆ X'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubX', hze⟩)
      · obtain ⟨y, hye, hyX'⟩ := Finset.not_subset.mp hsubX'
        have hyB : y ∈ Bad := by
          by_contra hyB; exact hyX' (Finset.mem_sdiff.mpr ⟨hsubS hye, hyB⟩)
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyB, hye⟩, hze⟩)
    have hsum_split : ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ Surv ∧ z ∈ inc e), w e ≤
        ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e +
          ∑ e ∈ E_bad.filter (fun e ↦ z ∈ inc e), w e :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hw0 e).trans
        (sum_union_le_of_nonneg fun e _ ↦ hw0 e)
    have hmul := mul_le_mul_of_nonneg_left hsum_split hS0
    dsimp only [deg'] at hlt; linarith
  have hsum_def : ε' * (Def.card : ℝ) ≤ S_scale * ∑ e ∈ E_bad, (k : ℝ) * w e := by
    calc ε' * (Def.card : ℝ)
        = ∑ _ ∈ Def, ε' := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ Def, S_scale * ∑ e ∈ E_bad.filter (fun e ↦ z ∈ inc e), w e :=
          Finset.sum_le_sum hloss
      _ = S_scale * ∑ z ∈ Def, ∑ e ∈ E_bad, if z ∈ inc e then w e else 0 := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [Finset.sum_filter]
      _ = S_scale * ∑ e ∈ E_bad, ∑ z ∈ Def, if z ∈ inc e then w e else 0 := by
          rw [Finset.sum_comm]
      _ ≤ S_scale * ∑ e ∈ E_bad, (k : ℝ) * w e := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hS0
          rw [← Finset.sum_filter]
          have hcard_le : ((Def.filter (fun z ↦ z ∈ inc e)).card : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Finset.card_le_card (s := Def.filter (fun z ↦ z ∈ inc e))
              (t := inc e) fun z hz ↦ (Finset.mem_filter.mp hz).2).trans_eq (hinc_card e)
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_le (hw0 e)
  have hsum_bad : ∑ e ∈ E_bad, w e ≤ 2 * (Bad.card : ℝ) := by
    have hsub : E_bad ⊆ Bad.biUnion (fun y ↦ Finset.univ.filter (fun e ↦ y ∈ inc e)) :=
      fun e he ↦ by
        rcases (Finset.mem_filter.mp he).2 with ⟨y, hyB, hye⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hye⟩⟩
    calc ∑ e ∈ E_bad, w e
        ≤ ∑ e ∈ Bad.biUnion (fun y ↦ Finset.univ.filter (fun e ↦ y ∈ inc e)), w e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hw0 e
      _ ≤ ∑ y ∈ Bad, ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e), w e :=
          sum_biUnion_le_of_nonneg fun e _ ↦ hw0 e
      _ ≤ ∑ _ ∈ Bad, (2 : ℝ) := Finset.sum_le_sum fun y hy ↦ hdeg_le y (hBadX hy)
      _ = 2 * (Bad.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have htot : ε' * (Def.card : ℝ) ≤ 4 * (k : ℝ) * (Bad.card : ℝ) := by
    rw [← Finset.mul_sum] at hsum_def
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : S_scale * ((k : ℝ) * ∑ e ∈ E_bad, w e) ≤ 2 * ((k : ℝ) * (2 * (Bad.card : ℝ))) :=
      mul_le_mul hS2 (mul_le_mul_of_nonneg_left hsum_bad hk0)
        (mul_nonneg hk0 (Finset.sum_nonneg fun e _ ↦ hw0 e)) (by norm_num)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hε'0]; linarith

private lemma nibble_expected_pieces {α : Type*} [DecidableEq α]
    {k M : ℕ} (hk : 2 ≤ k) (X R : Finset α) (hRX : R ⊆ X)
    (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ γ : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 8)
    (hδ0 : 0 < δ) (hδk10 : 10 * (k : ℝ) * δ ≤ 1) (hδ_eighth : δ ≤ 1 / 8)
    (hγ0 : 0 < γ) (hγ_w : ∀ e, w e ≤ γ)
    (hγ_ε : (k : ℝ) ^ 2 * γ ≤ ε_d) (hγ_δ : 4 * δ * (k : ℝ) * γ ≤ ε_d)
    (hq1 : ∀ e, δ * w e ≤ 1)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (hcodeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ) :
    let q : Fin M → ℝ := fun e ↦ δ * w e
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    let surv (ω : Fin M → Bool) (y : α) : Prop := ∀ f : Fin M, y ∈ inc f → ω f = false
    let wasteV (ω : Fin M → Bool) (v : α) : Prop :=
      ∃ e : Fin M, ω e = true ∧ v ∈ inc e ∧
        ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
    let S_scale := Real.exp (((k - 1 : ℕ) : ℝ) * δ)
    let ε' := (1 + 10 * (k : ℝ) * δ) * ε_d
    let d_surv (ω : Fin M → Bool) (y : α) : ℝ :=
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e ∧ ∀ u ∈ (inc e).erase y, surv ω u), w e
    let Bad (ω : Fin M → Bool) : Finset α :=
      X.filter (fun y ↦ surv ω y ∧ ε' < |d_surv ω y - 1|)
    (∑ ω, prodDistWeight bw ω * ((R.filter (surv ω)).card : ℝ) ≤
      (1 - (3 / 4 : ℝ) * δ) * (R.card : ℝ)) ∧
    (∑ ω, prodDistWeight bw ω * ((R.filter (wasteV ω)).card : ℝ) ≤
      4 * (k : ℝ) * δ ^ 2 * (R.card : ℝ)) ∧
    (∑ ω, prodDistWeight bw ω * ((Bad ω).card : ℝ) ≤
      (X.card : ℝ) * (2 * Real.exp (-δ * ε_d ^ 2 / (20 * γ)))) := by
  classical
  intro q bw surv wasteV S_scale ε' d_surv Bad
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hbw_nn : ∀ ω, 0 ≤ prodDistWeight bw ω := fun ω ↦
    prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
  have hdeg2 : ∀ y ∈ X, ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e), w e ≤ 2 :=
    fun y hy ↦ (hdeg y hy).2.trans (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_swap_indicator]
    calc ∑ v ∈ R, ∑ ω ∈ Finset.univ.filter (fun ω ↦ surv ω v), prodDistWeight bw ω
        ≤ ∑ _ ∈ R, (1 - (3 / 4 : ℝ) * δ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvX : v ∈ X := hRX hv
          let Av := Finset.univ.filter (fun e : Fin M ↦ v ∈ inc e)
          have heq : ∑ ω ∈ Finset.univ.filter (fun ω ↦ surv ω v), prodDistWeight bw ω =
              ∏ e ∈ Av, (1 - q e) := by
            rw [← sum_prodDistWeight_all_false q Av, Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            have hiff : surv ω v ↔ ∀ e ∈ Av, ω e = false := by simp [surv, Av]
            dsimp only [bw]
            split_ifs with hs ha1 ha2
            · rw [mul_one]
            · exact (ha1 (hiff.mp hs)).elim
            · exact (hs (hiff.mpr ha2)).elim
            · rw [mul_zero]
          rw [heq]
          refine (prod_one_sub_le_exp_neg_sum Av fun e _ ↦ hq1 e).trans ?_
          refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_seven_eighths_le hδ0.le hδ_eighth)
          have hsum_q : ∑ e ∈ Av, q e = δ * ∑ e ∈ Av, w e := by
            dsimp only [q]; rw [← Finset.mul_sum]
          rw [hsum_q]
          have hge := (hdeg v hvX).1; nlinarith
      _ = (1 - (3 / 4 : ℝ) * δ) * (R.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [sum_swap_indicator]
    calc ∑ v ∈ R, ∑ ω ∈ Finset.univ.filter (fun ω ↦ wasteV ω v), prodDistWeight bw ω
        ≤ ∑ _ ∈ R, 4 * (k : ℝ) * δ ^ 2 := Finset.sum_le_sum fun v hv ↦
          sum_prodDistWeight_waste_le X inc hinc_sub hinc_card w hw0 hδ0.le hq1 hdeg2 v (hRX hv)
      _ = 4 * (k : ℝ) * δ ^ 2 * (R.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [sum_swap_indicator]
    calc ∑ y ∈ X, ∑ ω ∈ Finset.univ.filter (fun ω ↦ surv ω y ∧ ε' < |d_surv ω y - 1|),
            prodDistWeight bw ω
        ≤ ∑ _ ∈ X, 2 * Real.exp (-δ * ε_d ^ 2 / (20 * γ)) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hsub : Finset.univ.filter (fun ω ↦ surv ω y ∧ ε' < |d_surv ω y - 1|) ⊆
              Finset.univ.filter (fun ω ↦ ε' < |d_surv ω y - 1|) :=
            fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.2⟩
          have htail := SimpleGraph.nibble_deg_tail hk X inc hinc_sub hinc_card w hw0
            hεd0 (by linarith) hδ0 hδk10 hγ0 hγ_w hγ_ε hγ_δ hdeg hcodeg y hy
          have hexp_eq : -((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ) =
              -δ * ε_d ^ 2 / (20 * γ) := by
            have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hk_pos.ne'
            field_simp
          rw [hexp_eq] at htail
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hbw_nn ω).trans htail
      _ = (X.card : ℝ) * (2 * Real.exp (-δ * ε_d ^ 2 / (20 * γ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma nibble_uncov_card_le {α : Type*} [DecidableEq α]
    {k M : ℕ} (X R : Finset α) (hRX : R ⊆ X)
    (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    (hdeg2 : ∀ y ∈ X, ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e), w e ≤ 2)
    {ε_d ε' S_scale : ℝ} (hεd0 : 0 < ε_d) (hε'_ge : ε_d ≤ ε') (hS0 : 0 ≤ S_scale)
    (hS_le2 : S_scale ≤ 2) (ω : Fin M → Bool) :
    let surv (y : α) : Prop := ∀ f : Fin M, y ∈ inc f → ω f = false
    let wasteV (v : α) : Prop :=
      ∃ e : Fin M, ω e = true ∧ v ∈ inc e ∧
        ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
    let d_surv (y : α) : ℝ :=
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e ∧ ∀ u ∈ (inc e).erase y, surv u), w e
    let Bad := X.filter (fun y ↦ surv y ∧ ε' < |d_surv y - 1|)
    let X' := X.filter surv \ Bad
    let Deff := X'.filter (fun z ↦
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e < 1 - 2 * ε')
    let ℳf := Finset.univ.filter (fun e ↦ ω e = true ∧
      ∀ f : Fin M, f ≠ e → ω f = true → Disjoint (inc e) (inc f))
    let Uf := R.filter (fun v ↦ (∀ e ∈ ℳf, v ∉ inc e) ∧ v ∉ X' \ Deff)
    (Uf.card : ℝ) ≤
      ((R.filter wasteV).card : ℝ) + (1 + 4 * (k : ℝ) / ε_d) * (Bad.card : ℝ) := by
  classical
  intro surv wasteV d_surv Bad X' Deff ℳf Uf
  have hsub : Uf ⊆ R.filter wasteV ∪
      R.filter (fun v ↦ v ∈ Bad ∨ v ∈ Deff) := fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hvR, hnoM, hnoR'⟩
    have hvX : v ∈ X := hRX hvR
    by_cases hs : surv v
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, ?_⟩)
      by_cases hb : v ∈ Bad
      · exact Or.inl hb
      · refine Or.inr ?_; by_contra hd
        exact hnoR' (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hs⟩, hb⟩, hd⟩)
    · simp only [surv, not_forall, Bool.not_eq_false] at hs
      rcases hs with ⟨e, hve, hωe⟩
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvR, e, hωe, hve, ?_⟩)
      by_contra! hdisj
      exact hnoM e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωe, hdisj⟩) hve
  have hcard1 : (Uf.card : ℝ) ≤ ((R.filter wasteV).card : ℝ) +
      (Bad.card : ℝ) + (Deff.card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (R.filter (fun v ↦ v ∈ Bad ∨ v ∈ Deff)).card ≤ (Bad ∪ Deff).card :=
      Finset.card_le_card fun _ hv ↦ Finset.mem_union.mpr (Finset.mem_filter.mp hv).2
    have h3 := (h1.trans (Nat.add_le_add_left (h2.trans (Finset.card_union_le _ _)) _)).trans_eq
      (Nat.add_assoc _ _ _).symm
    exact_mod_cast h3
  have hdef_bd : (Deff.card : ℝ) ≤ (4 * (k : ℝ) / ε') * (Bad.card : ℝ) := by
    refine deficit_card_le_bad X inc hinc_card w hw0 hdeg2 hS0 hS_le2
      (hεd0.trans_le hε'_ge) (X.filter surv) Bad (Finset.filter_subset _ _) fun z hz ↦ ?_
    rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzB⟩
    rcases Finset.mem_filter.mp hzS with ⟨hzX, hsz⟩
    have hgood : |d_surv z - 1| ≤ ε' := by
      by_contra! hgt; exact hzB (Finset.mem_filter.mpr ⟨hzX, hsz, hgt⟩)
    have hfeq : Finset.univ.filter (fun e ↦ inc e ⊆ X.filter surv ∧ z ∈ inc e) =
        Finset.univ.filter (fun e ↦ z ∈ inc e ∧ ∀ u ∈ (inc e).erase z, surv u) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦
          ⟨h2, fun u hu ↦ (Finset.mem_filter.mp (h1 (Finset.mem_of_mem_erase hu))).2⟩,
        fun ⟨h2, hall⟩ ↦ ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨hinc_sub e hu,
          if huz : u = z then huz ▸ hsz else hall u (Finset.mem_erase.mpr ⟨huz, hu⟩)⟩, h2⟩⟩
    rw [hfeq]; linarith [(abs_sub_le_iff.mp hgood).2]
  have h4div : 4 * (k : ℝ) / ε' ≤ 4 * (k : ℝ) / ε_d :=
    div_le_div_of_nonneg_left (by positivity) hεd0 hε'_ge
  have h4bd := mul_le_mul_of_nonneg_right h4div (Nat.cast_nonneg Bad.card)
  linarith

/-- Single-round weighted Rödl nibble step with finite first-moment selection and deficit bound. -/
theorem exists_nibble_deficit_step {α : Type*} [DecidableEq α]
    {k M : ℕ} (hk : 2 ≤ k) (X R : Finset α) (hRX : R ⊆ X)
    (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ γ : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 8)
    (hδ_def : δ ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hγ0 : 0 < γ)
    (hγ_w : ∀ e, w e ≤ γ)
    (hγ_ε : (k : ℝ) ^ 2 * γ ≤ ε_d) (hγ_δ : 4 * δ * (k : ℝ) * γ ≤ ε_d)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (hcodeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ) :
    let S_scale := Real.exp (((k - 1 : ℕ) : ℝ) * δ)
    let W_mult := 1 / (8 * (k : ℝ) * δ)
    let B_mult := 1 + 4 * (k : ℝ) / ε_d
    ∃ (ℳ : Finset (Fin M)) (X' Def : Finset α),
      (∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) ∧
      X' ⊆ X ∧ Def ⊆ X' ∧
      (∀ e ∈ ℳ, Disjoint (inc e) X') ∧
      (∀ z ∈ X' \ Def,
        1 - 4 * ε_d ≤ S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ∧
        S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1 + 4 * ε_d) ∧
      (∀ z ∈ Def,
        S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1) ∧
      (let R' := R.filter (fun v ↦ v ∈ X' \ Def)
       let U := R.filter (fun v ↦ (∀ e ∈ ℳ, v ∉ inc e) ∧ v ∉ X' \ Def)
       (R'.card : ℝ) + W_mult * (U.card : ℝ) ≤
         (1 - δ / 4) * (R.card : ℝ) +
           W_mult * B_mult * (X.card : ℝ) *
             (2 * Real.exp (-δ * ε_d ^ 2 / (20 * γ)))) := by
  classical
  intro S_scale W_mult B_mult
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδk_le : (k : ℝ) * δ ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left hδ_def hk_pos.le
    field_simp [hk_pos.ne'] at this; linarith
  have hδk10 : 10 * (k : ℝ) * δ ≤ 1 := by linarith
  have hδ_eighth : δ ≤ 1 / 8 := by nlinarith
  have hS_le2 : S_scale ≤ 2 := by
    have hexp_arg : ((k - 1 : ℕ) : ℝ) * δ ≤ 1 / 16 := by
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      exact (mul_le_mul_of_nonneg_right hle hδ0.le).trans hδk_le
    have harg0 : 0 ≤ ((k - 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
    have h1 := real_exp_le_one_add_add_sq (x := ((k - 1 : ℕ) : ℝ) * δ)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hsq : (((k - 1 : ℕ) : ℝ) * δ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
      pow_le_pow_left₀ harg0 hexp_arg 2
    dsimp only [S_scale]; linarith
  let q : Fin M → ℝ := fun e ↦ δ * w e
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ by
    have hw_le : w e ≤ ε_d / (k : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hk_pos)).mpr (by nlinarith [hγ_w e, hγ_ε])
    have hw_1 : w e ≤ 1 := hw_le.trans ((div_le_one (sq_pos_of_pos hk_pos)).mpr (by nlinarith))
    nlinarith
  let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
  let surv (ω : Fin M → Bool) (y : α) : Prop := ∀ f : Fin M, y ∈ inc f → ω f = false
  let ε' : ℝ := (1 + 10 * (k : ℝ) * δ) * ε_d
  have hε'_ge : ε_d ≤ ε' := by dsimp only [ε']; nlinarith [mul_pos hk_pos hδ0]
  have hε'_le : ε' ≤ 2 * ε_d := by dsimp only [ε']; nlinarith
  let d_surv (ω : Fin M → Bool) (y : α) : ℝ :=
    S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e ∧ ∀ u ∈ (inc e).erase y, surv ω u), w e
  let Bad (ω : Fin M → Bool) : Finset α :=
    X.filter (fun y ↦ surv ω y ∧ ε' < |d_surv ω y - 1|)
  let Surv (ω : Fin M → Bool) : Finset α := X.filter (surv ω)
  let X'f (ω : Fin M → Bool) : Finset α := Surv ω \ Bad ω
  let deg' (ω : Fin M → Bool) (z : α) : ℝ :=
    S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X'f ω ∧ z ∈ inc e), w e
  let Deff (ω : Fin M → Bool) : Finset α :=
    (X'f ω).filter (fun z ↦ deg' ω z < 1 - 2 * ε')
  let ℳf (ω : Fin M → Bool) : Finset (Fin M) :=
    Finset.univ.filter (fun e ↦ ω e = true ∧
      ∀ f : Fin M, f ≠ e → ω f = true → Disjoint (inc e) (inc f))
  let Rf (ω : Fin M → Bool) : Finset α := R.filter (fun v ↦ v ∈ X'f ω \ Deff ω)
  let Uf (ω : Fin M → Bool) : Finset α :=
    R.filter (fun v ↦ (∀ e ∈ ℳf ω, v ∉ inc e) ∧ v ∉ X'f ω \ Deff ω)
  let obj (ω : Fin M → Bool) : ℝ := ((Rf ω).card : ℝ) + W_mult * ((Uf ω).card : ℝ)
  have hdeg2 : ∀ y ∈ X, ∑ e ∈ Finset.univ.filter (fun e ↦ y ∈ inc e), w e ≤ 2 :=
    fun y hy ↦ (hdeg y hy).2.trans (by linarith)
  let wasteV (ω : Fin M → Bool) (v : α) : Prop :=
    ∃ e : Fin M, ω e = true ∧ v ∈ inc e ∧
      ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
  have hRf_le : ∀ ω, ((Rf ω).card : ℝ) ≤ ((R.filter (surv ω)).card : ℝ) := fun ω ↦ by
    exact_mod_cast Finset.card_le_card fun v hv ↦ by
      have hm := (Finset.mem_filter.mp hv).2
      have hS : v ∈ Surv ω := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hS).2⟩
  have hUf_le : ∀ ω, ((Uf ω).card : ℝ) ≤
      ((R.filter (wasteV ω)).card : ℝ) + B_mult * ((Bad ω).card : ℝ) := fun ω ↦
    nibble_uncov_card_le X R hRX inc hinc_sub hinc_card w hw0 hdeg2 hεd0 hε'_ge
      (Real.exp_pos _).le hS_le2 ω
  rcases nibble_expected_pieces hk X R hRX inc hinc_sub hinc_card w hw0 hεd0 hεd_le hδ0
    hδk10 hδ_eighth hγ0 hγ_w hγ_ε hγ_δ hq1 hdeg hcodeg with ⟨hexp_surv, hexp_waste, hexp_bad⟩
  have hbw_nn : ∀ ω, 0 ≤ prodDistWeight bw ω := fun ω ↦
    prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
  have hW_pos : 0 < W_mult := by dsimp only [W_mult]; positivity
  have hB_pos : 0 < B_mult := by dsimp only [B_mult]; positivity
  have hexp_obj : ∑ ω : Fin M → Bool, prodDistWeight bw ω * obj ω ≤
      (1 - δ / 4) * (R.card : ℝ) +
        W_mult * B_mult * (X.card : ℝ) * (2 * Real.exp (-δ * ε_d ^ 2 / (20 * γ))) := by
    calc ∑ ω : Fin M → Bool, prodDistWeight bw ω * obj ω
        ≤ ∑ ω : Fin M → Bool,
            (prodDistWeight bw ω * ((R.filter (surv ω)).card : ℝ) +
              W_mult * (prodDistWeight bw ω * ((R.filter (wasteV ω)).card : ℝ)) +
              (W_mult * B_mult) * (prodDistWeight bw ω * ((Bad ω).card : ℝ))) :=
          Finset.sum_le_sum fun ω _ ↦ by
            have h1 := mul_le_mul_of_nonneg_left (hRf_le ω) (hbw_nn ω)
            have h2 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hUf_le ω) (hbw_nn ω)) hW_pos.le
            dsimp only [obj]; linarith
      _ = (∑ ω, prodDistWeight bw ω * ((R.filter (surv ω)).card : ℝ)) +
            W_mult * (∑ ω, prodDistWeight bw ω * ((R.filter (wasteV ω)).card : ℝ)) +
            (W_mult * B_mult) * (∑ ω, prodDistWeight bw ω * ((Bad ω).card : ℝ)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 - (3 / 4 : ℝ) * δ) * (R.card : ℝ) +
            W_mult * (4 * (k : ℝ) * δ ^ 2 * (R.card : ℝ)) +
            (W_mult * B_mult) * ((X.card : ℝ) * (2 * Real.exp (-δ * ε_d ^ 2 / (20 * γ)))) :=
          add_le_add (add_le_add hexp_surv (mul_le_mul_of_nonneg_left hexp_waste hW_pos.le))
            (mul_le_mul_of_nonneg_left hexp_bad (mul_pos hW_pos hB_pos).le)
      _ = _ := by
          have hW_cancel : W_mult * (4 * (k : ℝ) * δ ^ 2) = δ / 2 := by
            dsimp only [W_mult]; field_simp [hk_pos.ne', hδ0.ne']; ring
          linear_combination (R.card : ℝ) * hW_cancel
  obtain ⟨ω₀, hω₀⟩ := exists_le_of_sum_prodDistWeight hq0 hq1 obj hexp_obj
  refine ⟨ℳf ω₀, X'f ω₀, Deff ω₀, ?_, Finset.sdiff_subset.trans (Finset.filter_subset _ _),
    Finset.filter_subset _ _, ?_, ?_, ?_, hω₀⟩
  · intro e₁ he₁ e₂ he₂ hne
    exact (Finset.mem_filter.mp he₁).2.2 e₂ hne.symm (Finset.mem_filter.mp he₂).2.1
  · intro e he
    refine Finset.disjoint_left.mpr fun z hze hzX' ↦ ?_
    have hs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzX').1).2 e hze
    have ht := (Finset.mem_filter.mp he).2.1
    rw [hs] at ht; cases ht
  · intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzX', hzD⟩
    rcases Finset.mem_sdiff.mp hzX' with ⟨hzS, hzB⟩
    rcases Finset.mem_filter.mp hzS with ⟨hzX, hsz⟩
    have hnot_lt : 1 - 2 * ε' ≤ deg' ω₀ z := by
      by_contra! hlt; exact hzD (Finset.mem_filter.mpr ⟨hzX', hlt⟩)
    have hgood : |d_surv ω₀ z - 1| ≤ ε' := by
      by_contra! hgt; exact hzB (Finset.mem_filter.mpr ⟨hzX, hsz, hgt⟩)
    have hsub_deg : deg' ω₀ z ≤ d_surv ω₀ z := by
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ hw0 e)
        (Real.exp_pos _).le
      rcases Finset.mem_filter.mp he with ⟨_, hsubX', hze⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hze, fun u hu ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hsubX' (Finset.mem_of_mem_erase hu))).1).2⟩
    have hup := (abs_sub_le_iff.mp hgood).1
    exact ⟨by linarith, by linarith⟩
  · intro z hz
    linarith [(Finset.mem_filter.mp hz).2]

end SingleRoundStep

/-! ### Section 3: Symmetrized `k`-Partite Deficit-Padding Gadget -/

section DeficitPadding

private lemma card_subtype_neq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    Fintype.card {x : ι // x ≠ a} = Fintype.card ι - 1 := by
  rw [← Finset.card_univ]
  have heq : (Finset.univ : Finset {x : ι // x ≠ a}).map (Function.Embedding.subtype _) =
      Finset.univ.erase a := by ext x; simp
  rw [← Finset.card_map (Function.Embedding.subtype _), heq,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma card_pi_eq_at {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (a : ι) (m : Fin M) :
    #(Finset.univ.filter fun t : ι → Fin M ↦ t a = m) = M ^ (Fintype.card ι - 1) := by
  let e : (ι → Fin M) ≃ Fin M × ({x : ι // x ≠ a} → Fin M) :=
    Equiv.piSplitAt a (fun _ ↦ Fin M)
  have hrest : Fintype.card ({x : ι // x ≠ a} → Fin M) = M ^ (Fintype.card ι - 1) := by
    rw [Fintype.card_fun, card_subtype_neq_eq, Fintype.card_fin]
  rw [← hrest, ← Finset.card_univ (α := {x : ι // x ≠ a} → Fin M)]
  refine Finset.card_bij (fun t _ ↦ (e t).2) (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_) (fun r _ ↦ ?_)
  · apply e.injective
    exact Prod.ext (by simp [e, (Finset.mem_filter.mp ht₁).2, (Finset.mem_filter.mp ht₂).2]) hEq
  · exact ⟨e.symm (m, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, by simp [e]⟩

private lemma card_pi_eq_at_two {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    {a b : ι} (hab : a ≠ b) (m₁ m₂ : Fin M) :
    #(Finset.univ.filter fun t : ι → Fin M ↦ t a = m₁ ∧ t b = m₂) =
      M ^ (Fintype.card ι - 2) := by
  let e : (ι → Fin M) ≃ Fin M × ({x : ι // x ≠ a} → Fin M) :=
    Equiv.piSplitAt a (fun _ ↦ Fin M)
  let b' : {x : ι // x ≠ a} := ⟨b, hab.symm⟩
  have hcard1 : Fintype.card {x : ι // x ≠ a} - 1 = Fintype.card ι - 2 := by
    rw [card_subtype_neq_eq]; omega
  rw [← hcard1, ← card_pi_eq_at M b' m₂]
  refine Finset.card_bij (fun t _ ↦ (e t).2)
    (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
    (fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_) (fun r hr ↦ ?_)
  · apply e.injective
    exact Prod.ext
      (by simp [e, (Finset.mem_filter.mp ht₁).2.1, (Finset.mem_filter.mp ht₂).2.1]) hEq
  · refine ⟨e.symm (m₁, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e], ?_⟩,
      by simp [e]⟩
    simpa [e, b', hab.symm] using (Finset.mem_filter.mp hr).2

/-- Vertex type `Unit ⊕ (Fin k × Fin M_pad)` of a single-vertex `k`-partite padding gadget. -/
abbrev GadgetVert (k M_pad : ℕ) : Type := Unit ⊕ (Fin k × Fin M_pad)

/-- Edge-index type of a single-vertex symmetrized `k`-partite padding gadget. -/
abbrev GadgetIdx (k M_pad : ℕ) : Type :=
  (Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad)) ⊕ (Fin k → Fin M_pad)

/-- `k`-element hyperedges (bridge edges through `Sum.inl ()` and internal `k`-partite edges)
of the degree-padding gadget. -/
@[expose]
def gadgetEdge {k M_pad : ℕ} : GadgetIdx k M_pad → Finset (GadgetVert k M_pad)
  | Sum.inl ⟨i₀, t⟩ =>
      insert (Sum.inl ())
        ((Finset.univ : Finset {j : Fin k // j ≠ i₀}).image fun j ↦ Sum.inr (j.1, t j))
  | Sum.inr t =>
      (Finset.univ : Finset (Fin k)).image fun j ↦ Sum.inr (j, t j)

/-- Edge weights of the degree-padding gadget adding exact weight `Δ` at `Sum.inl ()` and
exact weight `1` at every dummy vertex `Sum.inr (j, m)`. -/
@[expose]
noncomputable def gadgetWeight {k M_pad : ℕ} (Δ : ℝ) : GadgetIdx k M_pad → ℝ
  | Sum.inl _ => Δ / ((k : ℝ) * (M_pad : ℝ) ^ (k - 1))
  | Sum.inr _ =>
      (1 - ((k - 1 : ℕ) : ℝ) * Δ / ((k : ℝ) * (M_pad : ℝ))) / (M_pad : ℝ) ^ (k - 1)

/-- Uniformity, edge-weight bounds, and exact vertex degrees (`Δ` at `Sum.inl ()` and `1` at
every `Sum.inr (j, m)`) of the symmetrized `k`-partite padding gadget. -/
theorem gadget_basic_and_degrees {k M_pad : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M_pad)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    (∀ e : GadgetIdx k M_pad, (gadgetEdge e).card = k) ∧
    (∀ e : GadgetIdx k M_pad, 0 ≤ gadgetWeight (k := k) (M_pad := M_pad) Δ e ∧
      gadgetWeight (k := k) (M_pad := M_pad) Δ e ≤ 2 / (M_pad : ℝ)) ∧
    (∑ e ∈ Finset.univ.filter (fun e : GadgetIdx k M_pad ↦ Sum.inl () ∈ gadgetEdge e),
      gadgetWeight Δ e = Δ) ∧
    (∀ j₁ : Fin k, ∀ m₁ : Fin M_pad,
      ∑ e ∈ Finset.univ.filter (fun e : GadgetIdx k M_pad ↦ Sum.inr (j₁, m₁) ∈ gadgetEdge e),
        gadgetWeight Δ e = 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hM_pos : (0 : ℝ) < (M_pad : ℝ) := by exact_mod_cast (by omega : 0 < M_pad)
  have hM_ge2 : (2 : ℝ) ≤ (M_pad : ℝ) := by exact_mod_cast hM
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hpow_ge : (M_pad : ℝ) ≤ (M_pad : ℝ) ^ (k - 1) := by
    have h1 : (M_pad : ℝ) ^ 1 ≤ (M_pad : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    simpa using h1
  let b_deg : ℝ := ((k - 1 : ℕ) : ℝ) * Δ / ((k : ℝ) * (M_pad : ℝ))
  have hb_nn : 0 ≤ b_deg := by dsimp only [b_deg]; positivity
  have hb_le : b_deg ≤ 1 / (M_pad : ℝ) := by
    dsimp only [b_deg]
    rw [div_le_div_iff₀ (mul_pos hk_pos hM_pos) hM_pos]
    have h1 : ((k - 1 : ℕ) : ℝ) * Δ ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right hk1_le hΔ0).trans (mul_le_of_le_one_right hk_pos.le hΔ1)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨i₀, t⟩ | t)
    · dsimp only [gadgetEdge]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
        (fun a b h ↦ Subtype.ext (Prod.mk.inj (Sum.inr.inj h)).1)]
      rw [Finset.card_univ, card_subtype_neq_eq, Fintype.card_fin]; omega
    · dsimp only [gadgetEdge]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        Finset.card_univ, Fintype.card_fin]
  · rintro (⟨i₀, t⟩ | t)
    · dsimp only [gadgetWeight]
      refine ⟨by positivity, ?_⟩
      have hden : (M_pad : ℝ) ≤ (k : ℝ) * (M_pad : ℝ) ^ (k - 1) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      rw [div_le_div_iff₀ (mul_pos hk_pos (pow_pos hM_pos _)) hM_pos]
      nlinarith [mul_le_mul_of_nonneg_left hΔ1 hM_pos.le]
    · change 0 ≤ (1 - b_deg) / (M_pad : ℝ) ^ (k - 1) ∧
        (1 - b_deg) / (M_pad : ℝ) ^ (k - 1) ≤ 2 / (M_pad : ℝ)
      have h1b : 0 ≤ 1 - b_deg := by
        have : 1 / (M_pad : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
        linarith
      exact ⟨div_nonneg h1b (by positivity),
        (by rw [div_le_div_iff₀ (pow_pos hM_pos _) hM_pos]
            nlinarith [mul_le_mul_of_nonneg_left hpow_ge hb_nn])⟩
  · have hfilt : Finset.univ.filter (fun e : GadgetIdx k M_pad ↦ Sum.inl () ∈ gadgetEdge e) =
        (Finset.univ : Finset (Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad))).map
          Function.Embedding.inl := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.inl_apply]
      rcases e with ⟨i₀, t⟩ | t
      · simp [gadgetEdge]
      · simp [gadgetEdge]
    rw [hfilt, Finset.sum_map]
    have hg : ∀ x : Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad),
        gadgetWeight Δ (Function.Embedding.inl x) =
          Δ / ((k : ℝ) * (M_pad : ℝ) ^ (k - 1)) := fun _ ↦ rfl
    simp_rw [hg]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_sigma]
    have hc : ∀ i₀ : Fin k, Fintype.card ({j : Fin k // j ≠ i₀} → Fin M_pad) =
        M_pad ^ (k - 1) := fun i₀ ↦ by
      rw [Fintype.card_fun, card_subtype_neq_eq, Fintype.card_fin, Fintype.card_fin]
    simp_rw [hc, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    have hne : (k : ℝ) * (M_pad : ℝ) ^ (k - 1) ≠ 0 := (mul_pos hk_pos (pow_pos hM_pos _)).ne'
    field_simp [hne]
  · intro j₁ m₁
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hleft : (∑ x : Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad),
        if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl x) then
          gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inl x) else 0) = b_deg := by
      rw [Fintype.sum_sigma]
      have h_i₀ : ∀ i₀ : Fin k,
          (∑ t : {j : Fin k // j ≠ i₀} → Fin M_pad,
            if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩) then
              Δ / ((k : ℝ) * (M_pad : ℝ) ^ (k - 1)) else 0) =
            if j₁ ≠ i₀ then
              ((M_pad : ℝ) ^ (k - 2)) * (Δ / ((k : ℝ) * (M_pad : ℝ) ^ (k - 1)))
            else 0 := fun i₀ ↦ by
        by_cases hij : j₁ = i₀
        · subst hij
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          split_ifs with hm
          · exfalso
            simp only [gadgetEdge, Finset.mem_insert, reduceCtorEq, false_or,
              Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨⟨j, hj⟩, hjeq, _⟩; exact hj hjeq
          · rfl
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hfeq : (Finset.univ.filter fun t : {j : Fin k // j ≠ i₀} → Fin M_pad ↦
              Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩)) =
              Finset.univ.filter (fun t ↦ t ⟨j₁, hij⟩ = m₁) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gadgetEdge,
              Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Sum.inr.injEq,
              Prod.mk.injEq]
            exact ⟨by rintro ⟨⟨j, hj⟩, rfl, rfl⟩; rfl, fun h ↦ ⟨⟨j₁, hij⟩, rfl, h⟩⟩
          rw [hfeq, card_pi_eq_at M_pad (⟨j₁, hij⟩ : {j : Fin k // j ≠ i₀}) m₁,
            card_subtype_neq_eq, Fintype.card_fin, show k - 1 - 1 = k - 2 by omega, Nat.cast_pow]
      simp_rw [gadgetWeight, h_i₀, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc_ne : #(Finset.univ.filter fun i₀ : Fin k ↦ j₁ ≠ i₀) = k - 1 := by
        have : (Finset.univ.filter fun i₀ : Fin k ↦ j₁ ≠ i₀) = Finset.univ.erase j₁ := by
          ext i₀; simp [eq_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [hc_ne]
      have hpow_split : (M_pad : ℝ) ^ (k - 1) = (M_pad : ℝ) * (M_pad : ℝ) ^ (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
      dsimp only [b_deg]; rw [hpow_split]
      have := hk_pos.ne'; have := hM_pos.ne'; have := (pow_pos hM_pos (k - 2)).ne'
      field_simp
    have hright : (∑ t : Fin k → Fin M_pad,
        if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) then
          gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inr t) else 0) = 1 - b_deg := by
      change (∑ t : Fin k → Fin M_pad,
        if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) then
          (1 - b_deg) / (M_pad : ℝ) ^ (k - 1) else 0) = 1 - b_deg
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter fun t : Fin k → Fin M_pad ↦
          Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t)) =
          Finset.univ.filter (fun t ↦ t j₁ = m₁) := by
        ext t; simp [gadgetEdge]
      rw [hfeq, card_pi_eq_at M_pad j₁ m₁, Fintype.card_fin, Nat.cast_pow]
      exact mul_div_cancel₀ (1 - b_deg) (pow_pos hM_pos _).ne'
    linarith

private lemma gadget_codegree_inl_inr_le {k M_pad : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M_pad)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j₁ : Fin k) (m₁ : Fin M_pad) :
    ∑ e ∈ Finset.univ.filter (fun e : GadgetIdx k M_pad ↦
        Sum.inl () ∈ gadgetEdge e ∧ Sum.inr (j₁, m₁) ∈ gadgetEdge e),
      gadgetWeight Δ e ≤ 2 / (M_pad : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hM_pos : (0 : ℝ) < (M_pad : ℝ) := by exact_mod_cast (by omega : 0 < M_pad)
  rcases gadget_basic_and_degrees hk hM hΔ0 hΔ1 with ⟨_, hw_bds, _, hdeg_inr⟩
  let b_deg : ℝ := ((k - 1 : ℕ) : ℝ) * Δ / ((k : ℝ) * (M_pad : ℝ))
  have hsub : Finset.univ.filter (fun e : GadgetIdx k M_pad ↦
        Sum.inl () ∈ gadgetEdge e ∧ Sum.inr (j₁, m₁) ∈ gadgetEdge e) ⊆
      ((Finset.univ : Finset (Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad))).filter
        (fun x ↦ Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl x))).map Function.Embedding.inl := by
    rintro (⟨i₀, t⟩ | t) he
    · exact Finset.mem_map.mpr ⟨⟨i₀, t⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, rfl⟩
    · exfalso
      have h1 := (Finset.mem_filter.mp he).2.1
      simp only [gadgetEdge, Finset.mem_image, reduceCtorEq, and_false, exists_false] at h1
  calc ∑ e ∈ Finset.univ.filter (fun e : GadgetIdx k M_pad ↦
          Sum.inl () ∈ gadgetEdge e ∧ Sum.inr (j₁, m₁) ∈ gadgetEdge e), gadgetWeight Δ e
      ≤ ∑ x ∈ (Finset.univ : Finset (Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad))).filter
          (fun x ↦ Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl x)),
          gadgetWeight Δ (Sum.inl x) := by
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ (hw_bds e).1).trans_eq
          (Finset.sum_map _ Function.Embedding.inl _)
    _ ≤ 2 / (M_pad : ℝ) := by
        have htot := hdeg_inr j₁ m₁
        rw [Finset.sum_filter, Fintype.sum_sum_type] at htot
        have hint : (∑ t : Fin k → Fin M_pad,
            if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) then
              gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inr t) else 0) = 1 - b_deg := by
          change (∑ t : Fin k → Fin M_pad,
            if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) then
              (1 - b_deg) / (M_pad : ℝ) ^ (k - 1) else 0) = 1 - b_deg
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfeq : (Finset.univ.filter fun t : Fin k → Fin M_pad ↦
              Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t)) =
              Finset.univ.filter (fun t ↦ t j₁ = m₁) := by ext t; simp [gadgetEdge]
          rw [hfeq, card_pi_eq_at M_pad j₁ m₁, Fintype.card_fin, Nat.cast_pow]
          exact mul_div_cancel₀ (1 - b_deg) (pow_pos hM_pos _).ne'
        rw [Finset.sum_filter]
        have hb_le2 : b_deg ≤ 2 / (M_pad : ℝ) := by
          dsimp only [b_deg]
          have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          rw [div_le_div_iff₀ (mul_pos hk_pos hM_pos) hM_pos]
          have h1 : ((k - 1 : ℕ) : ℝ) * Δ ≤ (k : ℝ) :=
            (mul_le_mul hk1_le hΔ1 hΔ0 (Nat.cast_nonneg k)).trans_eq (mul_one _)
          nlinarith [mul_le_mul_of_nonneg_right h1 hM_pos.le]
        linarith

/-- Every pair of distinct vertices in the padding gadget has weighted codegree at most
`2 / M_pad`. -/
theorem gadget_codegree_le {k M_pad : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M_pad)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    {u v : GadgetVert k M_pad} (huv : u ≠ v) :
    ∑ e ∈ Finset.univ.filter (fun e : GadgetIdx k M_pad ↦ u ∈ gadgetEdge e ∧ v ∈ gadgetEdge e),
      gadgetWeight Δ e ≤ 2 / (M_pad : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hM_pos : (0 : ℝ) < (M_pad : ℝ) := by exact_mod_cast (by omega : 0 < M_pad)
  let b_deg : ℝ := ((k - 1 : ℕ) : ℝ) * Δ / ((k : ℝ) * (M_pad : ℝ))
  have hb_nn : 0 ≤ b_deg := by dsimp only [b_deg]; positivity
  have hinl_inr := gadget_codegree_inl_inr_le hk hM hΔ0 hΔ1
  rcases u with ⟨⟩ | ⟨j₁, m₁⟩ <;> rcases v with ⟨⟩ | ⟨j₂, m₂⟩
  · exact (huv rfl).elim
  · exact hinl_inr j₂ m₂
  · have hcomm : Finset.univ.filter (fun e : GadgetIdx k M_pad ↦
        Sum.inr (j₁, m₁) ∈ gadgetEdge e ∧ Sum.inl () ∈ gadgetEdge e) =
        Finset.univ.filter (fun e ↦
          Sum.inl () ∈ gadgetEdge e ∧ Sum.inr (j₁, m₁) ∈ gadgetEdge e) := by
      ext e; simp [and_comm]
    rw [hcomm]; exact hinl_inr j₁ m₁
  · by_cases hj : j₁ = j₂
    · subst hj
      have hm_ne : m₁ ≠ m₂ := fun h ↦ huv (by rw [h])
      have hemp : Finset.univ.filter (fun e : GadgetIdx k M_pad ↦
          Sum.inr (j₁, m₁) ∈ gadgetEdge e ∧ Sum.inr (j₁, m₂) ∈ gadgetEdge e) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun e _ ⟨h1, h2⟩ ↦ ?_
        rcases e with ⟨i₀, t⟩ | t
        · simp only [gadgetEdge, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
            Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨⟨a, ha⟩, rfl, rfl⟩
          rcases h2 with ⟨⟨b, hb⟩, hjb, hmb⟩
          have hab : (⟨a, ha⟩ : {j : Fin k // j ≠ i₀}) = ⟨b, hb⟩ := Subtype.ext hjb.symm
          exact hm_ne (hab ▸ hmb)
        · simp only [gadgetEdge, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
            Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨a, rfl, rfl⟩
          rcases h2 with ⟨b, hjb, hmb⟩
          subst hjb; exact hm_ne hmb
      rw [hemp, Finset.sum_empty]; positivity
    · rw [Finset.sum_filter, Fintype.sum_sum_type]
      have hint_part : (∑ t : Fin k → Fin M_pad,
          if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) ∧
              Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inr t) then
            gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inr t) else 0) ≤
          1 / (M_pad : ℝ) := by
        change (∑ t : Fin k → Fin M_pad,
          if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) ∧
              Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inr t) then
            (1 - b_deg) / (M_pad : ℝ) ^ (k - 1) else 0) ≤ 1 / (M_pad : ℝ)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfeq : (Finset.univ.filter fun t : Fin k → Fin M_pad ↦
            Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inr t) ∧
              Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inr t)) =
            Finset.univ.filter (fun t ↦ t j₁ = m₁ ∧ t j₂ = m₂) := by
          ext t; simp [gadgetEdge]
        rw [hfeq, card_pi_eq_at_two M_pad hj m₁ m₂, Fintype.card_fin, Nat.cast_pow]
        have hpow_split : (M_pad : ℝ) ^ (k - 1) = (M_pad : ℝ) * (M_pad : ℝ) ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        rw [hpow_split]
        have h1 : (M_pad : ℝ) ^ (k - 2) * ((1 - b_deg) / ((M_pad : ℝ) * (M_pad : ℝ) ^ (k - 2))) =
            (1 - b_deg) / (M_pad : ℝ) := by
          have := hM_pos.ne'; have := (pow_pos hM_pos (k - 2)).ne'; field_simp
        rw [h1]; exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
      have hbr_part : (∑ x : Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad),
          if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl x) ∧
              Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inl x) then
            gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inl x) else 0) ≤
          1 / (M_pad : ℝ) := by
        rcases eq_or_lt_of_le hk with rfl | hk3
        · -- For `k = 2`, `j₁ ≠ j₂` exhaust `Fin 2`, so no `i₀` avoids both!
          have hz : ∀ x : Σ i₀ : Fin 2, ({j : Fin 2 // j ≠ i₀} → Fin M_pad),
              ¬ (Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl x) ∧
                  Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inl x)) := by
            rintro ⟨i₀, t⟩ ⟨h1, h2⟩
            simp only [gadgetEdge, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
              Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨⟨a, ha⟩, rfl, _⟩
            rcases h2 with ⟨⟨b, hb⟩, rfl, _⟩
            have ha' : a.1 ≠ i₀.1 := Fin.val_ne_of_ne ha
            have hb' : b.1 ≠ i₀.1 := Fin.val_ne_of_ne hb
            have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hj
            omega
          rw [Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with hx
            · exact (hz x hx).elim
            · rfl]
          positivity
        · rw [Fintype.sum_sigma]
          have hi₀ : ∀ i₀ : Fin k,
              (∑ t : {j : Fin k // j ≠ i₀} → Fin M_pad,
                if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩) ∧
                    Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩) then
                  Δ / ((k : ℝ) * (M_pad : ℝ) ^ (k - 1)) else 0) ≤
                1 / ((k : ℝ) * (M_pad : ℝ)) := fun i₀ ↦ by
            by_cases h1 : j₁ = i₀
            · subst h1; rw [Finset.sum_eq_zero]; · positivity
              intro t _; split_ifs with hm; swap; · rfl
              exfalso; rcases hm with ⟨hm1, _⟩
              simp only [gadgetEdge, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
                Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq] at hm1
              rcases hm1 with ⟨⟨a, ha⟩, haeq, _⟩; exact ha haeq
            · by_cases h2 : j₂ = i₀
              · subst h2; rw [Finset.sum_eq_zero]; · positivity
                intro t _; split_ifs with hm; swap; · rfl
                exfalso; rcases hm with ⟨_, hm2⟩
                simp only [gadgetEdge, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
                  Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq] at hm2
                rcases hm2 with ⟨⟨b, hb⟩, hbeq, _⟩; exact hb hbeq
              · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hfeq : (Finset.univ.filter fun t : {j : Fin k // j ≠ i₀} → Fin M_pad ↦
                    Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩) ∧
                      Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩)) =
                    Finset.univ.filter (fun t ↦ t ⟨j₁, h1⟩ = m₁ ∧ t ⟨j₂, h2⟩ = m₂) := by
                  ext t
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, gadgetEdge,
                    Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Sum.inr.injEq,
                    Prod.mk.injEq]
                  exact ⟨by rintro ⟨⟨⟨a, ha⟩, rfl, rfl⟩, ⟨⟨b, hb⟩, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩,
                    fun ⟨e1, e2⟩ ↦ ⟨⟨⟨j₁, h1⟩, rfl, e1⟩, ⟨⟨j₂, h2⟩, rfl, e2⟩⟩⟩
                have hj12 : (⟨j₁, h1⟩ : {j : Fin k // j ≠ i₀}) ≠ ⟨j₂, h2⟩ :=
                  fun h ↦ hj (congrArg Subtype.val h)
                rw [hfeq, card_pi_eq_at_two M_pad hj12 m₁ m₂, card_subtype_neq_eq,
                  Fintype.card_fin, show k - 1 - 2 = k - 3 by omega, Nat.cast_pow]
                have hM1 : (1 : ℝ) ≤ (M_pad : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_pad)
                have hpow_le : (M_pad : ℝ) ^ (k - 3) * (M_pad : ℝ) ≤ (M_pad : ℝ) ^ (k - 1) := by
                  rw [← pow_succ]
                  exact pow_le_pow_right₀ hM1 (by omega)
                rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hk_pos (pow_pos hM_pos _))
                  (mul_pos hk_pos hM_pos)]
                calc (M_pad : ℝ) ^ (k - 3) * Δ * ((k : ℝ) * (M_pad : ℝ))
                    ≤ (M_pad : ℝ) ^ (k - 3) * 1 * ((k : ℝ) * (M_pad : ℝ)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hΔ1 (pow_nonneg hM_pos.le _)) (by positivity)
                  _ = (k : ℝ) * ((M_pad : ℝ) ^ (k - 3) * (M_pad : ℝ)) := by ring
                  _ ≤ 1 * ((k : ℝ) * (M_pad : ℝ) ^ (k - 1)) := by
                      rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow_le hk_pos.le
          calc (∑ i₀ : Fin k, ∑ t : {j : Fin k // j ≠ i₀} → Fin M_pad,
                  if Sum.inr (j₁, m₁) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩) ∧
                      Sum.inr (j₂, m₂) ∈ gadgetEdge (Sum.inl ⟨i₀, t⟩) then
                    gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inl ⟨i₀, t⟩) else 0)
              ≤ ∑ _ : Fin k, (1 / ((k : ℝ) * (M_pad : ℝ))) := Finset.sum_le_sum fun i₀ _ ↦ hi₀ i₀
            _ = 1 / (M_pad : ℝ) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                have := hk_pos.ne'; have := hM_pos.ne'; field_simp
      exact (add_le_add hbr_part hint_part).trans_eq (by ring)

end DeficitPadding

/-- Weight of a bridge edge `Sum.inl x` in the degree-padding gadget. -/
@[simp]
theorem gadgetWeight_inl {k M_pad : ℕ} (Δ : ℝ)
    (x : Σ i₀ : Fin k, ({j : Fin k // j ≠ i₀} → Fin M_pad)) :
    gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inl x) =
      Δ / ((k : ℝ) * (M_pad : ℝ) ^ (k - 1)) := rfl

/-- Weight of an internal `k`-partite edge `Sum.inr t` in the degree-padding gadget. -/
@[simp]
theorem gadgetWeight_inr {k M_pad : ℕ} (Δ : ℝ) (t : Fin k → Fin M_pad) :
    gadgetWeight (k := k) (M_pad := M_pad) Δ (Sum.inr t) =
      (1 - ((k - 1 : ℕ) : ℝ) * Δ / ((k : ℝ) * (M_pad : ℝ))) / (M_pad : ℝ) ^ (k - 1) := rfl

end PaperLib.Combinatorics.HypergraphMatching
