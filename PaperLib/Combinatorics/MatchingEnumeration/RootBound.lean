/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.HeilmannLieb
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Heilmann–Lieb Matching Polynomial Root Bound

This module establishes the **Heilmann–Lieb root bound** (Heilmann–Lieb 1972, Theorem 4.3;
Godsil 1993, Chapter 1, Lemma 1.3) for the real-rooted matching polynomial
`SimpleGraph.matchingPoly` of a finite simple graph `G = (V, E)`: every root `μ` of
`G.matchingPoly` satisfies `|μ| < 2 * √(d - 1)` whenever every vertex has degree at most `d ≥ 2`
(and hence `|μ| < 2 * √(Δ(G) - 1)` when `Δ(G) ≥ 2`), together with the sharp small-degree bounds
`μ = 0` for `Δ(G) = 0` and `|μ| ≤ 1` for `Δ(G) ≤ 1`, and concrete benchmark and sharpness
witnesses on `K₃` and `K₂`.

## Main declarations

* `SimpleGraph.eval_neg_matchingPoly`, `SimpleGraph.mem_roots_matchingPoly_neg_iff`,
  `SimpleGraph.matchingPoly_bot`:
  parity of `SimpleGraph.matchingPoly` under `x ↦ -x`, root negation symmetry, and the matching
  polynomial of an edgeless graph.
* `SimpleGraph.eval_matchingPoly_pos_of_two_mul_sqrt_le`,
  `SimpleGraph.sqrt_sub_one_mul_eval_induce_lt_eval_matchingPoly`:
  Godsil–Heilmann–Lieb inductive positivity of `m(G, x)` and the strict vertex-deletion ratio
  bound `√(d - 1) * m(G - v, x) < m(G, x)` for `x ≥ 2 * √(d - 1)` and `deg(v) ≤ d - 1`.
* `SimpleGraph.abs_lt_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly`,
  `SimpleGraph.abs_le_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly`,
  `SimpleGraph.abs_lt_two_mul_sqrt_maxDegree_sub_one_of_mem_roots_matchingPoly`,
  `SimpleGraph.abs_le_two_mul_sqrt_maxDegree_sub_one_of_mem_roots_matchingPoly`:
  strict and non-strict Heilmann–Lieb root bounds in terms of a uniform degree cap `d ≥ 2` and
  `G.maxDegree ≥ 2`.
* `SimpleGraph.eq_zero_of_mem_roots_matchingPoly_of_degree_eq_zero`,
  `SimpleGraph.abs_le_one_of_mem_roots_matchingPoly_of_degree_le_one`:
  sharp root bounds for degree `0` and degree at most `1`.
* `SimpleGraph.matchingPoly_completeGraph_fin_three`,
  `SimpleGraph.roots_completeGraph_fin_three`,
  `SimpleGraph.sqrt_three_lt_two_mul_sqrt_maxDegree_sub_one_completeGraph_fin_three`,
  `SimpleGraph.not_abs_le_two_mul_sqrt_maxDegree_sub_one_top_fin_two`:
  benchmark computation on `K₃` and sharpness of `2 ≤ G.maxDegree` on `K₂`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Parity, Root Symmetry, and Edgeless Matching Polynomials -/

section ParityAndEdgeless

variable {V : Type*}

/-- Parity of `SimpleGraph.matchingPoly` under negation:
`m(G, -x) = (-1)^|V| * m(G, x)`. -/
theorem eval_neg_matchingPoly [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : ℝ) :
    G.matchingPoly.eval (-x) = (-1 : ℝ) ^ Fintype.card V * G.matchingPoly.eval x := by
  rw [G.matchingPoly_eq_sum_edgeMatchingCount, ← Polynomial.coe_evalRingHom,
    ← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht2 : 2 * t ≤ Fintype.card V := by rw [Finset.mem_range] at ht; omega
  have hpow : (-1 : ℝ) ^ (Fintype.card V - 2 * t) = (-1 : ℝ) ^ Fintype.card V := by
    calc (-1 : ℝ) ^ (Fintype.card V - 2 * t)
        = (-1 : ℝ) ^ (Fintype.card V - 2 * t) * ((-1 : ℝ) ^ 2) ^ t := by norm_num
      _ = (-1 : ℝ) ^ (Fintype.card V - 2 * t + 2 * t) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℝ) ^ Fintype.card V := by rw [Nat.sub_add_cancel ht2]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [neg_eq_neg_one_mul x, mul_pow, hpow]
  ring

/-- Root negation symmetry for `SimpleGraph.matchingPoly`: `μ` is a root iff `-μ` is a root. -/
theorem mem_roots_matchingPoly_neg_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (μ : ℝ) :
    μ ∈ G.matchingPoly.roots ↔ -μ ∈ G.matchingPoly.roots := by
  have hne : G.matchingPoly ≠ 0 := G.monic_matchingPoly.ne_zero
  rw [Polynomial.mem_roots hne, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.IsRoot.def, G.eval_neg_matchingPoly, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]

/-- Matching polynomial of the edgeless graph: `m(⊥, X) = X^|V|`. -/
theorem matchingPoly_bot [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).matchingPoly = Polynomial.X ^ Fintype.card V := by
  rw [matchingPoly_eq_sum_edgeMatchingCount,
    Finset.sum_eq_single 0 (fun t _ ht ↦ by
      have h0 : (⊥ : SimpleGraph V).edgeMatchingCount t = 0 := by
        rw [edgeMatchingCount_eq_card_edgeMatchings, Finset.card_eq_zero]
        ext M
        simp only [mem_edgeMatchings_iff, isEdgeMatching_iff_isMatchingSet,
          isMatchingSet_iff, edgeSet_bot, Set.subset_empty_iff, Finset.coe_eq_empty,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨rfl, _⟩ rfl
        exact ht rfl
      simp [h0]) (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)]
  simp

end ParityAndEdgeless

/-! ### 2. Induced Subgraph Helpers and Inductive Root Bound -/

section RootBoundInduction

private def induceErasePairIso {V : Type*} (G : SimpleGraph V) (v u : V) (huv : u ≠ v) :
    (G.induce {w : V | w ≠ v}).induce {z : {w : V | w ≠ v} | z ≠ ⟨u, huv⟩} ≃g
      G.induce {w : V | w ≠ v ∧ w ≠ u} where
  toFun w := ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
  invFun w := ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun w ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_subtype_ne_pair {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) : Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)
    (fun w ↦ by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

private lemma degree_induce_le {V : Type*} (G : SimpleGraph V) (P : Set V)
    (z : P) [Fintype ((G.induce P).neighborSet z)]
    [Fintype (G.neighborSet z.1)] :
    (G.induce P).degree z ≤ G.degree z.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective (fun w ↦ ⟨w.1.1, w.2⟩) fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : G.neighborSet z.1 → V) h))

private lemma degree_induce_ne_add_one_le {V : Type*} (G : SimpleGraph V) {v u : V}
    (hvu : G.Adj v u)
    [Fintype ((G.induce {w : V | w ≠ v}).neighborSet ⟨u, hvu.ne.symm⟩)]
    [Fintype (G.neighborSet u)] :
    (G.induce {w : V | w ≠ v}).degree ⟨u, hvu.ne.symm⟩ + 1 ≤ G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← Fintype.card_option]
  let f : Option ((G.induce {w : V | w ≠ v}).neighborSet ⟨u, hvu.ne.symm⟩) →
      G.neighborSet u := fun
    | none => ⟨v, hvu.symm⟩
    | some w => ⟨w.1.1, w.2⟩
  refine Fintype.card_le_of_injective f fun a b hab ↦ ?_
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some w => exact absurd (congrArg Subtype.val hab) w.1.2.symm
  | some w₁ =>
    cases b with
    | none => exact absurd (congrArg Subtype.val hab) w₁.1.2
    | some w₂ =>
      exact congrArg some (Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : G.neighborSet u → V) hab)))

private lemma sum_lt_card_mul_of_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) (hf : ∀ i ∈ s, f i < c) :
    ∑ i ∈ s, f i < (#s : ℝ) * c := by
  have hlt := Finset.sum_lt_sum_of_nonempty hs hf
  simpa [Finset.sum_const, nsmul_eq_mul] using hlt

private lemma heilmannLieb_rootBound_aux {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = n → (∀ w : V, G.degree w ≤ d) →
        0 < G.matchingPoly.eval x ∧
          ∀ v : V, G.degree v ≤ d - 1 →
            Real.sqrt ((d : ℝ) - 1) * (G.induce {w : V | w ≠ v}).matchingPoly.eval x <
              G.matchingPoly.eval x := by
  set θ : ℝ := Real.sqrt ((d : ℝ) - 1)
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hθ_sq : θ * θ = (d : ℝ) - 1 := Real.mul_self_sqrt (by linarith)
  have hθ_one : 1 ≤ θ := by
    have h1 : Real.sqrt 1 ≤ θ := Real.sqrt_le_sqrt (by linarith)
    simpa using h1
  have hθ_pos : 0 < θ := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hn hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hpoly : G.matchingPoly = 1 := by
        rw [matchingPoly_def, hn]
        simp
      refine ⟨?_, fun v ↦ (IsEmpty.false v).elim⟩
      rw [hpoly, Polynomial.eval_one]
      exact zero_lt_one
    · have hvertex : ∀ v : V,
          0 < G.matchingPoly.eval x ∧
            (G.degree v ≤ d - 1 →
              θ * (G.induce {w : V | w ≠ v}).matchingPoly.eval x < G.matchingPoly.eval x) := by
        intro v
        let G' := G.induce {w : V | w ≠ v}
        have hcv : Fintype.card {w : V | w ≠ v} = n - 1 := by rw [card_subtype_ne v, hn]
        have hdeg' : ∀ z : {w : V | w ≠ v}, G'.degree z ≤ d :=
          fun z ↦ (degree_induce_le G {w : V | w ≠ v} z).trans (hdeg z.1)
        obtain ⟨hm'_pos, hih'⟩ :=
          ih (Fintype.card {w : V | w ≠ v}) (by rw [hcv]; omega) G' rfl hdeg'
        have hterm : ∀ u ∈ G.neighborFinset v,
            (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.eval x <
              G'.matchingPoly.eval x / θ := by
          intro u hu
          have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          have huv : u ≠ v := hvu.ne.symm
          have hdeg_u : G'.degree ⟨u, huv⟩ ≤ d - 1 := by
            have hle : G'.degree ⟨u, huv⟩ + 1 ≤ G.degree u := degree_induce_ne_add_one_le G hvu
            have hu_le := hdeg u
            omega
          have hlt := hih' ⟨u, huv⟩ hdeg_u
          rw [Iso.matchingPoly_eq (induceErasePairIso G v u huv)] at hlt
          exact (lt_div_iff₀' hθ_pos).mpr hlt
        have heval := congrArg (Polynomial.evalRingHom x)
          (G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v)
        simp only [map_sub, map_mul, map_sum, Polynomial.coe_evalRingHom,
          Polynomial.eval_X] at heval
        have h2θ : 2 * θ * G'.matchingPoly.eval x ≤ x * G'.matchingPoly.eval x :=
          mul_le_mul_of_nonneg_right hx hm'_pos.le
        have hdiv_pos : 0 < G'.matchingPoly.eval x / θ := div_pos hm'_pos hθ_pos
        rcases (G.neighborFinset v).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty, sub_zero] at heval
          have hratio_lt : θ * G'.matchingPoly.eval x < G.matchingPoly.eval x := by
            have hlt : θ * G'.matchingPoly.eval x < 2 * θ * G'.matchingPoly.eval x := by
              nlinarith
            linarith
          exact ⟨(mul_pos hθ_pos hm'_pos).trans hratio_lt, fun _ ↦ hratio_lt⟩
        · have hsum_lt := sum_lt_card_mul_of_nonempty (G.neighborFinset v) hne _ _ hterm
          rw [G.card_neighborFinset_eq_degree] at hsum_lt
          refine ⟨?_, fun hv ↦ ?_⟩
          · have hdeg_real : (G.degree v : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg v
            have hd_le_2θ2 : (d : ℝ) ≤ 2 * (θ * θ) := by linarith
            have hbound : (G.degree v : ℝ) * (G'.matchingPoly.eval x / θ) ≤
                2 * θ * G'.matchingPoly.eval x := by
              calc (G.degree v : ℝ) * (G'.matchingPoly.eval x / θ)
                  ≤ (2 * (θ * θ)) * (G'.matchingPoly.eval x / θ) :=
                    mul_le_mul_of_nonneg_right (hdeg_real.trans hd_le_2θ2) hdiv_pos.le
                _ = 2 * θ * G'.matchingPoly.eval x := by field_simp [hθ_pos.ne']
            linarith
          · have hdeg_real : (G.degree v : ℝ) ≤ θ * θ := by
              have hcast : (G.degree v : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hv
              have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              linarith
            have hbound : (G.degree v : ℝ) * (G'.matchingPoly.eval x / θ) ≤
                θ * G'.matchingPoly.eval x := by
              calc (G.degree v : ℝ) * (G'.matchingPoly.eval x / θ)
                  ≤ (θ * θ) * (G'.matchingPoly.eval x / θ) :=
                    mul_le_mul_of_nonneg_right hdeg_real hdiv_pos.le
                _ = θ * G'.matchingPoly.eval x := by field_simp [hθ_pos.ne']
            linarith
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ hn_pos)
      exact ⟨(hvertex v₀).1, fun v hv ↦ (hvertex v).2 hv⟩

/-- **Godsil–Heilmann–Lieb Positivity**: if every vertex of `G` has degree at most `d ≥ 2` and
`x ≥ 2 * √(d - 1)`, then `m(G, x) > 0`. -/
theorem eval_matchingPoly_pos_of_two_mul_sqrt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    0 < G.matchingPoly.eval x :=
  (heilmannLieb_rootBound_aux hd hx (Fintype.card V) G rfl hdeg).1

/-- **Godsil–Heilmann–Lieb Ratio Bound**: if every vertex of `G` has degree at most `d ≥ 2`,
`x ≥ 2 * √(d - 1)`, and `G.degree v ≤ d - 1`, then
`√(d - 1) * m(G - v, x) < m(G, x)`. -/
theorem sqrt_sub_one_mul_eval_induce_lt_eval_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ w : V, G.degree w ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x)
    {v : V} (hv : G.degree v ≤ d - 1) :
    Real.sqrt ((d : ℝ) - 1) * (G.induce {w : V | w ≠ v}).matchingPoly.eval x <
      G.matchingPoly.eval x :=
  (heilmannLieb_rootBound_aux hd hx (Fintype.card V) G rfl hdeg).2 v hv

/-- **Heilmann–Lieb Root Bound (strict)**: if every vertex of `G` has degree at most `d ≥ 2`,
then every root `μ` of `G.matchingPoly` satisfies `|μ| < 2 * √(d - 1)`. -/
theorem abs_lt_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {μ : ℝ} (hμ : μ ∈ G.matchingPoly.roots) :
    |μ| < 2 * Real.sqrt ((d : ℝ) - 1) := by
  by_contra hnot
  have hge : 2 * Real.sqrt ((d : ℝ) - 1) ≤ |μ| := not_lt.mp hnot
  have hne : G.matchingPoly ≠ 0 := G.monic_matchingPoly.ne_zero
  rcases le_total 0 μ with h0 | h0
  · have hpos := G.eval_matchingPoly_pos_of_two_mul_sqrt_le hd hdeg
      (by simpa [abs_of_nonneg h0] using hge)
    have hroot : G.matchingPoly.eval μ = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hne).mp hμ)
    linarith
  · have hneg_mem : -μ ∈ G.matchingPoly.roots := (G.mem_roots_matchingPoly_neg_iff μ).mp hμ
    have hpos := G.eval_matchingPoly_pos_of_two_mul_sqrt_le hd hdeg
      (by simpa [abs_of_nonpos h0] using hge)
    have hroot : G.matchingPoly.eval (-μ) = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hne).mp hneg_mem)
    linarith

/-- **Heilmann–Lieb Root Bound (non-strict)**: if every vertex of `G` has degree at most `d ≥ 2`,
then every root `μ` of `G.matchingPoly` satisfies `|μ| ≤ 2 * √(d - 1)`. -/
theorem abs_le_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {μ : ℝ} (hμ : μ ∈ G.matchingPoly.roots) :
    |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1) :=
  le_of_lt (G.abs_lt_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly hd hdeg hμ)

/-- **Heilmann–Lieb Root Bound in terms of `maxDegree` (strict)**: if `2 ≤ G.maxDegree`, then
every root `μ` of `G.matchingPoly` satisfies `|μ| < 2 * √(G.maxDegree - 1)`. -/
theorem abs_lt_two_mul_sqrt_maxDegree_sub_one_of_mem_roots_matchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : 2 ≤ G.maxDegree)
    {μ : ℝ} (hμ : μ ∈ G.matchingPoly.roots) :
    |μ| < 2 * Real.sqrt ((G.maxDegree : ℝ) - 1) :=
  G.abs_lt_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly hmax G.degree_le_maxDegree hμ

/-- **Heilmann–Lieb Root Bound in terms of `maxDegree` (non-strict)**: if `2 ≤ G.maxDegree`,
then every root `μ` of `G.matchingPoly` satisfies `|μ| ≤ 2 * √(G.maxDegree - 1)`. -/
theorem abs_le_two_mul_sqrt_maxDegree_sub_one_of_mem_roots_matchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : 2 ≤ G.maxDegree)
    {μ : ℝ} (hμ : μ ∈ G.matchingPoly.roots) :
    |μ| ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1) :=
  le_of_lt (G.abs_lt_two_mul_sqrt_maxDegree_sub_one_of_mem_roots_matchingPoly hmax hμ)

end RootBoundInduction

/-! ### 3. Small-Degree Companion Bounds (`Δ = 0` and `Δ ≤ 1`) -/

section SmallDegree

/-- If every vertex of `G` has degree `0`, then every root of `G.matchingPoly` is `0`. -/
theorem eq_zero_of_mem_roots_matchingPoly_of_degree_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 0) {μ : ℝ} (hμ : μ ∈ G.matchingPoly.roots) :
    μ = 0 := by
  have hbot : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hpos : 0 < #(G.neighborFinset u) := Finset.card_pos.mpr ⟨v, hmem⟩
    rw [G.card_neighborFinset_eq_degree, hdeg u] at hpos
    exact Nat.lt_irrefl 0 hpos
  subst hbot
  rw [matchingPoly_bot, Polynomial.roots_X_pow, Multiset.mem_nsmul] at hμ
  exact Multiset.mem_singleton.mp hμ.2

private lemma eval_matchingPoly_ne_zero_of_degree_le_one_aux {x : ℝ} (hx : 1 < x ^ 2) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = n → (∀ v : V, G.degree v ≤ 1) →
        G.matchingPoly.eval x ≠ 0 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, sq, mul_zero] at hx
    linarith
  have hx_sub : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hn hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hpoly : G.matchingPoly = 1 := by
        rw [matchingPoly_def, hn]
        simp
      rw [hpoly, Polynomial.eval_one]
      exact one_ne_zero
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ hn_pos)
      have hv_le := hdeg v
      rcases Nat.eq_zero_or_pos (G.degree v) with hv0 | hv1
      · have hcard : #(G.neighborFinset v) = 0 := by
          rw [G.card_neighborFinset_eq_degree, hv0]
        have hemp : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp hcard
        have hrec := congrArg (Polynomial.evalRingHom x)
          (G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v)
        simp only [hemp, Finset.sum_empty, sub_zero, map_mul, Polynomial.coe_evalRingHom,
          Polynomial.eval_X] at hrec
        rw [hrec]
        let G' := G.induce {w : V | w ≠ v}
        have hcv : Fintype.card {w : V | w ≠ v} < n := by rw [card_subtype_ne v, hn]; omega
        have hdeg' : ∀ z : {w : V | w ≠ v}, G'.degree z ≤ 1 :=
          fun z ↦ (degree_induce_le G {w : V | w ≠ v} z).trans (hdeg z.1)
        exact mul_ne_zero hx0 (ih _ hcv G' rfl hdeg')
      · have hv_eq : G.degree v = 1 := by omega
        have hcard : #(G.neighborFinset v) = 1 := by
          rw [G.card_neighborFinset_eq_degree, hv_eq]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (hu ▸ Finset.mem_singleton_self u)
        have huv : u ≠ v := hvu.ne.symm
        let G' := G.induce {w : V | w ≠ v}
        have hdeg_u0 : G'.degree ⟨u, huv⟩ = 0 := by
          have hle : G'.degree ⟨u, huv⟩ + 1 ≤ G.degree u := degree_induce_ne_add_one_le G hvu
          have hu_le := hdeg u
          omega
        have hemp' : G'.neighborFinset ⟨u, huv⟩ = ∅ :=
          Finset.card_eq_zero.mp (by rw [G'.card_neighborFinset_eq_degree, hdeg_u0])
        have hrec1 := G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v
        rw [hu, Finset.sum_singleton] at hrec1
        have hrec2 := G'.matchingPoly_eq_X_mul_induce_sub_sum_neighbors ⟨u, huv⟩
        rw [hemp', Finset.sum_empty, sub_zero,
          Iso.matchingPoly_eq (induceErasePairIso G v u huv)] at hrec2
        have heval1 := congrArg (Polynomial.evalRingHom x) hrec1
        have heval2 := congrArg (Polynomial.evalRingHom x) hrec2
        simp only [map_sub, map_mul, Polynomial.coe_evalRingHom,
          Polynomial.eval_X] at heval1 heval2
        have hfac : G.matchingPoly.eval x =
            (x ^ 2 - 1) * (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.eval x := by
          rw [heval1, heval2]
          ring
        rw [hfac]
        let G'' := G.induce {w : V | w ≠ v ∧ w ≠ u}
        have hcvu : Fintype.card {w : V | w ≠ v ∧ w ≠ u} < n := by
          rw [card_subtype_ne_pair huv.symm, hn]
          omega
        have hdeg'' : ∀ z : {w : V | w ≠ v ∧ w ≠ u}, G''.degree z ≤ 1 :=
          fun z ↦ (degree_induce_le G {w : V | w ≠ v ∧ w ≠ u} z).trans (hdeg z.1)
        exact mul_ne_zero hx_sub (ih _ hcvu G'' rfl hdeg'')

/-- If every vertex of `G` has degree at most `1`, then every root `μ` of `G.matchingPoly`
satisfies `|μ| ≤ 1`. -/
theorem abs_le_one_of_mem_roots_matchingPoly_of_degree_le_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 1) {μ : ℝ} (hμ : μ ∈ G.matchingPoly.roots) :
    |μ| ≤ 1 := by
  by_contra hnot
  have hgt : 1 < |μ| := not_le.mp hnot
  have hsq : 1 < μ ^ 2 := by
    have habs_sq : 1 < |μ| ^ 2 := by nlinarith
    simpa [sq_abs] using habs_sq
  have hne := eval_matchingPoly_ne_zero_of_degree_le_one_aux hsq (Fintype.card V) G rfl hdeg
  have hroot : G.matchingPoly.eval μ = 0 :=
    Polynomial.IsRoot.def.mp ((Polynomial.mem_roots G.monic_matchingPoly.ne_zero).mp hμ)
  exact hne hroot

end SmallDegree

/-! ### 4. Concrete Benchmark and Sharpness Witnesses -/

section Witnesses

/-- Matching polynomial of `K₃ = completeGraph (Fin 3)`: `m(K₃, X) = X^3 - 3 X`. -/
theorem matchingPoly_completeGraph_fin_three :
    (completeGraph (Fin 3)).matchingPoly = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [matchingPoly_eq_sum_edgeMatchingCount, Fintype.card_fin]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, one_mul, edgeMatchingCount_zero, Nat.cast_one,
    map_one, Nat.mul_zero, Nat.sub_zero, pow_one, mul_one]
  have h1 : (completeGraph (Fin 3)).edgeMatchingCount 1 = 3 := by
    rw [edgeMatchingCount_one]
    decide
  rw [h1]
  norm_num
  simp only [map_ofNat]
  ring

/-- Root multiset of `(completeGraph (Fin 3)).matchingPoly`: `{0, √3, -√3}`. -/
theorem roots_completeGraph_fin_three :
    (completeGraph (Fin 3)).matchingPoly.roots = {0, Real.sqrt 3, -Real.sqrt 3} := by
  have hfac : (completeGraph (Fin 3)).matchingPoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 3)) := by
    rw [matchingPoly_completeGraph_fin_three]
    have hsq : Polynomial.C (Real.sqrt 3) * Polynomial.C (Real.sqrt 3) =
        Polynomial.C (3 : ℝ) := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
    calc Polynomial.X ^ 3 - 3 * Polynomial.X
        = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (3 : ℝ)) := by
          simp only [map_ofNat]
          ring
      _ = Polynomial.X *
            (Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 3) * Polynomial.C (Real.sqrt 3)) := by
          rw [hsq]
      _ = Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 3)) *
            (Polynomial.X - Polynomial.C (-Real.sqrt 3)) := by
          simp only [map_neg]
          ring
  have hp1 : Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 3)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)
  rw [hfac, Polynomial.roots_mul (mul_ne_zero hp1 (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul hp1, Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  rfl

/-- Concrete verification of the Heilmann–Lieb bound on `K₃` (`maxDegree = 2`):
`√3 < 2 = 2 * √(maxDegree(K₃) - 1)`. -/
theorem sqrt_three_lt_two_mul_sqrt_maxDegree_sub_one_completeGraph_fin_three :
    Real.sqrt 3 ∈ (completeGraph (Fin 3)).matchingPoly.roots ∧
      2 * Real.sqrt (((completeGraph (Fin 3)).maxDegree : ℝ) - 1) = 2 ∧
      Real.sqrt 3 < 2 * Real.sqrt (((completeGraph (Fin 3)).maxDegree : ℝ) - 1) := by
  have hmem : Real.sqrt 3 ∈ (completeGraph (Fin 3)).matchingPoly.roots := by
    simp [roots_completeGraph_fin_three]
  have hmax : (completeGraph (Fin 3)).maxDegree = 2 := by decide
  have hval : 2 * Real.sqrt (((completeGraph (Fin 3)).maxDegree : ℝ) - 1) = 2 := by
    rw [hmax]
    norm_num
  have hlt : Real.sqrt 3 < 2 * Real.sqrt (((completeGraph (Fin 3)).maxDegree : ℝ) - 1) := by
    have h :=
      (completeGraph (Fin 3)).abs_lt_two_mul_sqrt_maxDegree_sub_one_of_mem_roots_matchingPoly
        (by omega : 2 ≤ (completeGraph (Fin 3)).maxDegree) hmem
    rwa [abs_of_nonneg (Real.sqrt_nonneg 3)] at h
  exact ⟨hmem, hval, hlt⟩

/-- Sharpness of `2 ≤ G.maxDegree` in the Heilmann–Lieb bound: `K₂` has `maxDegree = 1` and
root `1`, violating `|μ| ≤ 2 * √(maxDegree(K₂) - 1) = 0`. -/
theorem not_abs_le_two_mul_sqrt_maxDegree_sub_one_top_fin_two :
    ¬ (∀ μ ∈ (⊤ : SimpleGraph (Fin 2)).matchingPoly.roots,
      |μ| ≤ 2 * Real.sqrt (((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) - 1)) := by
  intro h
  have hmem : (1 : ℝ) ∈ (⊤ : SimpleGraph (Fin 2)).matchingPoly.roots := by
    simp [roots_top_fin_two]
  have hle := h 1 hmem
  rw [maxDegree_top, Fintype.card_fin] at hle
  norm_num at hle

end Witnesses

end SimpleGraph
