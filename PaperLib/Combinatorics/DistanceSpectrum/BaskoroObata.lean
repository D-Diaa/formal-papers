/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Baskoro–Obata Complete-Graph Rigidity and Quadratic Embedding Functoriality

Building on `PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding` and
`PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding`, this module establishes base-case
evaluations of `SimpleGraph.qec` on subsingleton, empty, and complete graphs, functoriality of
`SimpleGraph.IsQuadraticEmbedding` under graph isomorphisms and linear isometries together with
bridges to `SimpleGraph.IsOfQEClass` and `G.qec ≤ 0`, injectivity of quadratic embeddings for
connected graphs, and the Baskoro–Obata complete-graph lower bound and rigidity theorem
(`-2 / 3 ≤ G.qec` and `-1 < G.qec` whenever `G ≠ ⊤`, hence `G.qec = -1 ↔ G = ⊤`) under standard
Lean axioms.

Because Mathlib's `SimpleGraph.dist` vanishes on unreachable pairs of vertices, any disconnected
nontrivial finite graph admits an isometric embedding of `(⊥ : SimpleGraph (Fin 2))` and
satisfies `0 ≤ G.qec`; consequently, `SimpleGraph.neg_one_le_qec`,
`SimpleGraph.neg_two_div_three_le_qec_of_ne_top`, `SimpleGraph.neg_one_lt_qec_of_ne_top`, and
`SimpleGraph.qec_eq_neg_one_iff` hold unconditionally for all finite graphs on at least two
vertices without requiring `G.Connected`.

## Main declarations

- **Base-case QEC evaluations (`SimpleGraph`)**: `qec_eq_zero_of_subsingleton`, `qec_bot`,
  `qec_top`.
- **Quadratic-embedding functoriality & injectivity (`SimpleGraph`)**:
  `IsQuadraticEmbedding.comp_iso`, `IsQuadraticEmbedding.comp_linearIsometry`,
  `IsQuadraticEmbedding.isOfQEClass`, `IsQuadraticEmbedding.qec_nonpos`,
  `Connected.injective_of_isQuadraticEmbedding`.
- **Baskoro–Obata lower bound & complete-graph rigidity (`SimpleGraph`)**: `neg_one_le_qec`,
  `neg_two_div_three_le_qec_of_ne_top`, `neg_one_lt_qec_of_ne_top`, `qec_eq_neg_one_iff`.
- **Non-vacuity & sharpness witnesses (`SimpleGraph`)**: `qec_top_fin_three`, `qec_top_fin_one`,
  `not_qec_top_fin_one`, `not_injective_isQuadraticEmbedding_bot_fin_two`.
-/

public section

universe u

namespace SimpleGraph

/-! ### 1. Base Cases, Functoriality, and Connected Injectivity -/

section BaseAndFunctoriality

private lemma dist_bot_eq_zero {V : Type*} (u v : V) : (⊥ : SimpleGraph V).dist u v = 0 := by
  rw [dist_eq_zero_iff_eq_or_not_reachable]
  by_cases huv : u = v
  · exact .inl huv
  · refine .inr fun h ↦ huv ?_
    obtain ⟨p⟩ := h
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (by simp)

/-- On any subsingleton vertex type `V`, `qecSphere V` is empty and hence `G.qec = 0`. -/
theorem qec_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : G.qec = 0 := by
  have hempty : qecSphere V = ∅ := by
    ext f
    simp only [mem_qecSphere_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hf1 hf2
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      have huniv : (Finset.univ : Finset V) = {v₀} := by
        ext v; simp [Subsingleton.elim v v₀]
      rw [huniv, Finset.sum_singleton] at hf1 hf2
      rw [hf2, zero_pow two_ne_zero] at hf1
      exact zero_ne_one hf1
    · have : IsEmpty V := not_nonempty_iff.mp hV
      simp at hf1
  rw [qec_def, hempty, Set.image_empty, Real.sSup_empty]

/-- The empty graph `(⊥ : SimpleGraph V)` has quadratic embedding constant `0`. -/
theorem qec_bot {V : Type*} [Fintype V] : (⊥ : SimpleGraph V).qec = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact (⊥ : SimpleGraph V).qec_eq_zero_of_subsingleton
  · have hD : (⊥ : SimpleGraph V).distanceMatrix ℝ = 0 := by
      ext u v
      simp [distanceMatrix_apply]
    refine le_antisymm (qec_le_iff.mpr fun f _ ↦ by simp [hD]) ?_
    obtain ⟨f, -, hfeq⟩ := (⊥ : SimpleGraph V).exists_mem_qecSphere_eq_qec
    simp only [hD, Matrix.zero_mulVec, dotProduct_zero] at hfeq
    exact hfeq.le

/-- Every finite complete graph `(⊤ : SimpleGraph V)` on at least `2` vertices has quadratic
embedding constant `-1`. -/
theorem qec_top {V : Type*} [Fintype V] [Nontrivial V] : (⊤ : SimpleGraph V).qec = -1 := by
  rw [← completeGraph_eq_top V]
  exact qec_completeGraph

/-- Pullback of a quadratic embedding along a graph isomorphism `e : G ≃g H`. -/
theorem IsQuadraticEmbedding.comp_iso {V W E : Type*} [SeminormedAddCommGroup E]
    {G : SimpleGraph V} {H : SimpleGraph W} {φ : W → E}
    (hφ : H.IsQuadraticEmbedding φ) (e : G ≃g H) :
    G.IsQuadraticEmbedding (φ ∘ e) := fun x y ↦ by
  simpa [e.dist_eq x y] using hφ (e x) (e y)

/-- Postcomposition of a quadratic embedding with a linear isometry `L : E →ₗᵢ[𝕜] F`. -/
theorem IsQuadraticEmbedding.comp_linearIsometry {V 𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    {G : SimpleGraph V} {φ : V → E} (hφ : G.IsQuadraticEmbedding φ) (L : E →ₗᵢ[𝕜] F) :
    G.IsQuadraticEmbedding (L ∘ φ) := fun x y ↦ by
  simp only [Function.comp_apply, ← map_sub, L.norm_map]
  exact hφ x y

/-- Any finite graph admitting a quadratic embedding into a real inner product space `E` (in any
universe) belongs to `SimpleGraph.IsOfQEClass`. -/
theorem IsQuadraticEmbedding.isOfQEClass {V : Type u} {E : Type*} [Finite V]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} {φ : V → E}
    (hφ : G.IsQuadraticEmbedding φ) : G.IsOfQEClass :=
  isOfQEClass_iff_isConditionallyNegDef_distanceMatrix.mpr
    hφ.isConditionallyNegDef_distanceMatrix

/-- Any finite graph admitting a quadratic embedding into a real inner product space satisfies
`G.qec ≤ 0`. -/
theorem IsQuadraticEmbedding.qec_nonpos {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : SimpleGraph V} {φ : V → E}
    (hφ : G.IsQuadraticEmbedding φ) : G.qec ≤ 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [G.qec_eq_zero_of_subsingleton]
  · exact isConditionallyNegDef_distanceMatrix_iff_qec_le_zero.mp
      hφ.isConditionallyNegDef_distanceMatrix

/-- Every quadratic embedding of a connected graph into a seminormed group is injective. -/
theorem Connected.injective_of_isQuadraticEmbedding {V E : Type*} [SeminormedAddCommGroup E]
    {G : SimpleGraph V} (hG : G.Connected) {φ : V → E} (hφ : G.IsQuadraticEmbedding φ) :
    Function.Injective φ := by
  intro x y hxy
  have hnorm : ‖φ x - φ y‖ ^ 2 = 0 := by simp [hxy]
  rw [hφ x y, Nat.cast_eq_zero] at hnorm
  exact (hG.dist_eq_zero_iff).mp hnorm

end BaseAndFunctoriality

/-! ### 2. Baskoro–Obata Complete-Graph Lower Bound and Rigidity -/

section BaskoroObataRigidity

private lemma zero_le_qec_of_not_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) : 0 ≤ G.qec := by
  have hnot : ¬ G.Preconnected := fun hp ↦ hG ⟨hp⟩
  simp only [Preconnected, not_forall] at hnot
  obtain ⟨u, v, huv_not⟩ := hnot
  have huv : u ≠ v := fun heq ↦ huv_not (heq ▸ Reachable.refl u)
  let e : Fin 2 ↪ V := ⟨fun i ↦ if i = 0 then u else v, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [huv.symm]⟩
  have hdist : ∀ i j : Fin 2, G.dist (e i) (e j) = (⊥ : SimpleGraph (Fin 2)).dist i j := by
    intro i j
    rw [dist_bot_eq_zero, dist_eq_zero_iff_eq_or_not_reachable]
    fin_cases i <;> fin_cases j
    · exact .inl rfl
    · exact .inr huv_not
    · exact .inr fun hr ↦ huv_not hr.symm
    · exact .inl rfl
  have hle := qec_le_of_dist_eq (G := (⊥ : SimpleGraph (Fin 2))) (H := G) e hdist
  rwa [qec_bot] at hle

/-- Every finite simple graph on at least `2` vertices satisfies `-1 ≤ G.qec`. -/
theorem neg_one_le_qec {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    -1 ≤ G.qec := by
  by_cases hconn : G.Connected
  · exact hconn.neg_one_le_qec
  · exact le_trans (by norm_num) (zero_le_qec_of_not_connected hconn)

/-- **Baskoro–Obata gap theorem**: every non-complete finite simple graph `G ≠ ⊤` on at least `2`
vertices satisfies `-2 / 3 ≤ G.qec`, obtained by isometrically embedding `pathGraph 3` along a
shortest path when `G` is connected and `(⊥ : SimpleGraph (Fin 2))` otherwise. -/
theorem neg_two_div_three_le_qec_of_ne_top {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) : (-2 / 3 : ℝ) ≤ G.qec := by
  by_cases hconn : G.Connected
  · have hex : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra! hall
      apply hG
      ext a b
      simp only [top_adj]
      exact ⟨G.ne_of_adj, hall a b⟩
    obtain ⟨a, b, hab, hnadj⟩ := hex
    have hgt1 : 1 < G.dist a b := hconn.one_lt_dist_of_ne_of_not_adj hab hnadj
    obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (u := a) (v := b) (by omega)
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ v _ hadj₁ p₁ =>
      cases p₁ with
      | nil => exact absurd hadj₁ hnadj
      | @cons _ w _ hadj₂ p₂ =>
        have haw : a ≠ w := by
          intro heq
          subst heq
          have hle := G.dist_le p₂
          simp only [Walk.length_cons] at hp
          omega
        have hnadj_aw : ¬ G.Adj a w := by
          intro hadj_aw
          have hle := G.dist_le (.cons hadj_aw p₂)
          simp only [Walk.length_cons] at hle hp
          omega
        have hav : a ≠ v := G.ne_of_adj hadj₁
        have hvw : v ≠ w := G.ne_of_adj hadj₂
        let f : Fin 3 → V := fun i ↦ if i.val = 0 then a else if i.val = 1 then v else w
        let e : Fin 3 ↪ V := ⟨f, fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by
            first | exact hav | exact hav.symm | exact haw | exact haw.symm |
              exact hvw | exact hvw.symm)⟩
        have hdist_aw : G.dist a w = 2 := by
          have hle : G.dist a w ≤ 2 := G.dist_le (.cons hadj₁ (.cons hadj₂ .nil))
          have hlt : 1 < G.dist a w :=
            (hadj₁.reachable.trans hadj₂.reachable).one_lt_dist_of_ne_of_not_adj haw hnadj_aw
          omega
        have hdist : ∀ i j : Fin 3, G.dist (e i) (e j) = (pathGraph 3).dist i j := by
          intro i j
          rw [dist_pathGraph]
          fin_cases i <;> fin_cases j
          · simp
          · simpa [e, f] using dist_eq_one_iff_adj.mpr hadj₁
          · simpa [e, f] using hdist_aw
          · simpa [e, f] using dist_eq_one_iff_adj.mpr hadj₁.symm
          · simp
          · simpa [e, f] using dist_eq_one_iff_adj.mpr hadj₂
          · simpa [e, f] using (G.dist_comm (u := w) (v := a)).trans hdist_aw
          · simpa [e, f] using dist_eq_one_iff_adj.mpr hadj₂.symm
          · simp
        have hle := qec_le_of_dist_eq (G := pathGraph 3) (H := G) e hdist
        rwa [qec_pathGraph_three] at hle
  · exact le_trans (by norm_num) (zero_le_qec_of_not_connected hconn)

/-- Every non-complete finite simple graph `G ≠ ⊤` on at least `2` vertices satisfies
`-1 < G.qec`. -/
theorem neg_one_lt_qec_of_ne_top {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) : -1 < G.qec :=
  lt_of_lt_of_le (by norm_num) (neg_two_div_three_le_qec_of_ne_top hG)

/-- **Baskoro–Obata complete-graph rigidity theorem**: on any nontrivial finite vertex type `V`,
`G.qec = -1` if and only if `G = ⊤`. -/
theorem qec_eq_neg_one_iff {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} :
    G.qec = -1 ↔ G = ⊤ :=
  ⟨fun h ↦ by_contra fun hne ↦ absurd h (neg_one_lt_qec_of_ne_top hne).ne',
   fun h ↦ h ▸ qec_top⟩

end BaskoroObataRigidity

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `(⊤ : SimpleGraph (Fin 3)).qec = -1`. -/
theorem qec_top_fin_three : (⊤ : SimpleGraph (Fin 3)).qec = -1 :=
  qec_top

/-- Boundary witness: on `Fin 1`, `qecSphere (Fin 1) = ∅` and `(⊤ : SimpleGraph (Fin 1)).qec = 0`.
-/
theorem qec_top_fin_one : (⊤ : SimpleGraph (Fin 1)).qec = 0 :=
  qec_eq_zero_of_subsingleton _

/-- Sharpness witness showing `[Nontrivial V]` is essential in `qec_top` and `qec_eq_neg_one_iff`.
-/
theorem not_qec_top_fin_one : (⊤ : SimpleGraph (Fin 1)).qec ≠ -1 := by
  rw [qec_top_fin_one]
  norm_num

/-- Sharpness witness showing `Connected` is essential in
`Connected.injective_of_isQuadraticEmbedding`: the constant zero map is a non-injective
quadratic embedding of `(⊥ : SimpleGraph (Fin 2))` into `ℝ`. -/
theorem not_injective_isQuadraticEmbedding_bot_fin_two :
    ∃ φ : Fin 2 → ℝ, (⊥ : SimpleGraph (Fin 2)).IsQuadraticEmbedding φ ∧
      ¬ Function.Injective φ :=
  ⟨fun _ ↦ 0, fun x y ↦ by simp,
    fun hinj ↦ by
      have h01 : (0 : Fin 2) = 1 := hinj rfl
      exact absurd h01 (by decide)⟩

end Witnesses

end SimpleGraph
