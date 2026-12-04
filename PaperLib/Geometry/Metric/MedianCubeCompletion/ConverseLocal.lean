/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.MedianCubeCompletion.FourCycleComplex

/-!
# Local Combinatorial Conditions from $\mathrm{CAT}(0)$ Cube Completions

This module proves (under standard Lean axioms) the local half of the converse direction of
**Chepoi's Theorem**: if a connected simple graph `G` has a $\mathrm{CAT}(0)$ piecewise-Euclidean
cube completion `PaperLib.SimpleGraph.CubeCompletion G`, then:

1. `G` is triangle-free (`PaperLib.SimpleGraph.triangle_free_of_isCATZeroSpace_cubeCompletion`),
2. `PaperLib.SimpleGraph.fourCycleSquareComplex G` has no two distinct squares sharing consecutive
   edges (`PaperLib.SimpleGraph.noSharedConsecutiveEdges_of_isCATZeroSpace_cubeCompletion`), and
3. `PaperLib.SimpleGraph.fourCycleSquareComplex G` satisfies the $3$-cube link flag condition
   (`PaperLib.SimpleGraph.threeSquareCyclesSpanCube_of_isCATZeroSpace_cubeCompletion`).

We also provide canonical edge-segment points `PaperLib.SimpleGraph.CubeCompletion.edgePt` and
their elementary distance and vertex-height formulas, which are reused by
`PaperLib.Geometry.Metric.MedianCubeCompletion.Chepoi` to prove simple connectivity via
$\mathrm{CAT}(0)$ geodesic contraction.

## Main declarations

- `PaperLib.SimpleGraph.CubeCompletion.edgePt`: canonical unit-speed edge segment point in
  `PaperLib.SimpleGraph.CubeCompletion G`.
- `PaperLib.SimpleGraph.triangle_free_of_isCATZeroSpace_cubeCompletion`: triangle-freeness of `G`
  when `PaperLib.SimpleGraph.CubeCompletion G` is $\mathrm{CAT}(0)$.
- `PaperLib.SimpleGraph.noSharedConsecutiveEdges_of_isCATZeroSpace_cubeCompletion`: absence of two
  distinct squares sharing two consecutive edges in
  `PaperLib.SimpleGraph.fourCycleSquareComplex G`.
- `PaperLib.SimpleGraph.threeSquareCyclesSpanCube_of_isCATZeroSpace_cubeCompletion`: $3$-cube link
  flag condition for `PaperLib.SimpleGraph.fourCycleSquareComplex G`.

## References

- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- H.-J. Bandelt and V. Chepoi, *Metric graph theory and geometry: a survey*, Contemp. Math. 453
  (2008), 49–86.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Set
open scoped BigOperators
open PaperLib (SquareComplex)

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Edge Points, Square Points, and Lipschitz Bounds -/

section EdgeAndSquarePoints

universe u

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Canonical $1$-cube embedding of an edge `G.Adj u v` into `V`. -/
@[expose] def CubeCompletion.edgeEmb {u v : V} (hadj : G.Adj u v) : (Fin 1 → Bool) ↪ V :=
  ⟨fun a ↦ if a 0 then v else u, fun a b hab ↦ funext fun i ↦ by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    cases ha : a 0 <;> cases hb : b 0
    · rfl
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
      exact False.elim (hadj.ne hab)
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
      exact False.elim (hadj.ne hab.symm)
    · rfl⟩

lemma CubeCompletion.edgeEmb_apply {u v : V} (hadj : G.Adj u v) (a : Fin 1 → Bool) :
    CubeCompletion.edgeEmb hadj a = if a 0 then v else u := rfl

lemma CubeCompletion.isInducedCube_edgeEmb {u v : V} (hadj : G.Adj u v) :
    IsInducedCube G (CubeCompletion.edgeEmb hadj) := by
  intro a b
  constructor
  · intro h
    refine ⟨0, funext fun i ↦ ?_⟩
    have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [PaperLib.CubicalComplex.flipCoord_self]
    rw [CubeCompletion.edgeEmb_apply, CubeCompletion.edgeEmb_apply] at h
    cases ha : a 0 <;> cases hb : b 0
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h
      exact False.elim (G.loopless.irrefl u h)
    · rfl
    · rfl
    · simp only [ha, hb, ↓reduceIte] at h
      exact False.elim (G.loopless.irrefl v h)
  · rintro ⟨i, rfl⟩
    have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [CubeCompletion.edgeEmb_apply, CubeCompletion.edgeEmb_apply,
      PaperLib.CubicalComplex.flipCoord_self]
    cases ha : a 0
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hadj
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hadj.symm

/-- The point at parameter `t ∈ [0, 1]` along the edge `G.Adj u v` in `CubeCompletion G`. -/
@[expose] noncomputable def CubeCompletion.edgePt {u v : V} (hadj : G.Adj u v) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : CubeCompletion G :=
  ⟨cubePoint (CubeCompletion.edgeEmb hadj) (fun _ ↦ t),
    ⟨1, CubeCompletion.edgeEmb hadj, fun _ ↦ t, CubeCompletion.isInducedCube_edgeEmb hadj,
      fun _ ↦ ht, rfl⟩⟩

lemma CubeCompletion.edgePt_zero {u v : V} (hadj : G.Adj u v) :
    CubeCompletion.edgePt hadj 0 (left_mem_Icc.2 zero_le_one) = CubeCompletion.vertex u := by
  apply CubeCompletion.ext
  have h1 : (CubeCompletion.vertex (G := G) u).weight =
      cubePoint (CubeCompletion.edgeEmb hadj)
        (fun i ↦ if (fun _ : Fin 1 ↦ false) i then 1 else 0) :=
    CubeCompletion.vertex_weight_eq_cubePoint (CubeCompletion.edgeEmb hadj) (fun _ ↦ false)
  simpa only [CubeCompletion.edgePt, Bool.false_eq_true, ↓reduceIte] using h1.symm

lemma CubeCompletion.edgePt_one {u v : V} (hadj : G.Adj u v) :
    CubeCompletion.edgePt hadj 1 (right_mem_Icc.2 zero_le_one) = CubeCompletion.vertex v := by
  apply CubeCompletion.ext
  have h1 : (CubeCompletion.vertex (G := G) v).weight =
      cubePoint (CubeCompletion.edgeEmb hadj)
        (fun i ↦ if (fun _ : Fin 1 ↦ true) i then 1 else 0) :=
    CubeCompletion.vertex_weight_eq_cubePoint (CubeCompletion.edgeEmb hadj) (fun _ ↦ true)
  simpa only [CubeCompletion.edgePt, ↓reduceIte] using h1.symm

lemma CubeCompletion.chainDist_edgePt_le {u v : V} (hadj : G.Adj u v) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    CubeCompletion.chainDist (CubeCompletion.edgePt hadj t₁ ht₁)
      (CubeCompletion.edgePt hadj t₂ ht₂) ≤ |t₁ - t₂| := by
  have hst : CubeCompletion.CubeStep (CubeCompletion.edgePt hadj t₁ ht₁)
      (CubeCompletion.edgePt hadj t₂ ht₂) |t₁ - t₂| := by
    refine ⟨1, CubeCompletion.edgeEmb hadj, fun _ ↦ t₁, fun _ ↦ t₂,
      CubeCompletion.isInducedCube_edgeEmb hadj, fun _ ↦ ht₁, fun _ ↦ ht₂, rfl, rfl, ?_⟩
    simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  exact CubeCompletion.chainDist_le_of_hasChain (.single hst)

lemma CubeCompletion.vertexHeight_edgePt {u v : V} (hadj : G.Adj u v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    CubeCompletion.vertexHeight u (CubeCompletion.edgePt hadj t ht) = t := by
  have h := CubeCompletion.vertexHeight_eq_finset_sup (CubeCompletion.isInducedCube_edgeEmb hadj)
    (fun _ ↦ ht) (x := CubeCompletion.edgePt hadj t ht) rfl (fun _ ↦ false)
  change CubeCompletion.vertexHeight u (CubeCompletion.edgePt hadj t ht) = _ at h
  rw [h]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.fold_singleton,
    CubeCompletion.relCoord_def, Bool.false_eq_true, ↓reduceIte, max_eq_left ht.1]

lemma CubeCompletion.vertexHeight_edgePt_tgt {u v : V} (hadj : G.Adj u v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    CubeCompletion.vertexHeight v (CubeCompletion.edgePt hadj t ht) = 1 - t := by
  have h := CubeCompletion.vertexHeight_eq_finset_sup (CubeCompletion.isInducedCube_edgeEmb hadj)
    (fun _ ↦ ht) (x := CubeCompletion.edgePt hadj t ht) rfl (fun _ ↦ true)
  change CubeCompletion.vertexHeight v (CubeCompletion.edgePt hadj t ht) = _ at h
  rw [h]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.fold_singleton,
    CubeCompletion.relCoord_def, ↓reduceIte, max_eq_left (sub_nonneg.2 ht.2)]

private lemma edgeCoord_edgePt_self {u v : V} (hadj : G.Adj u v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlt : t < 1) :
    CubeCompletion.edgeCoord u v (CubeCompletion.edgePt hadj t ht) = t := by
  have hpos : 0 < (CubeCompletion.edgePt hadj t ht).weight
      (CubeCompletion.edgeEmb hadj (fun _ ↦ false)) := by
    change 0 < cubePoint (CubeCompletion.edgeEmb hadj) (fun _ ↦ t)
      (CubeCompletion.edgeEmb hadj (fun _ ↦ false))
    rw [cubePoint_apply_eq]
    simp only [cubeProdWeight_def, Fin.prod_univ_one, Bool.false_eq_true, ↓reduceIte]
    linarith
  have h := CubeCompletion.edgeCoord_eq_relCoord (φ := CubeCompletion.edgeEmb hadj)
    (fun _ ↦ ht) (x := CubeCompletion.edgePt hadj t ht) rfl hpos 0
  have hv :
      CubeCompletion.edgeEmb hadj (PaperLib.CubicalComplex.flipCoord (fun _ ↦ false) 0) = v := by
    rw [CubeCompletion.edgeEmb_apply, PaperLib.CubicalComplex.flipCoord_self]; rfl
  rw [hv] at h
  change CubeCompletion.edgeCoord u v (CubeCompletion.edgePt hadj t ht) = _ at h
  simpa only [CubeCompletion.relCoord_def, Bool.false_eq_true, ↓reduceIte] using h

private lemma edgeCoord_edgePt_of_ne {u v w : V} (hadj : G.Adj u v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hwv : w ≠ v) (huw : G.Adj u w) :
    CubeCompletion.edgeCoord u w (CubeCompletion.edgePt hadj t ht) = 0 := by
  refine CubeCompletion.edgeCoord_eq_zero_of_not_mem (φ := CubeCompletion.edgeEmb hadj)
    (x := CubeCompletion.edgePt hadj t ht) rfl ?_
  rintro ⟨a, ha⟩
  rw [CubeCompletion.edgeEmb_apply] at ha
  cases h0 : a 0
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at ha; exact huw.ne ha
  · simp only [h0, ↓reduceIte] at ha; exact hwv ha.symm

private lemma chainDist_vertex_adj (hconn : G.Connected) {u v : V} (hadj : G.Adj u v) :
    CubeCompletion.chainDist (CubeCompletion.vertex (G := G) u)
      (CubeCompletion.vertex (G := G) v) = 1 := by
  apply le_antisymm
  · rw [← CubeCompletion.edgePt_zero hadj, ← CubeCompletion.edgePt_one hadj]
    have hle := CubeCompletion.chainDist_edgePt_le hadj
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simpa only [zero_sub, abs_neg, abs_one] using hle
  · have hvh := CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn u
      (CubeCompletion.vertex u) (CubeCompletion.vertex v)
    have h0 : CubeCompletion.vertexHeight u (CubeCompletion.vertex (G := G) u) = 0 := by
      rw [← CubeCompletion.edgePt_zero hadj, CubeCompletion.vertexHeight_edgePt hadj]
    have h1 : CubeCompletion.vertexHeight u (CubeCompletion.vertex (G := G) v) = 1 :=
      CubeCompletion.vertexHeight_eq_one_of_not_mem_supp (by
        rw [CubeCompletion.mem_supp_iff, CubeCompletion.vertex_weight_of_ne hadj.ne.symm]
        exact lt_irrefl 0)
    rw [h0, h1] at hvh
    simpa only [zero_sub, abs_neg, abs_one] using hvh

private def sqEmb {u v₁ w v₂ : V}
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) : (Fin 2 → Bool) ↪ V :=
  ⟨fun a ↦ if a 0 then (if a 1 then w else v₁) else (if a 1 then v₂ else u),
    fun a b hab ↦ funext fun i ↦ by
      have h0 : a 0 = b 0 ∧ a 1 = b 1 := by
        cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;>
          simp only [ha0, ha1, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at hab
        · exact ⟨rfl, rfl⟩
        · exact False.elim (h4.ne.symm hab)
        · exact False.elim (h1.ne hab)
        · exact False.elim (huw hab)
        · exact False.elim (h4.ne hab)
        · exact ⟨rfl, rfl⟩
        · exact False.elim (hv hab.symm)
        · exact False.elim (h3.ne.symm hab)
        · exact False.elim (h1.ne.symm hab)
        · exact False.elim (hv hab)
        · exact ⟨rfl, rfl⟩
        · exact False.elim (h2.ne hab)
        · exact False.elim (huw hab.symm)
        · exact False.elim (h3.ne hab)
        · exact False.elim (h2.ne.symm hab)
        · exact ⟨rfl, rfl⟩
      fin_cases i
      · exact h0.1
      · exact h0.2⟩

private lemma sqEmb_apply {u v₁ w v₂ : V}
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) (a : Fin 2 → Bool) :
    sqEmb h1 h2 h3 h4 hv huw a =
      if a 0 then (if a 1 then w else v₁) else (if a 1 then v₂ else u) := rfl

private lemma isInducedCube_sqEmb {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) :
    IsInducedCube G (sqEmb h1 h2 h3 h4 hv huw) := by
  intro a b
  constructor
  · intro hadj
    rw [sqEmb_apply, sqEmb_apply] at hadj
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;>
      simp only [ha0, ha1, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at hadj
    · exact False.elim (G.loopless.irrefl u hadj)
    · refine ⟨1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · refine ⟨0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · exact False.elim (htri h1 h2 hadj)
    · refine ⟨1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · exact False.elim (G.loopless.irrefl v₂ hadj)
    · exact False.elim (htri h4 h1 hadj)
    · refine ⟨0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · refine ⟨0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · exact False.elim (htri h1.symm h4.symm hadj)
    · exact False.elim (G.loopless.irrefl v₁ hadj)
    · refine ⟨1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · exact False.elim (htri h2.symm h1.symm hadj)
    · refine ⟨0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · refine ⟨1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha0, ha1, hb0, hb1]
    · exact False.elim (G.loopless.irrefl w hadj)
  · rintro ⟨i, rfl⟩
    rw [sqEmb_apply, sqEmb_apply]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [PaperLib.CubicalComplex.flipCoord_self,
        PaperLib.CubicalComplex.flipCoord_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      cases a 0 <;> cases a 1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      · exact h1
      · exact h3.symm
      · exact h1.symm
      · exact h3
    · rw [PaperLib.CubicalComplex.flipCoord_ne _ (by decide : (0 : Fin 2) ≠ 1),
        PaperLib.CubicalComplex.flipCoord_self]
      cases a 0 <;> cases a 1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      · exact h4.symm
      · exact h4
      · exact h2
      · exact h2.symm

private noncomputable def sqPt {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) : CubeCompletion G :=
  ⟨cubePoint (sqEmb h1 h2 h3 h4 hv huw) ![t₁, t₂],
    ⟨2, sqEmb h1 h2 h3 h4 hv huw, ![t₁, t₂], isInducedCube_sqEmb htri h1 h2 h3 h4 hv huw,
      fun i ↦ by fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one], rfl⟩⟩

private lemma sqPt_zero_right {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) :
    sqPt htri h1 h2 h3 h4 hv huw ht₁ (left_mem_Icc.2 zero_le_one) =
      CubeCompletion.edgePt h1 t₁ ht₁ := by
  apply CubeCompletion.ext; ext x
  change cubePoint (sqEmb h1 h2 h3 h4 hv huw) ![t₁, 0] x =
    cubePoint (CubeCompletion.edgeEmb h1) (fun _ ↦ t₁) x
  by_cases hx : x ∈ Set.range (CubeCompletion.edgeEmb h1)
  · obtain ⟨a, rfl⟩ := hx
    have hmem : CubeCompletion.edgeEmb h1 a =
        sqEmb h1 h2 h3 h4 hv huw (fun i ↦ if i = 0 then a 0 else false) := by
      rw [CubeCompletion.edgeEmb_apply, sqEmb_apply]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10, Bool.false_eq_true]
    rw [cubePoint_apply_eq, hmem, cubePoint_apply_eq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [cubeProdWeight_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, h10, Bool.false_eq_true, sub_zero, mul_one]
  · rw [cubePoint_apply_of_not_mem _ _ hx]
    by_cases hxs : x ∈ Set.range (sqEmb h1 h2 h3 h4 hv huw)
    · obtain ⟨b, rfl⟩ := hxs
      rw [cubePoint_apply_eq]
      cases hb1 : b 1
      · exfalso; apply hx
        refine ⟨fun _ ↦ b 0, ?_⟩
        rw [CubeCompletion.edgeEmb_apply, sqEmb_apply, hb1]
        cases b 0 <;> rfl
      · simp only [cubeProdWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          hb1, ↓reduceIte, mul_zero]
    · rw [cubePoint_apply_of_not_mem _ _ hxs]

private lemma sqPt_zero_left {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₂ : ℝ} (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    sqPt htri h1 h2 h3 h4 hv huw (left_mem_Icc.2 zero_le_one) ht₂ =
      CubeCompletion.edgePt h4.symm t₂ ht₂ := by
  apply CubeCompletion.ext; ext x
  change cubePoint (sqEmb h1 h2 h3 h4 hv huw) ![0, t₂] x =
    cubePoint (CubeCompletion.edgeEmb h4.symm) (fun _ ↦ t₂) x
  by_cases hx : x ∈ Set.range (CubeCompletion.edgeEmb h4.symm)
  · obtain ⟨a, rfl⟩ := hx
    have hmem : CubeCompletion.edgeEmb h4.symm a =
        sqEmb h1 h2 h3 h4 hv huw (fun i ↦ if i = 1 then a 0 else false) := by
      rw [CubeCompletion.edgeEmb_apply, sqEmb_apply]
      simp only [zero_ne_one, ↓reduceIte, Bool.false_eq_true]
    rw [cubePoint_apply_eq, hmem, cubePoint_apply_eq]
    simp only [cubeProdWeight_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true, sub_zero, one_mul,
      Fin.isValue, zero_ne_one]
  · rw [cubePoint_apply_of_not_mem _ _ hx]
    by_cases hxs : x ∈ Set.range (sqEmb h1 h2 h3 h4 hv huw)
    · obtain ⟨b, rfl⟩ := hxs
      rw [cubePoint_apply_eq]
      cases hb0 : b 0
      · exfalso; apply hx
        refine ⟨fun _ ↦ b 1, ?_⟩
        rw [CubeCompletion.edgeEmb_apply, sqEmb_apply, hb0]
        cases b 1 <;> rfl
      · simp only [cubeProdWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          hb0, ↓reduceIte, zero_mul]
    · rw [cubePoint_apply_of_not_mem _ _ hxs]

private lemma chainDist_sqPt_le {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ s₁ s₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) :
    CubeCompletion.chainDist (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂)
      (sqPt htri h1 h2 h3 h4 hv huw hs₁ hs₂) ≤
      Real.sqrt ((t₁ - s₁) ^ 2 + (t₂ - s₂) ^ 2) := by
  have hst : CubeCompletion.CubeStep (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂)
      (sqPt htri h1 h2 h3 h4 hv huw hs₁ hs₂)
      (Real.sqrt ((t₁ - s₁) ^ 2 + (t₂ - s₂) ^ 2)) := by
    refine ⟨2, sqEmb h1 h2 h3 h4 hv huw, ![t₁, t₂], ![s₁, s₂],
      isInducedCube_sqEmb htri h1 h2 h3 h4 hv huw,
      fun i ↦ by fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one],
      fun i ↦ by fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one],
      rfl, rfl, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact CubeCompletion.chainDist_le_of_hasChain (.single hst)

private lemma sqPt_weight_corner {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂).weight w = t₁ * t₂ := by
  have h := cubePoint_apply_eq (sqEmb h1 h2 h3 h4 hv huw) ![t₁, t₂] (fun _ ↦ true)
  change (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂).weight w = _ at h
  rw [h]
  simp only [cubeProdWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte]

private lemma vertexHeight_sqPt_le {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    CubeCompletion.vertexHeight u (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) ≤ max t₁ t₂ := by
  have h := CubeCompletion.vertexHeight_eq_finset_sup
    (isInducedCube_sqEmb htri h1 h2 h3 h4 hv huw)
    (t := ![t₁, t₂])
    (fun i ↦ by fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one])
    (x := sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) rfl (fun _ ↦ false)
  change CubeCompletion.vertexHeight u (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) = _ at h
  rw [h, Finset.fold_max_le]
  refine ⟨le_trans ht₁.1 (le_max_left _ _), fun i _ ↦ ?_⟩
  fin_cases i
  · simp only [CubeCompletion.relCoord_def, Bool.false_eq_true, ↓reduceIte]
    exact le_max_left _ _
  · simp only [CubeCompletion.relCoord_def, Bool.false_eq_true, ↓reduceIte]
    exact le_max_right _ _

private lemma edgeCoord_sqPt_left {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (hlt1 : t₁ < 1) (hlt2 : t₂ < 1) :
    CubeCompletion.edgeCoord u v₁ (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) = t₁ := by
  have hpos : 0 < (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂).weight
      (sqEmb h1 h2 h3 h4 hv huw (fun _ ↦ false)) := by
    change 0 < cubePoint (sqEmb h1 h2 h3 h4 hv huw) ![t₁, t₂]
      (sqEmb h1 h2 h3 h4 hv huw (fun _ ↦ false))
    rw [cubePoint_apply_eq]
    simp only [cubeProdWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, ↓reduceIte]
    exact mul_pos (by linarith) (by linarith)
  have h := CubeCompletion.edgeCoord_eq_relCoord
    (φ := sqEmb h1 h2 h3 h4 hv huw) (t := ![t₁, t₂])
    (fun i ↦ by fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one])
    (x := sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) rfl hpos 0
  have hv₁ :
      sqEmb h1 h2 h3 h4 hv huw (PaperLib.CubicalComplex.flipCoord (fun _ ↦ false) 0) = v₁ := by
    rw [sqEmb_apply, PaperLib.CubicalComplex.flipCoord_self,
      PaperLib.CubicalComplex.flipCoord_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  rw [hv₁] at h
  change CubeCompletion.edgeCoord u v₁ (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) = _ at h
  simpa only [CubeCompletion.relCoord_def, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_zero] using h

private lemma edgeCoord_sqPt_right {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (hlt1 : t₁ < 1) (hlt2 : t₂ < 1) :
    CubeCompletion.edgeCoord u v₂ (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) = t₂ := by
  have hpos : 0 < (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂).weight
      (sqEmb h1 h2 h3 h4 hv huw (fun _ ↦ false)) := by
    change 0 < cubePoint (sqEmb h1 h2 h3 h4 hv huw) ![t₁, t₂]
      (sqEmb h1 h2 h3 h4 hv huw (fun _ ↦ false))
    rw [cubePoint_apply_eq]
    simp only [cubeProdWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, ↓reduceIte]
    exact mul_pos (by linarith) (by linarith)
  have h := CubeCompletion.edgeCoord_eq_relCoord
    (φ := sqEmb h1 h2 h3 h4 hv huw) (t := ![t₁, t₂])
    (fun i ↦ by fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one])
    (x := sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) rfl hpos 1
  have hv₂ :
      sqEmb h1 h2 h3 h4 hv huw (PaperLib.CubicalComplex.flipCoord (fun _ ↦ false) 1) = v₂ := by
    rw [sqEmb_apply, PaperLib.CubicalComplex.flipCoord_ne _ (by decide : (0 : Fin 2) ≠ 1),
      PaperLib.CubicalComplex.flipCoord_self]
    rfl
  rw [hv₂] at h
  change CubeCompletion.edgeCoord u v₂ (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) = _ at h
  simpa only [CubeCompletion.relCoord_def, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_one, Matrix.cons_val_zero] using h

private lemma edgeCoord_sqPt_of_ne {u v₁ w v₂ v₃ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (hv₃₁ : v₃ ≠ v₁) (hv₃₂ : v₃ ≠ v₂) (huv₃ : G.Adj u v₃) :
    CubeCompletion.edgeCoord u v₃ (sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) = 0 := by
  refine CubeCompletion.edgeCoord_eq_zero_of_not_mem (φ := sqEmb h1 h2 h3 h4 hv huw)
    (x := sqPt htri h1 h2 h3 h4 hv huw ht₁ ht₂) rfl ?_
  rintro ⟨a, ha⟩
  rw [sqEmb_apply] at ha
  cases ha0 : a 0 <;> cases ha1 : a 1 <;>
    simp only [ha0, ha1, Bool.false_eq_true, ↓reduceIte] at ha
  · exact huv₃.ne ha
  · exact hv₃₂ ha.symm
  · exact hv₃₁ ha.symm
  · exact htri h1 h2 (ha ▸ huv₃)

private lemma abs_add_le_sqrt2_mul_sqrt_sum {n : ℕ} (f : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    |f i| + |f j| ≤ Real.sqrt 2 * Real.sqrt (∑ k : Fin n, f k ^ 2) := by
  have h1 : f i ^ 2 + f j ^ 2 ≤ ∑ k : Fin n, f k ^ 2 := by
    have hpair : ∑ k ∈ ({i, j} : Finset (Fin n)), f k ^ 2 = f i ^ 2 + f j ^ 2 :=
      Finset.sum_pair hij
    rw [← hpair]
    exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (f k)
  have hsq : (|f i| + |f j|) ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt (∑ k : Fin n, f k ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (f k))]
    have : (|f i| - |f j|) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs (f i), sq_abs (f j)]
  have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (∑ k : Fin n, f k ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (f i), abs_nonneg (f j)]

private lemma abs_sub_le_sqrt2_of_hasChain {u : V} {f : CubeCompletion G → ℝ}
    (hlip : ∀ a b r, u ∈ a.supp → u ∈ b.supp →
      CubeCompletion.CubeStep a b r → |f a - f b| ≤ Real.sqrt 2 * r)
    {x y : CubeCompletion G} {L : ℝ} (hc : CubeCompletion.HasChain x y L)
    (hvh : CubeCompletion.vertexHeight u x + L < 1) :
    |f x - f y| ≤ Real.sqrt 2 * L := by
  induction hc with
  | refl a => simp only [sub_self, abs_zero, mul_zero, le_refl]
  | @cons a b c r L' hst hc' ih =>
    have hr0 : 0 ≤ r := CubeCompletion.cubeStep_nonneg hst
    have hL'0 : 0 ≤ L' := hc'.nonneg
    have hva : CubeCompletion.vertexHeight u a < 1 := by linarith
    have hstep_vh := CubeCompletion.abs_vertexHeight_sub_le_of_cubeStep u hst
    have hvb : CubeCompletion.vertexHeight u b + L' < 1 := by
      linarith [(abs_le.1 hstep_vh).1]
    have hvb1 : CubeCompletion.vertexHeight u b < 1 := by linarith
    have hu_a : u ∈ a.supp := CubeCompletion.vertexHeight_lt_one_iff.1 hva
    have hu_b : u ∈ b.supp := CubeCompletion.vertexHeight_lt_one_iff.1 hvb1
    have h1 := hlip a b r hu_a hu_b hst
    have h2 := ih hvb
    calc |f a - f c| = |(f a - f b) + (f b - f c)| := by ring_nf
      _ ≤ |f a - f b| + |f b - f c| := abs_add_le _ _
      _ ≤ Real.sqrt 2 * r + Real.sqrt 2 * L' := add_le_add h1 h2
      _ = Real.sqrt 2 * (r + L') := by ring

private lemma sqrt2_div_four_le_chainDist (hconn : G.Connected) {u : V}
    {f : CubeCompletion G → ℝ}
    (hlip : ∀ a b r, u ∈ a.supp → u ∈ b.supp →
      CubeCompletion.CubeStep a b r → |f a - f b| ≤ Real.sqrt 2 * r)
    {x y : CubeCompletion G} (hvx : CubeCompletion.vertexHeight u x ≤ 1 / 4)
    (hfg : |f x - f y| = 1 / 2) :
    Real.sqrt 2 / 4 ≤ CubeCompletion.chainDist x y := by
  refine le_csInf (CubeCompletion.exists_hasChain_of_connected hconn x y) fun L hL ↦ ?_
  by_cases hbig : (1 : ℝ) / 2 ≤ L
  · have hs2 : Real.sqrt 2 ≤ 2 := by
      have hsq : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    linarith
  · push Not at hbig
    have hlipL := abs_sub_le_sqrt2_of_hasChain hlip hL (by linarith)
    rw [hfg] at hlipL
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]

private lemma edgeCoord_diff_lipschitz {u v₁ v₂ : V} (hv : v₁ ≠ v₂)
    (hu1 : G.Adj u v₁) (hu2 : G.Adj u v₂) :
    ∀ (a b : CubeCompletion G) (r : ℝ), u ∈ a.supp → u ∈ b.supp →
      CubeCompletion.CubeStep a b r →
      |(CubeCompletion.edgeCoord u v₁ a - CubeCompletion.edgeCoord u v₂ a) -
        (CubeCompletion.edgeCoord u v₁ b - CubeCompletion.edgeCoord u v₂ b)| ≤
        Real.sqrt 2 * r := by
  intro a b r hua hub ⟨n, φ, ta, tb, hφ, hta, htb, ha, hb, hr⟩
  rw [hr]
  have hua' : u ∈ Set.range φ := by
    by_contra hn
    rw [CubeCompletion.mem_supp_iff, ha, cubePoint_apply_of_not_mem _ _ hn] at hua
    exact lt_irrefl 0 hua
  obtain ⟨a₀, ha₀⟩ := hua'
  have hpos_a : 0 < a.weight (φ a₀) := ha₀.symm ▸ hua
  have hpos_b : 0 < b.weight (φ a₀) := ha₀.symm ▸ hub
  have hcoord : ∀ {v : V}, G.Adj u v →
      (∃ i : Fin n, φ (PaperLib.CubicalComplex.flipCoord a₀ i) = v ∧
        CubeCompletion.edgeCoord u v a = CubeCompletion.relCoord a₀ ta i ∧
        CubeCompletion.edgeCoord u v b = CubeCompletion.relCoord a₀ tb i) ∨
      (CubeCompletion.edgeCoord u v a = 0 ∧ CubeCompletion.edgeCoord u v b = 0) := by
    intro v hadj
    by_cases hm : v ∈ Set.range φ
    · obtain ⟨b₀, hb₀⟩ := hm
      obtain ⟨i, hi⟩ := (hφ a₀ b₀).1 (ha₀.symm ▸ hb₀.symm ▸ hadj)
      have hfi : φ (PaperLib.CubicalComplex.flipCoord a₀ i) = v := hi ▸ hb₀
      refine Or.inl ⟨i, hfi, ?_, ?_⟩
      · have h := CubeCompletion.edgeCoord_eq_relCoord hta ha hpos_a i
        rwa [ha₀, hfi] at h
      · have h := CubeCompletion.edgeCoord_eq_relCoord htb hb hpos_b i
        rwa [ha₀, hfi] at h
    · exact Or.inr ⟨CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hm,
        CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hm⟩
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr_nn : 0 ≤ Real.sqrt (∑ i : Fin n, (ta i - tb i) ^ 2) := Real.sqrt_nonneg _
  rcases hcoord hu1 with ⟨i₁, hi₁, ha₁, hb₁⟩ | ⟨ha₁, hb₁⟩ <;>
    rcases hcoord hu2 with ⟨i₂, hi₂, ha₂, hb₂⟩ | ⟨ha₂, hb₂⟩
  · have hne : i₁ ≠ i₂ := fun heq ↦ hv (hi₁.symm.trans (heq ▸ hi₂))
    rw [ha₁, hb₁, ha₂, hb₂]
    calc |(CubeCompletion.relCoord a₀ ta i₁ - CubeCompletion.relCoord a₀ ta i₂) -
            (CubeCompletion.relCoord a₀ tb i₁ - CubeCompletion.relCoord a₀ tb i₂)|
        = |(CubeCompletion.relCoord a₀ ta i₁ - CubeCompletion.relCoord a₀ tb i₁) -
            (CubeCompletion.relCoord a₀ ta i₂ - CubeCompletion.relCoord a₀ tb i₂)| := by
          ring_nf
      _ ≤ |CubeCompletion.relCoord a₀ ta i₁ - CubeCompletion.relCoord a₀ tb i₁| +
            |CubeCompletion.relCoord a₀ ta i₂ - CubeCompletion.relCoord a₀ tb i₂| :=
          abs_sub _ _
      _ ≤ |ta i₁ - tb i₁| + |ta i₂ - tb i₂| :=
          add_le_add (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₁).le
            (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₂).le
      _ ≤ Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (ta i - tb i) ^ 2) :=
          abs_add_le_sqrt2_mul_sqrt_sum (fun i ↦ ta i - tb i) hne
  · rw [ha₁, hb₁, ha₂, hb₂, sub_zero, sub_zero]
    exact (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₁).le.trans
      ((CubeCompletion.abs_coord_le_sqrt_sum (fun i ↦ ta i - tb i) i₁).trans
        (le_mul_of_one_le_left hsr_nn h1le))
  · rw [ha₁, hb₁, ha₂, hb₂, zero_sub, zero_sub, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg, abs_sub_comm]
    exact (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₂).le.trans
      ((CubeCompletion.abs_coord_le_sqrt_sum (fun i ↦ ta i - tb i) i₂).trans
        (le_mul_of_one_le_left hsr_nn h1le))
  · rw [ha₁, hb₁, ha₂, hb₂, sub_zero, sub_self, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hsr_nn

private lemma dist_edgePt_sq_midpoints (hconn : G.Connected) {u v₁ w v₂ : V}
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h1 : G.Adj u v₁) (h2 : G.Adj v₁ w) (h3 : G.Adj w v₂) (h4 : G.Adj v₂ u)
    (hv : v₁ ≠ v₂) (huw : u ≠ w) :
    let hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let he : (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let x := CubeCompletion.edgePt h1 (1 / 4) hq
    let y := CubeCompletion.edgePt h4.symm (1 / 4) hq
    let m := sqPt htri h1 h2 h3 h4 hv huw he he
    CubeCompletion.chainDist x y = Real.sqrt 2 / 4 ∧
      CubeCompletion.chainDist x m = Real.sqrt 2 / 8 ∧
      CubeCompletion.chainDist m y = Real.sqrt 2 / 8 := by
  intro hq he x y m
  have hsqrt : Real.sqrt ((1 / 4 - 1 / 8 : ℝ) ^ 2 + (0 - 1 / 8 : ℝ) ^ 2) = Real.sqrt 2 / 8 := by
    have h1' : (1 / 4 - 1 / 8 : ℝ) ^ 2 + (0 - 1 / 8 : ℝ) ^ 2 = 2 / 64 := by ring
    have hs64 : Real.sqrt 64 = 8 := by
      have h64 : (64 : ℝ) = 8 ^ 2 := by norm_num
      rw [h64, Real.sqrt_sq (by norm_num)]
    rw [h1', Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), hs64]
  have hxm : CubeCompletion.chainDist x m ≤ Real.sqrt 2 / 8 := by
    dsimp only [x, m]
    rw [← sqPt_zero_right htri h1 h2 h3 h4 hv huw hq]
    exact (chainDist_sqPt_le htri h1 h2 h3 h4 hv huw hq (left_mem_Icc.2 zero_le_one) he he).trans_eq
      hsqrt
  have hmy : CubeCompletion.chainDist m y ≤ Real.sqrt 2 / 8 := by
    dsimp only [y, m]
    rw [CubeCompletion.chainDist_comm, ← sqPt_zero_left htri h1 h2 h3 h4 hv huw hq]
    have hsqrt2 : Real.sqrt ((0 - 1 / 8 : ℝ) ^ 2 + (1 / 4 - 1 / 8 : ℝ) ^ 2) =
        Real.sqrt 2 / 8 := by
      rw [add_comm]; exact hsqrt
    exact (chainDist_sqPt_le htri h1 h2 h3 h4 hv huw (left_mem_Icc.2 zero_le_one) hq he he).trans_eq
      hsqrt2
  have hxy_ge : Real.sqrt 2 / 4 ≤ CubeCompletion.chainDist x y := by
    refine sqrt2_div_four_le_chainDist hconn (u := u)
      (f := fun p ↦ CubeCompletion.edgeCoord u v₁ p - CubeCompletion.edgeCoord u v₂ p)
      (edgeCoord_diff_lipschitz hv h1 h4.symm) ?_ ?_
    · rw [CubeCompletion.vertexHeight_edgePt h1 hq]
    · rw [edgeCoord_edgePt_self h1 hq (by norm_num),
        edgeCoord_edgePt_of_ne h1 hq hv.symm h4.symm,
        edgeCoord_edgePt_of_ne h4.symm hq hv h1,
        edgeCoord_edgePt_self h4.symm hq (by norm_num)]
      norm_num
  have htri_d := CubeCompletion.chainDist_triangle hconn x m y
  refine ⟨by linarith, by linarith, by linarith⟩

end EdgeAndSquarePoints

/-! ### 2. Local Combinatorial Conditions from $\mathrm{CAT}(0)$ -/

section LocalConditions

universe u

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- If `CubeCompletion G` is $\mathrm{CAT}(0)$ (for connected `G`), then `G` is triangle-free. -/
theorem triangle_free_of_isCATZeroSpace_cubeCompletion (hconn : G.Connected)
    (hcat : let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G))
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := by
  let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
  have : TauCeti.IsCATZeroSpace (CubeCompletion G) := hcat
  intro hac
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let m : CubeCompletion G := CubeCompletion.edgePt hab (1 / 2) hhalf
  have hd_ab : Dist.dist (CubeCompletion.vertex (G := G) a) (CubeCompletion.vertex b) = 1 :=
    chainDist_vertex_adj hconn hab
  have hd_ac : Dist.dist (CubeCompletion.vertex (G := G) a) (CubeCompletion.vertex c) = 1 :=
    chainDist_vertex_adj hconn hac
  have hd_bc : Dist.dist (CubeCompletion.vertex (G := G) b) (CubeCompletion.vertex c) = 1 :=
    chainDist_vertex_adj hconn hbc
  have h_am_le : Dist.dist (CubeCompletion.vertex (G := G) a) m ≤ 1 / 2 := by
    change CubeCompletion.chainDist (CubeCompletion.vertex a) m ≤ 1 / 2
    rw [← CubeCompletion.edgePt_zero hab]
    have hle := CubeCompletion.chainDist_edgePt_le hab (left_mem_Icc.2 zero_le_one) hhalf
    simpa only [zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hle
  have h_mb_le : Dist.dist m (CubeCompletion.vertex (G := G) b) ≤ 1 / 2 := by
    change CubeCompletion.chainDist m (CubeCompletion.vertex b) ≤ 1 / 2
    rw [← CubeCompletion.edgePt_one hab]
    have hle := CubeCompletion.chainDist_edgePt_le hab hhalf (right_mem_Icc.2 zero_le_one)
    have hval : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
    rwa [hval] at hle
  have h_am : Dist.dist (CubeCompletion.vertex (G := G) a) m =
      Dist.dist (CubeCompletion.vertex (G := G) a) (CubeCompletion.vertex b) / 2 := by
    have htr := _root_.dist_triangle (CubeCompletion.vertex (G := G) a) m (CubeCompletion.vertex b)
    linarith
  have h_mb : Dist.dist m (CubeCompletion.vertex (G := G) b) =
      Dist.dist (CubeCompletion.vertex (G := G) a) (CubeCompletion.vertex b) / 2 := by
    have htr := _root_.dist_triangle (CubeCompletion.vertex (G := G) a) m (CubeCompletion.vertex b)
    linarith
  have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half h_am h_mb
    (CubeCompletion.vertex (G := G) c)
  have hc_not_supp : c ∉ m.supp := by
    rw [CubeCompletion.mem_supp_iff]
    have hnot : c ∉ Set.range (CubeCompletion.edgeEmb hab) := by
      rintro ⟨x, hx⟩
      rw [CubeCompletion.edgeEmb_apply] at hx
      cases hx0 : x 0 <;> simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hx
      · exact hac.ne hx
      · exact hbc.ne hx
    change ¬ 0 < cubePoint (CubeCompletion.edgeEmb hab) (fun _ ↦ 1 / 2) c
    rw [cubePoint_apply_of_not_mem _ _ hnot]; exact lt_irrefl 0
  have hcm_ge : 1 ≤ Dist.dist (CubeCompletion.vertex (G := G) c) m := by
    have hvh := CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn c
      (CubeCompletion.vertex c) m
    have hc0 : CubeCompletion.vertexHeight c (CubeCompletion.vertex (G := G) c) = 0 := by
      rw [← CubeCompletion.edgePt_zero hbc.symm, CubeCompletion.vertexHeight_edgePt hbc.symm]
    have hc1 : CubeCompletion.vertexHeight c m = 1 :=
      CubeCompletion.vertexHeight_eq_one_of_not_mem_supp hc_not_supp
    rw [hc0, hc1] at hvh
    change 1 ≤ CubeCompletion.chainDist (CubeCompletion.vertex c) m
    simpa only [zero_sub, abs_neg, abs_one] using hvh
  rw [_root_.dist_comm (CubeCompletion.vertex (G := G) c) (CubeCompletion.vertex a),
    _root_.dist_comm (CubeCompletion.vertex (G := G) c) (CubeCompletion.vertex b),
    hd_ac, hd_bc, hd_ab] at hcn
  nlinarith

/-- If `CubeCompletion G` is $\mathrm{CAT}(0)$ (for connected `G`), then `fourCycleSquareComplex G`
satisfies `NoSharedConsecutiveEdges`. -/
theorem noSharedConsecutiveEdges_of_isCATZeroSpace_cubeCompletion (hconn : G.Connected)
    (hcat : let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G)) :
    (fourCycleSquareComplex G).NoSharedConsecutiveEdges := by
  let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
  have : TauCeti.IsCATZeroSpace (CubeCompletion G) := hcat
  have htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c :=
    fun hab hbc ↦ triangle_free_of_isCATZeroSpace_cubeCompletion hconn hcat hab hbc
  rw [(fourCycleSquareComplex G).noSharedConsecutiveEdges_iff_corner_eq]
  intro e₁ e₂ e₃ e₄ e₃' e₄' hsq1 hsq2
  rcases hsq1 with ⟨h12, h23, h34, h41, hne13, hne24⟩
  rcases hsq2 with ⟨_, h23', h34', h41', _, hne24'⟩
  change e₁.dst = e₂.src at h12
  change e₂.dst = e₃.src at h23
  change e₃.dst = e₄.src at h34
  change e₄.dst = e₁.src at h41
  change e₁.src ≠ e₃.src at hne13
  change e₂.src ≠ e₄.src at hne24
  change e₂.dst = e₃'.src at h23'
  change e₃'.dst = e₄'.src at h34'
  change e₄'.dst = e₁.src at h41'
  change e₂.src ≠ e₄'.src at hne24'
  set u := e₂.src
  set v₁ := e₁.src
  set v₂ := e₂.dst
  set w := e₄.src
  set w' := e₄'.src
  have hu1 : G.Adj u v₁ := (h12 ▸ e₁.adj).symm
  have hu2 : G.Adj u v₂ := e₂.adj
  have h1w : G.Adj v₁ w := (h41 ▸ e₄.adj).symm
  have h2w : G.Adj w v₂ := (h23 ▸ h34 ▸ e₃.adj).symm
  have h1w' : G.Adj v₁ w' := (h41' ▸ e₄'.adj).symm
  have h2w' : G.Adj w' v₂ := (h23' ▸ h34' ▸ e₃'.adj).symm
  change w = w'
  by_contra hne_w
  have hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have he : (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let x := CubeCompletion.edgePt hu1 (1 / 4) hq
  let y := CubeCompletion.edgePt hu2 (1 / 4) hq
  let m₁ := sqPt htri hu1 h1w h2w hu2.symm (h23.symm ▸ hne13) hne24 he he
  let m₂ := sqPt htri hu1 h1w' h2w' hu2.symm (h23.symm ▸ hne13) hne24' he he
  obtain ⟨hd_xy, hd_xm1, hd_m1y⟩ :=
    dist_edgePt_sq_midpoints hconn htri hu1 h1w h2w hu2.symm (h23.symm ▸ hne13) hne24
  obtain ⟨_, hd_xm2, hd_m2y⟩ :=
    dist_edgePt_sq_midpoints hconn htri hu1 h1w' h2w' hu2.symm (h23.symm ▸ hne13) hne24'
  have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
    (x := x) (y := y) (m := m₁)
    (by change CubeCompletion.chainDist x m₁ = CubeCompletion.chainDist x y / 2; linarith)
    (by change CubeCompletion.chainDist m₁ y = CubeCompletion.chainDist x y / 2; linarith) m₂
  have hm2x : Dist.dist m₂ x = Real.sqrt 2 / 8 := by rw [_root_.dist_comm]; exact hd_xm2
  have hm2y : Dist.dist m₂ y = Real.sqrt 2 / 8 := hd_m2y
  have hxy' : Dist.dist x y = Real.sqrt 2 / 4 := hd_xy
  rw [hm2x, hm2y, hxy'] at hcn
  have hd0 : Dist.dist m₂ m₁ = 0 := by
    have hnn : 0 ≤ Dist.dist m₂ m₁ := dist_nonneg
    nlinarith
  have hm_eq : m₂ = m₁ := dist_eq_zero.1 hd0
  have hw1 : m₁.weight w = (1 / 8 : ℝ) * (1 / 8) :=
    sqPt_weight_corner htri hu1 h1w h2w hu2.symm (h23.symm ▸ hne13) hne24 he he
  have hw2 : m₂.weight w = 0 := by
    change cubePoint (sqEmb hu1 h1w' h2w' hu2.symm (h23.symm ▸ hne13) hne24')
      ![1 / 8, 1 / 8] w = 0
    refine cubePoint_apply_of_not_mem _ _ ?_
    rintro ⟨a, ha⟩
    rw [sqEmb_apply] at ha
    cases ha0 : a 0 <;> cases ha1 : a 1 <;>
      simp only [ha0, ha1, Bool.false_eq_true, ↓reduceIte] at ha
    · exact hne24 ha
    · exact h2w.ne.symm ha
    · exact h1w.ne ha
    · exact hne_w ha.symm
  have hwt := congrArg (fun p : CubeCompletion G ↦ p.weight w) hm_eq
  rw [hw2, hw1] at hwt
  norm_num at hwt

/-- If `CubeCompletion G` is $\mathrm{CAT}(0)$ (for connected `G`), then `fourCycleSquareComplex G`
satisfies the $3$-cube link flag condition `ThreeSquareCyclesSpanCube`. -/
theorem threeSquareCyclesSpanCube_of_isCATZeroSpace_cubeCompletion (hconn : G.Connected)
    (hcat : let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G)) :
    (fourCycleSquareComplex G).ThreeSquareCyclesSpanCube := by
  let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
  have : TauCeti.IsCATZeroSpace (CubeCompletion G) := hcat
  have htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj a c :=
    fun hab hbc ↦ triangle_free_of_isCATZeroSpace_cubeCompletion hconn hcat hab hbc
  have hNoSh := noSharedConsecutiveEdges_of_isCATZeroSpace_cubeCompletion hconn hcat
  intro e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ hs12 hs23 hs13
  set u := e₁.src
  set v₁ := e₁.dst; set v₂ := e₂.dst; set v₃ := e₃.dst
  set w₁₂ := f₁₂.dst; set w₂₃ := f₂₃.dst; set w₁₃ := f₁₃.dst
  have hf12_src : f₁₂.src = v₁ := hs12.1.symm
  have hf21_tgt : f₂₁.dst = w₁₂ := hs12.2.1.symm
  have hf21_src : f₂₁.src = v₂ := hs12.2.2.1
  have he2_src : e₂.src = u := hs12.2.2.2.1
  have hv12 : v₁ ≠ v₂ := by
    have h := hs12.2.2.2.2.2; change f₁₂.src ≠ v₂ at h; rwa [hf12_src] at h
  have hw12_u : u ≠ w₁₂ := by
    have h := hs12.2.2.2.2.1; change u ≠ f₂₁.dst at h; rwa [hf21_tgt] at h
  have hf23_src : f₂₃.src = v₂ := hs23.1.symm
  have hf32_tgt : f₃₂.dst = w₂₃ := hs23.2.1.symm
  have hf32_src : f₃₂.src = v₃ := hs23.2.2.1
  have he3_src : e₃.src = u := hs23.2.2.2.1.trans he2_src
  have hv23 : v₂ ≠ v₃ := by
    have h := hs23.2.2.2.2.2; change f₂₃.src ≠ v₃ at h; rwa [hf23_src] at h
  have hw23_u : u ≠ w₂₃ := by
    have h := hs23.2.2.2.2.1; change e₂.src ≠ f₃₂.dst at h; rwa [he2_src, hf32_tgt] at h
  have hf13_src : f₁₃.src = v₁ := hs13.1.symm
  have hf31_tgt : f₃₁.dst = w₁₃ := hs13.2.1.symm
  have hf31_src : f₃₁.src = v₃ := hs13.2.2.1
  have hv13 : v₁ ≠ v₃ := by
    have h := hs13.2.2.2.2.2; change f₁₃.src ≠ v₃ at h; rwa [hf13_src] at h
  have hw13_u : u ≠ w₁₃ := by
    have h := hs13.2.2.2.2.1; change u ≠ f₃₁.dst at h; rwa [hf31_tgt] at h
  have hau1 : G.Adj u v₁ := e₁.adj
  have hau2 : G.Adj u v₂ := he2_src ▸ e₂.adj
  have hau3 : G.Adj u v₃ := he3_src ▸ e₃.adj
  have ha1_12 : G.Adj v₁ w₁₂ := hf12_src ▸ f₁₂.adj
  have ha2_12 : G.Adj v₂ w₁₂ := hf21_src ▸ hf21_tgt ▸ f₂₁.adj
  have ha2_23 : G.Adj v₂ w₂₃ := hf23_src ▸ f₂₃.adj
  have ha3_23 : G.Adj v₃ w₂₃ := hf32_src ▸ hf32_tgt ▸ f₃₂.adj
  have ha1_13 : G.Adj v₁ w₁₃ := hf13_src ▸ f₁₃.adj
  have ha3_13 : G.Adj v₃ w₁₃ := hf31_src ▸ hf31_tgt ▸ f₃₁.adj
  have hex_cube : ∃ (n : ℕ) (φ : (Fin n → Bool) ↪ V), IsInducedCube G φ ∧
      u ∈ Set.range φ ∧ v₁ ∈ Set.range φ ∧
      v₂ ∈ Set.range φ ∧ v₃ ∈ Set.range φ := by
    by_contra hno
    push Not at hno
    have hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have he : (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let x := CubeCompletion.edgePt hau1 (1 / 4) hq
    let y := CubeCompletion.edgePt hau2 (1 / 4) hq
    let z := CubeCompletion.edgePt hau3 (1 / 4) hq
    let m₁₂ := sqPt htri hau1 ha1_12 ha2_12.symm hau2.symm hv12 hw12_u he he
    obtain ⟨hd_xy, hd_xm, hd_my⟩ :=
      dist_edgePt_sq_midpoints hconn htri hau1 ha1_12 ha2_12.symm hau2.symm hv12 hw12_u
    obtain ⟨hd_xz, _, _⟩ :=
      dist_edgePt_sq_midpoints hconn htri hau1 ha1_13 ha3_13.symm hau3.symm hv13 hw13_u
    obtain ⟨hd_yz, _, _⟩ :=
      dist_edgePt_sq_midpoints hconn htri hau2 ha2_23 ha3_23.symm hau3.symm hv23 hw23_u
    have hlip : ∀ (a b : CubeCompletion G) (r : ℝ), u ∈ a.supp → u ∈ b.supp →
        CubeCompletion.CubeStep a b r →
        |(CubeCompletion.edgeCoord u v₁ a + CubeCompletion.edgeCoord u v₂ a -
            CubeCompletion.edgeCoord u v₃ a) -
          (CubeCompletion.edgeCoord u v₁ b + CubeCompletion.edgeCoord u v₂ b -
            CubeCompletion.edgeCoord u v₃ b)| ≤ Real.sqrt 2 * r := by
      intro a b r hua hub ⟨n, φ, ta, tb, hφ, hta, htb, ha, hb, hr⟩
      rw [hr]
      have hua' : u ∈ Set.range φ := by
        by_contra hn
        rw [CubeCompletion.mem_supp_iff, ha, cubePoint_apply_of_not_mem _ _ hn] at hua
        exact lt_irrefl 0 hua
      obtain ⟨a₀, ha₀⟩ := hua'
      have hpos_a : 0 < a.weight (φ a₀) := ha₀.symm ▸ hua
      have hpos_b : 0 < b.weight (φ a₀) := ha₀.symm ▸ hub
      have hnot_all : v₁ ∉ Set.range φ ∨ v₂ ∉ Set.range φ ∨
          v₃ ∉ Set.range φ := by
        by_contra hall; push Not at hall
        exact hno n φ hφ ⟨a₀, ha₀⟩ hall.1 hall.2.1 hall.2.2
      have hcoord : ∀ v, v ∈ Set.range φ → G.Adj u v →
          ∃ i : Fin n, φ (PaperLib.CubicalComplex.flipCoord a₀ i) = v ∧
            CubeCompletion.edgeCoord u v a = CubeCompletion.relCoord a₀ ta i ∧
            CubeCompletion.edgeCoord u v b = CubeCompletion.relCoord a₀ tb i := by
        intro v ⟨b₀, hb₀⟩ hadj
        obtain ⟨i, hi⟩ := (hφ a₀ b₀).1 (ha₀.symm ▸ hb₀.symm ▸ hadj)
        have hfi : φ (PaperLib.CubicalComplex.flipCoord a₀ i) = v := hi ▸ hb₀
        refine ⟨i, hfi, ?_, ?_⟩
        · have h := CubeCompletion.edgeCoord_eq_relCoord hta ha hpos_a i
          rwa [ha₀, hfi] at h
        · have h := CubeCompletion.edgeCoord_eq_relCoord htb hb hpos_b i
          rwa [ha₀, hfi] at h
      have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hsr_nn : 0 ≤ Real.sqrt (∑ i : Fin n, (ta i - tb i) ^ 2) := Real.sqrt_nonneg _
      have hpair_le : ∀ {w₁ w₂ : V}, w₁ ≠ w₂ → G.Adj u w₁ → G.Adj u w₂ →
          |CubeCompletion.edgeCoord u w₁ a - CubeCompletion.edgeCoord u w₁ b| +
            |CubeCompletion.edgeCoord u w₂ a - CubeCompletion.edgeCoord u w₂ b| ≤
            Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (ta i - tb i) ^ 2) := by
        intro w₁ w₂ hwne hw1 hw2
        by_cases hm1 : w₁ ∈ Set.range φ <;> by_cases hm2 : w₂ ∈ Set.range φ
        · obtain ⟨i₁, hi₁, ha₁, hb₁⟩ := hcoord w₁ hm1 hw1
          obtain ⟨i₂, hi₂, ha₂, hb₂⟩ := hcoord w₂ hm2 hw2
          have hne : i₁ ≠ i₂ := fun h ↦ hwne (hi₁.symm.trans (h ▸ hi₂))
          rw [ha₁, hb₁, ha₂, hb₂]
          exact (add_le_add (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₁).le
            (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₂).le).trans
            (abs_add_le_sqrt2_mul_sqrt_sum (fun i ↦ ta i - tb i) hne)
        · obtain ⟨i₁, _, ha₁, hb₁⟩ := hcoord w₁ hm1 hw1
          rw [ha₁, hb₁, CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hm2,
            CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hm2, sub_self, abs_zero, add_zero]
          exact (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₁).le.trans
            ((CubeCompletion.abs_coord_le_sqrt_sum (fun i ↦ ta i - tb i) i₁).trans
              (le_mul_of_one_le_left hsr_nn h1le))
        · obtain ⟨i₂, _, ha₂, hb₂⟩ := hcoord w₂ hm2 hw2
          rw [ha₂, hb₂, CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hm1,
            CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hm1, sub_self, abs_zero, zero_add]
          exact (CubeCompletion.abs_relCoord_sub_le a₀ ta tb i₂).le.trans
            ((CubeCompletion.abs_coord_le_sqrt_sum (fun i ↦ ta i - tb i) i₂).trans
              (le_mul_of_one_le_left hsr_nn h1le))
        · rw [CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hm1,
            CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hm1,
            CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hm2,
            CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hm2, sub_self, abs_zero, add_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) hsr_nn
      rcases hnot_all with hn1 | hn2 | hn3
      · rw [CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hn1,
          CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hn1, zero_add, zero_add]
        calc |(CubeCompletion.edgeCoord u v₂ a - CubeCompletion.edgeCoord u v₃ a) -
                (CubeCompletion.edgeCoord u v₂ b - CubeCompletion.edgeCoord u v₃ b)|
            = |(CubeCompletion.edgeCoord u v₂ a - CubeCompletion.edgeCoord u v₂ b) -
                (CubeCompletion.edgeCoord u v₃ a - CubeCompletion.edgeCoord u v₃ b)| := by
              ring_nf
          _ ≤ _ := (abs_sub _ _).trans (hpair_le hv23 hau2 hau3)
      · rw [CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hn2,
          CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hn2, add_zero, add_zero]
        calc |(CubeCompletion.edgeCoord u v₁ a - CubeCompletion.edgeCoord u v₃ a) -
                (CubeCompletion.edgeCoord u v₁ b - CubeCompletion.edgeCoord u v₃ b)|
            = |(CubeCompletion.edgeCoord u v₁ a - CubeCompletion.edgeCoord u v₁ b) -
                (CubeCompletion.edgeCoord u v₃ a - CubeCompletion.edgeCoord u v₃ b)| := by
              ring_nf
          _ ≤ _ := (abs_sub _ _).trans (hpair_le hv13 hau1 hau3)
      · rw [CubeCompletion.edgeCoord_eq_zero_of_not_mem ha hn3,
          CubeCompletion.edgeCoord_eq_zero_of_not_mem hb hn3, sub_zero, sub_zero]
        calc |(CubeCompletion.edgeCoord u v₁ a + CubeCompletion.edgeCoord u v₂ a) -
                (CubeCompletion.edgeCoord u v₁ b + CubeCompletion.edgeCoord u v₂ b)|
            = |(CubeCompletion.edgeCoord u v₁ a - CubeCompletion.edgeCoord u v₁ b) +
                (CubeCompletion.edgeCoord u v₂ a - CubeCompletion.edgeCoord u v₂ b)| := by
              ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (hpair_le hv12 hau1 hau2)
    have hzm_ge : Real.sqrt 2 / 4 ≤ Dist.dist z m₁₂ := by
      rw [_root_.dist_comm]
      refine sqrt2_div_four_le_chainDist hconn (u := u)
        (f := fun p ↦ CubeCompletion.edgeCoord u v₁ p + CubeCompletion.edgeCoord u v₂ p -
          CubeCompletion.edgeCoord u v₃ p) hlip ?_ ?_
      · exact (vertexHeight_sqPt_le htri hau1 ha1_12 ha2_12.symm hau2.symm hv12 hw12_u he he).trans
          (by norm_num)
      · rw [edgeCoord_sqPt_left htri hau1 ha1_12 ha2_12.symm hau2.symm hv12 hw12_u he he
            (by norm_num) (by norm_num),
          edgeCoord_sqPt_right htri hau1 ha1_12 ha2_12.symm hau2.symm hv12 hw12_u he he
            (by norm_num) (by norm_num),
          edgeCoord_sqPt_of_ne htri hau1 ha1_12 ha2_12.symm hau2.symm hv12 hw12_u he he
            hv13.symm hv23.symm hau3,
          edgeCoord_edgePt_of_ne hau3 hq hv13 hau1, edgeCoord_edgePt_of_ne hau3 hq hv23 hau2,
          edgeCoord_edgePt_self hau3 hq (by norm_num)]
        norm_num
    have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
      (x := x) (y := y) (m := m₁₂)
      (by change CubeCompletion.chainDist x m₁₂ = CubeCompletion.chainDist x y / 2; linarith)
      (by change CubeCompletion.chainDist m₁₂ y = CubeCompletion.chainDist x y / 2; linarith) z
    have hdzx : Dist.dist z x = Real.sqrt 2 / 4 := by rw [_root_.dist_comm]; exact hd_xz
    have hdzy : Dist.dist z y = Real.sqrt 2 / 4 := by rw [_root_.dist_comm]; exact hd_yz
    have hdxy : Dist.dist x y = Real.sqrt 2 / 4 := hd_xy
    rw [hdzx, hdzy, hdxy] at hcn
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hzm_sq : (Real.sqrt 2 / 4) ^ 2 ≤ Dist.dist z m₁₂ ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    nlinarith
  obtain ⟨n, φ, hφ, ⟨a₀, ha₀⟩, ⟨b₁, hb₁⟩,
    ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩ := hex_cube
  obtain ⟨i₁, rfl⟩ := (hφ a₀ b₁).1 (ha₀.symm ▸ hb₁.symm ▸ hau1)
  obtain ⟨i₂, rfl⟩ := (hφ a₀ b₂).1 (ha₀.symm ▸ hb₂.symm ▸ hau2)
  obtain ⟨i₃, rfl⟩ := (hφ a₀ b₃).1 (ha₀.symm ▸ hb₃.symm ▸ hau3)
  have hi12 : i₁ ≠ i₂ := fun h ↦ hv12 (hb₁.symm.trans (h ▸ hb₂))
  have hi23 : i₂ ≠ i₃ := fun h ↦ hv23 (hb₂.symm.trans (h ▸ hb₃))
  have hi13 : i₁ ≠ i₃ := fun h ↦ hv13 (hb₁.symm.trans (h ▸ hb₃))
  have hflip_comm : ∀ (a : Fin n → Bool) {i j : Fin n}, i ≠ j →
      PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a i) j =
        PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a j) i := by
    intro a i j hij; funext k
    by_cases hki : k = i
    · subst hki
      rw [PaperLib.CubicalComplex.flipCoord_ne _ hij, PaperLib.CubicalComplex.flipCoord_self,
        PaperLib.CubicalComplex.flipCoord_self, PaperLib.CubicalComplex.flipCoord_ne _ hij]
    · by_cases hkj : k = j
      · subst hkj
        rw [PaperLib.CubicalComplex.flipCoord_self,
          PaperLib.CubicalComplex.flipCoord_ne _ (Ne.symm hij),
          PaperLib.CubicalComplex.flipCoord_ne _ (Ne.symm hij),
          PaperLib.CubicalComplex.flipCoord_self]
      · rw [PaperLib.CubicalComplex.flipCoord_ne _ hkj, PaperLib.CubicalComplex.flipCoord_ne _ hki,
          PaperLib.CubicalComplex.flipCoord_ne _ hki, PaperLib.CubicalComplex.flipCoord_ne _ hkj]
  have hcorner : ∀ {i j : Fin n} (hij : i ≠ j) {va vb w : V}
      (hva : φ (PaperLib.CubicalComplex.flipCoord a₀ i) = va)
      (hvb : φ (PaperLib.CubicalComplex.flipCoord a₀ j) = vb)
      (ea eb fa fb : FourCycleEdge G)
      (_ : (fourCycleSquareComplex G).isSquare ea fa
        ((fourCycleSquareComplex G).opp fb) ((fourCycleSquareComplex G).opp eb)),
      ea.src = u → ea.dst = va → eb.src = u → eb.dst = vb → fa.dst = w →
      φ (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i) j) = w := by
    intro i j hij va vb w hva hvb ea eb fa fb hsq hea1 hea2 heb1 heb2 hfa2
    let c := PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i) j
    have hac : G.Adj va (φ c) := hva ▸ (hφ _ c).2 ⟨j, rfl⟩
    have hbc : G.Adj vb (φ c) := hvb ▸ (hφ _ c).2 ⟨i, hflip_comm a₀ hij⟩
    have huc : u ≠ φ c := fun heq ↦ by
      have := congrFun (φ.injective (ha₀.trans heq)) i
      simp only [c, PaperLib.CubicalComplex.flipCoord_ne _ hij,
        PaperLib.CubicalComplex.flipCoord_self] at this
      exact Bool.not_ne_self _ this.symm
    have hvab : va ≠ vb := by
      have h := hsq.2.2.2.2.2; change fa.src ≠ eb.dst at h
      have hfa1 : fa.src = va := hsq.1.symm.trans hea2
      rwa [hfa1, heb2] at h
    have hsq' : (fourCycleSquareComplex G).isSquare ((fourCycleSquareComplex G).opp ea) eb
        ⟨vb, φ c, hbc⟩ ((fourCycleSquareComplex G).opp ⟨va, φ c, hac⟩) :=
      ⟨hea1.trans heb1.symm, heb2, rfl, hea2.symm,
        by change ea.dst ≠ vb; rw [hea2]; exact hvab,
        by change eb.src ≠ φ c; rw [heb1]; exact huc⟩
    have hsq1' : (fourCycleSquareComplex G).isSquare ((fourCycleSquareComplex G).opp ea) eb
        fb ((fourCycleSquareComplex G).opp fa) := by
      simpa only [SquareComplex.opp_opp] using
        (fourCycleSquareComplex G).isSquare_rot_three ((fourCycleSquareComplex G).isSquare_rev hsq)
    have hcor := ((fourCycleSquareComplex G).noSharedConsecutiveEdges_iff_corner_eq.1 hNoSh)
      hsq' hsq1'
    change φ c = fa.dst at hcor
    exact hcor.trans hfa2
  have hw12_eq :
      φ (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i₁) i₂) = w₁₂ :=
    hcorner hi12 hb₁ hb₂ e₁ e₂ f₁₂ f₂₁ hs12 rfl rfl he2_src rfl rfl
  have hw23_eq :
      φ (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i₂) i₃) = w₂₃ :=
    hcorner hi23 hb₂ hb₃ e₂ e₃ f₂₃ f₃₂ hs23 he2_src rfl he3_src rfl rfl
  have hw13_eq :
      φ (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i₁) i₃) = w₁₃ :=
    hcorner hi13 hb₁ hb₃ e₁ e₃ f₁₃ f₃₁ hs13 rfl rfl he3_src rfl rfl
  set c := PaperLib.CubicalComplex.flipCoord
    (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i₁) i₂) i₃
  set m := φ c
  have hm_12 : G.Adj w₁₂ m := hw12_eq ▸ (hφ _ c).2 ⟨i₃, rfl⟩
  have hm_13 : G.Adj w₁₃ m := by
    rw [← hw13_eq]; refine (hφ _ c).2 ⟨i₂, ?_⟩
    exact hflip_comm _ hi23
  have hm_23 : G.Adj w₂₃ m := by
    rw [← hw23_eq]; refine (hφ _ c).2 ⟨i₁, ?_⟩
    dsimp only [c]
    calc PaperLib.CubicalComplex.flipCoord
            (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i₁) i₂) i₃
        = PaperLib.CubicalComplex.flipCoord
            (PaperLib.CubicalComplex.flipCoord
              (PaperLib.CubicalComplex.flipCoord a₀ i₂) i₁) i₃ := by
          rw [hflip_comm a₀ hi12]
      _ = PaperLib.CubicalComplex.flipCoord
            (PaperLib.CubicalComplex.flipCoord (PaperLib.CubicalComplex.flipCoord a₀ i₂) i₃) i₁ :=
          hflip_comm _ hi13
  have hv1_ne_m : v₁ ≠ m := fun heq ↦ by
    have := congrFun (φ.injective (hb₁.trans heq)) i₂
    simp only [c, PaperLib.CubicalComplex.flipCoord_ne _ hi23,
      PaperLib.CubicalComplex.flipCoord_self,
      PaperLib.CubicalComplex.flipCoord_ne _ hi12.symm] at this
    exact Bool.not_ne_self _ this.symm
  have hv2_ne_m : v₂ ≠ m := fun heq ↦ by
    have := congrFun (φ.injective (hb₂.trans heq)) i₁
    simp only [c, PaperLib.CubicalComplex.flipCoord_ne _ hi13,
      PaperLib.CubicalComplex.flipCoord_ne _ hi12, PaperLib.CubicalComplex.flipCoord_self] at this
    exact Bool.not_ne_self _ this.symm
  have hv3_ne_m : v₃ ≠ m := fun heq ↦ by
    have := congrFun (φ.injective (hb₃.trans heq)) i₁
    simp only [c, PaperLib.CubicalComplex.flipCoord_ne _ hi13,
      PaperLib.CubicalComplex.flipCoord_ne _ hi12, PaperLib.CubicalComplex.flipCoord_self] at this
    exact Bool.not_ne_self _ this.symm
  have hw_ne12_13 : w₁₂ ≠ w₁₃ := fun heq ↦ by
    have := congrFun (φ.injective (hw12_eq.trans (heq.trans hw13_eq.symm))) i₂
    simp only [PaperLib.CubicalComplex.flipCoord_self, PaperLib.CubicalComplex.flipCoord_ne _ hi23,
      PaperLib.CubicalComplex.flipCoord_ne _ hi12.symm] at this
    exact Bool.not_ne_self _ this
  have hw_ne12_23 : w₁₂ ≠ w₂₃ := fun heq ↦ by
    have := congrFun (φ.injective (hw12_eq.trans (heq.trans hw23_eq.symm))) i₁
    simp only [PaperLib.CubicalComplex.flipCoord_ne _ hi12, PaperLib.CubicalComplex.flipCoord_self,
      PaperLib.CubicalComplex.flipCoord_ne _ hi13] at this
    exact Bool.not_ne_self _ this
  have hw_ne13_23 : w₁₃ ≠ w₂₃ := fun heq ↦ by
    have := congrFun (φ.injective (hw13_eq.trans (heq.trans hw23_eq.symm))) i₁
    simp only [PaperLib.CubicalComplex.flipCoord_ne _ hi13, PaperLib.CubicalComplex.flipCoord_self,
      PaperLib.CubicalComplex.flipCoord_ne _ hi12] at this
    exact Bool.not_ne_self _ this
  refine ⟨⟨w₂₃, m, hm_23⟩, ⟨w₁₃, m, hm_13⟩, ⟨w₁₂, m, hm_12⟩,
    ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, hf13_src.trans hf12_src.symm,
      by change f₁₂.src ≠ m; rw [hf12_src]; exact hv1_ne_m,
      by change w₁₂ ≠ w₁₃; exact hw_ne12_13⟩
  · exact ⟨hf21_tgt, rfl, rfl, hf23_src.trans hf21_src.symm,
      by change f₂₁.src ≠ m; rw [hf21_src]; exact hv2_ne_m,
      by change w₁₂ ≠ w₂₃; exact hw_ne12_23⟩
  · exact ⟨hf31_tgt, rfl, hf32_tgt.symm, hf32_src.trans hf31_src.symm,
      by change f₃₁.src ≠ m; rw [hf31_src]; exact hv3_ne_m,
      by change w₁₃ ≠ f₃₂.dst; rw [hf32_tgt]; exact hw_ne13_23⟩

end LocalConditions

end PaperLib.SimpleGraph
