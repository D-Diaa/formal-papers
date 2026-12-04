/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AuslanderReiten.CoxeterMatrixADEGabriel.EulerCoxeterGabriel
public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.RepresentationTheory.Quiver.TypeA.Interval

import TauCeti.CategoryTheory.AlmostSplit.Components
import TauCeti.CategoryTheory.AlmostSplit.Ext
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.AuslanderReiten.Realization
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Finite

/-!
# Complete Auslander–Reiten Quiver Knitting on `A₃`

This module carries out the complete six-vertex Auslander–Reiten quiver knitting computation for
the canonical linearly oriented Dynkin quiver `TauCeti.LineQuiver 3` (`0 ⟶ 1 ⟶ 2`) over any
field `k`. Using the canonical interval representations `TauCeti.LineQuiver.intervalRep`, it
computes all `36` Hom-space dimensions and all `36` irreducible arrow multiplicities, proves that
the three explicit mesh complexes are almost-split sequences, and verifies the Auslander–Reiten
translation `τ` on all six vertices against the Coxeter matrix action. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.AuslanderReiten.a3Endpoints`: `Fin 6` endpoint parametrization of
  the six interval representations `[0, 0]`, `[1, 1]`, `[2, 2]`, `[0, 1]`, `[1, 2]`, `[0, 2]`.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3HasARArrow`: irreducible arrow relation on
  `Fin 6` for the Auslander–Reiten quiver of `A₃`.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3IntervalRep`: the `i`-th indecomposable
  interval representation of `TauCeti.LineQuiver 3` over a field `k`.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3IntervalHom`: canonical nonzero morphism
  `I[a, b] ⟶ I[c, d]` whenever `c ≤ a ≤ d ≤ b`.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3VertexEquiv`: explicit bijection
  `Fin 6 ≃ IrreducibleMorphismQuiver k (IsFinDim k (LineQuiver 3))`.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3ARSeqOne`,
  `PaperLib.RepresentationTheory.AuslanderReiten.a3ARSeqTwo`,
  `PaperLib.RepresentationTheory.AuslanderReiten.a3ARSeqThree`: the three Auslander–Reiten mesh
  short complexes of `A₃`.

## Main results

* `PaperLib.RepresentationTheory.AuslanderReiten.finrank_hom_intervalRep`: exact `Hom`-space
  dimension `0` or `1` between interval representations of `TauCeti.LineQuiver 3`.
* `PaperLib.RepresentationTheory.AuslanderReiten.card_a3_arQuiver_vertices`: the
  Auslander–Reiten quiver of `A₃` has `6` vertices.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3ARSeqs_isAlmostSplit`: all three explicit
  mesh complexes are almost-split sequences.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3_arArrow_card`: exact multiplicity `0` or `1`
  for all `36` ordered pairs of vertices in the Auslander–Reiten quiver of `A₃`.
* `PaperLib.RepresentationTheory.AuslanderReiten.a3_arTranslation_translate`: exact evaluation of
  `(arTranslation k (LineQuiver 3)).translate` on all `6` vertices and Coxeter matrix matching.
* `PaperLib.RepresentationTheory.AuslanderReiten.typeA3Quiver_sixIndecomp_arKnitting`: bundled
  knitting characterization combining vertex count, `Hom` dimensions, irreducible arrow counts,
  `τ`-action, and almost-split sequences.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Vol. 1: *Techniques of Representation Theory*, London Math. Soc. Student Texts 65,
  Cambridge University Press (2006), Chapters III–IV and Section VII.1, ISBN 978-0-521-58423-4.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press (1995), Sections IV.1, V.1, V.5,
  and VII.1, ISBN 978-0-521-41134-9.

## Tags

Auslander-Reiten quiver, Dynkin quiver, interval representation, almost-split sequence,
Coxeter matrix, knitting
-/

public section

namespace PaperLib.RepresentationTheory.AuslanderReiten

open _root_.Quiver CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators Matrix
open TauCeti (dimVector IsFinDim eulerForm titsForm QuiverRep arTranslation indecProjRep
  IsIrreducibleMorphism IrreducibleMorphismQuiver LineQuiver)
open RepresentationTheory.AzumayaCartanCoxeter (quiverCoxeterMatrix quiverCartanMatrix_apply
  eulerMatrix_apply)

universe u

section TypeA3ARQuiver

private def a3V (i : Fin 3) : LineQuiver 3 :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertex (SimpleGraph.pathGraph 3)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) i

private lemma a3V_eq_vertexEquiv (i : Fin 3) :
    a3V i = TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 3)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) i :=
  (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_apply _ _ i).symm

private def a3Idx (x : LineQuiver 3) : Fin 3 :=
  (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 3)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm x

private lemma a3Idx_a3V (i : Fin 3) : a3Idx (a3V i) = i :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex _ _ i

private lemma a3V_eq_iff (i j : Fin 3) : a3V i = a3V j ↔ i = j :=
  ⟨fun h ↦ by simpa [a3Idx_a3V] using congrArg a3Idx h, fun h ↦ h ▸ rfl⟩

private lemma lineThree_le_iff (u v : LineQuiver 3) : u ≤ v ↔ a3Idx u ≤ a3Idx v :=
  LineQuiver.le_iff u v

private lemma lineThree_ext {x y : LineQuiver 3} (h : a3Idx x = a3Idx y) : x = y :=
  (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 3)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm.injective h

private lemma lineThree_cases (x : LineQuiver 3) : x = a3V 0 ∨ x = a3V 1 ∨ x = a3V 2 := by
  obtain ⟨i, hi⟩ := (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 3)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).surjective x
  rw [← a3V_eq_vertexEquiv] at hi
  fin_cases i <;> [exact .inl hi.symm; exact .inr (.inl hi.symm); exact .inr (.inr hi.symm)]

private lemma lineThree_sum_univ {M : Type*} [AddCommMonoid M] (f : LineQuiver 3 → M) :
    ∑ x : LineQuiver 3, f x = f (a3V 0) + f (a3V 1) + f (a3V 2) := by
  rw [← Fintype.sum_equiv (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv
      (SimpleGraph.pathGraph 3) (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _))
      (fun i ↦ f (a3V i)) f (fun i ↦ by rw [a3V_eq_vertexEquiv]), Fin.sum_univ_three]

private lemma lineThree_card_hom (a b : LineQuiver 3) :
    Fintype.card (a ⟶ b) = if (a3Idx a).val + 1 = (a3Idx b).val then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := (LineQuiver.nonempty_hom_iff a b).mpr h
    exact Fintype.card_eq_one_iff.mpr ⟨e, fun e' ↦ Subsingleton.elim e' e⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ h ((LineQuiver.nonempty_hom_iff a b).mp ⟨e⟩)⟩

private lemma lineThree_card_path (a b : LineQuiver 3) :
    Nat.card (Quiver.Path a b) = if a ≤ b then 1 else 0 := by
  split_ifs with h
  · have : Nonempty (Quiver.Path a b) := (LineQuiver.nonempty_path_iff_le a b).mpr h
    exact Nat.card_unique
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun p ↦ h ((LineQuiver.nonempty_path_iff_le a b).mp ⟨p⟩)⟩)

private lemma lineThree_eulerForm_apply (d e : LineQuiver 3 → ℤ) :
    eulerForm (LineQuiver 3) d e =
      d (a3V 0) * e (a3V 0) + d (a3V 1) * e (a3V 1) + d (a3V 2) * e (a3V 2) -
        d (a3V 0) * e (a3V 1) - d (a3V 1) * e (a3V 2) := by
  rw [TauCeti.eulerForm_eq_sum_card]
  simp only [lineThree_sum_univ, lineThree_card_hom, a3Idx_a3V]
  norm_num; ring

private lemma lineThree_titsForm_apply (d : LineQuiver 3 → ℤ) :
    titsForm (LineQuiver 3) d =
      d (a3V 0) ^ 2 + d (a3V 1) ^ 2 + d (a3V 2) ^ 2 -
        d (a3V 0) * d (a3V 1) - d (a3V 1) * d (a3V 2) := by
  rw [TauCeti.titsForm_def, lineThree_eulerForm_apply]; ring

private lemma lineThree_posDef_titsForm : (titsForm (LineQuiver 3)).PosDef := fun d hd ↦ by
  rw [lineThree_titsForm_apply]
  have hne : d (a3V 0) ≠ 0 ∨ d (a3V 1) ≠ 0 ∨ d (a3V 2) ≠ 0 := by
    by_contra h; push Not at h
    exact hd <| funext fun x ↦ by
      rcases lineThree_cases x with rfl | rfl | rfl <;> tauto
  rcases hne with h | h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (d (a3V 0)),
    sq_nonneg (d (a3V 0) - d (a3V 1)), sq_nonneg (d (a3V 1) - d (a3V 2)), sq_nonneg (d (a3V 2))]

private lemma lineThree_coxeterMatrix_mulVec (d : LineQuiver 3 → ℤ) :
    quiverCoxeterMatrix (LineQuiver 3)
        (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ d =
      fun x ↦ match a3Idx x with
        | ⟨0, _⟩ => -d (a3V 2)
        | ⟨1, _⟩ => d (a3V 0) - d (a3V 2)
        | ⟨2, _⟩ => d (a3V 1) - d (a3V 2) := by
  funext x
  rcases lineThree_cases x with rfl | rfl | rfl <;>
    simp only [RepresentationTheory.AzumayaCartanCoxeter.quiverCoxeterMatrix_def, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      quiverCartanMatrix_apply, eulerMatrix_apply, lineThree_sum_univ, lineThree_card_path,
      lineThree_card_hom, a3Idx_a3V, a3V_eq_iff, lineThree_le_iff] <;> norm_num <;> ring

/-- Explicit `Fin 6` endpoint parametrization of the six indecomposable interval representations
of `TauCeti.LineQuiver 3`: `[0,0], [1,1], [2,2], [0,1], [1,2], [0,2]`. -/
@[expose] def a3Endpoints : Fin 6 → LineQuiver 3 × LineQuiver 3 :=
  let v := TauCeti.DoubledQuiver.OrientedQuiver.vertex (SimpleGraph.pathGraph 3)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  fun
  | ⟨0, _⟩ => (v 0, v 0) | ⟨1, _⟩ => (v 1, v 1) | ⟨2, _⟩ => (v 2, v 2)
  | ⟨3, _⟩ => (v 0, v 1) | ⟨4, _⟩ => (v 1, v 2) | ⟨5, _⟩ => (v 0, v 2)

/-- Casewise formula for the endpoint pair `a3Endpoints i`. -/
theorem a3Endpoints_def (i : Fin 6) :
    let v := TauCeti.DoubledQuiver.OrientedQuiver.vertex (SimpleGraph.pathGraph 3)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
    a3Endpoints i = match i with
      | ⟨0, _⟩ => (v 0, v 0) | ⟨1, _⟩ => (v 1, v 1) | ⟨2, _⟩ => (v 2, v 2)
      | ⟨3, _⟩ => (v 0, v 1) | ⟨4, _⟩ => (v 1, v 2) | ⟨5, _⟩ => (v 0, v 2) := by
  fin_cases i <;> rfl

/-- Every interval endpoint pair `(a3Endpoints i)` satisfies `fst ≤ snd`. -/
theorem a3Endpoints_le (i : Fin 6) : (a3Endpoints i).1 ≤ (a3Endpoints i).2 := by
  fin_cases i <;> simp [a3Endpoints]

/-- The six irreducible arrow pairs in the Auslander–Reiten quiver of `A₃` (`0 ⟶ 1 ⟶ 2`). -/
@[expose] def a3HasARArrow (i j : Fin 6) : Prop :=
  (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 4 ∧ j = 1) ∨
    (i = 5 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

/-- Characterization of the six irreducible arrow pairs in `a3HasARArrow`. -/
theorem a3HasARArrow_def (i j : Fin 6) :
    a3HasARArrow i j ↔ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 4 ∧ j = 1) ∨
      (i = 5 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := Iff.rfl

/-- Decidability of the `A₃` Auslander–Reiten arrow relation `a3HasARArrow`. -/
instance instDecidableA3HasARArrow (i j : Fin 6) : Decidable (a3HasARArrow i j) := by
  unfold a3HasARArrow; infer_instance

private lemma a3_nonArrow_classification {i j : Fin 6} (hnot : ¬ a3HasARArrow i j) (hne : i ≠ j)
    (hhom : (a3Endpoints j).1 ≤ (a3Endpoints i).1 ∧ (a3Endpoints i).1 ≤ (a3Endpoints j).2 ∧
      (a3Endpoints j).2 ≤ (a3Endpoints i).2) :
    (i = 2 ∧ j = 5) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;>
    simp only [a3Endpoints, LineQuiver.vertex_le_vertex_iff] at hhom <;>
    revert hnot hne hhom <;> decide

section A3OverField

variable (k : Type u) [Field k]

/-- The `i`-th indecomposable interval representation of `A₃` indexed by `i : Fin 6`. -/
@[expose] noncomputable def a3IntervalRep (i : Fin 6) :
    QuiverRep.{u, 0, 0, u} k (LineQuiver 3) :=
  LineQuiver.intervalRep k (a3Endpoints i).1 (a3Endpoints i).2

/-- Unfolding `a3IntervalRep` as a `LineQuiver.intervalRep`. -/
theorem a3IntervalRep_def (i : Fin 6) :
    a3IntervalRep k i = LineQuiver.intervalRep k (a3Endpoints i).1 (a3Endpoints i).2 := rfl

private lemma isFinDim_intervalRep (a b : LineQuiver 3) :
    IsFinDim.{u, 0, 0, u} k (LineQuiver 3) (LineQuiver.intervalRep k a b) :=
  TauCeti.isFinDim_iff.mpr fun x ↦ LineQuiver.finiteDimensional_intervalRep_obj k a b x

/-- Every `a3IntervalRep k i` is pointwise finite-dimensional. -/
theorem isFinDim_a3IntervalRep (i : Fin 6) :
    IsFinDim.{u, 0, 0, u} k (LineQuiver 3) (a3IntervalRep k i) :=
  isFinDim_intervalRep k (a3Endpoints i).1 (a3Endpoints i).2

/-- Every `a3IntervalRep k i` is indecomposable. -/
theorem indecomposable_a3IntervalRep (i : Fin 6) :
    Indecomposable (a3IntervalRep k i) :=
  LineQuiver.indecomposable_intervalRep (a3Endpoints_le i)

private lemma dimVector_intervalRep (a b x : LineQuiver 3) :
    dimVector (LineQuiver.intervalRep k a b) x = if a ≤ x ∧ x ≤ b then 1 else 0 := by
  rw [TauCeti.dimVector_apply, LineQuiver.finrank_intervalRep_obj]

private lemma eq_zero_of_isZero {M : ModuleCat k} (hM : IsZero M) (x : M) : x = 0 := by
  have h0 : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src (𝟙 M) 0
  simpa using ConcreteCategory.congr_hom h0 x

private lemma a3IntervalHom_naturality {a b c d : LineQuiver 3} (h : c ≤ a ∧ a ≤ d ∧ d ≤ b)
    {x₀ y₀ : LineQuiver 3}
    (p : (Paths.of (LineQuiver 3)).obj x₀ ⟶ (Paths.of (LineQuiver 3)).obj y₀) :
    (LineQuiver.intervalRep k a b).map p ≫
        ModuleCat.ofHom
          ((LineQuiver.intervalRepCoord k a b y₀).smulRight
            (LineQuiver.intervalRepGenerator k c d y₀)) =
      ModuleCat.ofHom
          ((LineQuiver.intervalRepCoord k a b x₀).smulRight
            (LineQuiver.intervalRepGenerator k c d x₀)) ≫
        (LineQuiver.intervalRep k c d).map p := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
  apply LineQuiver.intervalRepCoord_injective k c d y₀
  have hxy : x₀ ≤ y₀ := (LineQuiver.le_iff x₀ y₀).mpr
    (TauCeti.DoubledQuiver.OrientedQuiver.le_of_path_ofLinearOrder
      (SimpleGraph.pathGraph 3) p)
  have hmap₁ : LineQuiver.intervalRepCoord k a b y₀
      (((LineQuiver.intervalRep k a b).map p).hom v) =
    if y₀ ≤ b then LineQuiver.intervalRepCoord k a b x₀ v else 0 :=
    LineQuiver.intervalRepCoord_map k a b p v
  have hmap₂ : LineQuiver.intervalRepCoord k c d y₀
      (((LineQuiver.intervalRep k c d).map p).hom (LineQuiver.intervalRepGenerator k c d x₀)) =
    if y₀ ≤ d then
      LineQuiver.intervalRepCoord k c d x₀ (LineQuiver.intervalRepGenerator k c d x₀) else 0 :=
    LineQuiver.intervalRepCoord_map k c d p (LineQuiver.intervalRepGenerator k c d x₀)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.smulRight_apply, map_smul, smul_eq_mul, hmap₁, hmap₂,
    LineQuiver.intervalRepCoord_intervalRepGenerator]
  by_cases hcy : c ≤ y₀ ∧ y₀ ≤ d
  · have hyb : y₀ ≤ b := hcy.2.trans h.2.2
    rw [ite_eq_left hcy, ite_eq_left hyb, ite_eq_left hcy.2, mul_one]
    by_cases hcx : c ≤ x₀ ∧ x₀ ≤ d
    · rw [ite_eq_left hcx, mul_one]
    · have hax : ¬ (a ≤ x₀ ∧ x₀ ≤ b) := fun hx ↦ hcx ⟨h.1.trans hx.1, hxy.trans hcy.2⟩
      have hv0 : v = 0 := eq_zero_of_isZero k (LineQuiver.isZero_intervalRep_obj k a b hax) v
      simp [hv0]
  · rw [ite_eq_right hcy, mul_zero]
    by_cases hyd : y₀ ≤ d
    · have hncx : ¬ (c ≤ x₀ ∧ x₀ ≤ d) := fun hx ↦ hcy ⟨hx.1.trans hxy, hyd⟩
      rw [ite_eq_left hyd, ite_eq_right hncx, mul_zero]
    · rw [ite_eq_right hyd, mul_zero]

/-- Canonical nonzero morphism `I[a, b] ⟶ I[c, d]` on `TauCeti.LineQuiver 3` whenever
`c ≤ a ≤ d ≤ b`. -/
noncomputable def a3IntervalHom {a b c d : LineQuiver 3} (h : c ≤ a ∧ a ≤ d ∧ d ≤ b) :
    LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d where
  app x :=
    let x₀ : LineQuiver 3 := x
    ModuleCat.ofHom
      ((LineQuiver.intervalRepCoord k a b x₀).smulRight
        (LineQuiver.intervalRepGenerator k c d x₀))
  naturality {x y} p := a3IntervalHom_naturality k h (x₀ := x) (y₀ := y) p

/-- Component evaluation of `a3IntervalHom k h` at a vertex `x`. -/
theorem a3IntervalHom_def {a b c d : LineQuiver 3} (h : c ≤ a ∧ a ≤ d ∧ d ≤ b)
    (x : LineQuiver 3) :
    (a3IntervalHom k h).app ((Paths.of (LineQuiver 3)).obj x) = ModuleCat.ofHom
      ((LineQuiver.intervalRepCoord k a b x).smulRight
        (LineQuiver.intervalRepGenerator k c d x)) := by
  unfold a3IntervalHom; rfl

/-- Scalar coordinate of `a3IntervalHom k h` applied to a vector `f` at vertex `x`. -/
@[simp]
theorem intervalRepCoord_a3IntervalHom {a b c d : LineQuiver 3} (h : c ≤ a ∧ a ≤ d ∧ d ≤ b)
    (x : LineQuiver 3) (f : (LineQuiver.intervalRep k a b).obj ((Paths.of _).obj x)) :
    LineQuiver.intervalRepCoord k c d x
        (((a3IntervalHom k h).app ((Paths.of _).obj x)).hom f) =
      if c ≤ x ∧ x ≤ d then LineQuiver.intervalRepCoord k a b x f else 0 := by
  rw [a3IntervalHom_def]
  change LineQuiver.intervalRepCoord k c d x
    (LineQuiver.intervalRepCoord k a b x f • LineQuiver.intervalRepGenerator k c d x) = _
  rw [map_smul, smul_eq_mul, LineQuiver.intervalRepCoord_intervalRepGenerator]
  split_ifs <;> simp

/-- Composition of canonical interval morphisms on `TauCeti.LineQuiver 3`. -/
theorem a3IntervalHom_comp {a b c d e f : LineQuiver 3}
    (h₁ : c ≤ a ∧ a ≤ d ∧ d ≤ b) (h₂ : e ≤ c ∧ c ≤ f ∧ f ≤ d) (haf : a ≤ f) :
    a3IntervalHom k h₁ ≫ a3IntervalHom k h₂ =
      a3IntervalHom k (⟨le_trans h₂.1 h₁.1, haf, le_trans h₂.2.2 h₁.2.2⟩ :
        e ≤ a ∧ a ≤ f ∧ f ≤ b) := by
  apply LineQuiver.intervalRep_hom_ext
  apply LineQuiver.intervalRepCoord_injective k e f a
  change LineQuiver.intervalRepCoord k e f a
      (((a3IntervalHom k h₂).app ((Paths.of _).obj a)).hom
        (((a3IntervalHom k h₁).app ((Paths.of _).obj a)).hom
          (LineQuiver.intervalRepGenerator k a b a))) = _
  rw [intervalRepCoord_a3IntervalHom, intervalRepCoord_a3IntervalHom,
    intervalRepCoord_a3IntervalHom]
  have hea : e ≤ a := h₂.1.trans h₁.1
  simp [hea, haf, h₁.1, h₁.2.1]

/-- The canonical interval endomorphism on `[a, b]` equals the identity. -/
theorem a3IntervalHom_self_eq_id {a b : LineQuiver 3} (hab : a ≤ b) :
    a3IntervalHom k (⟨le_rfl, hab, le_rfl⟩ : a ≤ a ∧ a ≤ b ∧ b ≤ b) =
      𝟙 (LineQuiver.intervalRep k a b) := by
  apply LineQuiver.intervalRep_hom_ext
  apply LineQuiver.intervalRepCoord_injective k a b a
  change LineQuiver.intervalRepCoord k a b a
      (((a3IntervalHom k _).app ((Paths.of _).obj a)).hom
        (LineQuiver.intervalRepGenerator k a b a)) = _
  rw [intervalRepCoord_a3IntervalHom]
  simp [hab]

private lemma hom_intervalRep_eq_zero_of_not_cond {a b c d : LineQuiver 3}
    (hab : a ≤ b) (hnot : ¬ (c ≤ a ∧ a ≤ d ∧ d ≤ b))
    (g : LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d) : g = 0 := by
  apply LineQuiver.intervalRep_hom_ext
  by_cases hca : c ≤ a ∧ a ≤ d
  · have hbd : b < d := lt_of_not_ge fun hdb ↦ hnot ⟨hca.1, hca.2, hdb⟩
    obtain ⟨p⟩ := (LineQuiver.nonempty_path_iff_le a d).mpr (hab.trans hbd.le)
    have hnat := congrArg (LineQuiver.intervalRepCoord k c d d)
      (ConcreteCategory.congr_hom (g.naturality p) (LineQuiver.intervalRepGenerator k a b a))
    change LineQuiver.intervalRepCoord k c d d
        (g.app ((Paths.of _).obj d)
          ((LineQuiver.intervalRep k a b).map p (LineQuiver.intervalRepGenerator k a b a))) =
      LineQuiver.intervalRepCoord k c d d
        ((LineQuiver.intervalRep k c d).map p
          (g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a))) at hnat
    rw [LineQuiver.intervalRep_map_intervalRepGenerator, ite_eq_right (fun h ↦ not_le.mpr hbd h.2),
      map_zero, map_zero, LineQuiver.intervalRepCoord_map, ite_eq_left le_rfl] at hnat
    change g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a) =
      ((0 : LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d).app
        ((Paths.of _).obj a)) (LineQuiver.intervalRepGenerator k a b a)
    rw [← LineQuiver.intervalRepCoord_smul_intervalRepGenerator k c d a
      (g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a)), ← hnat, zero_smul]
    rfl
  · have hz := (LineQuiver.isZero_intervalRep_obj k c d hca).eq_of_tgt
      (g.app ((Paths.of _).obj a)) 0
    change (g.app ((Paths.of _).obj a)).hom (LineQuiver.intervalRepGenerator k a b a) =
      ((0 : LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d).app
        ((Paths.of _).obj a)).hom (LineQuiver.intervalRepGenerator k a b a)
    rw [hz]; rfl

private lemma hom_intervalRep_eq_smul {a b c d : LineQuiver 3}
    (h : c ≤ a ∧ a ≤ d ∧ d ≤ b)
    (g : LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d) :
    g = LineQuiver.intervalRepCoord k c d a
        (g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a)) •
      a3IntervalHom k h := by
  apply LineQuiver.intervalRep_hom_ext
  apply LineQuiver.intervalRepCoord_injective k c d a
  change LineQuiver.intervalRepCoord k c d a
      (g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a)) =
    LineQuiver.intervalRepCoord k c d a
      (LineQuiver.intervalRepCoord k c d a
          (g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a)) •
        ((a3IntervalHom k h).app ((Paths.of _).obj a)).hom
          (LineQuiver.intervalRepGenerator k a b a))
  rw [map_smul, smul_eq_mul, intervalRepCoord_a3IntervalHom]
  have hab : a ≤ b := h.2.1.trans h.2.2
  simp [h.1, h.2.1, hab]

private lemma isIso_of_ne_zero_end_intervalRep {a b : LineQuiver 3} (hab : a ≤ b)
    {ψ : LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k a b} (hψ : ψ ≠ 0) :
    IsIso ψ := by
  have hsmul := hom_intervalRep_eq_smul k (⟨le_rfl, hab, le_rfl⟩ : a ≤ a ∧ a ≤ b ∧ b ≤ b) ψ
  rw [a3IntervalHom_self_eq_id k hab] at hsmul
  set r := LineQuiver.intervalRepCoord k a b a
    (ψ.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a))
  have hr : r ≠ 0 := fun h0 ↦ hψ (by rw [hsmul, h0, zero_smul])
  exact ⟨⟨r⁻¹ • 𝟙 _, by simp [hsmul, smul_smul, hr], by simp [hsmul, smul_smul, hr]⟩⟩

/-- Exact `Hom`-space dimension between two interval representations of `TauCeti.LineQuiver 3`. -/
theorem finrank_hom_intervalRep {a b c d : LineQuiver 3} (hab : a ≤ b) (_hcd : c ≤ d) :
    Module.finrank k (LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d) =
      if c ≤ a ∧ a ≤ d ∧ d ≤ b then 1 else 0 := by
  split_ifs with h
  · let e : (LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d) ≃ₗ[k] k :=
      { toFun := fun g ↦ LineQuiver.intervalRepCoord k c d a
          (g.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a))
        invFun := fun r ↦ r • a3IntervalHom k h
        left_inv := fun g ↦ (hom_intervalRep_eq_smul k h g).symm
        right_inv := fun r ↦ by
          change LineQuiver.intervalRepCoord k c d a
            (r • ((a3IntervalHom k h).app ((Paths.of _).obj a)).hom
              (LineQuiver.intervalRepGenerator k a b a)) = r
          rw [map_smul, smul_eq_mul, intervalRepCoord_a3IntervalHom,
            ite_eq_left ⟨h.1, h.2.1⟩, LineQuiver.intervalRepCoord_intervalRepGenerator,
            ite_eq_left ⟨le_rfl, hab⟩, mul_one]
        map_add' := fun g₁ g₂ ↦ by simp
        map_smul' := fun r g ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self]
  · have : Subsingleton (LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k c d) :=
      ⟨fun g₁ g₂ ↦ by
        rw [hom_intervalRep_eq_zero_of_not_cond k hab h g₁,
          hom_intervalRep_eq_zero_of_not_cond k hab h g₂]⟩
    exact Module.finrank_zero_of_subsingleton

private lemma exists_a3IntervalRep_of_indecomposable
    (M : QuiverRep.{u, 0, 0, u} k (LineQuiver 3)) (hM : Indecomposable M)
    (hfd : IsFinDim k (LineQuiver 3) M) : ∃ i : Fin 6, Nonempty (M ≅ a3IntervalRep k i) := by
  -- Step 1: Bound the vertex dimensions `d0, d1, d2` in `{0, 1}` via the Tits quadratic form.
  have htits :=
    TauCeti.titsForm_dimVector_eq_one_of_indecomposable lineThree_posDef_titsForm M hM hfd
  rw [lineThree_titsForm_apply] at htits
  set d0 := dimVector M (a3V 0); set d1 := dimVector M (a3V 1); set d2 := dimVector M (a3V 2)
  have h2 : (d0 : ℤ) ^ 2 + ((d0 : ℤ) - d1) ^ 2 + ((d1 : ℤ) - d2) ^ 2 + (d2 : ℤ) ^ 2 = 2 := by
    linarith
  have : d0 ≤ 1 := by nlinarith
  have : d1 ≤ 1 := by nlinarith
  have : d2 ≤ 1 := by nlinarith
  -- Step 2: Match each positive root `(d0, d1, d2)` against `a3IntervalRep k i` via Gabriel.
  have hchk (i : Fin 6)
      (h0 : d0 = if a3Idx (a3Endpoints i).1 ≤ 0 ∧ 0 ≤ a3Idx (a3Endpoints i).2 then 1 else 0 := by
        simp only [a3Endpoints, a3Idx,
          TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex]; decide)
      (h1 : d1 = if a3Idx (a3Endpoints i).1 ≤ 1 ∧ 1 ≤ a3Idx (a3Endpoints i).2 then 1 else 0 := by
        simp only [a3Endpoints, a3Idx,
          TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex]; decide)
      (h2' : d2 = if a3Idx (a3Endpoints i).1 ≤ 2 ∧ 2 ≤ a3Idx (a3Endpoints i).2 then 1 else 0 := by
        simp only [a3Endpoints, a3Idx,
          TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex]; decide) :
      ∃ j : Fin 6, Nonempty (M ≅ a3IntervalRep k j) :=
    ⟨i, TauCeti.nonempty_iso_of_dimVector_eq_of_indecomposable lineThree_posDef_titsForm M
      (a3IntervalRep k i) hM (LineQuiver.indecomposable_intervalRep (a3Endpoints_le i)) hfd
      (isFinDim_intervalRep k _ _) (funext fun x ↦ by
        rw [a3IntervalRep_def, dimVector_intervalRep]
        rcases lineThree_cases x with rfl | rfl | rfl <;>
          simpa only [lineThree_le_iff, a3Idx_a3V] using ‹_›)⟩
  interval_cases d0 <;> interval_cases d1 <;> interval_cases d2 <;> norm_num at h2 <;> first
    | exact hchk 2 | exact hchk 1 | exact hchk 4 | exact hchk 0 | exact hchk 3 | exact hchk 5

/-- Explicit bijection `Fin 6 ≃ IrreducibleMorphismQuiver k (IsFinDim k (LineQuiver 3))`. -/
noncomputable def a3VertexEquiv :
    Fin 6 ≃ IrreducibleMorphismQuiver k (IsFinDim.{u, 0, 0, u} k (LineQuiver 3)) :=
  Equiv.ofBijective (fun i ↦ IrreducibleMorphismQuiver.of k
      (isFinDim_a3IntervalRep k i)
      (indecomposable_a3IntervalRep k i))
    ⟨fun i j hij ↦ by
      rw [IrreducibleMorphismQuiver.of_eq_of_iff] at hij
      have heq := (LineQuiver.nonempty_intervalRep_iso_iff
        (a3Endpoints_le i) (a3Endpoints_le j)).mp hij
      have heq' : a3Idx (a3Endpoints i).1 = a3Idx (a3Endpoints j).1 ∧
          a3Idx (a3Endpoints i).2 = a3Idx (a3Endpoints j).2 :=
        ⟨congrArg a3Idx heq.1, congrArg a3Idx heq.2⟩
      fin_cases i <;> fin_cases j <;> simp [a3Endpoints, a3Idx] at heq' ⊢,
     fun x ↦ by
      obtain ⟨i, ⟨e⟩⟩ := exists_a3IntervalRep_of_indecomposable k x.representative
        x.representative_property.2 x.representative_property.1
      exact ⟨i, by rw [← IrreducibleMorphismQuiver.of_representative x,
        IrreducibleMorphismQuiver.of_eq_of_iff]; exact ⟨e.symm⟩⟩⟩

/-- Evaluation of `a3VertexEquiv` as an `IrreducibleMorphismQuiver` class. -/
@[simp] theorem a3VertexEquiv_apply (i : Fin 6) :
    a3VertexEquiv k i = IrreducibleMorphismQuiver.of k
      (isFinDim_a3IntervalRep k i)
      (indecomposable_a3IntervalRep k i) := by
  unfold a3VertexEquiv; rfl

/-- The Auslander–Reiten quiver of `TauCeti.LineQuiver 3` has exactly `6` vertices. -/
theorem card_a3_arQuiver_vertices :
    Nat.card (IrreducibleMorphismQuiver k (IsFinDim.{u, 0, 0, u} k (LineQuiver 3))) = 6 := by
  rw [← Nat.card_congr (a3VertexEquiv k), Nat.card_fin]

private lemma a3_indecProjRep_iso_interval (x : LineQuiver 3) :
    Nonempty (indecProjRep.{u, 0, 0} k (LineQuiver 3) x ≅
      LineQuiver.intervalRep k x (a3V 2)) := by
  have hx2 : x ≤ a3V 2 := by
    rcases lineThree_cases x with rfl | rfl | rfl <;> simp [a3V]
  have hfd : IsFinDim k (LineQuiver 3) (indecProjRep.{u, 0, 0} k (LineQuiver 3) x) :=
    TauCeti.isFinDim_iff.mpr fun (y : LineQuiver 3) ↦
      TauCeti.finiteDimensional_indecProjRep_obj (k := k) x y
  refine TauCeti.nonempty_iso_of_dimVector_eq_of_indecomposable lineThree_posDef_titsForm _ _
    (TauCeti.indecomposable_indecProjRep_of_isAcyclic
      (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) x)
    (LineQuiver.indecomposable_intervalRep hx2) hfd (isFinDim_intervalRep k x (a3V 2))
    (funext fun y ↦ by
      rw [TauCeti.dimVector_indecProjRep, lineThree_card_path, dimVector_intervalRep]
      have hy2 : y ≤ a3V 2 := by
        rcases lineThree_cases y with rfl | rfl | rfl <;> simp [a3V]
      simp [hy2])

/-- First Auslander–Reiten sequence on `A₃`: `0 ⟶ I[2, 2] ⟶ I[1, 2] ⟶ I[1, 1] ⟶ 0`. -/
noncomputable def a3ARSeqOne : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3)) :=
  ShortComplex.mk
    (a3IntervalHom k (a := (a3Endpoints 2).1) (b := (a3Endpoints 2).2)
      (c := (a3Endpoints 4).1) (d := (a3Endpoints 4).2) (by simp [a3Endpoints]))
    (a3IntervalHom k (a := (a3Endpoints 4).1) (b := (a3Endpoints 4).2)
      (c := (a3Endpoints 1).1) (d := (a3Endpoints 1).2) (by simp [a3Endpoints]))
    (hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le 2) (by simp [a3Endpoints]) _)

/-- Explicit `ShortComplex.mk` expansion of `a3ARSeqOne`. -/
theorem a3ARSeqOne_def : ∃ hz, a3ARSeqOne k = ShortComplex.mk
    (a3IntervalHom k (a := (a3Endpoints 2).1) (b := (a3Endpoints 2).2)
      (c := (a3Endpoints 4).1) (d := (a3Endpoints 4).2) (by simp [a3Endpoints]))
    (a3IntervalHom k (a := (a3Endpoints 4).1) (b := (a3Endpoints 4).2)
      (c := (a3Endpoints 1).1) (d := (a3Endpoints 1).2) (by simp [a3Endpoints])) hz :=
  ⟨_, rfl⟩

/-- Second Auslander–Reiten sequence on `A₃`: `0 ⟶ I[1, 2] ⟶ I[0, 2] ⊞ I[1, 1] ⟶ I[0, 1] ⟶ 0`. -/
noncomputable def a3ARSeqTwo : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3)) :=
  ShortComplex.mk
    (biprod.lift
      (a3IntervalHom k (a := (a3Endpoints 4).1) (b := (a3Endpoints 4).2)
        (c := (a3Endpoints 5).1) (d := (a3Endpoints 5).2) (by simp [a3Endpoints]))
      (a3IntervalHom k (a := (a3Endpoints 4).1) (b := (a3Endpoints 4).2)
        (c := (a3Endpoints 1).1) (d := (a3Endpoints 1).2) (by simp [a3Endpoints])))
    (biprod.desc
      (a3IntervalHom k (a := (a3Endpoints 5).1) (b := (a3Endpoints 5).2)
        (c := (a3Endpoints 3).1) (d := (a3Endpoints 3).2) (by simp [a3Endpoints]))
      (-a3IntervalHom k (a := (a3Endpoints 1).1) (b := (a3Endpoints 1).2)
        (c := (a3Endpoints 3).1) (d := (a3Endpoints 3).2) (by simp [a3Endpoints])))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg,
        a3IntervalHom_comp k _ _ (by simp [a3Endpoints]),
        a3IntervalHom_comp k _ _ (by simp [a3Endpoints]), add_neg_cancel])

/-- Explicit `ShortComplex.mk` expansion of `a3ARSeqTwo`. -/
theorem a3ARSeqTwo_def : ∃ hz, a3ARSeqTwo k = ShortComplex.mk
    (biprod.lift
      (a3IntervalHom k (a := (a3Endpoints 4).1) (b := (a3Endpoints 4).2)
        (c := (a3Endpoints 5).1) (d := (a3Endpoints 5).2) (by simp [a3Endpoints]))
      (a3IntervalHom k (a := (a3Endpoints 4).1) (b := (a3Endpoints 4).2)
        (c := (a3Endpoints 1).1) (d := (a3Endpoints 1).2) (by simp [a3Endpoints])))
    (biprod.desc
      (a3IntervalHom k (a := (a3Endpoints 5).1) (b := (a3Endpoints 5).2)
        (c := (a3Endpoints 3).1) (d := (a3Endpoints 3).2) (by simp [a3Endpoints]))
      (-a3IntervalHom k (a := (a3Endpoints 1).1) (b := (a3Endpoints 1).2)
        (c := (a3Endpoints 3).1) (d := (a3Endpoints 3).2) (by simp [a3Endpoints]))) hz :=
  ⟨_, rfl⟩

/-- Third Auslander–Reiten sequence on `A₃`: `0 ⟶ I[1, 1] ⟶ I[0, 1] ⟶ I[0, 0] ⟶ 0`. -/
noncomputable def a3ARSeqThree : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3)) :=
  ShortComplex.mk
    (a3IntervalHom k (a := (a3Endpoints 1).1) (b := (a3Endpoints 1).2)
      (c := (a3Endpoints 3).1) (d := (a3Endpoints 3).2) (by simp [a3Endpoints]))
    (a3IntervalHom k (a := (a3Endpoints 3).1) (b := (a3Endpoints 3).2)
      (c := (a3Endpoints 0).1) (d := (a3Endpoints 0).2) (by simp [a3Endpoints]))
    (hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le 1) (by simp [a3Endpoints]) _)

/-- Explicit `ShortComplex.mk` expansion of `a3ARSeqThree`. -/
theorem a3ARSeqThree_def : ∃ hz, a3ARSeqThree k = ShortComplex.mk
    (a3IntervalHom k (a := (a3Endpoints 1).1) (b := (a3Endpoints 1).2)
      (c := (a3Endpoints 3).1) (d := (a3Endpoints 3).2) (by simp [a3Endpoints]))
    (a3IntervalHom k (a := (a3Endpoints 3).1) (b := (a3Endpoints 3).2)
      (c := (a3Endpoints 0).1) (d := (a3Endpoints 0).2) (by simp [a3Endpoints])) hz :=
  ⟨_, rfl⟩

private lemma a3_shortExact_of_eval {S : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3))}
    (h : ∀ x : LineQuiver 3,
      (∀ y, (S.g.app ((Paths.of _).obj x)).hom y = 0 →
        ∃ u, (S.f.app ((Paths.of _).obj x)).hom u = y) ∧
      Function.Injective (S.f.app ((Paths.of _).obj x)).hom ∧
      Function.Surjective (S.g.app ((Paths.of _).obj x)).hom) : S.ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun x ↦
    let x₀ : LineQuiver 3 := x
    ShortComplex.ShortExact.mk'
      ((ShortComplex.moduleCat_exact_iff _).mpr (h x₀).1)
      ((ModuleCat.mono_iff_injective _).mpr (h x₀).2.1)
      ((ModuleCat.epi_iff_surjective _).mpr (h x₀).2.2)

private lemma a3_shortExact_of_adjacent (a b : LineQuiver 3)
    (hab : (a3Idx a).val + 1 = (a3Idx b).val) :
    (ShortComplex.mk
      (a3IntervalHom k (a := b) (b := b) (c := a) (d := b)
        ⟨(lineThree_le_iff a b).mpr (by omega), le_rfl, le_rfl⟩)
      (a3IntervalHom k (a := a) (b := b) (c := a) (d := a)
        ⟨le_rfl, le_rfl, (lineThree_le_iff a b).mpr (by omega)⟩)
      (hom_intervalRep_eq_zero_of_not_cond k le_rfl
        (fun h ↦ by
          have : (a3Idx b).val ≤ (a3Idx a).val := (lineThree_le_iff b a).mp h.2.1
          omega) _)).ShortExact := by
  have hab_le : a ≤ b := (lineThree_le_iff a b).mpr (by omega)
  refine a3_shortExact_of_eval k fun x ↦ ⟨fun y hy ↦ ?_, fun _ _ hf ↦ ?_, fun z ↦ ?_⟩
  · by_cases hxb : x = b
    · subst x
      refine ⟨LineQuiver.intervalRepCoord k a b b y • LineQuiver.intervalRepGenerator k b b b,
        LineQuiver.intervalRepCoord_injective k a b b ?_⟩
      rw [intervalRepCoord_a3IntervalHom, ite_eq_left ⟨hab_le, le_rfl⟩, map_smul, smul_eq_mul,
        LineQuiver.intervalRepCoord_intervalRepGenerator, ite_eq_left ⟨le_rfl, le_rfl⟩, mul_one]
    · refine ⟨0, ?_⟩
      by_cases hax : a ≤ x ∧ x ≤ b
      · have hxa : x = a := lineThree_ext (Fin.ext (by
          have hne : (a3Idx x).val ≠ (a3Idx b).val := fun h ↦ hxb (lineThree_ext (Fin.ext h))
          have h1 : (a3Idx a).val ≤ (a3Idx x).val := (lineThree_le_iff a x).mp hax.1
          have h2 : (a3Idx x).val ≤ (a3Idx b).val := (lineThree_le_iff x b).mp hax.2
          omega))
        subst x
        have hy0 := congrArg (LineQuiver.intervalRepCoord k a a a) hy
        rw [intervalRepCoord_a3IntervalHom, ite_eq_left ⟨le_rfl, le_rfl⟩, map_zero] at hy0
        exact ((LineQuiver.intervalRepCoord_injective k a b a (hy0.trans (map_zero _).symm)).trans
          (map_zero _).symm).symm
      · rw [map_zero, eq_zero_of_isZero k (LineQuiver.isZero_intervalRep_obj k a b hax) y]
  · by_cases hbx : b ≤ x ∧ x ≤ b
    · have hxb : x = b := le_antisymm hbx.2 hbx.1
      subst x
      apply LineQuiver.intervalRepCoord_injective k b b b
      have hf' := congrArg (LineQuiver.intervalRepCoord k a b b) hf
      simpa [intervalRepCoord_a3IntervalHom, hab_le] using hf'
    · exact (eq_zero_of_isZero k (LineQuiver.isZero_intervalRep_obj k b b hbx) _).trans
        (eq_zero_of_isZero k (LineQuiver.isZero_intervalRep_obj k b b hbx) _).symm
  · by_cases hxa : x = a
    · subst x
      refine ⟨LineQuiver.intervalRepCoord k a a a z • LineQuiver.intervalRepGenerator k a b a,
        LineQuiver.intervalRepCoord_injective k a a a ?_⟩
      rw [intervalRepCoord_a3IntervalHom, ite_eq_left ⟨le_rfl, le_rfl⟩, map_smul, smul_eq_mul,
        LineQuiver.intervalRepCoord_intervalRepGenerator, ite_eq_left ⟨le_rfl, hab_le⟩, mul_one]
    · exact ⟨0, by
        rw [map_zero, eq_zero_of_isZero k
          (LineQuiver.isZero_intervalRep_obj k a a fun h ↦ hxa (le_antisymm h.2 h.1)) z]⟩

private lemma biprod_app_ext {X Y : QuiverRep.{u, 0, 0, u} k (LineQuiver 3)} (x : LineQuiver 3)
    {y₁ y₂ : (X ⊞ Y).obj ((Paths.of _).obj x)}
    (hfst : ((biprod.fst : X ⊞ Y ⟶ X).app ((Paths.of _).obj x)).hom y₁ =
      ((biprod.fst : X ⊞ Y ⟶ X).app ((Paths.of _).obj x)).hom y₂)
    (hsnd : ((biprod.snd : X ⊞ Y ⟶ Y).app ((Paths.of _).obj x)).hom y₁ =
      ((biprod.snd : X ⊞ Y ⟶ Y).app ((Paths.of _).obj x)).hom y₂) :
    y₁ = y₂ := by
  have ht z := congrArg (fun m : X ⊞ Y ⟶ X ⊞ Y ↦ (m.app ((Paths.of _).obj x)).hom z)
    (biprod.total (X := X) (Y := Y))
  simp only [NatTrans.app_add, ModuleCat.hom_add, LinearMap.add_apply, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id,
    LinearMap.id_apply] at ht
  rw [← ht y₁, ← ht y₂, hfst, hsnd]

private lemma a3ARSeqTwo_shortExact : (a3ARSeqTwo k).ShortExact := by
  -- Step 1: Set up the constituent interval maps and biproduct projection identities.
  let R02 := LineQuiver.intervalRep k (a3V 0) (a3V 2)
  let R11 := LineQuiver.intervalRep k (a3V 1) (a3V 1)
  let f₁ := a3IntervalHom k (a := a3V 1) (b := a3V 2) (c := a3V 0) (d := a3V 2) (by simp [a3V])
  let f₂ := a3IntervalHom k (a := a3V 1) (b := a3V 2) (c := a3V 1) (d := a3V 1) (by simp [a3V])
  let g₁ := a3IntervalHom k (a := a3V 0) (b := a3V 2) (c := a3V 0) (d := a3V 1) (by simp [a3V])
  let g₂ := a3IntervalHom k (a := a3V 1) (b := a3V 1) (c := a3V 0) (d := a3V 1) (by simp [a3V])
  have hfst_f (x : LineQuiver 3) z : ((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom
      (((biprod.lift f₁ f₂).app ((Paths.of _).obj x)).hom z) =
      (f₁.app ((Paths.of _).obj x)).hom z :=
    congrArg (fun m ↦ (m.app ((Paths.of _).obj x)).hom z) (biprod.lift_fst f₁ f₂)
  have hsnd_f (x : LineQuiver 3) z : ((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)).hom
      (((biprod.lift f₁ f₂).app ((Paths.of _).obj x)).hom z) =
      (f₂.app ((Paths.of _).obj x)).hom z :=
    congrArg (fun m ↦ (m.app ((Paths.of _).obj x)).hom z) (biprod.lift_snd f₁ f₂)
  have hg_app (x : LineQuiver 3) y : ((biprod.desc g₁ (-g₂)).app ((Paths.of _).obj x)).hom y =
      (g₁.app ((Paths.of _).obj x)).hom
          (((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom y) -
        (g₂.app ((Paths.of _).obj x)).hom
          (((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)).hom y) :=
    congrArg (fun m ↦ (m.app ((Paths.of _).obj x)).hom y)
      (by apply biprod.hom_ext' <;> simp [g₁, g₂, R02, R11] :
        biprod.desc g₁ (-g₂) = (biprod.fst : R02 ⊞ R11 ⟶ R02) ≫ g₁ -
          (biprod.snd : R02 ⊞ R11 ⟶ R11) ≫ g₂)
  -- Step 2: Establish vertexwise injectivity, surjectivity, and kernel coordinates on supports.
  have hinj (x : LineQuiver 3) (h12 : a3V 1 ≤ x ∧ x ≤ a3V 2) :
      Function.Injective ((biprod.lift f₁ f₂).app ((Paths.of _).obj x)).hom := fun u₁ u₂ hu ↦ by
    apply LineQuiver.intervalRepCoord_injective k (a3V 1) (a3V 2) x
    have hf := congrArg (fun y ↦ LineQuiver.intervalRepCoord k (a3V 0) (a3V 2) x
      (((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom y)) hu
    simp only [hfst_f] at hf
    have h02 : a3V 0 ≤ x ∧ x ≤ a3V 2 :=
      ⟨(LineQuiver.vertex_le_vertex_iff 0 1).mpr (by decide) |>.trans h12.1, h12.2⟩
    simpa [f₁, intervalRepCoord_a3IntervalHom, h02] using hf
  have hsurj (x : LineQuiver 3) (h01 : a3V 0 ≤ x ∧ x ≤ a3V 1) :
      Function.Surjective ((biprod.desc g₁ (-g₂)).app ((Paths.of _).obj x)).hom := fun z ↦ by
    refine ⟨((biprod.inl : R02 ⟶ R02 ⊞ R11).app ((Paths.of _).obj x)).hom
      (LineQuiver.intervalRepCoord k (a3V 0) (a3V 1) x z •
        LineQuiver.intervalRepGenerator k (a3V 0) (a3V 2) x), ?_⟩
    change ((biprod.inl ≫ biprod.desc g₁ (-g₂)).app ((Paths.of _).obj x)).hom _ = z
    rw [biprod.inl_desc]
    apply LineQuiver.intervalRepCoord_injective k (a3V 0) (a3V 1) x
    have h02 : a3V 0 ≤ x ∧ x ≤ a3V 2 :=
      ⟨h01.1, h01.2.trans ((LineQuiver.vertex_le_vertex_iff 1 2).mpr (by decide))⟩
    rw [intervalRepCoord_a3IntervalHom, ite_eq_left h01, map_smul, smul_eq_mul,
      LineQuiver.intervalRepCoord_intervalRepGenerator, ite_eq_left h02, mul_one]
  have hker (x : LineQuiver 3) (h01 : a3V 0 ≤ x ∧ x ≤ a3V 1) y
      (hy : ((biprod.desc g₁ (-g₂)).app ((Paths.of _).obj x)).hom y = 0) :
      LineQuiver.intervalRepCoord k (a3V 0) (a3V 2) x
          (((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom y) =
        if a3V 1 ≤ x ∧ x ≤ a3V 1 then
          LineQuiver.intervalRepCoord k (a3V 1) (a3V 1) x
            (((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)).hom y) else 0 := by
    rw [hg_app] at hy
    have h := congrArg (LineQuiver.intervalRepCoord k (a3V 0) (a3V 1) x) hy
    rw [map_sub, map_zero, sub_eq_zero] at h
    dsimp only [g₁, g₂] at h
    rw [intervalRepCoord_a3IntervalHom, intervalRepCoord_a3IntervalHom,
      ite_eq_left h01, ite_eq_left h01] at h
    by_cases hv : a3V 1 ≤ x ∧ x ≤ a3V 1
    · rw [ite_eq_left hv]; exact h
    · rw [ite_eq_right hv]
      have hsnd0 : ((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)).hom y = 0 :=
        (LineQuiver.isZero_intervalRep_obj k (a3V 1) (a3V 1) hv).eq_of_tgt
          ((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)) 0 ▸ rfl
      rw [hsnd0, map_zero] at h; exact h
  have hfst_lift (x : LineQuiver 3) (h02 : a3V 0 ≤ x ∧ x ≤ a3V 2)
      (h12 : a3V 1 ≤ x ∧ x ≤ a3V 2) y :
      ((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom
          (((biprod.lift f₁ f₂).app ((Paths.of _).obj x)).hom
            (LineQuiver.intervalRepCoord k (a3V 0) (a3V 2) x
                (((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom y) •
              LineQuiver.intervalRepGenerator k (a3V 1) (a3V 2) x)) =
        ((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj x)).hom y := by
    rw [hfst_f]
    apply LineQuiver.intervalRepCoord_injective k (a3V 0) (a3V 2) x
    rw [intervalRepCoord_a3IntervalHom, ite_eq_left h02, map_smul, smul_eq_mul,
      LineQuiver.intervalRepCoord_intervalRepGenerator, ite_eq_left h12, mul_one]
  have hsnd_zero (x : LineQuiver 3) (hx : ¬ (a3V 1 ≤ x ∧ x ≤ a3V 1)) (u y) :
      ((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)).hom u =
        ((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)).hom y := by
    have hz := (LineQuiver.isZero_intervalRep_obj k (a3V 1) (a3V 1) hx).eq_of_tgt
      ((biprod.snd : R02 ⊞ R11 ⟶ R11).app ((Paths.of _).obj x)) 0
    change ((biprod.snd : R02 ⊞ R11 ⟶ R11).app _).hom _ =
      ((biprod.snd : R02 ⊞ R11 ⟶ R11).app _).hom y
    rw [hz]; rfl
  -- Step 3: Verify vertexwise exactness at `a3V 0`, `a3V 1`, and `a3V 2`.
  change (ShortComplex.mk (biprod.lift f₁ f₂) (biprod.desc g₁ (-g₂)) _).ShortExact
  refine a3_shortExact_of_eval k fun x ↦ ?_
  rcases lineThree_cases x with rfl | rfl | rfl
  · refine ⟨fun y hy ↦ ⟨0, biprod_app_ext k (a3V 0) (by
        rw [hfst_f, map_zero]
        apply LineQuiver.intervalRepCoord_injective k (a3V 0) (a3V 2) (a3V 0)
        have h := hker (a3V 0) (by simp [a3V]) y hy
        rw [ite_eq_right (by simp [a3V])] at h
        rw [h, map_zero])
        (hsnd_zero (a3V 0) (by simp [a3V]) _ y)⟩,
      fun u₁ u₂ _ ↦ (eq_zero_of_isZero k (LineQuiver.isZero_intervalRep_obj k (a3V 1) (a3V 2)
        (by simp [a3V])) u₁).trans (eq_zero_of_isZero k
        (LineQuiver.isZero_intervalRep_obj k (a3V 1) (a3V 2) (by simp [a3V])) u₂).symm,
      hsurj (a3V 0) (by simp [a3V])⟩
  · refine ⟨fun y hy ↦ ⟨LineQuiver.intervalRepCoord k (a3V 0) (a3V 2) (a3V 1)
        (((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj (a3V 1))).hom y) •
        LineQuiver.intervalRepGenerator k (a3V 1) (a3V 2) (a3V 1),
      biprod_app_ext k (a3V 1) (hfst_lift (a3V 1) (by simp [a3V]) (by simp [a3V]) y)
        (by
          rw [hsnd_f]
          apply LineQuiver.intervalRepCoord_injective k (a3V 1) (a3V 1) (a3V 1)
          rw [intervalRepCoord_a3IntervalHom, ite_eq_left (by simp [a3V]), map_smul, smul_eq_mul,
            LineQuiver.intervalRepCoord_intervalRepGenerator, ite_eq_left (by simp [a3V]), mul_one]
          have h := hker (a3V 1) (by simp [a3V]) y hy
          rw [ite_eq_left ⟨le_rfl, le_rfl⟩] at h
          exact h)⟩,
      hinj (a3V 1) (by simp [a3V]), hsurj (a3V 1) (by simp [a3V])⟩
  · refine ⟨fun y _ ↦ ⟨LineQuiver.intervalRepCoord k (a3V 0) (a3V 2) (a3V 2)
        (((biprod.fst : R02 ⊞ R11 ⟶ R02).app ((Paths.of _).obj (a3V 2))).hom y) •
        LineQuiver.intervalRepGenerator k (a3V 1) (a3V 2) (a3V 2),
      biprod_app_ext k (a3V 2) (hfst_lift (a3V 2) (by simp [a3V]) (by simp [a3V]) y)
        (hsnd_zero (a3V 2) (by simp [a3V]) _ y)⟩,
      hinj (a3V 2) (by simp [a3V]), fun z ↦
        ⟨0, by
          rw [map_zero, eq_zero_of_isZero k
            (LineQuiver.isZero_intervalRep_obj k (a3V 0) (a3V 1) (by simp [a3V])) z]⟩⟩

private lemma a3_isAlmostSplit_of_unique
    {S : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3))}
    (hS : S.ShortExact) (hns : ¬ IsSplitEpi S.g) {i₁ i₃ : Fin 6}
    (hX₁ : S.X₁ = a3IntervalRep k i₁) (hX₃ : S.X₃ = a3IntervalRep k i₃)
    (huniq : ∀ j : Fin 6, ¬ Subsingleton (a3IntervalRep k i₁ ⟶ a3IntervalRep k j) →
      ¬ Subsingleton (Ext (a3IntervalRep k i₃) (a3IntervalRep k j) 1) → j = i₁) :
    S.IsAlmostSplit := by
  -- Step 1: Compare `S` against the canonical almost-split sequence `S₀` ending at `S.X₃`.
  have hp : ¬ Projective S.X₃ := fun _ ↦ hns hS.splittingOfProjective.isSplitEpi_g
  have hfd₃ : IsFinDim k (LineQuiver 3) S.X₃ := hX₃ ▸ isFinDim_intervalRep k _ _
  have hi₃ : Indecomposable S.X₃ := hX₃ ▸ LineQuiver.indecomposable_intervalRep (a3Endpoints_le i₃)
  obtain ⟨B, i₀, p₀, hw₀, _, hAS₀⟩ :=
    TauCeti.QuiverRep.exists_isAlmostSplit_arTranslate.{u, 0, 0, 0} S.X₃ hfd₃ hi₃ hp
  let S₀ : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3)) := ShortComplex.mk i₀ p₀ hw₀
  obtain ⟨φ, hφ₃⟩ := TauCeti.IsRightAlmostSplit.exists_hom_τ₃_eq_of_not_isSplitEpi
    hAS₀.isRightAlmostSplit_g hAS₀.shortExact.fIsKernel (𝟙 S.X₃) (by simpa using hns)
  -- Step 2: Show `φ.τ₁ ≠ 0` and identify `S₀.X₁` with `a3IntervalRep k i₁` via `Hom`/`Ext¹`.
  have hφ₁_ne : φ.τ₁ ≠ 0 := fun h0 ↦ by
    have hc : S.f ≫ φ.τ₂ = 0 := by rw [← φ.comm₁₂, h0, Limits.zero_comp]
    let s := hS.gIsCokernel.desc (CokernelCofork.ofπ φ.τ₂ hc)
    have hs : S.g ≫ s = φ.τ₂ := hS.gIsCokernel.fac (CokernelCofork.ofπ φ.τ₂ hc) .one
    have : Epi S.g := hS.epi_g
    exact hAS₀.isRightAlmostSplit_g.not_isSplitEpi
      (IsSplitEpi.mk' ⟨s, by rw [← cancel_epi S.g, ← Category.assoc, hs, φ.comm₂₃, hφ₃]⟩)
  obtain ⟨j, ⟨e₁⟩⟩ := exists_a3IntervalRep_of_indecomposable k S₀.X₁
    ((TauCeti.indecomposable_arTranslate_iff k (LineQuiver 3) S.X₃ hfd₃ hi₃).mpr hp)
    (TauCeti.isFinDim_arTranslate k (LineQuiver 3) S.X₃ hfd₃)
  have hhom_ne : ¬ Subsingleton (a3IntervalRep k i₁ ⟶ a3IntervalRep k j) := fun _ ↦ hφ₁_ne (by
    rw [← cancel_epi (eqToHom hX₁.symm), Limits.comp_zero, ← cancel_mono e₁.hom, Category.assoc,
      Limits.zero_comp]
    exact Subsingleton.elim _ 0)
  have hext_ne : ¬ Subsingleton (Ext (a3IntervalRep k i₃) (a3IntervalRep k j) 1) := fun _ ↦ by
    have : IsLocalRing (End S₀.X₃) := hAS₀.isRightAlmostSplit_g.isLocalRing_end
    have he : Ext S₀.X₃ S₀.X₁ 1 ≃ Ext (a3IntervalRep k i₃) (a3IntervalRep k j) 1 :=
      ⟨fun c ↦ ((Ext.mk₀ (eqToIso hX₃).inv).comp c (zero_add 1)).comp (Ext.mk₀ e₁.hom)
        (add_zero 1),
       fun c ↦ ((Ext.mk₀ (eqToIso hX₃).hom).comp c (zero_add 1)).comp (Ext.mk₀ e₁.inv)
        (add_zero 1),
       fun c ↦ by
         dsimp only
         rw [Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) rfl,
           Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) rfl,
           Ext.mk₀_comp_mk₀, e₁.hom_inv_id, Ext.comp_mk₀_id,
           Ext.mk₀_comp_mk₀_assoc, (eqToIso hX₃).hom_inv_id, Ext.mk₀_id_comp],
       fun c ↦ by
         dsimp only
         rw [Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) rfl,
           Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) rfl,
           Ext.mk₀_comp_mk₀, e₁.inv_hom_id, Ext.comp_mk₀_id,
           Ext.mk₀_comp_mk₀_assoc, (eqToIso hX₃).inv_hom_id, Ext.mk₀_id_comp]⟩
    have := he.subsingleton
    exact ((ShortComplex.ShortExact.isAlmostSplit_iff_extClass hAS₀.shortExact).mp hAS₀).1
      (Subsingleton.elim _ 0)
  -- Step 3: Deduce `φ.τ₁` is an isomorphism (by brickness) and transport `IsAlmostSplit`.
  obtain rfl : j = i₁ := huniq j hhom_ne hext_ne
  let ψ : a3IntervalRep k j ⟶ a3IntervalRep k j := eqToHom hX₁.symm ≫ φ.τ₁ ≫ e₁.hom
  have : IsIso ψ := isIso_of_ne_zero_end_intervalRep k (a3Endpoints_le j) fun h0 ↦ hφ₁_ne (by
    rw [← cancel_epi (eqToHom hX₁.symm), Limits.comp_zero, ← cancel_mono e₁.hom, Category.assoc,
      Limits.zero_comp]
    exact h0)
  have : IsIso φ.τ₁ := by
    rw [show φ.τ₁ = eqToHom hX₁ ≫ ψ ≫ e₁.inv by
      dsimp only [ψ, S₀]
      rw [Category.assoc, Category.assoc, e₁.hom_inv_id, Category.comp_id,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]]
    infer_instance
  have : IsIso φ.τ₃ := by rw [hφ₃]; infer_instance
  have : IsIso φ.τ₂ := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hS hAS₀.shortExact
  exact ShortComplex.isAlmostSplit_of_iso
    (ShortComplex.isoMk (asIso φ.τ₁) (asIso φ.τ₂) (asIso φ.τ₃) φ.comm₁₂ φ.comm₂₃).symm hAS₀

/-- The three explicit short complexes `a3ARSeqOne`, `a3ARSeqTwo`, and `a3ARSeqThree` are
Auslander–Reiten almost-split sequences over any field `k`. -/
theorem a3ARSeqs_isAlmostSplit :
    (a3ARSeqOne k).IsAlmostSplit ∧ (a3ARSeqTwo k).IsAlmostSplit ∧
      (a3ARSeqThree k).IsAlmostSplit := by
  -- Step 1: Show `Hom(I[i₁], I[j]) ≠ 0` and `Ext¹(I[i₃], I[j]) ≠ 0` uniquely select `j = i₁`.
  have huniq (i₁ i₃ : Fin 6)
      (hok : ∀ j : Fin 6, j ≠ i₁ →
        ¬ (a3Idx (a3Endpoints j).1 ≤ a3Idx (a3Endpoints i₁).1 ∧
            a3Idx (a3Endpoints i₁).1 ≤ a3Idx (a3Endpoints j).2 ∧
            a3Idx (a3Endpoints j).2 ≤ a3Idx (a3Endpoints i₁).2) ∨
          (let d := fun x : Fin 3 ↦ if a3Idx (a3Endpoints i₃).1 ≤ x ∧
              x ≤ a3Idx (a3Endpoints i₃).2 then (1 : ℤ) else 0
           let e := fun x : Fin 3 ↦ if a3Idx (a3Endpoints j).1 ≤ x ∧
              x ≤ a3Idx (a3Endpoints j).2 then (1 : ℤ) else 0
           d 0 * e 0 + d 1 * e 1 + d 2 * e 2 - d 0 * e 1 - d 1 * e 2 =
           if a3Idx (a3Endpoints j).1 ≤ a3Idx (a3Endpoints i₃).1 ∧
              a3Idx (a3Endpoints i₃).1 ≤ a3Idx (a3Endpoints j).2 ∧
              a3Idx (a3Endpoints j).2 ≤ a3Idx (a3Endpoints i₃).2 then 1 else 0) := by
        intro j hj; fin_cases j <;> simp only [a3Endpoints, a3Idx,
          TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex] <;>
          revert hj <;> decide) :
      ∀ j : Fin 6, ¬ Subsingleton (a3IntervalRep k i₁ ⟶ a3IntervalRep k j) →
        ¬ Subsingleton (Ext (a3IntervalRep k i₃) (a3IntervalRep k j) 1) → j = i₁ := by
    intro j hhom hext; by_contra hne
    have hok' := hok j hne
    rcases hok' with hno | h
    · simp only [← lineThree_le_iff] at hno
      exact hhom ⟨fun f g ↦ by
        rw [hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le i₁) hno f,
          hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le i₁) hno g]⟩
    · have hfi : IsFinDim k (LineQuiver 3) (a3IntervalRep k i₃) :=
        isFinDim_intervalRep k (a3Endpoints i₃).1 (a3Endpoints i₃).2
      have hfj : IsFinDim k (LineQuiver 3) (a3IntervalRep k j) :=
        isFinDim_intervalRep k (a3Endpoints j).1 (a3Endpoints j).2
      have heuler :=
        TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext_one.{u, 0, 0, u} hfi hfj
      have := TauCeti.QuiverRep.finiteDimensional_ext_one.{u, 0, 0, u} hfi hfj
      have h0 : eulerForm (LineQuiver 3) (fun x ↦ (dimVector (a3IntervalRep k i₃) x : ℤ))
          (fun x ↦ (dimVector (a3IntervalRep k j) x : ℤ)) =
          (Module.finrank k (a3IntervalRep k i₃ ⟶ a3IntervalRep k j) : ℤ) := by
        rw [lineThree_eulerForm_apply, a3IntervalRep_def, a3IntervalRep_def,
          finrank_hom_intervalRep k (a3Endpoints_le i₃) (a3Endpoints_le j)]
        simp only [dimVector_intervalRep, lineThree_le_iff, a3Idx_a3V,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact h
      exact hext ((Module.finrank_zero_iff (R := k)).mp (by omega))
  -- Step 2: Non-splitting criterion from vanishing reverse Hom spaces.
  have hns : ∀ {a b : LineQuiver 3} (_hab : a ≤ b) {X : QuiverRep.{u, 0, 0, u} k (LineQuiver 3)}
      (g : X ⟶ LineQuiver.intervalRep k a b), (∀ s : LineQuiver.intervalRep k a b ⟶ X, s = 0) →
      ¬ IsSplitEpi g := fun hab _ _ hz ⟨⟨s, hs⟩⟩ ↦ by
    rw [hz s, Limits.zero_comp] at hs
    exact (LineQuiver.indecomposable_intervalRep hab).1 ((IsZero.iff_id_eq_zero _).mpr hs.symm)
  -- Step 3: Conclude `IsAlmostSplit` for each of the three mesh complexes.
  refine ⟨a3_isAlmostSplit_of_unique k
      (a3_shortExact_of_adjacent k (a3V 1) (a3V 2) (by simp [a3Idx_a3V]))
      (hns (a3Endpoints_le 1) _ (hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le 1)
        (by simp only [a3Endpoints, LineQuiver.vertex_le_vertex_iff]; decide))) rfl rfl
      (huniq 2 1),
    a3_isAlmostSplit_of_unique k (a3ARSeqTwo_shortExact k)
      (hns (a3Endpoints_le 3) (a3ARSeqTwo k).g fun s ↦ by
        change LineQuiver.intervalRep k (a3Endpoints 3).1 (a3Endpoints 3).2 ⟶
            LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2 ⊞
              LineQuiver.intervalRep k (a3Endpoints 1).1 (a3Endpoints 1).2 at s
        change s = (0 : LineQuiver.intervalRep k (a3Endpoints 3).1 (a3Endpoints 3).2 ⟶
            LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2 ⊞
              LineQuiver.intervalRep k (a3Endpoints 1).1 (a3Endpoints 1).2)
        apply biprod.hom_ext <;> rw [Limits.zero_comp]
        · exact hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le 3)
            (by simp only [a3Endpoints, LineQuiver.vertex_le_vertex_iff]; decide) _
        · exact hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le 3)
            (by simp only [a3Endpoints, LineQuiver.vertex_le_vertex_iff]; decide) _)
      rfl rfl (huniq 4 3),
    a3_isAlmostSplit_of_unique k
      (a3_shortExact_of_adjacent k (a3V 0) (a3V 1) (by simp [a3Idx_a3V]))
      (hns (a3Endpoints_le 0) _ (hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le 0)
        (by simp only [a3Endpoints, LineQuiver.vertex_le_vertex_iff]; decide))) rfl rfl
      (huniq 1 0)⟩

private lemma not_isIrreducible_of_factor_zero_back {a b e f : LineQuiver 3} (c d : LineQuiver 3)
    (hc : (c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ (e ≤ c ∧ c ≤ f ∧ f ≤ d) ∧ a ≤ f ∧
      ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d) ∧ ¬ (c ≤ e ∧ e ≤ d ∧ d ≤ f))
    (h : LineQuiver.intervalRep k a b ⟶ LineQuiver.intervalRep k e f) :
    ¬ IsIrreducibleMorphism h := fun hirr ↦ by
  rcases hc with ⟨h₁, h₂, haf, hback₁, hback₂⟩
  set r := LineQuiver.intervalRepCoord k e f a
    (h.app ((Paths.of _).obj a) (LineQuiver.intervalRepGenerator k a b a))
  rcases hirr.factors (r • a3IntervalHom k h₁) (a3IntervalHom k h₂) (by
      rw [Linear.smul_comp, a3IntervalHom_comp k h₁ h₂ haf]
      exact (hom_intervalRep_eq_smul k
        ⟨le_trans h₂.1 h₁.1, haf, le_trans h₂.2.2 h₁.2.2⟩ h).symm) with _ | _
  · have hid := IsSplitMono.id (r • a3IntervalHom k h₁)
    rw [hom_intervalRep_eq_zero_of_not_cond k (le_trans h₁.1 h₁.2.1)
      hback₁ (retraction _), Limits.comp_zero] at hid
    exact (LineQuiver.indecomposable_intervalRep (le_trans h₁.2.1 h₁.2.2)).1
      ((IsZero.iff_id_eq_zero _).mpr hid.symm)
  · have hid := IsSplitEpi.id (a3IntervalHom k h₂)
    rw [hom_intervalRep_eq_zero_of_not_cond k (le_trans h₂.1 h₂.2.1)
      hback₂ (section_ _), Limits.zero_comp] at hid
    exact (LineQuiver.indecomposable_intervalRep (le_trans h₂.1 h₂.2.1)).1
      ((IsZero.iff_id_eq_zero _).mpr hid.symm)

private noncomputable def a3VertexRepIso (i : Fin 6) :
    (a3VertexEquiv k i).representative ≅ a3IntervalRep k i :=
  eqToIso (congrArg IrreducibleMorphismQuiver.representative (a3VertexEquiv_apply k i)) ≪≫
    IrreducibleMorphismQuiver.representativeIso k
      (isFinDim_a3IntervalRep k i)
      (indecomposable_a3IntervalRep k i)

private lemma a3_card_arrows_eq_one_of_exists {i j : Fin 6}
    (hex : ∃ f : a3IntervalRep k i ⟶ a3IntervalRep k j, IsIrreducibleMorphism f) :
    Nat.card (a3VertexEquiv k i ⟶ a3VertexEquiv k j) = 1 := by
  have := TauCeti.QuiverRep.finiteDimensional_hom
    (isFinDim_a3IntervalRep k i) (isFinDim_a3IntervalRep k j)
  have hne : Nonempty (a3VertexEquiv k i ⟶ a3VertexEquiv k j) := by
    rw [IrreducibleMorphismQuiver.nonempty_arrows_iff,
      TauCeti.nontrivial_irreducibleMorphismSpace_iff]
    obtain ⟨f, hf⟩ := hex
    let ei := a3VertexRepIso k i; let ej := a3VertexRepIso k j
    have := Iso.isIso_inv ej
    exact ⟨ei.hom ≫ f ≫ ej.inv, (hf.comp_iso ej.inv).iso_comp ei.hom⟩
  have hpos : 0 < Nat.card (a3VertexEquiv k i ⟶ a3VertexEquiv k j) := Nat.card_pos
  rw [a3VertexEquiv_apply, a3VertexEquiv_apply, IrreducibleMorphismQuiver.card_arrows_of] at hpos ⊢
  have hle := TauCeti.finrank_irreducibleMorphismSpace_le (k := k)
    (C := QuiverRep.{u, 0, 0, u} k (LineQuiver 3))
    (X := a3IntervalRep k i) (Y := a3IntervalRep k j)
  have hhom_le : Module.finrank k (a3IntervalRep k i ⟶ a3IntervalRep k j) ≤ 1 := by
    rw [a3IntervalRep_def, a3IntervalRep_def,
      finrank_hom_intervalRep k (a3Endpoints_le i) (a3Endpoints_le j)]
    split_ifs <;> omega
  omega

private lemma a3_card_arrows_eq_zero_of_not_exists {i j : Fin 6}
    (hno : ∀ f : a3IntervalRep k i ⟶ a3IntervalRep k j, ¬ IsIrreducibleMorphism f) :
    Nat.card (a3VertexEquiv k i ⟶ a3VertexEquiv k j) = 0 := by
  rw [IrreducibleMorphismQuiver.card_arrows]
  have : Subsingleton (TauCeti.irreducibleMorphismSpace k
      (a3VertexEquiv k i).representative (a3VertexEquiv k j).representative) := by
    rw [TauCeti.subsingleton_irreducibleMorphismSpace_iff (k := k)]; intro f hf
    let ei := a3VertexRepIso k i; let ej := a3VertexRepIso k j; have := Iso.isIso_inv ei
    exact hno (ei.inv ≫ f ≫ ej.hom) ((hf.comp_iso ej.hom).iso_comp ei.inv)
  exact Module.finrank_zero_of_subsingleton

/-- Exact calculation of all 36 irreducible arrow counts in the Auslander–Reiten quiver of `A₃`. -/
theorem a3_arArrow_card (i j : Fin 6) :
    Nat.card (a3VertexEquiv k i ⟶ a3VertexEquiv k j) = if a3HasARArrow i j then 1 else 0 := by
  obtain ⟨hS1, hS2, hS3⟩ := a3ARSeqs_isAlmostSplit k
  have hnz (r : Fin 6) : ¬ IsZero (a3IntervalRep k r) :=
    (LineQuiver.indecomposable_intervalRep (a3Endpoints_le r)).1
  have hf_irr {S : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3))} (hS : S.IsAlmostSplit)
      (h : ¬ IsZero S.X₂) : IsIrreducibleMorphism S.f :=
    have : IsSplitEpi (𝟙 S.X₂) := IsSplitEpi.mk' ⟨𝟙 _, Category.id_comp _⟩
    by simpa using hS.isIrreducibleMorphism_f_comp h (𝟙 S.X₂)
  have hg_irr {S : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3))} (hS : S.IsAlmostSplit)
      (h : ¬ IsZero S.X₂) : IsIrreducibleMorphism S.g :=
    have : IsSplitMono (𝟙 S.X₂) := IsSplitMono.mk' ⟨𝟙 _, Category.id_comp _⟩
    by simpa using hS.isIrreducibleMorphism_comp_g h (𝟙 S.X₂)
  by_cases har : a3HasARArrow i j
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd har hn]; unfold a3ARSeqTwo at hS2
    rcases har with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a3_card_arrows_eq_one_of_exists k ⟨_, hf_irr hS1 (hnz 4)⟩
    · let p : LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2 ⊞
          LineQuiver.intervalRep k (a3Endpoints 1).1 (a3Endpoints 1).2 ⟶
          LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2 := biprod.fst
      have : IsSplitEpi p := IsSplitEpi.mk' ⟨biprod.inl, biprod.inl_fst⟩
      have hnz5 : ¬ IsZero (LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2) :=
        hnz 5
      exact a3_card_arrows_eq_one_of_exists k ⟨_, hS2.isIrreducibleMorphism_f_comp hnz5 p⟩
    · exact a3_card_arrows_eq_one_of_exists k ⟨_, hg_irr hS1 (hnz 4)⟩
    · let q : LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2 ⟶
          LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2 ⊞
            LineQuiver.intervalRep k (a3Endpoints 1).1 (a3Endpoints 1).2 := biprod.inl
      have : IsSplitMono q := IsSplitMono.mk' ⟨biprod.fst, biprod.inl_fst⟩
      have hnz5 : ¬ IsZero (LineQuiver.intervalRep k (a3Endpoints 5).1 (a3Endpoints 5).2) :=
        hnz 5
      exact a3_card_arrows_eq_one_of_exists k ⟨_, hS2.isIrreducibleMorphism_comp_g hnz5 q⟩
    · exact a3_card_arrows_eq_one_of_exists k ⟨_, hf_irr hS3 (hnz 3)⟩
    · exact a3_card_arrows_eq_one_of_exists k ⟨_, hg_irr hS3 (hnz 3)⟩
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp har]
    by_cases hij : i = j
    · subst hij
      exact a3_card_arrows_eq_zero_of_not_exists k fun f hf ↦
        hf.not_isIso (isIso_of_ne_zero_end_intervalRep k (a3Endpoints_le i) hf.ne_zero)
    · by_cases hhom : (a3Endpoints j).1 ≤ (a3Endpoints i).1 ∧
          (a3Endpoints i).1 ≤ (a3Endpoints j).2 ∧ (a3Endpoints j).2 ≤ (a3Endpoints i).2
      · rcases a3_nonArrow_classification har hij hhom with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact a3_card_arrows_eq_zero_of_not_exists k
            (not_isIrreducible_of_factor_zero_back k (a3V 1) (a3V 2) (by simp [a3Endpoints, a3V]))
        · exact a3_card_arrows_eq_zero_of_not_exists k
            (not_isIrreducible_of_factor_zero_back k (a3V 0) (a3V 2) (by simp [a3Endpoints, a3V]))
        · exact a3_card_arrows_eq_zero_of_not_exists k
            (not_isIrreducible_of_factor_zero_back k (a3V 0) (a3V 1) (by simp [a3Endpoints, a3V]))
      · exact a3_card_arrows_eq_zero_of_not_exists k fun f hf ↦ hf.ne_zero
          (hom_intervalRep_eq_zero_of_not_cond k (a3Endpoints_le i) hhom f)

/-- Exact action of `arTranslation.translate` on all 6 vertices of `A₃`, matching
`quiverCoxeterMatrix (TauCeti.LineQuiver 3) *ᵥ dimVector` on the 3 non-projective vertices. -/
theorem a3_arTranslation_translate :
    (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 2) = none ∧
    (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 4) = none ∧
    (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 5) = none ∧
    (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 1) =
      some (a3VertexEquiv k 2) ∧
    (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 3) =
      some (a3VertexEquiv k 4) ∧
    (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 0) =
      some (a3VertexEquiv k 1) ∧
    (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 2) x : ℤ)) =
      quiverCoxeterMatrix (LineQuiver 3)
          (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ
        (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 1) x : ℤ)) ∧
    (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 4) x : ℤ)) =
      quiverCoxeterMatrix (LineQuiver 3)
          (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ
        (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 3) x : ℤ)) ∧
    (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 1) x : ℤ)) =
      quiverCoxeterMatrix (LineQuiver 3)
          (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ
        (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 0) x : ℤ)) := by
  obtain ⟨e2⟩ := a3_indecProjRep_iso_interval k (a3V 2)
  obtain ⟨e1⟩ := a3_indecProjRep_iso_interval k (a3V 1)
  obtain ⟨e0⟩ := a3_indecProjRep_iso_interval k (a3V 0)
  obtain ⟨hS1, hS2, hS3⟩ := a3ARSeqs_isAlmostSplit k
  have htr {S : ShortComplex (QuiverRep.{u, 0, 0, u} k (LineQuiver 3))} {i₁ i₃ : Fin 6}
      (hS : S.IsAlmostSplit)
      (h1 : S.X₁ = LineQuiver.intervalRep k (a3Endpoints i₁).1 (a3Endpoints i₁).2)
      (h3 : S.X₃ = LineQuiver.intervalRep k (a3Endpoints i₃).1 (a3Endpoints i₃).2) :
      (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k i₃) =
        some (a3VertexEquiv k i₁) := by
    have hS' := ShortComplex.isAlmostSplit_of_iso (ShortComplex.isoMk (eqToIso h1) (Iso.refl _)
      (eqToIso h3) (by simp) (by simp) :
        S ≅ ShortComplex.mk (eqToHom h1.symm ≫ S.f) (S.g ≫ eqToHom h3)
          (by rw [Category.assoc, ← Category.assoc S.f, S.zero, Limits.zero_comp,
            Limits.comp_zero])) hS
    rw [a3VertexEquiv_apply, a3VertexEquiv_apply, TauCeti.ARTranslation.translate_of_eq_some_of_iff]
    exact ⟨hS'.not_projective_X₃, by
      rw [TauCeti.arTranslation_obj]
      exact (hS'.nonempty_iso_arTranslate (isFinDim_intervalRep k _ _)).map Iso.symm⟩
  have hnone {i : Fin 6} {x : LineQuiver 3}
      (e : indecProjRep.{u, 0, 0} k (LineQuiver 3) x ≅ a3IntervalRep k i) :
      (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k i) = none := by
    rw [a3VertexEquiv_apply]
    exact (TauCeti.ARTranslation.translate_of_eq_none_iff _ _ _).mpr
      (Projective.of_iso e inferInstance)
  refine ⟨hnone e2, hnone e1, hnone e0, htr hS1 rfl rfl, htr hS2 rfl rfl, htr hS3 rfl rfl,
    ?_, ?_, ?_⟩
  all_goals
    rw [lineThree_coxeterMatrix_mulVec]; funext x
    rcases lineThree_cases x with rfl | rfl | rfl <;>
      simp only [a3IntervalRep_def, dimVector_intervalRep, a3Endpoints, LineQuiver.le_iff,
        a3V, a3Idx, TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex] <;> decide

/-- Complete six-vertex Auslander–Reiten quiver knitting characterization on `A₃` over any
field `k`. -/
theorem typeA3Quiver_sixIndecomp_arKnitting :
    Nat.card (IrreducibleMorphismQuiver k (IsFinDim.{u, 0, 0, u} k (LineQuiver 3))) = 6 ∧
      (∀ i j : Fin 6, Module.finrank k (a3IntervalRep k i ⟶ a3IntervalRep k j) =
        if (a3Endpoints j).1 ≤ (a3Endpoints i).1 ∧ (a3Endpoints i).1 ≤ (a3Endpoints j).2 ∧
            (a3Endpoints j).2 ≤ (a3Endpoints i).2 then 1 else 0) ∧
      (∀ i j : Fin 6,
        Nat.card (a3VertexEquiv k i ⟶ a3VertexEquiv k j) = if a3HasARArrow i j then 1 else 0) ∧
      ((arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 2) = none ∧
        (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 4) = none ∧
        (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 5) = none ∧
        (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 1) =
          some (a3VertexEquiv k 2) ∧
        (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 3) =
          some (a3VertexEquiv k 4) ∧
        (arTranslation.{u, 0, 0, 0} k (LineQuiver 3)).translate (a3VertexEquiv k 0) =
          some (a3VertexEquiv k 1) ∧
        (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 2) x : ℤ)) =
          quiverCoxeterMatrix (LineQuiver 3)
              (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ
            (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 1) x : ℤ)) ∧
        (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 4) x : ℤ)) =
          quiverCoxeterMatrix (LineQuiver 3)
              (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ
            (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 3) x : ℤ)) ∧
        (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 1) x : ℤ)) =
          quiverCoxeterMatrix (LineQuiver 3)
              (TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder _) *ᵥ
            (fun x : LineQuiver 3 ↦ (dimVector (a3IntervalRep k 0) x : ℤ))) ∧
      ((a3ARSeqOne k).IsAlmostSplit ∧ (a3ARSeqTwo k).IsAlmostSplit ∧
        (a3ARSeqThree k).IsAlmostSplit) :=
  ⟨card_a3_arQuiver_vertices k,
    fun i j ↦ finrank_hom_intervalRep k (a3Endpoints_le i) (a3Endpoints_le j),
    a3_arArrow_card k, a3_arTranslation_translate k, a3ARSeqs_isAlmostSplit k⟩

end A3OverField

example : Nat.card (IrreducibleMorphismQuiver ℚ (IsFinDim.{0, 0, 0, 0} ℚ (LineQuiver 3))) = 6 ∧
    Module.finrank ℚ (a3IntervalRep ℚ 5 ⟶ a3IntervalRep ℚ 3) = 1 ∧
    Module.finrank ℚ (a3IntervalRep ℚ 3 ⟶ a3IntervalRep ℚ 5) = 0 ∧
    (a3ARSeqOne ℚ).IsAlmostSplit :=
  ⟨card_a3_arQuiver_vertices ℚ,
    by rw [a3IntervalRep_def, a3IntervalRep_def,
      finrank_hom_intervalRep ℚ (a3Endpoints_le 5) (a3Endpoints_le 3)]
       simp [a3Endpoints],
    by rw [a3IntervalRep_def, a3IntervalRep_def,
      finrank_hom_intervalRep ℚ (a3Endpoints_le 3) (a3Endpoints_le 5)]
       simp [a3Endpoints],
    (a3ARSeqs_isAlmostSplit ℚ).1⟩

end TypeA3ARQuiver
end PaperLib.RepresentationTheory.AuslanderReiten
