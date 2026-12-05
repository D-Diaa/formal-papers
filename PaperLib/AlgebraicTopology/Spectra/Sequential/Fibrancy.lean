/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.Sequential.Basic
public import Mathlib.CategoryTheory.CodiscreteCategory

import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Codiscrete

/-!
# Sequential Level Fibrancy, Sequential `Ω`-Prespectra, and Non-Vacuity Witnesses

This module proves that the minimal simplicial circle `SSet.S1 = Δ[1]/∂Δ[1]` is not a Kan complex
(`TauCeti.not_kanComplex_S1`), defines level fibrancy (`TauCeti.SequentialSpectrum.IsLevelFibrant`)
and sequential `Ω`-prespectra (`TauCeti.SequentialSpectrum.IsOmegaPrespectrum`), and constructs
domain-authentic `[Nontrivial]` witnesses separating arbitrary sequential spectra, level-fibrant
sequential spectra, and sequential `Ω`-prespectra (`truncatedDiscreteInt`, `pointedCodiscreteInt`,
and `codiscreteInt`).

## Main declarations

* `TauCeti.simplicialCircleLoop`, `TauCeti.circle_one_simplex_eq_point_or_circleLoop`,
  `TauCeti.circleLoop_ne_point`, `TauCeti.not_kanComplex_S1`: the non-degenerate `1`-simplex of
  `SSet.S1`, its dichotomy with the basepoint, and non-Kan-fibrancy of `S¹`.
* `TauCeti.SequentialSpectrum.IsLevelFibrant`,
  `TauCeti.SequentialSpectrum.isLevelFibrant_iff_of_iso`,
  `TauCeti.SequentialSpectrum.IsOmegaPrespectrum`: level fibrancy and sequential `Ω`-prespectra.
* `TauCeti.SequentialSpectrum.not_isLevelFibrant_free_zero_circle`,
  `TauCeti.SequentialSpectrum.truncatedDiscreteInt`,
  `TauCeti.SequentialSpectrum.not_isOmegaPrespectrum_truncatedDiscreteInt`,
  `TauCeti.SequentialSpectrum.pointedCodiscreteInt`,
  `TauCeti.SequentialSpectrum.codiscreteInt`,
  `TauCeti.SequentialSpectrum.isOmegaPrespectrum_codiscreteInt`: `[Nontrivial]` positive and
  negative witnesses separating level fibrancy and the sequential `Ω`-prespectrum condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Opposite Simplicial

namespace TauCeti

/-! ### Non-fibrancy of the simplicial circle `S¹` -/

private instance subsingleton_stdSimplex_obj₀ (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{0}).obj n) :=
  SSet.stdSimplex.objEquiv.subsingleton_congr.2
    ⟨fun a b ↦ SimplexCategory.Hom.ext a b (OrderHom.ext _ _ (funext fun i ↦
      Fin.eq_zero (a.toOrderHom i) ▸ (Fin.eq_zero (b.toOrderHom i)).symm))⟩

/-- The non-degenerate `1`-simplex (fundamental loop) of the minimal simplicial circle
`SSet.S1 = Δ[1]/∂Δ[1]`. -/
noncomputable def simplicialCircleLoop : SSet.S1 _⦋1⦌ :=
  SSet.S1.quotient.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- Every `1`-simplex of `SSet.S1` is either the basepoint `1`-simplex or `simplicialCircleLoop`. -/
lemma circle_one_simplex_eq_point_or_circleLoop (x : SSet.S1 _⦋1⦌) :
    x = PointedSSet.circle.point (op ⦋1⦌) ∨ x = simplicialCircleLoop := by
  have hsurj : Function.Surjective (SSet.S1.quotient.app (op ⦋1⦌)) :=
    (epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app SSet.S1.quotient).1 inferInstance (op ⦋1⦌))
  obtain ⟨u, rfl⟩ := hsurj x
  let α : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv u
  have hu : u = SSet.stdSimplex.objEquiv.symm α :=
    (SSet.stdSimplex.objEquiv.symm_apply_apply u).symm
  rw [hu]
  have hc (i : Fin 2) :
      SSet.S1.quotient.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ i)) =
        PointedSSet.circle.point (op ⦋1⦌) := by
    have hq := congr_hom (congr_app (SSet.S1.δ_quotient i) (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    have hmap : (SSet.stdSimplex.δ i).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ i) :=
      SSet.stdSimplex.objEquiv.injective rfl
    rw [NatTrans.comp_app, types_comp_apply, hmap] at hq
    exact hq.trans (PointedSSet.hom_app PointedSSet.circle (op ⦋1⦌) _)
  let f := α.toOrderHom
  have h01 : f 0 = 0 ∨ f 0 = 1 := by generalize f 0 = a; fin_cases a <;> simp
  have h11 : f 1 = 0 ∨ f 1 = 1 := by generalize f 1 = b; fin_cases b <;> simp
  have mkExt (β : ⦋1⦌ ⟶ ⦋1⦌) (h0 : f 0 = β.toOrderHom 0) (h1 : f 1 = β.toOrderHom 1) : α = β :=
    SimplexCategory.Hom.ext α β (OrderHom.ext _ _ (funext fun i : Fin 2 ↦ by
      fin_cases i <;> [exact h0; exact h1]))
  rcases h01 with h0 | h0 <;> rcases h11 with h1 | h1
  · exact Or.inl (mkExt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1) h0 h1 ▸ hc 1)
  · exact Or.inr (mkExt (𝟙 ⦋1⦌) h0 h1 ▸ rfl)
  · exact absurd (h0 ▸ h1 ▸ f.monotone (by decide : (0 : Fin 2) ≤ 1)) (by decide)
  · exact Or.inl (mkExt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 0) h0 h1 ▸ hc 0)

private noncomputable def circleToSingleObjNerve {M : Type} [Monoid M] (m : M) :
    SSet.S1 ⟶ nerve (SingleObj M) :=
  let e1 : (nerve (SingleObj M)) _⦋1⦌ :=
    @ComposableArrows.mk₁ (SingleObj M) _ (SingleObj.star M) (SingleObj.star M) m
  SSet.S1.desc (SSet.yonedaEquiv.symm e1) (SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl))

private lemma edgeElem_circleToSingleObjNerve_loop {M : Type} [Monoid M] (m : M) :
    nerve.edgeElem ((circleToSingleObjNerve m).app (op ⦋1⦌) simplicialCircleLoop) = m := by
  let e1 : (nerve (SingleObj M)) _⦋1⦌ :=
    @ComposableArrows.mk₁ (SingleObj M) _ (SingleObj.star M) (SingleObj.star M) m
  have hw : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e1 =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e1 :=
    SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  have h := congr_hom (congr_app (SSet.S1.quotient_desc (SSet.yonedaEquiv.symm e1) hw) (op ⦋1⦌))
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  rw [NatTrans.comp_app, types_comp_apply] at h
  exact (congrArg nerve.edgeElem h).trans (congrArg nerve.edgeElem (SSet.yonedaEquiv.right_inv e1))

private lemma edgeElem_circleToSingleObjNerve_point {M : Type} [Monoid M] (m : M) :
    nerve.edgeElem ((circleToSingleObjNerve m).app (op ⦋1⦌)
      (PointedSSet.circle.point (op ⦋1⦌))) = 1 := by
  have hp : (circleToSingleObjNerve m).app (op ⦋1⦌) (PointedSSet.circle.point (op ⦋1⦌)) =
      (nerve (SingleObj M)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((circleToSingleObjNerve m).app (op ⦋0⦌) (PointedSSet.circle.point (op ⦋0⦌))) := by
    rw [← PointedSSet.map_point PointedSSet.circle (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op]
    exact NatTrans.naturality_apply (circleToSingleObjNerve m)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (PointedSSet.circle.point (op ⦋0⦌))
  rw [hp, nerve.edgeElem_map]

/-- The fundamental loop `simplicialCircleLoop` of `SSet.S1` is distinct from the basepoint
`1`-simplex. -/
lemma circleLoop_ne_point : simplicialCircleLoop ≠ PointedSSet.circle.point (op ⦋1⦌) := by
  intro h
  have heq := congrArg (fun x ↦ nerve.edgeElem
    ((circleToSingleObjNerve (Multiplicative.ofAdd (1 : ℤ))).app (op ⦋1⦌) x)) h
  rw [edgeElem_circleToSingleObjNerve_loop, edgeElem_circleToSingleObjNerve_point] at heq
  exact absurd (Multiplicative.ofAdd.injective heq) (by decide)

/-- The minimal simplicial circle `SSet.S1 = Δ[1]/∂Δ[1]` is not a Kan complex: the inner `2`-horn
with faces `d₀ = simplicialCircleLoop` and `d₂ = simplicialCircleLoop` has no filler in `S¹`. -/
theorem not_kanComplex_S1 : ¬ SSet.KanComplex SSet.S1 := by
  intro hKan
  have hd_loop (i : Fin 2) :
      SSet.S1.δ i simplicialCircleLoop = PointedSSet.circle.point (op ⦋0⦌) := by
    have hq := congr_hom (congr_app (SSet.S1.δ_quotient i) (op ⦋0⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    rw [simplicialCircleLoop, ← SSet.δ_naturality_apply]
    have hδ : Δ[1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        (SSet.stdSimplex.δ i).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) :=
      SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j : Fin 1 ↦ by
          fin_cases j; rfl)))
    rw [NatTrans.comp_app, types_comp_apply] at hq
    exact (congrArg _ hδ).trans (hq.trans (PointedSSet.hom_app PointedSSet.circle (op ⦋0⦌) _))
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{0}) ⟶ SSet.S1 :=
    fun _ _ ↦ SSet.yonedaEquiv.symm simplicialCircleLoop
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]; intro j k hj hk hjk
    have hpair : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
    rcases hpair with ⟨rfl, rfl⟩
    apply SSet.yonedaEquiv.injective
    simp only [f, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (hd_loop 1).trans (hd_loop 0).symm
  obtain ⟨σ, hσ⟩ := (SSet.KanComplex.iff.1 hKan) f hf
  let w : SSet.S1 _⦋2⦌ := SSet.yonedaEquiv σ
  have hw (j : Fin 3) (hj : j ≠ 1) : SSet.S1.δ j w = simplicialCircleLoop := by
    simpa [w, f, SSet.stdSimplex.yonedaEquiv_δ_comp] using congrArg SSet.yonedaEquiv (hσ j hj)
  have heq := nerve.edgeElem_app_δ_one (circleToSingleObjNerve (Multiplicative.ofAdd (1 : ℤ))) w
  rw [hw 0 (by decide), hw 2 (by decide), edgeElem_circleToSingleObjNerve_loop] at heq
  rcases circle_one_simplex_eq_point_or_circleLoop (SSet.S1.δ 1 w) with h1 | h1
  · rw [h1, edgeElem_circleToSingleObjNerve_point] at heq
    exact absurd (Multiplicative.ofAdd.injective heq) (by decide)
  · rw [h1, edgeElem_circleToSingleObjNerve_loop] at heq
    exact absurd (Multiplicative.ofAdd.injective heq) (by decide)

/-! ### Sequential fibrancy, sequential `Ω`-prespectra, and non-vacuity witnesses -/

namespace SequentialSpectrum

/-- A sequential spectrum `X` is *level fibrant* if the underlying simplicial set of `X.level n` is
a Kan complex for every `n : ℕ`. -/
class IsLevelFibrant (X : SequentialSpectrum) : Prop where
  /-- Every level `X.level n` has a Kan-complex underlying simplicial set. -/
  kanComplex_level (n : ℕ) : SSet.KanComplex (X.level n).right

attribute [instance] IsLevelFibrant.kanComplex_level
/-- Characterization of sequential level fibrancy as degreewise Kan fibrancy. -/
@[simp, grind =] lemma isLevelFibrant_iff (X : SequentialSpectrum) :
    X.IsLevelFibrant ↔ ∀ n : ℕ, SSet.KanComplex (X.level n).right :=
  ⟨fun h ↦ h.kanComplex_level, fun h ↦ ⟨h⟩⟩

open SSet.modelCategoryQuillen in
/-- Level fibrancy transfers along isomorphisms of sequential spectra. -/
theorem isLevelFibrant_of_iso {X Y : SequentialSpectrum} (e : X ≅ Y) [X.IsLevelFibrant] :
    Y.IsLevelFibrant where
  kanComplex_level n :=
    have : IsIso (e.inv.app n).right :=
      ((Under.forget (Δ[0] : SSet.{0})).mapIso
        ((SequentialPrespectrum.evaluation PointedSSet.circle n).mapIso e)).isIso_inv
    HomotopicalAlgebra.isFibrant_of_fibration (p := (e.inv.app n).right)

/-- Level fibrancy is invariant under isomorphism of sequential spectra. -/
theorem isLevelFibrant_iff_of_iso {X Y : SequentialSpectrum} (e : X ≅ Y) :
    X.IsLevelFibrant ↔ Y.IsLevelFibrant :=
  ⟨fun _ ↦ isLevelFibrant_of_iso e, fun _ ↦ isLevelFibrant_of_iso e.symm⟩

/-- A sequential spectrum `X` is a *sequential `Ω`-prespectrum* if it is level fibrant and for
every `n : ℕ`, the underlying simplicial map of `X.adjointStructureMap n : X_n ⟶ Ω X_{n+1}` is a
weak homotopy equivalence of simplicial sets. -/
class IsOmegaPrespectrum (X : SequentialSpectrum) : Prop extends X.IsLevelFibrant where
  /-- Every adjoint structure map `X_n ⟶ Ω X_{n+1}` is a weak homotopy equivalence on underlying
  simplicial sets. -/
  isWeakHomotopyEquivalence_adjointStructureMap (n : ℕ) :
    SSet.IsWeakHomotopyEquivalence (X.adjointStructureMap n).right
attribute [instance] IsOmegaPrespectrum.isWeakHomotopyEquivalence_adjointStructureMap

/-- Characterization of sequential `Ω`-prespectra by level fibrancy and adjoint structure weak
homotopy equivalences. -/
@[simp, grind =] lemma isOmegaPrespectrum_iff (X : SequentialSpectrum) :
    X.IsOmegaPrespectrum ↔
      X.IsLevelFibrant ∧
        ∀ n : ℕ, SSet.IsWeakHomotopyEquivalence (X.adjointStructureMap n).right :=
  ⟨fun h ↦ ⟨h.toIsLevelFibrant, h.isWeakHomotopyEquivalence_adjointStructureMap⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsLevelFibrant := h₁, isWeakHomotopyEquivalence_adjointStructureMap := h₂ }⟩

/-- Level `0` of `(SequentialPrespectrum.free S¹ 0).obj S¹` has `[Nontrivial]` `1`-simplices. -/
instance nontrivial_free_zero_circle_level_zero :
    Nontrivial
      ((((SequentialPrespectrum.free PointedSSet.circle 0).obj
        PointedSSet.circle).level 0).right.obj (op ⦋1⦌)) := by
  rw [SequentialPrespectrum.free_obj, SequentialPrespectrum.freeObj_level_self]
  exact ⟨⟨simplicialCircleLoop, PointedSSet.circle.point (op ⦋1⦌), circleLoop_ne_point⟩⟩

/-- `(SequentialPrespectrum.free S¹ 0).obj S¹` is not level fibrant because level `0` is `S¹`. -/
theorem not_isLevelFibrant_free_zero_circle :
    ¬ IsLevelFibrant
      ((SequentialPrespectrum.free PointedSSet.circle 0).obj PointedSSet.circle) := fun h ↦ by
  have h0 := h.kanComplex_level 0
  rw [SequentialPrespectrum.free_obj, SequentialPrespectrum.freeObj_level_self] at h0
  exact not_kanComplex_S1 h0

/-- The sequential spectrum with discrete `ℤ` pointed at `0` in degree `0` and the point in all
positive degrees. -/
noncomputable def truncatedDiscreteInt : SequentialSpectrum where
  level
    | 0 => Under.mk (SSet.const (show ((Functor.const SimplexCategoryᵒᵖ).obj ℤ) _⦋0⦌ from (0 : ℤ)))
    | _ + 1 => Under.mk (𝟙 (Δ[0] : SSet.{0}))
  structureMap _ := SequentialPrespectrum.isTerminalBasepoint.from _

/-- The underlying simplicial set of level `0` of `truncatedDiscreteInt` is discrete `ℤ`. -/
@[simp, grind =] lemma truncatedDiscreteInt_level_zero_right :
    (truncatedDiscreteInt.level 0).right = (Functor.const SimplexCategoryᵒᵖ).obj ℤ := rfl

/-- Every positive level of `truncatedDiscreteInt` is the basepoint `(Δ[0], id)`. -/
@[simp, grind =] lemma truncatedDiscreteInt_level_succ (n : ℕ) :
    truncatedDiscreteInt.level (n + 1) = Under.mk (𝟙 (Δ[0] : SSet.{0})) := rfl

/-- Level `0` of `truncatedDiscreteInt` has `[Nontrivial]` `0`-simplices (`ℤ`). -/
instance nontrivial_truncatedDiscreteInt_level_zero :
    Nontrivial ((truncatedDiscreteInt.level 0).right.obj (op ⦋0⦌)) := by
  change Nontrivial ℤ; infer_instance

/-- `truncatedDiscreteInt` is level fibrant because discrete simplicial sets and `Δ[0]` are Kan
complexes. -/
instance isLevelFibrant_truncatedDiscreteInt : IsLevelFibrant truncatedDiscreteInt where
  kanComplex_level
    | 0 => SSet.kanComplex_const ℤ
    | _ + 1 => SSet.kanComplex_of_isTerminal SSet.stdSimplex.isTerminalObj₀

/-- `truncatedDiscreteInt` is not a sequential `Ω`-prespectrum: its `0`-th adjoint structure map
sends the disconnected Kan complex `const ℤ` to the subsingleton loop space `Ω(*)`. -/
theorem not_isOmegaPrespectrum_truncatedDiscreteInt :
    ¬ IsOmegaPrespectrum truncatedDiscreteInt := by
  intro hOmega
  let B := PointedSSet.basedMaps PointedSSet.circle (truncatedDiscreteInt.level 1)
  let L := (CategoryTheory.ihom PointedSSet.circle).obj (truncatedDiscreteInt.level 1)
  have : SSet.IsWeaklyContractible L.right := by
    refine SSet.IsWeaklyContractible.of_homotopy (x := L.point (op ⦋0⦌))
      (SSet.Homotopy.mk' (CartesianMonoidalCategory.fst L.right Δ[1]) ?_
        (SSet.ι₁_fst L.right))
    refine NatTrans.ext (funext fun ⟨k⟩ ↦ ?_)
    induction k using SimplexCategory.rec with | _ k
    apply ConcreteCategory.hom_ext; intro φ
    refine PointedSSet.ihom_obj_right_ext fun ⟨m⟩ f x ↦ ?_
    exact @Subsingleton.elim ((Δ[0] : SSet.{0}).obj ⟨m⟩) inferInstance
      ((((SSet.ι₀ ≫ CartesianMonoidalCategory.fst L.right Δ[1]).app (op ⦋k⦌) φ :
        B.obj (op ⦋k⦌)).1).app ⟨m⟩ f x)
      (((SSet.const (L.point (op ⦋0⦌)) : L.right ⟶ L.right).app (op ⦋k⦌) φ :
        B.obj (op ⦋k⦌)).1.app ⟨m⟩ f x)
  have : SSet.IsWeakHomotopyEquivalence (truncatedDiscreteInt.adjointStructureMap 0).right :=
    hOmega.isWeakHomotopyEquivalence_adjointStructureMap 0
  have hwc : SSet.IsWeaklyContractible (truncatedDiscreteInt.level 0).right :=
    (SSet.isWeaklyContractible_iff_isWeakHomotopyEquivalence
      ((truncatedDiscreteInt.adjointStructureMap 0).right ≫
        SSet.stdSimplex.isTerminalObj₀.from L.right)).2 inferInstance
  rw [truncatedDiscreteInt_level_zero_right, SSet.isWeaklyContractible_const_iff] at hwc
  obtain ⟨huniq⟩ := hwc
  exact zero_ne_one (huniq.uniq (0 : ℤ) ▸ huniq.uniq (1 : ℤ)).symm

/-- The nerve of the codiscrete groupoid on `ℤ`, pointed at `Codiscrete.mk 0`. -/
noncomputable def pointedCodiscreteInt : PointedSSet.{0} :=
  Under.mk (SSet.const
    (show (nerve (Codiscrete ℤ)) _⦋0⦌ from ComposableArrows.mk₀ (Codiscrete.mk (0 : ℤ))))

/-- The underlying simplicial set of `pointedCodiscreteInt` is `nerve (Codiscrete ℤ)`. -/
@[simp, grind =]
lemma pointedCodiscreteInt_right : pointedCodiscreteInt.right = nerve (Codiscrete ℤ) := rfl

private instance isGroupoid_codiscreteInt : IsGroupoid (Codiscrete ℤ) where
  all_isIso {x y} _ := ⟨(Codiscrete.iso y x).hom, rfl, rfl⟩

private instance kanComplex_pointedCodiscreteInt : SSet.KanComplex pointedCodiscreteInt.right :=
  nerve.kanComplex (C := Codiscrete ℤ)

private lemma nerve_codiscrete_ext {n : ℕ} {x y : (nerve (Codiscrete ℤ)) _⦋n⦌}
    (h : ∀ i : Fin (n + 1), (x.obj i).as = (y.obj i).as) : x = y :=
  ComposableArrows.ext (fun i ↦ Codiscrete.ext (h i)) fun _ _ ↦ rfl

private lemma pointedCodiscreteInt_point_obj_as (k : ℕ) (i : Fin (k + 1)) :
    ((pointedCodiscreteInt.point (op ⦋k⦌)).obj i).as = 0 := by
  have hp : pointedCodiscreteInt.point (op ⦋k⦌) =
      (SSet.const (show (nerve (Codiscrete ℤ)) _⦋0⦌ from
        ComposableArrows.mk₀ (Codiscrete.mk (0 : ℤ)))).app (op ⦋k⦌)
        (SSet.stdSimplex.const 0 0 (op ⦋k⦌)) :=
    PointedSSet.point_mk _ (op ⦋k⦌)
  rw [hp, SSet.const_app]; rfl

private lemma isWeaklyContractible_pointedCodiscreteInt :
    SSet.IsWeaklyContractible pointedCodiscreteInt.right := by
  let x₀ : pointedCodiscreteInt.right _⦋0⦌ := ComposableArrows.mk₀ (Codiscrete.mk (0 : ℤ))
  let e : pointedCodiscreteInt.right ≅ SSet.uliftFunctor.{0, 0}.obj (nerve (Codiscrete ℤ)) :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.symm.toIso) (fun _ ↦ rfl)
  obtain ⟨H⟩ := _root_.TauCeti.nonempty_homotopy_ulift_nerveCodiscrete.{0, 0}
    (SSet.const x₀ ≫ e.hom) e.hom
  refine SSet.IsWeaklyContractible.of_homotopy (x := x₀) (SSet.Homotopy.mk' (H.h ≫ e.inv) ?_ ?_)
  · rw [← Category.assoc, H.h₀, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, H.h₁, e.hom_inv_id]

private lemma isWeaklyContractible_loops_pointedCodiscreteInt :
    SSet.IsWeaklyContractible ((CategoryTheory.ihom PointedSSet.circle).obj
      pointedCodiscreteInt).right := by
  classical
  let M := (CategoryTheory.ihom PointedSSet.circle).obj pointedCodiscreteInt
  let B := PointedSSet.basedMaps PointedSSet.circle pointedCodiscreteInt
  let hUnpointed : PointedSSet.circle.right ⊗ (M.right ⊗ Δ[1]) ⟶ pointedCodiscreteInt.right :=
    { app := fun ⟨k⟩ ↦ ↾fun p ↦ Codiscrete.functor fun i ↦
        if SSet.stdSimplex.objEquiv p.2.2 i = 0 then (0 : ℤ)
        else (((p.2.1 : B.obj (op k)).1.app (op k) (𝟙 (op k)) p.1).obj i).as
      naturality := fun ⟨k⟩ ⟨l⟩ θ ↦ by
        induction k using SimplexCategory.rec with | _ k
        induction l using SimplexCategory.rec with | _ l
        apply ConcreteCategory.hom_ext; intro p
        refine nerve_codiscrete_ext fun i ↦ ?_
        have h2 : (SSet.stdSimplex.objEquiv (Δ[1].map θ p.2.2)).toOrderHom i =
            (SSet.stdSimplex.objEquiv p.2.2).toOrderHom (θ.unop.toOrderHom i) := rfl
        change (if (SSet.stdSimplex.objEquiv (Δ[1].map θ p.2.2)).toOrderHom i = 0 then 0 else _) =
          (if (SSet.stdSimplex.objEquiv p.2.2).toOrderHom (θ.unop.toOrderHom i) = 0 then 0 else _)
        rw [h2]; split_ifs
        · rfl
        · have hnat := PointedSSet.ihom_obj_right_map_coe_app_apply (X := PointedSSet.circle)
            (Y := pointedCodiscreteInt) θ p.2.1 (𝟙 (op ⦋l⦌)) (PointedSSet.circle.right.map θ p.1)
          have happ := congr_hom
            ((p.2.1 : B.obj (op ⦋k⦌)).1.naturality θ (𝟙 (op ⦋k⦌))) p.1
          dsimp at hnat happ
          rw [Category.comp_id] at hnat
          rw [Category.id_comp] at happ
          exact congrArg (fun q : ComposableArrows (Codiscrete ℤ) l ↦ (q.obj i).as)
            (hnat.trans happ) }
  let hBased : PointedSSet.circle ⊗ Under.mk (M.hom ≫ SSet.ι₀) ⟶ pointedCodiscreteInt :=
    PointedSSet.smashLift (X := PointedSSet.circle)
      (Y := Under.mk (M.hom ≫ SSet.ι₀)) (Z := pointedCodiscreteInt) hUnpointed
      (fun ⟨k⟩ y ↦ by
        induction k using SimplexCategory.rec with | _ k
        refine nerve_codiscrete_ext fun i ↦ ?_
        rw [pointedCodiscreteInt_point_obj_as]
        have hbpi := congrArg (fun q : ComposableArrows (Codiscrete ℤ) k ↦ (q.obj i).as)
          (PointedSSet.basedMaps_app_point (y.1 : B.obj (op ⦋k⦌)) (𝟙 (op ⦋k⦌)))
        rw [pointedCodiscreteInt_point_obj_as] at hbpi
        change (if (SSet.stdSimplex.objEquiv y.2).toOrderHom i = 0 then 0 else _) = (0 : ℤ)
        rw [hbpi]; exact ite_id 0)
      (fun ⟨k⟩ _ ↦ by
        induction k using SimplexCategory.rec with | _ k
        refine nerve_codiscrete_ext fun i ↦ ?_
        rw [pointedCodiscreteInt_point_obj_as]
        have hmk : PointedSSet.point (Under.mk (M.hom ≫ SSet.ι₀)) (op ⦋k⦌) =
            (M.hom ≫ SSet.ι₀).app (op ⦋k⦌) (SSet.stdSimplex.const 0 0 (op ⦋k⦌)) :=
          PointedSSet.point_mk (M.hom ≫ SSet.ι₀) (op ⦋k⦌)
        have hp0 : (SSet.stdSimplex.objEquiv
            ((M.hom ≫ SSet.ι₀).app (op ⦋k⦌)
              (SSet.stdSimplex.const 0 0 (op ⦋k⦌))).2).toOrderHom i = 0 := rfl
        change (if (SSet.stdSimplex.objEquiv
            (PointedSSet.point (Under.mk (M.hom ≫ SSet.ι₀)) (op ⦋k⦌)).2).toOrderHom i = 0
          then 0 else _) = (0 : ℤ)
        rw [hmk]; exact ite_eq_left_iff.2 fun h ↦ absurd hp0 h)
  let hCyl : M.right ⊗ Δ[1] ⟶ M.right := (MonoidalClosed.curry hBased).right
  have hh0 : SSet.ι₀ ≫ hCyl = SSet.const (M.point (op ⦋0⦌)) := by
    refine NatTrans.ext (funext fun ⟨k⟩ ↦ ?_)
    induction k using SimplexCategory.rec with | _ k
    apply ConcreteCategory.hom_ext; intro φ
    refine PointedSSet.ihom_obj_right_ext fun ⟨l⟩ θ x ↦ ?_
    induction l using SimplexCategory.rec with | _ l
    refine nerve_codiscrete_ext fun i ↦ ?_
    rw [show (((SSet.ι₀ ≫ hCyl).app (op ⦋k⦌) φ : B.obj (op ⦋k⦌)).1.app (op ⦋l⦌) θ x) =
        ((hCyl.app (op ⦋k⦌) (SSet.ι₀.app (op ⦋k⦌) φ) : B.obj (op ⦋k⦌)).1.app (op ⦋l⦌) θ x) from rfl,
      PointedSSet.curry_right_app_coe_app_apply hBased (SSet.ι₀.app (op ⦋k⦌) φ) θ x,
      PointedSSet.smashLift_app_smashMk]
    have h0 : (SSet.stdSimplex.objEquiv
        ((M.right ⊗ Δ[1]).map θ (SSet.ι₀.app (op ⦋k⦌) φ)).2).toOrderHom i = 0 := by
      rw [← types_comp_apply (SSet.ι₀.app (op ⦋k⦌)), ← congr_hom (SSet.ι₀.naturality θ) φ]; rfl
    have hbp : (SSet.const (M.point (op ⦋0⦌)) : M.right ⟶ M.right).app (op ⦋k⦌) φ =
        M.point (op ⦋k⦌) := by
      rw [SSet.const_app]
      exact PointedSSet.map_point M (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
    have hpt := (congrArg (fun q : ComposableArrows (Codiscrete ℤ) l ↦ (q.obj i).as)
      ((congrArg (fun ψ : M.right _⦋k⦌ ↦ (ψ : B.obj (op ⦋k⦌)).1.app (op ⦋l⦌) θ x) hbp).trans
        (PointedSSet.ihom_obj_point_coe_app_apply (X := PointedSSet.circle)
          (Y := pointedCodiscreteInt) θ x))).trans (pointedCodiscreteInt_point_obj_as l i)
    refine (?_ : (if (SSet.stdSimplex.objEquiv
        ((M.right ⊗ Δ[1]).map θ (SSet.ι₀.app (op ⦋k⦌) φ)).2).toOrderHom i = 0 then (0 : ℤ)
      else (((((M.right ⊗ Δ[1]).map θ (SSet.ι₀.app (op ⦋k⦌) φ)).1 : B.obj (op ⦋l⦌)).1.app
        (op ⦋l⦌) (𝟙 (op ⦋l⦌)) x).obj i).as) = 0).trans hpt.symm
    exact ite_eq_left_iff.2 fun h ↦ absurd h0 h
  have hh1 : SSet.ι₁ ≫ hCyl = 𝟙 M.right := by
    refine NatTrans.ext (funext fun ⟨k⟩ ↦ ?_)
    induction k using SimplexCategory.rec with | _ k
    apply ConcreteCategory.hom_ext; intro φ
    refine PointedSSet.ihom_obj_right_ext fun ⟨l⟩ θ x ↦ ?_
    induction l using SimplexCategory.rec with | _ l
    refine nerve_codiscrete_ext fun i ↦ ?_
    rw [show (((SSet.ι₁ ≫ hCyl).app (op ⦋k⦌) φ : B.obj (op ⦋k⦌)).1.app (op ⦋l⦌) θ x) =
        ((hCyl.app (op ⦋k⦌) (SSet.ι₁.app (op ⦋k⦌) φ) : B.obj (op ⦋k⦌)).1.app (op ⦋l⦌) θ x) from rfl,
      PointedSSet.curry_right_app_coe_app_apply hBased (SSet.ι₁.app (op ⦋k⦌) φ) θ x,
      PointedSSet.smashLift_app_smashMk]
    have h1 : (SSet.stdSimplex.objEquiv
        ((M.right ⊗ Δ[1]).map θ (SSet.ι₁.app (op ⦋k⦌) φ)).2).toOrderHom i = 1 := by
      rw [← types_comp_apply (SSet.ι₁.app (op ⦋k⦌)), ← congr_hom (SSet.ι₁.naturality θ) φ]; rfl
    change (if (SSet.stdSimplex.objEquiv
        ((M.right ⊗ Δ[1]).map θ (SSet.ι₁.app (op ⦋k⦌) φ)).2).toOrderHom i = 0 then 0 else _) =
      (((φ : B.obj (op ⦋k⦌)).1.app (op ⦋l⦌) θ x).obj i).as
    rw [ite_eq_right_iff.2 fun h ↦ absurd (h.symm.trans h1) (by decide)]
    have hmap := PointedSSet.ihom_obj_right_map_coe_app_apply (X := PointedSSet.circle)
      (Y := pointedCodiscreteInt) θ φ (𝟙 (op ⦋l⦌)) x
    dsimp at hmap; rw [Category.comp_id] at hmap
    exact congrArg (fun q : ComposableArrows (Codiscrete ℤ) l ↦ (q.obj i).as) hmap
  exact SSet.IsWeaklyContractible.of_homotopy (SSet.Homotopy.mk' hCyl hh0 hh1)

/-- The sequential spectrum with `(nerve (Codiscrete ℤ), 0)` in every degree and trivial structure
maps factoring through `*`. -/
noncomputable def codiscreteInt : SequentialSpectrum where
  level _ := pointedCodiscreteInt
  structureMap _ :=
    SequentialPrespectrum.isTerminalBasepoint.from _ ≫ Under.mkIdInitial.to pointedCodiscreteInt

/-- Every level of `codiscreteInt` is `pointedCodiscreteInt`. -/
@[simp, grind =]
lemma codiscreteInt_level (n : ℕ) : codiscreteInt.level n = pointedCodiscreteInt := rfl

/-- Every level of `codiscreteInt` has `[Nontrivial]` `0`-simplices (indexed by `ℤ`). -/
instance nontrivial_codiscreteInt_level (n : ℕ) :
    Nontrivial ((codiscreteInt.level n).right.obj (op ⦋0⦌)) :=
  ⟨⟨ComposableArrows.mk₀ (Codiscrete.mk (0 : ℤ)),
    ComposableArrows.mk₀ (Codiscrete.mk (1 : ℤ)), fun h ↦
      zero_ne_one (congrArg (fun q : ComposableArrows (Codiscrete ℤ) 0 ↦ (q.obj 0).as) h)⟩⟩

/-- `codiscreteInt` is level fibrant. -/
instance isLevelFibrant_codiscreteInt : IsLevelFibrant codiscreteInt where
  kanComplex_level _ := kanComplex_pointedCodiscreteInt

/-- `codiscreteInt` is a sequential `Ω`-prespectrum because both `nerve (Codiscrete ℤ)` and its
based loop space are weakly contractible Kan complexes. -/
instance isOmegaPrespectrum_codiscreteInt : IsOmegaPrespectrum codiscreteInt where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    have : SSet.IsWeaklyContractible (codiscreteInt.level n).right :=
      isWeaklyContractible_pointedCodiscreteInt
    let L := (CategoryTheory.ihom PointedSSet.circle).obj (codiscreteInt.level (n + 1))
    have : SSet.IsWeaklyContractible L.right := isWeaklyContractible_loops_pointedCodiscreteInt
    exact SSet.IsWeakHomotopyEquivalence.of_postcomp (codiscreteInt.adjointStructureMap n).right
      (SSet.stdSimplex.isTerminalObj₀.from L.right)

end SequentialSpectrum

end TauCeti
