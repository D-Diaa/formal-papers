/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.GradedResolution.DerivedPreprojective.BimoduleResolution

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Homology.DG.Algebra.Defs
import TauCeti.Algebra.Homology.DG.Bimodule.Category
import TauCeti.Algebra.Homology.DG.Bimodule.Defs
import TauCeti.Algebra.Homology.DG.Bimodule.Hom.Basic
import TauCeti.Algebra.Homology.Ginzburg.Basic
import TauCeti.Algebra.Homology.Ginzburg.LoopGrading
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra
import TauCeti.Algebra.Module.GradedModule.Opposite
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.BimoduleResolution.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Idempotents.TensorProduct

/-!
# Envelope-Cell Filtration and Homological Smoothness of `Π₂(Q)`

This module establishes the 3-step finite projective envelope-cell filtration of the canonical
bimodule resolution `derivedPreprojectiveBimoduleRes k Q` of the derived preprojective DG algebra
`Π₂(Q)` over any commutative ring `k`, and deduces that `Π₂(Q)` is homologically smooth under
standard Lean axioms.

## Main definitions

* `PaperLib.DerivedPreprojective.derivedPreprojectiveFiltrationZero`,
  `derivedPreprojectiveFiltrationOne`: the first two stages of the 3-step envelope-cell filtration
  of `derivedPreprojectiveBimoduleRes k Q`.

## Main results

* `PaperLib.DerivedPreprojective.derivedPreprojectiveBimoduleRes_cellFiltration`: the 3-step
  finite projective envelope-cell filtration of `derivedPreprojectiveBimoduleRes k Q`.
* `PaperLib.DerivedPreprojective.isHomologicallySmooth_derivedPreprojectiveDGA`: homological
  smoothness of `Π₂(Q)` over any commutative ring `k`.

## References

* V. Ginzburg, *Calabi--Yau algebras*, Section 4.2--5.3.
* B. Keller, *Deformed Calabi--Yau completions*, J. Reine Angew. Math. 654 (2011), 125--180.
-/

public section

noncomputable section

namespace PaperLib.DerivedPreprojective

open CategoryTheory MulOpposite
open scoped DirectSum TensorProduct

universe u v w v'

/-! ### Section 1: 3-Step Envelope-Cell Filtration of `P(Q)` -/

section CellFiltration

open TauCeti TauCeti.PathAlgebra

section BaseHelpers

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]

private noncomputable def ginzburgArrowEquiv :
    (Σ i j : GinzburgQuiver Q, i ⟶ j) ≃ (Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) ⊕ Q where
  toFun
    | ⟨i, j, GinzburgHom.double a⟩ => Sum.inl ⟨i, j, a⟩
    | ⟨i, _, GinzburgHom.loop _⟩ => Sum.inr i
  invFun
    | Sum.inl ⟨i, j, a⟩ => ⟨i, j, GinzburgHom.double a⟩
    | Sum.inr i => ⟨i, i, GinzburgHom.loop i⟩
  left_inv | ⟨_, _, .double _⟩ => rfl | ⟨_, _, .loop _⟩ => rfl
  right_inv | .inl ⟨_, _, _⟩ => rfl | .inr _ => rfl

private noncomputable abbrev gDblIdem (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) :
    derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ :=
  vertexIdempotent (Q := GinzburgQuiver Q) k (a.2.1 : GinzburgQuiver Q) ⊗ₜ[k]
    op (vertexIdempotent (Q := GinzburgQuiver Q) k (a.1 : GinzburgQuiver Q))

/-- Vertex envelope idempotent `e_v ⊗ op(e_v)` in `Π₂(Q) ⊗ Π₂(Q)ᵐᵒᵖ`. -/
noncomputable abbrev gVIdem (v : Q) :
    derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ :=
  vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q) ⊗ₜ[k]
    op (vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q))

private lemma gVIdem_isIdem (v : Q) : IsIdempotentElem (gVIdem k Q v) :=
  IsIdempotentElem.tmul (k := k)
    (vertexIdempotent_mul_self (Q := GinzburgQuiver Q) (v : GinzburgQuiver Q))
    (by rw [IsIdempotentElem, ← op_mul,
      vertexIdempotent_mul_self (Q := GinzburgQuiver Q) (v : GinzburgQuiver Q)])

private lemma gDblIdem_isIdem (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) :
    IsIdempotentElem (gDblIdem k Q a) :=
  IsIdempotentElem.tmul (k := k)
    (vertexIdempotent_mul_self (Q := GinzburgQuiver Q) (a.2.1 : GinzburgQuiver Q))
    (by rw [IsIdempotentElem, ← op_mul,
      vertexIdempotent_mul_self (Q := GinzburgQuiver Q) (a.1 : GinzburgQuiver Q)])

private abbrev gLoopIdx {Q : Type u} [Quiver.{v} Q] (v : Q) :
    Σ i j : GinzburgQuiver Q, i ⟶ j :=
  ⟨(v : GinzburgQuiver Q), (v : GinzburgQuiver Q), GinzburgHom.loop v⟩

private abbrev gDblIdx {Q : Type u} [Quiver.{v} Q] (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) :
    Σ i j : GinzburgQuiver Q, i ⟶ j :=
  ⟨(a.1 : GinzburgQuiver Q), (a.2.1 : GinzburgQuiver Q), GinzburgHom.double a.2.2⟩

private lemma vtx_mem_piece0 [Finite Q] (v : GinzburgQuiver Q) :
    vertexIdempotent (Q := GinzburgQuiver Q) k v ∈
      (InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)).piece 0 := by
  rw [InternalGrading.ofDecomposition_piece]
  exact vertexIdempotent_mem_gradeBy_zero (ginzburgTwoDegree (Q := Q)) v

/-- Each vertex envelope idempotent `gVIdem k Q v` has envelope degree `0`. -/
theorem gVIdem_mem_piece0 [Finite Q] (v : Q) :
    gVIdem k Q v ∈ (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece 0 := by
  let G := InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)
  have hv := vtx_mem_piece0 k Q (v : GinzburgQuiver Q)
  simpa only [zero_add] using
    G.tmul_mem_tensorProduct G.opposite hv ((G.op_mem_opposite_piece_iff 0 _).mpr hv)

private lemma gDblIdem_mem_piece0 [Finite Q] (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) :
    gDblIdem k Q a ∈ (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece 0 := by
  let G := InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)
  simpa only [zero_add] using G.tmul_mem_tensorProduct G.opposite
    (vtx_mem_piece0 k Q (a.2.1 : GinzburgQuiver Q))
    ((G.op_mem_opposite_piece_iff 0 _).mpr (vtx_mem_piece0 k Q (a.1 : GinzburgQuiver Q)))

private lemma span_arrowIdem_decompose_mem [Finite Q]
    (b : Σ i j : GinzburgQuiver Q, i ⟶ j) (u : derivedPreprojectiveAlgebra k Q ⊗[k]
      (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)
    (hu : u ∈ (Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) b} :
      Ideal (derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)))
    (q : ℤ) :
    (DirectSum.decompose (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece u q :
      derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) ∈
      (Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) b} :
        Ideal (derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)) := by
  let G := InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)
  have hb0 : arrowTensorIdempotent k (GinzburgQuiver Q) b ∈
      (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece 0 := by
    rw [arrowTensorIdempotent_def]
    simpa only [zero_add] using G.tmul_mem_tensorProduct G.opposite
      (vtx_mem_piece0 k Q b.2.1) ((G.op_mem_opposite_piece_iff 0 _).mpr (vtx_mem_piece0 k Q b.1))
  have hR : TauCeti.LinearMap.IsHomogeneous
      (LinearMap.mulRight k (arrowTensorIdempotent k (GinzburgQuiver Q) b))
      (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece
      (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx => by
      simpa only [add_zero, LinearMap.mulRight_apply] using envPiece_mul_mem G
        (InternalGrading.ofDecomposition_piece (derivedPreprojectiveGrading k Q)) hx hb0
  have hm := hR.map_decompose q u
  rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, add_zero,
    (TauCeti.mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) b)).mp hu] at hm
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self
    (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) b)).mpr hm

private lemma arrowTensorBoundary_mem_piece [Finite Q]
    (b : Σ i j : GinzburgQuiver Q, i ⟶ j) :
    arrowTensorBoundary k (GinzburgQuiver Q) b ∈
      (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece
        (ginzburgTwoDegree b.2.2) := by
  let G := InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)
  rw [arrowTensorBoundary_def]
  have ha : ofArrow (Q := GinzburgQuiver Q) b.2.2 ∈ G.piece (ginzburgTwoDegree b.2.2) := by
    rw [InternalGrading.ofDecomposition_piece]; exact ofArrow_mem_gradeBy _ _
  refine Submodule.sub_mem _ ?_ ?_
  · simpa only [add_zero] using G.tmul_mem_tensorProduct G.opposite ha
      ((G.op_mem_opposite_piece_iff 0 _).mpr (vtx_mem_piece0 k Q b.1))
  · simpa only [zero_add] using G.tmul_mem_tensorProduct G.opposite
      (vtx_mem_piece0 k Q b.2.1) ((G.op_mem_opposite_piece_iff _ _).mpr ha)

end BaseHelpers

section HelpersWithFintype

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Each vertex envelope idempotent `gVIdem k Q v` is annihilated by the degree-`0`
envelope differential. -/
theorem gVIdem_diff0 (v : Q) :
    envelopeDifferential (derivedPreprojectiveGrading k Q)
      (derivedPreprojectiveDifferential k Q) 0 (gVIdem k Q v) = 0 := by
  rw [gVIdem, envelopeDifferential_tmul,
    derivedPreprojectiveDifferential_vertexIdempotent k Q (v : GinzburgQuiver Q),
    _root_.TensorProduct.zero_tmul, zero_add, op_zero, _root_.TensorProduct.tmul_zero, smul_zero]

private lemma gDblIdem_diff0 (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) :
    envelopeDifferential (derivedPreprojectiveGrading k Q)
      (derivedPreprojectiveDifferential k Q) 0 (gDblIdem k Q a) = 0 := by
  rw [gDblIdem, envelopeDifferential_tmul,
    derivedPreprojectiveDifferential_vertexIdempotent k Q (a.2.1 : GinzburgQuiver Q),
    derivedPreprojectiveDifferential_vertexIdempotent k Q (a.1 : GinzburgQuiver Q),
    _root_.TensorProduct.zero_tmul, zero_add, op_zero, _root_.TensorProduct.tmul_zero, smul_zero]

end HelpersWithFintype

section KtOneAndArrows

section KtOneHelpers

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q]
  [∀ i j : Q, Finite (i ⟶ j)]

private lemma ktOne_apply_of_mem {p : ℤ} {a : derivedPreprojectiveAlgebra k Q}
    (ha : a ∈ derivedPreprojectiveGrading k Q p) :
    ktOne k Q a = p.negOnePow • a := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ => Fintype.ofFinite _
  let E := derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ
  have hkt_v : ∀ v : Q, ktOne k Q a * vertexIdempotent (Q := GinzburgQuiver Q) k
      (v : GinzburgQuiver Q) =
      (p.negOnePow • a) * vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q) := by
    intro v
    let vG : GinzburgQuiver Q := v
    let loopV : vG ⟶ vG := GinzburgHom.loop v
    have hL : (resVertHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential
        (a • resLoopGen k Q v)) : E) =
        coneL k Q a * ((ofArrow loopV ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) -
          (1 : derivedPreprojectiveAlgebra k Q) ⊗ₜ[k] op (ofArrow loopV)) *
          vertexTensorIdempotent k (GinzburgQuiver Q)) := by
      rw [resVertHom_diff, resVertHom_smul_left, resVertHom_resLoopGen, smul_zero, map_zero,
        add_zero, resArrHom_smul_left, resArrHom_resLoopGen, map_smul, coe_smul_vertexTensor,
        coe_arrowTensorDifferential_arrowTensorDerivation]
    have hR : (resVertHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential
        (a • resLoopGen k Q v)) : E) =
        p.negOnePow • (coneV k Q a * ((ofArrow loopV ⊗ₜ[k]
          (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) -
          (1 : derivedPreprojectiveAlgebra k Q) ⊗ₜ[k] op (ofArrow loopV)) *
          vertexTensorIdempotent k (GinzburgQuiver Q))) := by
      rw [(derivedPreprojectiveBimoduleRes k Q).isDGBimodule.leibniz ha (resLoopGen k Q v),
        map_add, Units.smul_def, map_zsmul, resVertHom_smul_left, resVertHom_resLoopGen, smul_zero,
        zero_add, resVertHom_smul_left, AddSubgroupClass.coe_zsmul, coe_smul_vertexTensor,
        resVertHom_diff, resVertHom_resLoopGen, map_zero, add_zero, resArrHom_resLoopGen,
        coe_arrowTensorDifferential_arrowTensorDerivation, Units.smul_def]
    let t : Quiver.TotalPath (GinzburgQuiver Q) := ⟨vG, vG, loopV.toPath⟩
    let proj : E →ₗ[k] derivedPreprojectiveAlgebra k Q :=
      _root_.TensorProduct.lift
        ((LinearMap.lsmul k (derivedPreprojectiveAlgebra k Q)).comp
          (((Finsupp.lapply t).comp (pathAlgebraBasis k (GinzburgQuiver Q)).repr.toLinearMap).comp
            (opLinearEquiv k (M := derivedPreprojectiveAlgebra k Q)).symm.toLinearMap)).flip
    have hproj_tmul : ∀ x y : derivedPreprojectiveAlgebra k Q,
        proj (x ⊗ₜ[k] op y) = ((pathAlgebraBasis k (GinzburgQuiver Q)).repr y t) • x :=
      fun x y => rfl
    have h0 : (pathAlgebraBasis k (GinzburgQuiver Q)).repr
        (vertexIdempotent (Q := GinzburgQuiver Q) k vG) t = 0 := by
      rw [vertexIdempotent_eq_ofPath,
        show ofPath (Q := GinzburgQuiver Q) (k := k) ⟨vG, vG, Quiver.Path.nil⟩ =
          pathAlgebraBasis k (GinzburgQuiver Q) ⟨vG, vG, Quiver.Path.nil⟩ from
          (congrFun (coe_pathAlgebraBasis k (GinzburgQuiver Q)) _).symm,
        Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
      intro h; have hlen := congrArg (fun z : Quiver.TotalPath (GinzburgQuiver Q) => z.2.2.length) h
      simp [t] at hlen
    have h1 : (pathAlgebraBasis k (GinzburgQuiver Q)).repr (ofArrow loopV) t = 1 := by
      rw [ofArrow_eq_ofPath,
        show ofPath (Q := GinzburgQuiver Q) (k := k) ⟨vG, vG, loopV.toPath⟩ =
          pathAlgebraBasis k (GinzburgQuiver Q) t from
          (congrFun (coe_pathAlgebraBasis k (GinzburgQuiver Q)) t).symm,
        Module.Basis.repr_self, Finsupp.single_eq_same]
    have hid1 : (ofArrow loopV ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)) *
        vertexTensorIdempotent k (GinzburgQuiver Q) =
        ofArrow loopV ⊗ₜ[k] op (vertexIdempotent (Q := GinzburgQuiver Q) k vG) := by
      rw [← op_one, tmul_mul_vertexTensorIdempotent_of_mul_vertexIdempotent
        (ofArrow_mul_vertexIdempotent_self (Q := GinzburgQuiver Q) loopV), mul_one]
    have hid2 : ((1 : derivedPreprojectiveAlgebra k Q) ⊗ₜ[k] op (ofArrow loopV)) *
        vertexTensorIdempotent k (GinzburgQuiver Q) =
        vertexIdempotent (Q := GinzburgQuiver Q) k vG ⊗ₜ[k] op (ofArrow loopV) := by
      rw [tmul_mul_vertexTensorIdempotent_of_vertexIdempotent_mul _
        (vertexIdempotent_mul_ofArrow_self (Q := GinzburgQuiver Q) loopV), one_mul]
    have ht_eval : ∀ x : derivedPreprojectiveAlgebra k Q,
        proj ((x ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)) *
          ((ofArrow loopV ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) -
            (1 : derivedPreprojectiveAlgebra k Q) ⊗ₜ[k] op (ofArrow loopV)) *
            vertexTensorIdempotent k (GinzburgQuiver Q))) =
          - (x * vertexIdempotent (Q := GinzburgQuiver Q) k vG) := fun x => by
      rw [sub_mul, hid1, hid2, mul_sub, _root_.Algebra.TensorProduct.tmul_mul_tmul,
        _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, map_sub,
        hproj_tmul, hproj_tmul, h0, h1, zero_smul, one_smul, zero_sub]
    have hp := congrArg proj (hL.symm.trans hR)
    rw [coneL_eq, coneV_eq, ht_eval, Units.smul_def, map_zsmul, ht_eval, smul_neg, neg_inj] at hp
    rw [Units.smul_def, smul_mul_assoc]
    exact hp
  have hsum : ∀ f : GinzburgQuiver Q → derivedPreprojectiveAlgebra k Q,
      (∑ v : GinzburgQuiver Q, f v) = ∑ v : Q, f (v : GinzburgQuiver Q) := fun f =>
    Finset.sum_equiv (Equiv.refl Q : GinzburgQuiver Q ≃ Q) (by simp) (fun _ _ => rfl)
  calc ktOne k Q a = ktOne k Q a * (1 : derivedPreprojectiveAlgebra k Q) := (mul_one _).symm
    _ = ktOne k Q a * ∑ v : GinzburgQuiver Q,
          vertexIdempotent (Q := GinzburgQuiver Q) k v := by rw [one_def]
    _ = ∑ v : GinzburgQuiver Q, ktOne k Q a *
          vertexIdempotent (Q := GinzburgQuiver Q) k v := Finset.mul_sum ..
    _ = ∑ v : Q, ktOne k Q a *
          vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q) := hsum _
    _ = ∑ v : Q, (p.negOnePow • a) *
          vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q) :=
        Finset.sum_congr rfl fun v _ => hkt_v v
    _ = ∑ v : GinzburgQuiver Q, (p.negOnePow • a) *
          vertexIdempotent (Q := GinzburgQuiver Q) k v := (hsum _).symm
    _ = (p.negOnePow • a) * ∑ v : GinzburgQuiver Q,
          vertexIdempotent (Q := GinzburgQuiver Q) k v :=
        (Finset.mul_sum Finset.univ (fun v : GinzburgQuiver Q =>
          vertexIdempotent (Q := GinzburgQuiver Q) k v) (p.negOnePow • a)).symm
    _ = p.negOnePow • a := by rw [← one_def, mul_one]

private lemma ktOne_ktOne (a : derivedPreprojectiveAlgebra k Q) :
    ktOne k Q (ktOne k Q a) = a := by
  classical
  rw [← DirectSum.sum_support_decompose (derivedPreprojectiveGrading k Q) a]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := SetLike.coe_mem (DirectSum.decompose (derivedPreprojectiveGrading k Q) a p)
  rw [ktOne_apply_of_mem k Q hp, Units.smul_def, map_zsmul, ktOne_apply_of_mem k Q hp,
    Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul,
    Int.negOnePow_two_mul, Units.val_one, one_smul]

private lemma ktOne_mem_piece {p : ℤ} {a : derivedPreprojectiveAlgebra k Q}
    (ha : a ∈ derivedPreprojectiveGrading k Q p) :
    ktOne k Q a ∈ derivedPreprojectiveGrading k Q p := by
  rw [ktOne_apply_of_mem k Q ha, Units.smul_def]; exact zsmul_mem ha _

private lemma tauL_mem_piece {q : ℤ}
    {u : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ}
    (hu : u ∈ (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece q) :
    tauL k Q u ∈ (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece q := by
  let G := InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)
  refine G.tensorProduct_piece_le G.opposite
    (C := ((envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece q).comap
      (tauL k Q).toLinearMap) (fun s a ha b hb => ?_) hu
  rcases MulOpposite.op_surjective b with ⟨b, rfl⟩
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, tauL_tmul]
  have ha' : ktOne k Q a ∈ G.piece s := by
    rw [InternalGrading.ofDecomposition_piece] at ha ⊢; exact ktOne_mem_piece k Q ha
  simpa only [show s + (q - s) = q by omega] using
    G.tmul_mem_tensorProduct G.opposite ha' hb

private lemma tauL_arrowIdem_loop (v : Q) :
    tauL k Q (arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx v)) = gVIdem k Q v := by
  rw [arrowTensorIdempotent_def, tauL_tmul]; dsimp only [gLoopIdx]
  rw [ktOne_apply_of_mem k Q (vertexIdempotent_mem_gradeBy_zero (ginzburgTwoDegree (Q := Q))
    (v : GinzburgQuiver Q)), Int.negOnePow_zero, one_smul]

end KtOneHelpers

section KtOneAndArrowsFintype

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

private lemma tauL_envDiff_negOne
    (u : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :
    envelopeDifferential (derivedPreprojectiveGrading k Q) (derivedPreprojectiveDifferential k Q) 0
        (tauL k Q u) =
      tauL k Q (- envelopeDifferential (derivedPreprojectiveGrading k Q)
        (derivedPreprojectiveDifferential k Q) (-1) u) := by
  classical
  have hz_tmul (z : ℤ) (x : derivedPreprojectiveAlgebra k Q)
      (y : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :
      (z • x) ⊗ₜ[k] y = z • (x ⊗ₜ[k] y) := by
    rw [← Int.cast_smul_eq_zsmul k, _root_.TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul k]
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    rcases MulOpposite.op_surjective b with ⟨b, rfl⟩
    rw [← DirectSum.sum_support_decompose (derivedPreprojectiveGrading k Q) a]
    simp only [_root_.TensorProduct.sum_tmul, map_sum]
    rw [← Finset.sum_neg_distrib, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    let ap := (DirectSum.decompose (derivedPreprojectiveGrading k Q) a p :
      derivedPreprojectiveAlgebra k Q)
    have hap : ap ∈ derivedPreprojectiveGrading k Q p := SetLike.coe_mem _
    have hkt : ktOne k Q ap = p.negOnePow • ap := ktOne_apply_of_mem k Q hap
    have hktd : ktOne k Q (derivedPreprojectiveDifferential k Q ap) =
        - (p.negOnePow • derivedPreprojectiveDifferential k Q ap) := by
      rw [ktOne_apply_of_mem k Q ((derivedPreprojectiveDGA k Q).map_mem hap),
        Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, Units.smul_def, Units.val_neg,
        neg_smul, ← Units.smul_def]
    rw [tauL_tmul, hkt, Units.smul_def, hz_tmul, map_zsmul,
      envelopeDifferential_tmul_of_mem 0 hap, envelopeDifferential_tmul_of_mem (-1) hap,
      neg_add, map_add, map_neg, map_neg, tauL_tmul]
    simp only [negOnePowCast_smul_eq_zsmul, Units.smul_def, map_zsmul]
    rw [tauL_tmul, hkt, hktd, _root_.TensorProduct.neg_tmul]
    simp only [Units.smul_def, hz_tmul]
    simp only [add_zero, neg_neg, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [show p + p = 2 * p by omega, Int.negOnePow_two_mul,
      show (p + -1) + p = 2 * p - 1 by omega,
      show (2 * p - 1 : ℤ).negOnePow = -1 by
        rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_two_mul,
          show (-1 : ℤ).negOnePow = -1 by decide, one_mul],
      Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_one_smul, neg_neg]
  | add y z hy hz => simp only [map_add, neg_add, hy, hz]

end KtOneAndArrowsFintype

section ArrowGradingHelper

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

private lemma mem_arrowTensorGrading_piece_iff_forall
    {n : ℤ} {w : arrowTensorBimodule k (GinzburgQuiver Q)}
    [DecidableEq (GinzburgQuiver Q)] [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)] :
    w ∈ (arrowTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))).piece n ↔
      ∀ b : Σ i j : GinzburgQuiver Q, i ⟶ j,
        ((w b : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) ∈
          (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece
            (n - ginzburgTwoDegree b.2.2)) := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ => Fintype.ofFinite _
  let _ : Fintype (Σ i j : GinzburgQuiver Q, i ⟶ j) :=
    Fintype.ofEquiv _ (ginzburgArrowEquiv Q).symm
  let G := InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)
  let Ξ := envelopeTensorGrading (derivedPreprojectiveGrading k Q)
  let E := derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ
  have hback : ∀ (m : ℤ) (z : arrowTensorBimodule k (GinzburgQuiver Q)),
      (∀ b, (z b : E) ∈ Ξ.piece (m - ginzburgTwoDegree b.2.2)) →
        z ∈ (arrowTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))).piece m := by
    intro m z hz
    rw [mem_arrowTensorGrading_piece_iff, ← DirectSum.sum_univ_of z, map_sum,
      AddSubmonoidClass.coe_finsetSum,
      ← internalGrading_ofDecomp_eq (derivedPreprojectiveGrading k Q) (isInternal_gradeBy k _)]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← DirectSum.lof_eq_of E, coe_arrowTensorDifferential_lof]
    simpa only [sub_add_cancel] using envPiece_mul_mem G
      (InternalGrading.ofDecomposition_piece (derivedPreprojectiveGrading k Q))
      (hz b) (arrowTensorBoundary_mem_piece k Q b)
  refine ⟨fun hw b => ?_, hback n w⟩
  let comp (q : ℤ) : arrowTensorBimodule k (GinzburgQuiver Q) :=
    ∑ c : Σ i j : GinzburgQuiver Q, i ⟶ j,
      DirectSum.of _ c ⟨(DirectSum.decompose Ξ.piece (w c : E)
        (q - ginzburgTwoDegree c.2.2) : E),
        span_arrowIdem_decompose_mem k Q c (w c : E) (w c).2 _⟩
  have hcomp_eval : ∀ (q : ℤ) (c : Σ i j : GinzburgQuiver Q, i ⟶ j), ((comp q) c : E) =
      (DirectSum.decompose Ξ.piece (w c : E) (q - ginzburgTwoDegree c.2.2) : E) := fun q c => by
    simp only [comp, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single c (fun c' _ hcc' => by
      rw [DirectSum.of_eq_of_ne _ _ _ hcc'.symm, ZeroMemClass.coe_zero])
      (fun h => absurd (Finset.mem_univ c) h)]
    simp
  have hcomp_mem : ∀ q, comp q ∈
      (arrowTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))).piece q :=
    fun q => hback q (comp q) fun c => by rw [hcomp_eval]; exact SetLike.coe_mem _
  let T : Finset ℤ := Finset.univ.biUnion fun c : Σ i j : GinzburgQuiver Q, i ⟶ j =>
    (DirectSum.decompose Ξ.piece (w c : E)).support.image (· + ginzburgTwoDegree c.2.2)
  have hsum_w : ∑ q ∈ T, comp q = w := by
    ext c : 1; apply Subtype.ext
    rw [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
    simp_rw [hcomp_eval]
    have hsub : (DirectSum.decompose Ξ.piece (w c : E)).support ⊆
        T.map (Equiv.addRight (ginzburgTwoDegree c.2.2)).symm.toEmbedding := fun m hm =>
      Finset.mem_map.mpr ⟨m + ginzburgTwoDegree c.2.2,
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩, by simp⟩
    have hsum := DirectSum.sum_support_decompose Ξ.piece (w c : E)
    rw [Finset.sum_subset hsub (fun m _ hm => by simp [DFinsupp.notMem_support_iff.mp hm]),
      Finset.sum_map] at hsum
    exact hsum
  let D := DirectSum.decompose
    (arrowTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))).piece
  have hDsum : ∑ q ∈ T, DirectSum.of _ q ⟨comp q, hcomp_mem q⟩ = D w := by
    apply (arrowTensorGrading k (GinzburgQuiver Q)
      (ginzburgTwoDegree (Q := Q))).isInternal.injective
    rw [map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]; rw [hsum_w]
    exact ((DirectSum.decomposeAddEquiv _).left_inv w).symm
  have hcomp_zero : ∀ q ≠ n, comp q = 0 := fun q hqn => by
    by_cases hqT : q ∈ T
    · have hq := congrArg (fun d : ⨁ m, (arrowTensorGrading k (GinzburgQuiver Q)
        (ginzburgTwoDegree (Q := Q))).piece m => (d q : arrowTensorBimodule k (GinzburgQuiver Q)))
        hDsum
      rw [DirectSum.sum_apply, Submodule.coe_sum, Finset.sum_eq_single q
        (fun r _ hrq => by rw [DirectSum.of_eq_of_ne _ _ _ hrq.symm, ZeroMemClass.coe_zero])
        (fun h => absurd hqT h), DirectSum.of_eq_same,
        DirectSum.decompose_of_mem_ne _ hw hqn.symm] at hq
      exact hq
    · ext c : 1; apply Subtype.ext; rw [hcomp_eval, DirectSum.zero_apply, ZeroMemClass.coe_zero]
      have hnot : q - ginzburgTwoDegree c.2.2 ∉
          (DirectSum.decompose Ξ.piece (w c : E)).support := fun hmem => hqT <|
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr
          ⟨q - ginzburgTwoDegree c.2.2, hmem, sub_add_cancel _ _⟩⟩
      rw [DFinsupp.notMem_support_iff.mp hnot, ZeroMemClass.coe_zero]
  have hw_dec_eq : ∀ q, q ≠ n - ginzburgTwoDegree b.2.2 →
      (DirectSum.decompose Ξ.piece (w b : E) q : E) = 0 := fun q hqn => by
    have h0 := congrArg (fun z : arrowTensorBimodule k (GinzburgQuiver Q) => (z b : E))
      (hcomp_zero (q + ginzburgTwoDegree b.2.2) (by omega))
    rw [hcomp_eval, DirectSum.zero_apply, ZeroMemClass.coe_zero, add_sub_cancel_right] at h0
    exact h0
  rw [← DirectSum.sum_support_decompose Ξ.piece (w b : E)]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hqn : q = n - ginzburgTwoDegree b.2.2
  · subst hqn; exact SetLike.coe_mem _
  · rw [hw_dec_eq q hqn]; exact Submodule.zero_mem _

end ArrowGradingHelper

section ArrowLoop

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Finite Q]

private lemma double_ne_loop {Q : Type u} [Quiver.{v} Q]
    (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) (v : Q) : gDblIdx a ≠ gLoopIdx v := by
  intro h
  have hd := congrArg (fun p : Σ i j : GinzburgQuiver Q, i ⟶ j =>
    match p with | ⟨_, _, GinzburgHom.double _⟩ => true | ⟨_, _, GinzburgHom.loop _⟩ => false) h
  simp at hd

private lemma loopIdx_inj {Q : Type u} [Quiver.{v} Q] {w v : Q}
    (h : gLoopIdx w = gLoopIdx v) : w = v :=
  congrArg Sigma.fst h

private lemma arrowTensorDerivation_ginzburgMap_loop
    (y : pathAlgebra k (_root_.Quiver.Symmetrify Q)) (v : Q)
    [DecidableEq (GinzburgQuiver Q)] [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)] :
    (arrowTensorDerivation k (GinzburgQuiver Q) (ginzburgMap k y)) (gLoopIdx v) = 0 := by
  induction y using PathAlgebra.induction_linear with
  | zero => simp [map_zero]
  | add f g hf hg => simp only [map_add, DirectSum.add_apply]; rw [hf, hg, add_zero]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, DirectSum.smul_apply, ginzburgMap_ofPath]
    suffices h : ∀ {a b : _root_.Quiver.Symmetrify Q} (p : _root_.Quiver.Path a b),
        (arrowTensorDerivation k (GinzburgQuiver Q)
          (ofPath (ginzburgOf.mapTotalPath ⟨a, b, p⟩))) (gLoopIdx v) = 0 by
      rw [h x.2.2, smul_zero]
    intro a b p
    induction p with
    | nil =>
      rw [Prefunctor.mapTotalPath_mk]
      have hnil : (ofPath ⟨ginzburgOf.obj a, ginzburgOf.obj a, ginzburgOf.mapPath .nil⟩ :
          derivedPreprojectiveAlgebra k Q) =
          vertexIdempotent (Q := GinzburgQuiver Q) k (ginzburgOf.obj a) :=
        (vertexIdempotent_eq_ofPath (Q := GinzburgQuiver Q) k (ginzburgOf.obj a)).symm
      rw [hnil, arrowTensorDerivation_vertexIdempotent, DirectSum.zero_apply]
    | @cons b' c' q e ih =>
      rw [Prefunctor.mapTotalPath_mk]
      have hmul : (ofPath ⟨ginzburgOf.obj a, ginzburgOf.obj c',
          ginzburgOf.mapPath (q.cons e)⟩ : derivedPreprojectiveAlgebra k Q) =
          ofArrow (Q := GinzburgQuiver Q) (ginzburgOf.map e) *
            ofPath (ginzburgOf.mapTotalPath ⟨a, b', q⟩) := by
        rw [Prefunctor.mapTotalPath_mk]
        exact (ofArrow_mul_ofPath (Q := GinzburgQuiver Q) (ginzburgOf.map e)
          (ginzburgOf.mapPath q)).symm
      have hda := arrowTensorDerivation_ofArrow (Q := GinzburgQuiver Q) (k := k)
        (i := (b' : GinzburgQuiver Q)) (j := (c' : GinzburgQuiver Q))
        (GinzburgHom.double (Q := Q) (i := (b' : Q)) (j := (c' : Q)) e)
      rw [hmul, arrowTensorDerivation_mul, DirectSum.add_apply, DirectSum.smul_apply,
        DirectSum.smul_apply, ih, smul_zero, zero_add, ginzburgOf_map]
      change (1 ⊗ₜ[k] op (ofPath (ginzburgOf.mapTotalPath ⟨a, b', q⟩)) •
        (arrowTensorDerivation k (GinzburgQuiver Q)
          (ofArrow (Q := GinzburgQuiver Q) (a := (b' : GinzburgQuiver Q))
            (b := (c' : GinzburgQuiver Q))
            (GinzburgHom.double (Q := Q) (i := (b' : Q)) (j := (c' : Q)) e))) (gLoopIdx v)) = 0
      rw [hda, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _
          (double_ne_loop (⟨(b' : Q), (c' : Q), e⟩ : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) v).symm,
        smul_zero]

end ArrowLoop

section ArrowCompBase

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Finite Q]

private lemma arrowTensor_lof_eq_smul
    (b : Σ i j : GinzburgQuiver Q, i ⟶ j)
    (u : (Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) b} :
      Ideal (derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)))
    [DecidableEq (GinzburgQuiver Q)] [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)] :
    DirectSum.of _ b u =
      (u : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) •
        arrowTensorDerivation k (GinzburgQuiver Q) (ofArrow b.2.2) := by
  rw [smul_arrowTensorDerivation_ofArrow_eq_of]
  congr 1; apply Subtype.ext
  rw [SetLike.val_smul, smul_eq_mul, coe_spanSingletonGenerator]
  exact ((mem_span_singleton_iff_mul_eq_self
    (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) b)).mp u.2).symm

private lemma directSum_of_ginzburgArrow {Q : Type u} [Quiver.{v} Q]
    [DecidableEq (GinzburgQuiver Q)] [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)]
    {M : (Σ i j : GinzburgQuiver Q, i ⟶ j) → Type*} [∀ b, AddCommMonoid (M b)]
    {P : (⨁ b, M b) → Prop}
    (hd : ∀ (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) (u : M (gDblIdx a)),
      P (DirectSum.of M (gDblIdx a) u))
    (hl : ∀ (v : Q) (u : M (gLoopIdx v)),
      P (DirectSum.of M (gLoopIdx v) u))
    (b : Σ i j : GinzburgQuiver Q, i ⟶ j) (u : M b) : P (DirectSum.of M b u) := by
  obtain ⟨a | v, rfl⟩ := (ginzburgArrowEquiv Q).symm.surjective b
  · exact hd a u
  · exact hl v u

end ArrowCompBase

section ArrowComp

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

private lemma envDiff_arrowIdem_zero
    (b : Σ i j : GinzburgQuiver Q, i ⟶ j) (n : ℤ) :
    envelopeDifferential (derivedPreprojectiveGrading k Q)
      (derivedPreprojectiveDifferential k Q) n
      (arrowTensorIdempotent k (GinzburgQuiver Q) b) = 0 := by
  rw [arrowTensorIdempotent_def, envelopeDifferential_tmul,
    derivedPreprojectiveDifferential_vertexIdempotent k Q b.2.1,
    derivedPreprojectiveDifferential_vertexIdempotent k Q b.1,
    _root_.TensorProduct.zero_tmul, zero_add, op_zero, _root_.TensorProduct.tmul_zero, smul_zero]

private lemma arrowTensorBimoduleDifferential_loop_comp
    (w : arrowTensorBimodule k (GinzburgQuiver Q)) (v : Q)
    [DecidableEq (GinzburgQuiver Q)] [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)] :
    ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
      (derivedPreprojectiveDifferential k Q) w) (gLoopIdx v) :
      derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) =
      envelopeDifferential (derivedPreprojectiveGrading k Q)
        (derivedPreprojectiveDifferential k Q) (-1) (w (gLoopIdx v) :
          derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) := by
  let hA := derivedPreprojectiveDGA k Q
  let hdε := derivedPreprojectiveDifferential_vertexIdempotent k Q
  let E := derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ
  induction w using DirectSum.induction_on with
  | zero => simp [map_zero]
  | of b u =>
    refine directSum_of_ginzburgArrow (Q := Q)
      (M := fun b => ↥(Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) b}))
      (P := fun z => ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
        (derivedPreprojectiveDifferential k Q) z) (gLoopIdx v) : E) =
        envelopeDifferential (derivedPreprojectiveGrading k Q)
          (derivedPreprojectiveDifferential k Q) (-1) (z (gLoopIdx v) : E))
      (fun a u => ?_) (fun w0 u => ?_) b u
    · have hne := double_ne_loop a v
      rw [arrowTensor_lof_eq_smul,
        arrowTensorBimoduleDifferential_smul_arrowTensorDerivation_ofArrow hA hdε]
      simp only [DirectSum.add_apply, Submodule.coe_add, DirectSum.smul_apply, SetLike.val_smul,
        smul_eq_mul]
      have hdd : derivedPreprojectiveDifferential k Q
          (ofArrow (Q := GinzburgQuiver Q) (a := (a.1 : GinzburgQuiver Q))
            (b := (a.2.1 : GinzburgQuiver Q)) (GinzburgHom.double a.2.2)) = 0 :=
        derivedPreprojectiveDifferential_double k Q (i := a.1) (j := a.2.1) a.2.2
      have hda := arrowTensorDerivation_ofArrow (Q := GinzburgQuiver Q) (k := k)
        (i := (a.1 : GinzburgQuiver Q)) (j := (a.2.1 : GinzburgQuiver Q))
        (GinzburgHom.double a.2.2)
      rw [hdd, map_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, mul_zero, add_zero, hda,
        DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
      simp only [ZeroMemClass.coe_zero, mul_zero, map_zero]
    · rw [arrowTensor_lof_eq_smul,
        arrowTensorBimoduleDifferential_smul_arrowTensorDerivation_ofArrow hA hdε]
      simp only [DirectSum.add_apply, Submodule.coe_add, DirectSum.smul_apply, SetLike.val_smul,
        smul_eq_mul]
      rw [derivedPreprojectiveDifferential_loop, arrowTensorDerivation_ginzburgMap_loop,
        ZeroMemClass.coe_zero, mul_zero, add_zero]
      by_cases hvw : w0 = v
      · subst hvw
        have hda := arrowTensorDerivation_ofArrow (Q := GinzburgQuiver Q) (k := k)
          (i := (w0 : GinzburgQuiver Q)) (j := (w0 : GinzburgQuiver Q))
          (GinzburgHom.loop w0)
        rw [hda, DirectSum.lof_eq_of, DirectSum.of_eq_same, coe_spanSingletonGenerator,
          ginzburgTwoDegree_loop]
        have hid : arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx w0) ∈
            (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece 0 := by
          simpa [arrowTensorIdempotent_def] using gVIdem_mem_piece0 k Q w0
        have hm := envelopeDifferential_mul_of_mem hA.toIsNonUnitalDGAlgebra (-1) hid (u : E)
        have hu := (mem_span_singleton_iff_mul_eq_self
          (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx w0))).mp u.2
        rw [hu, envDiff_arrowIdem_zero, mul_zero, add_zero, Int.add_zero] at hm
        rw [← hm, hu]
      · have hne : gLoopIdx w0 ≠ gLoopIdx v := fun h => hvw (loopIdx_inj h)
        have hda := arrowTensorDerivation_ofArrow (Q := GinzburgQuiver Q) (k := k)
          (i := (w0 : GinzburgQuiver Q)) (j := (w0 : GinzburgQuiver Q))
          (GinzburgHom.loop w0)
        rw [hda, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
        simp only [ZeroMemClass.coe_zero, mul_zero, map_zero]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]

private lemma arrowTensorBimoduleDifferential_double_comp
    (w : arrowTensorBimodule k (GinzburgQuiver Q)) (hw : ∀ v : Q, w (gLoopIdx v) = 0)
    (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i))
    [DecidableEq (GinzburgQuiver Q)] [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)] :
    ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
      (derivedPreprojectiveDifferential k Q) w) (gDblIdx a) :
      derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) =
      envelopeDifferential (derivedPreprojectiveGrading k Q)
        (derivedPreprojectiveDifferential k Q) 0 (w (gDblIdx a) :
          derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) := by
  let hA := derivedPreprojectiveDGA k Q
  let hdε := derivedPreprojectiveDifferential_vertexIdempotent k Q
  let E := derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ
  let σ := InternalGrading.koszulTwist
    (InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)) 1
  suffices h : ∀ z : arrowTensorBimodule k (GinzburgQuiver Q),
      ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
        (derivedPreprojectiveDifferential k Q) z) (gDblIdx a) : E) =
      envelopeDifferential (derivedPreprojectiveGrading k Q)
        (derivedPreprojectiveDifferential k Q) 0 (z (gDblIdx a) : E) +
      ∑ v : Q, ((_root_.TensorProduct.map σ (LinearMap.id : _ →ₗ[k] _) (z (gLoopIdx v) : E) •
        arrowTensorDerivation k (GinzburgQuiver Q) (derivedPreprojectiveDifferential k Q
          (ofArrow (Q := GinzburgQuiver Q) (a := (v : GinzburgQuiver Q))
            (b := (v : GinzburgQuiver Q)) (GinzburgHom.loop v)))) (gDblIdx a) : E) by
    have h0 := h w
    simp_rw [hw, ZeroMemClass.coe_zero, map_zero, zero_smul, DirectSum.zero_apply,
      ZeroMemClass.coe_zero, Finset.sum_const_zero, add_zero] at h0
    exact h0
  intro z
  induction z using DirectSum.induction_on with
  | zero => simp [map_zero]
  | of b u =>
    refine directSum_of_ginzburgArrow (Q := Q)
      (M := fun b => ↥(Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) b}))
      (P := fun z =>
        ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
          (derivedPreprojectiveDifferential k Q) z) (gDblIdx a) : E) =
        envelopeDifferential (derivedPreprojectiveGrading k Q)
          (derivedPreprojectiveDifferential k Q) 0 (z (gDblIdx a) : E) +
        ∑ v : Q, ((_root_.TensorProduct.map σ (LinearMap.id : _ →ₗ[k] _) (z (gLoopIdx v) : E) •
          arrowTensorDerivation k (GinzburgQuiver Q) (derivedPreprojectiveDifferential k Q
            (ofArrow (Q := GinzburgQuiver Q) (a := (v : GinzburgQuiver Q))
              (b := (v : GinzburgQuiver Q)) (GinzburgHom.loop v)))) (gDblIdx a) : E))
      (fun c u => ?_) (fun w0 u => ?_) b u
    · have hlof := arrowTensor_lof_eq_smul k Q (gDblIdx c) u
      have hsum0 : (∑ v : Q, ((_root_.TensorProduct.map σ (LinearMap.id : _ →ₗ[k] _)
          (((DirectSum.of _ (gDblIdx c) u : arrowTensorBimodule k (GinzburgQuiver Q))
            (gLoopIdx v)) : E) •
          arrowTensorDerivation k (GinzburgQuiver Q) (derivedPreprojectiveDifferential k Q
            (ofArrow (Q := GinzburgQuiver Q) (a := (v : GinzburgQuiver Q))
              (b := (v : GinzburgQuiver Q)) (GinzburgHom.loop v)))) (gDblIdx a) : E)) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          rw [DirectSum.of_eq_of_ne (β := fun b =>
                ↥(Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) b}))
              _ _ _ (double_ne_loop c v).symm,
            ZeroMemClass.coe_zero, map_zero, zero_smul, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
      have hdd : derivedPreprojectiveDifferential k Q
          (ofArrow (Q := GinzburgQuiver Q) (a := (c.1 : GinzburgQuiver Q))
            (b := (c.2.1 : GinzburgQuiver Q)) (GinzburgHom.double c.2.2)) = 0 :=
        derivedPreprojectiveDifferential_double k Q (i := c.1) (j := c.2.1) c.2.2
      rw [hsum0, add_zero, hlof,
        arrowTensorBimoduleDifferential_smul_arrowTensorDerivation_ofArrow hA hdε,
        hdd, map_zero, smul_zero,
        add_zero, ginzburgTwoDegree_double, smul_arrowTensorDerivation_ofArrow_eq_of, ← hlof]
      by_cases hba : gDblIdx c = gDblIdx a
      · have hca : c = a := Sum.inl.inj ((ginzburgArrowEquiv Q).symm.injective hba)
        subst hca
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, SetLike.val_smul, smul_eq_mul,
          coe_spanSingletonGenerator]
        have hid : arrowTensorIdempotent k (GinzburgQuiver Q) (gDblIdx c) ∈
            (envelopeTensorGrading (derivedPreprojectiveGrading k Q)).piece 0 := by
          simpa [arrowTensorIdempotent_def] using gDblIdem_mem_piece0 k Q c
        have hm := envelopeDifferential_mul_of_mem hA.toIsNonUnitalDGAlgebra 0 hid (u : E)
        have hu := (mem_span_singleton_iff_mul_eq_self
          (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) (gDblIdx c))).mp u.2
        rw [hu, envDiff_arrowIdem_zero, mul_zero, add_zero, Int.add_zero] at hm
        exact hm.symm
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba),
          ZeroMemClass.coe_zero, map_zero]
    · have hlof := arrowTensor_lof_eq_smul k Q (gLoopIdx w0) u
      have hne_aG := (double_ne_loop a w0).symm
      rw [DirectSum.of_eq_of_ne _ _ _ hne_aG.symm, ZeroMemClass.coe_zero, map_zero, zero_add,
        hlof, arrowTensorBimoduleDifferential_smul_arrowTensorDerivation_ofArrow hA hdε,
        DirectSum.add_apply, Submodule.coe_add, smul_arrowTensorDerivation_ofArrow_eq_of,
        DirectSum.of_eq_of_ne _ _ _ hne_aG.symm, ZeroMemClass.coe_zero, zero_add, ← hlof,
        Finset.sum_eq_single w0 (fun v _ hvw => by
          have hne : gLoopIdx w0 ≠ gLoopIdx v := fun h => hvw (loopIdx_inj h).symm
          rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, ZeroMemClass.coe_zero, map_zero, zero_smul,
            DirectSum.zero_apply, ZeroMemClass.coe_zero])
          (fun h => absurd (Finset.mem_univ w0) h),
        DirectSum.of_eq_same]
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, Submodule.coe_add, hx, hy, add_smul,
      Finset.sum_add_distrib]
    abel

end ArrowComp

end KtOneAndArrows

section FiltrationDefs

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Stage `F₀` of the 3-step envelope-cell filtration of `derivedPreprojectiveBimoduleRes k Q`,
realized as the degree-`0` vertex idempotent cell. -/
noncomputable abbrev derivedPreprojectiveFiltrationZero :
    DGBimoduleCat.{w, max u v w, max u v w, max u v w}
      (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q) :=
  idemCellZero (derivedPreprojectiveDGA k Q) (gVIdem k Q)
    (gVIdem_mem_piece0 k Q) (gVIdem_diff0 k Q)

/-- Carrier of stage `F₁` of the 3-step envelope-cell filtration of
`derivedPreprojectiveBimoduleRes k Q` (elements with vanishing vertex-loop components). -/
@[ext]
private structure FiltrationOneCarrier where
  /-- Underlying element of `derivedPreprojectiveBimoduleRes k Q`. -/
  val : derivedPreprojectiveBimoduleRes k Q
  /-- Vanishing of every vertex-loop arrow component. -/
  loop_eq_zero : ∀ v : Q, resArrHom k Q val (gLoopIdx v) = 0

private noncomputable instance : Zero (FiltrationOneCarrier k Q) := ⟨⟨0, fun v => by simp⟩⟩
private noncomputable instance : Add (FiltrationOneCarrier k Q) :=
  ⟨fun x y => ⟨x.val + y.val, fun v => by simp [x.loop_eq_zero v, y.loop_eq_zero v]⟩⟩
private noncomputable instance : Neg (FiltrationOneCarrier k Q) :=
  ⟨fun x => ⟨-x.val, fun v => by
    rw [map_neg, ← neg_one_smul ℤ, DirectSum.smul_apply, x.loop_eq_zero v, smul_zero]⟩⟩
private noncomputable instance : Sub (FiltrationOneCarrier k Q) :=
  ⟨fun x y => ⟨x.val - y.val, fun v => by simp [x.loop_eq_zero v, y.loop_eq_zero v]⟩⟩
private noncomputable instance : SMul ℕ (FiltrationOneCarrier k Q) :=
  ⟨fun n x => ⟨n • x.val, fun v => by rw [map_nsmul, DirectSum.smul_apply, x.loop_eq_zero v]; simp⟩⟩
private noncomputable instance : SMul ℤ (FiltrationOneCarrier k Q) :=
  ⟨fun n x => ⟨n • x.val, fun v => by rw [map_zsmul, DirectSum.smul_apply, x.loop_eq_zero v]; simp⟩⟩
private noncomputable instance : SMul k (FiltrationOneCarrier k Q) :=
  ⟨fun r x => ⟨r • x.val, fun v => by rw [map_smul, DirectSum.smul_apply, x.loop_eq_zero v]; simp⟩⟩
private noncomputable instance : AddCommGroup (FiltrationOneCarrier k Q) :=
  Function.Injective.addCommGroup FiltrationOneCarrier.val (fun _ _ h => FiltrationOneCarrier.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
private noncomputable instance : Module k (FiltrationOneCarrier k Q) :=
  Function.Injective.module k ⟨⟨FiltrationOneCarrier.val, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => FiltrationOneCarrier.ext h) (fun _ _ => rfl)
private noncomputable instance :
    Module (derivedPreprojectiveAlgebra k Q) (FiltrationOneCarrier k Q) where
  smul a x := ⟨a • x.val, fun v => by
    rw [resArrHom_smul_left, DirectSum.smul_apply, x.loop_eq_zero v, smul_zero]⟩
  one_smul x := FiltrationOneCarrier.ext (one_smul _ _)
  mul_smul a b x := FiltrationOneCarrier.ext (mul_smul a b x.val)
  smul_zero _ := FiltrationOneCarrier.ext (smul_zero _)
  smul_add _ x y := FiltrationOneCarrier.ext (smul_add _ x.val y.val)
  add_smul _ _ x := FiltrationOneCarrier.ext (add_smul _ _ x.val)
  zero_smul x := FiltrationOneCarrier.ext (zero_smul _ x.val)
private noncomputable instance :
    Module (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ (FiltrationOneCarrier k Q) where
  smul b x := ⟨b • x.val, fun v => by
    rw [resArrHom_smul_right, DirectSum.smul_apply, x.loop_eq_zero v, smul_zero]⟩
  one_smul x := FiltrationOneCarrier.ext (one_smul _ _)
  mul_smul a b x := FiltrationOneCarrier.ext (mul_smul a b x.val)
  smul_zero _ := FiltrationOneCarrier.ext (smul_zero _)
  smul_add _ x y := FiltrationOneCarrier.ext (smul_add _ x.val y.val)
  add_smul _ _ x := FiltrationOneCarrier.ext (add_smul _ _ x.val)
  zero_smul x := FiltrationOneCarrier.ext (zero_smul _ x.val)
private noncomputable instance : IsScalarTower k (derivedPreprojectiveAlgebra k Q)
    (FiltrationOneCarrier k Q) := ⟨fun _ _ x => FiltrationOneCarrier.ext (smul_assoc _ _ x.val)⟩
private noncomputable instance : IsScalarTower k (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ
    (FiltrationOneCarrier k Q) := ⟨fun _ _ x => FiltrationOneCarrier.ext (smul_assoc _ _ x.val)⟩
private noncomputable instance : SMulCommClass (derivedPreprojectiveAlgebra k Q)
    (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ (FiltrationOneCarrier k Q) :=
  ⟨fun _ _ x => FiltrationOneCarrier.ext (smul_comm _ _ x.val)⟩

private noncomputable abbrev EnvAlg :=
  derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ

private noncomputable abbrev gDblCell := idemCellZero (derivedPreprojectiveDGA k Q)
  (gDblIdem k Q) (gDblIdem_mem_piece0 k Q) (gDblIdem_diff0 k Q)

/-- Doubled-arrow idempotent envelope cell `⨁_{a ∈ Q̄} Π₂(Q)^e e_a` of `Q`. -/
noncomputable def derivedPreprojectiveDoubledArrowCell :
    DGBimoduleCat.{w, max u v w, max u v w, max u v w}
      (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q) :=
  gDblCell k Q

private noncomputable abbrev gVEquiv := idemCellZeroEquiv (derivedPreprojectiveDGA k Q)
  (gVIdem k Q) (gVIdem_mem_piece0 k Q) (gVIdem_diff0 k Q)

private noncomputable abbrev gDblEquiv := idemCellZeroEquiv (derivedPreprojectiveDGA k Q)
  (gDblIdem k Q) (gDblIdem_mem_piece0 k Q) (gDblIdem_diff0 k Q)

private noncomputable def filOneValLM : FiltrationOneCarrier k Q →ₗ[k]
    derivedPreprojectiveBimoduleRes k Q :=
  ⟨⟨FiltrationOneCarrier.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private noncomputable def filOnePiece (p : ℤ) : Submodule k (FiltrationOneCarrier k Q) :=
  ((derivedPreprojectiveBimoduleRes k Q).grading p).comap (filOneValLM k Q)

private lemma filOnePiece_isInternal : DirectSum.IsInternal (filOnePiece k Q) := by
  classical
  refine TauCeti.DirectSum.isInternal_comap
    (derivedPreprojectiveBimoduleRes k Q).grading (filOnePiece k Q)
    (filOneValLM k Q) (fun _ _ h => FiltrationOneCarrier.ext h) (fun _ _ => Iff.rfl) fun p x => ?_
  refine ⟨⟨_, fun v => ?_⟩, rfl⟩
  let Ξ := envelopeTensorGrading (derivedPreprojectiveGrading k Q)
  have hloop_dec : ∀ q, ((resArrHom k Q (DirectSum.decompose
      (derivedPreprojectiveBimoduleRes k Q).grading x.val q :
      derivedPreprojectiveBimoduleRes k Q) (gLoopIdx v) :
      Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx v)}) : EnvAlg k Q) ∈
      Ξ.piece (q + 2) := fun q => by
    have hq := SetLike.coe_mem
      (DirectSum.decompose (derivedPreprojectiveBimoduleRes k Q).grading x.val q)
    rw [resEquiv_mem_grading_iff, mem_conePiece_iff, ← resArrHom_apply] at hq
    have hm := (mem_arrowTensorGrading_piece_iff_forall k Q).mp hq.1 (gLoopIdx v)
    rw [ginzburgTwoDegree_loop] at hm
    simpa only [sub_neg_eq_add, show q + 1 + 1 = q + 2 by omega] using hm
  let S := (DirectSum.decompose (derivedPreprojectiveBimoduleRes k Q).grading x.val).support
  have hsum_loop : ∑ q ∈ S,
      ((resArrHom k Q (DirectSum.decompose (derivedPreprojectiveBimoduleRes k Q).grading x.val q :
        derivedPreprojectiveBimoduleRes k Q) (gLoopIdx v) : _) : EnvAlg k Q) = 0 := by
    rw [← AddSubmonoidClass.coe_finsetSum, ← DirectSum.sum_apply, ← map_sum,
      DirectSum.sum_support_decompose, x.loop_eq_zero v, ZeroMemClass.coe_zero]
  let decH := (DirectSum.decomposeAddEquiv Ξ.piece).toAddMonoidHom
  have h0 := congrArg (fun z : EnvAlg k Q => ((decH z) (p + 2) : EnvAlg k Q)) hsum_loop
  rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum, map_zero, DirectSum.zero_apply,
    ZeroMemClass.coe_zero] at h0
  change ∑ q ∈ S, (DirectSum.decompose Ξ.piece _ (p + 2) : EnvAlg k Q) = 0 at h0
  by_cases hp : p ∈ S
  · rw [Finset.sum_eq_single p (fun q _ hqp => by
      rw [DirectSum.decompose_of_mem_ne _ (hloop_dec q) (by omega)])
      (fun h => absurd hp h), DirectSum.decompose_of_mem_same _ (hloop_dec p)] at h0
    exact Subtype.ext h0
  · have hzero : (DirectSum.decompose (derivedPreprojectiveBimoduleRes k Q).grading x.val p :
        derivedPreprojectiveBimoduleRes k Q) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp hp, ZeroMemClass.coe_zero]
    change resArrHom k Q (DirectSum.decompose (derivedPreprojectiveBimoduleRes k Q).grading
      x.val p : derivedPreprojectiveBimoduleRes k Q) (gLoopIdx v) = 0
    rw [hzero, map_zero, DirectSum.zero_apply]

private noncomputable instance filOneDecomp : DirectSum.Decomposition (filOnePiece k Q) :=
  (filOnePiece_isInternal k Q).chooseDecomposition

private noncomputable instance filOneGradedSMulLeft :
    SetLike.GradedSMul (derivedPreprojectiveGrading k Q) (filOnePiece k Q) :=
  ⟨fun {p q a x} ha hx => by
    have h : a • x.val ∈ (derivedPreprojectiveBimoduleRes k Q).grading (p + q) :=
      SetLike.GradedSMul.smul_mem ha
        (show x.val ∈ (derivedPreprojectiveBimoduleRes k Q).grading q from hx)
    exact h⟩

private noncomputable instance filOneGradedSMulRight :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)).opposite.piece
      (filOnePiece k Q) :=
  ⟨fun {p q b x} hb hx => by
    have h : b • x.val ∈ (derivedPreprojectiveBimoduleRes k Q).grading (p + q) :=
      SetLike.GradedSMul.smul_mem hb
        (show x.val ∈ (derivedPreprojectiveBimoduleRes k Q).grading q from hx)
    exact h⟩

private noncomputable def filOneDiff : FiltrationOneCarrier k Q →ₗ[k] FiltrationOneCarrier k Q := by
  classical
  exact
    { toFun := fun x => ⟨(derivedPreprojectiveBimoduleRes k Q).differential x.val, fun v => by
        rw [resArrHom_diff]
        have hcomp := arrowTensorBimoduleDifferential_loop_comp k Q (resArrHom k Q x.val) v
        rw [x.loop_eq_zero v, ZeroMemClass.coe_zero, map_zero] at hcomp
        have h0 : arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
            (derivedPreprojectiveDifferential k Q) (resArrHom k Q x.val) (gLoopIdx v) = 0 :=
          Subtype.ext hcomp
        change - (arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
          (derivedPreprojectiveDifferential k Q) (resArrHom k Q x.val) (gLoopIdx v)) = 0
        rw [h0, neg_zero]⟩
      map_add' := fun _ _ => FiltrationOneCarrier.ext (map_add _ _ _)
      map_smul' := fun _ _ => FiltrationOneCarrier.ext (map_smul _ _ _) }

private lemma filOneIsDGBimodule :
    IsDGBimodule (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q)
      (filOnePiece k Q) (filOneDiff k Q) :=
  { isHomogeneous := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx =>
      (derivedPreprojectiveBimoduleRes k Q).isDGBimodule.isHomogeneous.map_mem hx
    sq_zero := fun x => FiltrationOneCarrier.ext
      ((derivedPreprojectiveBimoduleRes k Q).isDGBimodule.sq_zero x.val)
    leibniz := fun ha x => FiltrationOneCarrier.ext
      ((derivedPreprojectiveBimoduleRes k Q).isDGBimodule.leibniz ha x.val)
    leibniz_right := fun hx b => FiltrationOneCarrier.ext
      ((derivedPreprojectiveBimoduleRes k Q).isDGBimodule.leibniz_right hx b) }

/-- Stage `F₁` of the 3-step envelope-cell filtration of `derivedPreprojectiveBimoduleRes k Q`. -/
def derivedPreprojectiveFiltrationOne :
    DGBimoduleCat.{w, max u v w, max u v w, max u v w}
      (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q) :=
  DGBimoduleCat.of (filOneIsDGBimodule k Q)

private noncomputable def filZeroEquiv :
    derivedPreprojectiveFiltrationZero k Q ≃ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      EnvelopeIdemCarrier (gVIdem k Q) := gVEquiv k Q

private noncomputable def filOneEquiv :
    derivedPreprojectiveFiltrationOne k Q ≃ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      FiltrationOneCarrier k Q :=
  LinearEquiv.refl _ _

private noncomputable def filZeroMkElt (x : derivedPreprojectiveFiltrationZero k Q) :
    FiltrationOneCarrier k Q :=
  ⟨(resEquiv k Q).symm ⟨0, ⟨∑ v : Q, (filZeroEquiv k Q x).val v,
    (mem_vertexTensorBimodule_iff (k := k) (Q := GinzburgQuiver Q)).mpr <| by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv := (filZeroEquiv k Q x).mul_idem v
      nth_rw 1 [← hv]
      rw [mul_assoc, vertexTensorIdempotent_def, Finset.mul_sum, Finset.mul_sum]
      refine (Finset.sum_eq_single (s := (Finset.univ : Finset (GinzburgQuiver Q)))
        (v : GinzburgQuiver Q) (fun w _ hw => by
          rw [gVIdem, _root_.Algebra.TensorProduct.tmul_mul_tmul,
            vertexIdempotent_mul_vertexIdempotent_of_ne (Q := GinzburgQuiver Q) hw.symm,
            _root_.TensorProduct.zero_tmul, mul_zero])
        (fun h => absurd (Finset.mem_univ (α := GinzburgQuiver Q) (v : GinzburgQuiver Q)) h)).trans
        ?_
      rw [← mul_assoc]
      exact (hv.symm ▸ hv)⟩⟩, fun v => by simp⟩

private lemma filZeroMkElt_arr (x : derivedPreprojectiveFiltrationZero k Q) :
    resArrHom k Q (filZeroMkElt k Q x).val = 0 := by
  rw [filZeroMkElt, resArrHom_symm]

private lemma filZeroMkElt_vert (x : derivedPreprojectiveFiltrationZero k Q) :
    (resVertHom k Q (filZeroMkElt k Q x).val : EnvAlg k Q) =
      ∑ v : Q, (filZeroEquiv k Q x).val v := by
  rw [filZeroMkElt, resVertHom_symm]

private noncomputable def filInclZero :
    derivedPreprojectiveFiltrationZero k Q ⟶ derivedPreprojectiveFiltrationOne k Q :=
  let hA := derivedPreprojectiveDGA k Q; let eqO := filOneEquiv k Q
  let g : derivedPreprojectiveFiltrationZero k Q →ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      derivedPreprojectiveFiltrationOne k Q :=
    { toFun := fun x => eqO.symm (filZeroMkElt k Q x)
      map_add' := fun x y => eqO.injective <| FiltrationOneCarrier.ext <| res_ext _ _
        (by rw [eqO.apply_symm_apply, map_add, eqO.apply_symm_apply, eqO.apply_symm_apply]
            change resArrHom k Q (filZeroMkElt k Q (x + y)).val =
              resArrHom k Q ((filZeroMkElt k Q x).val + (filZeroMkElt k Q y).val)
            rw [map_add, filZeroMkElt_arr, filZeroMkElt_arr, filZeroMkElt_arr, add_zero])
        (by rw [eqO.apply_symm_apply, map_add, eqO.apply_symm_apply, eqO.apply_symm_apply]
            change (resVertHom k Q (filZeroMkElt k Q (x + y)).val : EnvAlg k Q) =
              (resVertHom k Q ((filZeroMkElt k Q x).val + (filZeroMkElt k Q y).val) : EnvAlg k Q)
            rw [map_add, Submodule.coe_add, filZeroMkElt_vert, filZeroMkElt_vert, filZeroMkElt_vert]
            simp_rw [map_add, EnvelopeIdemCarrier.val_add]; exact Finset.sum_add_distrib)
      map_smul' := fun b x => eqO.injective <| FiltrationOneCarrier.ext <| res_ext _ _
        (by rw [eqO.apply_symm_apply, map_smul, eqO.apply_symm_apply]
            change resArrHom k Q (filZeroMkElt k Q (b • x)).val =
              resArrHom k Q (b • (filZeroMkElt k Q x).val)
            rw [resArrHom_smul_right, filZeroMkElt_arr, filZeroMkElt_arr, smul_zero])
        (by rw [RingHom.id_apply, eqO.apply_symm_apply, map_smul, eqO.apply_symm_apply]
            change (resVertHom k Q (filZeroMkElt k Q (b • x)).val : EnvAlg k Q) =
              (resVertHom k Q (b • (filZeroMkElt k Q x).val) : EnvAlg k Q)
            rw [resVertHom_smul_right, coe_smul_vertexTensor, filZeroMkElt_vert,
              filZeroMkElt_vert, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [map_smul, EnvelopeIdemCarrier.val_smul_right]) }
  mkDGBimoduleHom (hM := (derivedPreprojectiveFiltrationZero k Q).isDGBimodule)
    (hN := (derivedPreprojectiveFiltrationOne k Q).isDGBimodule) g
    (fun p x hx => by
      classical
      change (eqO (eqO.symm (filZeroMkElt k Q x))).val ∈
        (derivedPreprojectiveBimoduleRes k Q).grading p
      rw [eqO.apply_symm_apply, filZeroMkElt, resEquiv_mem_grading_iff,
        LinearEquiv.apply_symm_apply, mem_conePiece_iff]
      refine ⟨Submodule.zero_mem _, ?_⟩
      rw [mem_vertexTensorGrading_piece_iff]
      exact Submodule.sum_mem _ fun v _ => by
        have hv := (idemCellZeroEquiv_mem_grading_iff ..).mp hx v
        rwa [← internalGrading_ofDecomp_eq (derivedPreprojectiveGrading k Q)
          (isInternal_gradeBy k _)])
    (fun x => by
      classical
      apply eqO.injective; apply FiltrationOneCarrier.ext; apply res_ext
      · change resArrHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential
            (eqO (eqO.symm (filZeroMkElt k Q x))).val) =
          resArrHom k Q (eqO (eqO.symm (filZeroMkElt k Q
            ((derivedPreprojectiveFiltrationZero k Q).differential x)))).val
        rw [eqO.apply_symm_apply, eqO.apply_symm_apply, resArrHom_diff, filZeroMkElt_arr,
          filZeroMkElt_arr, map_zero, neg_zero]
      · change (resVertHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential
            (eqO (eqO.symm (filZeroMkElt k Q x))).val) : EnvAlg k Q) =
          (resVertHom k Q (eqO (eqO.symm (filZeroMkElt k Q
            ((derivedPreprojectiveFiltrationZero k Q).differential x)))).val : EnvAlg k Q)
        rw [eqO.apply_symm_apply, eqO.apply_symm_apply, resVertHom_diff, filZeroMkElt_arr,
          map_zero, zero_add, coe_vertexTensorBimoduleDifferential hA
            (derivedPreprojectiveDifferential_vertexIdempotent k Q),
          filZeroMkElt_vert, filZeroMkElt_vert, map_sum]
        exact Finset.sum_congr rfl fun v _ =>
          (idemCellZeroEquiv_differential hA (gVIdem k Q)
            (gVIdem_mem_piece0 k Q) (gVIdem_diff0 k Q) x v).symm)
    (fun a x => by
      apply eqO.injective; apply FiltrationOneCarrier.ext; apply res_ext
      · change resArrHom k Q (eqO (eqO.symm (filZeroMkElt k Q (a • x)))).val =
          resArrHom k Q (eqO (a • eqO.symm (filZeroMkElt k Q x))).val
        rw [eqO.apply_symm_apply, show (eqO (a • eqO.symm (filZeroMkElt k Q x))).val =
          a • (filZeroMkElt k Q x).val from rfl, resArrHom_smul_left, filZeroMkElt_arr,
          filZeroMkElt_arr, smul_zero]
      · change (resVertHom k Q (eqO (eqO.symm (filZeroMkElt k Q (a • x)))).val : EnvAlg k Q) =
          (resVertHom k Q (eqO (a • eqO.symm (filZeroMkElt k Q x))).val : EnvAlg k Q)
        rw [eqO.apply_symm_apply, show (eqO (a • eqO.symm (filZeroMkElt k Q x))).val =
          a • (filZeroMkElt k Q x).val from rfl, resVertHom_smul_left, coe_smul_vertexTensor,
          filZeroMkElt_vert, filZeroMkElt_vert, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [filZeroEquiv, gVEquiv, idemCellZeroEquiv_smul_left,
          EnvelopeIdemCarrier.val_smul_left])

private noncomputable def filInclOne :
    derivedPreprojectiveFiltrationOne k Q ⟶ derivedPreprojectiveBimoduleRes k Q :=
  let g : derivedPreprojectiveFiltrationOne k Q →ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      derivedPreprojectiveBimoduleRes k Q :=
    { toFun := fun x => (filOneEquiv k Q x).val, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  mkDGBimoduleHom (hM := (derivedPreprojectiveFiltrationOne k Q).isDGBimodule)
    (hN := (derivedPreprojectiveBimoduleRes k Q).isDGBimodule) g
    (fun _ _ hx => hx) (fun _ => rfl) (fun _ _ => rfl)

private lemma dgHom_apply
    {M N : DGBimoduleCat.{w, max u v w, max u v w, max u v w}
      (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q)}
    (f : M ⟶ N) (x : M) : f.val.toLinearMap x = f x := rfl

private noncomputable def filProjZero :
    derivedPreprojectiveFiltrationOne k Q ⟶ (gDblCell k Q).shift 1 :=
  let C₀ := gDblCell k Q
  let eq₀ := gDblEquiv k Q
  let sh₀ := DGBimoduleCat.shiftEquiv C₀ 1
  let eqO := filOneEquiv k Q
  let valFn : derivedPreprojectiveFiltrationOne k Q → EnvelopeIdemCarrier (gDblIdem k Q) :=
    fun x => ⟨fun a => (resArrHom k Q (eqO x).val (gDblIdx a) : EnvAlg k Q),
      fun a => by
        have hm := (mem_span_singleton_iff_mul_eq_self
          (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) (gDblIdx a))).mp
          (resArrHom k Q (eqO x).val (gDblIdx a)).2
        simpa only [arrowTensorIdempotent_def] using hm⟩
  let g : derivedPreprojectiveFiltrationOne k Q →ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      C₀.shift 1 := by
    classical
    exact
      { toFun := fun x => sh₀.symm (eq₀.symm (valFn x))
        map_add' := fun x y => by
          apply sh₀.injective; apply eq₀.injective; apply EnvelopeIdemCarrier.ext; ext a
          simp only [LinearEquiv.apply_symm_apply, map_add, EnvelopeIdemCarrier.val_add, valFn]
          have hadd : (eqO x + eqO y).val = (eqO x).val + (eqO y).val := rfl
          rw [hadd, map_add, DirectSum.add_apply, Submodule.coe_add]
        map_smul' := fun b x => by
          apply sh₀.injective; apply eq₀.injective; apply EnvelopeIdemCarrier.ext; ext a
          rw [RingHom.id_apply, DGBimoduleCat.shiftEquiv_smul_right, map_smul]
          simp only [sh₀, eq₀, LinearEquiv.apply_symm_apply, EnvelopeIdemCarrier.val_smul_right]
          dsimp only [valFn]
          have hsmul : (eqO (b • x)).val = b • (eqO x).val := by rw [map_smul]; rfl
          rw [hsmul, resArrHom_smul_right, DirectSum.smul_apply, SetLike.val_smul, smul_eq_mul] }
  mkDGBimoduleHom (hM := (derivedPreprojectiveFiltrationOne k Q).isDGBimodule)
    (hN := (C₀.shift 1).isDGBimodule) g
    (fun p x hx => by
      classical
      rw [← DGBimoduleCat.shiftEquiv_mem_grading_iff C₀ 1 p, idemCellZeroEquiv_mem_grading_iff]
      intro a; dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have hx' : (eqO x).val ∈ (derivedPreprojectiveBimoduleRes k Q).grading p := hx
      rw [resEquiv_mem_grading_iff, mem_conePiece_iff, ← resArrHom_apply] at hx'
      have hm := (mem_arrowTensorGrading_piece_iff_forall k Q).mp hx'.1 (gDblIdx a)
      rw [ginzburgTwoDegree_double, sub_zero] at hm; exact hm)
    (fun x => by
      classical
      apply sh₀.injective; apply eq₀.injective; apply EnvelopeIdemCarrier.ext; ext a
      rw [DGBimoduleCat.shiftEquiv_differential, Units.smul_def, Int.negOnePow_one, Units.val_neg,
        Units.val_one, neg_one_smul, map_neg]
      change - (eq₀ (C₀.differential (sh₀ (g x)))).val a =
        (eq₀ (sh₀ (g ((derivedPreprojectiveFiltrationOne k Q).differential x)))).val a
      rw [idemCellZeroEquiv_differential]; dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk, valFn]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change - envelopeDifferential _ _ 0 (resArrHom k Q (eqO x).val (gDblIdx a) : EnvAlg k Q) =
        (resArrHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential (eqO x).val)
          (gDblIdx a) : EnvAlg k Q)
      rw [resArrHom_diff]
      change _ = - ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
        (derivedPreprojectiveDifferential k Q) (resArrHom k Q (eqO x).val) (gDblIdx a) :
          Ideal.span {arrowTensorIdempotent k (GinzburgQuiver Q) (gDblIdx a)}) : EnvAlg k Q)
      rw [arrowTensorBimoduleDifferential_double_comp k Q (resArrHom k Q (eqO x).val)
        (eqO x).loop_eq_zero a])
    (fun r x => by
      classical
      apply sh₀.injective; apply eq₀.injective; apply EnvelopeIdemCarrier.ext; ext a
      rw [DGBimoduleCat.shiftEquiv_smul_left, idemCellZeroEquiv_smul_left,
        EnvelopeIdemCarrier.val_smul_left]
      dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk, valFn]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change (resArrHom k Q (r • (eqO x).val) (gDblIdx a) : _) =
        (InternalGrading.koszulTwistAlgEquiv (derivedPreprojectiveGrading k Q) 1 r ⊗ₜ[k]
          (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)) *
          (resArrHom k Q (eqO x).val (gDblIdx a) : _)
      rw [resArrHom_smul_left, DirectSum.smul_apply, SetLike.val_smul, smul_eq_mul]
      congr 1; rw [coneL_eq, ← DirectSum.sum_support_decompose (derivedPreprojectiveGrading k Q) r]
      simp only [map_sum, _root_.TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp := SetLike.coe_mem (DirectSum.decompose (derivedPreprojectiveGrading k Q) r p)
      rw [ktOne_apply_of_mem k Q hp, InternalGrading.koszulTwistAlgEquiv_apply_of_mem
        (𝒜 := derivedPreprojectiveGrading k Q) 1 hp, one_mul])

private lemma filInclZero_arr (z : derivedPreprojectiveFiltrationZero k Q) :
    resArrHom k Q (filOneEquiv k Q (filInclZero k Q z)).val = 0 := by
  rw [filInclZero, mkDGBimoduleHom_apply]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply, filZeroMkElt_arr]

private lemma filInclZero_vert (z : derivedPreprojectiveFiltrationZero k Q) :
    (resVertHom k Q (filOneEquiv k Q (filInclZero k Q z)).val : EnvAlg k Q) =
      ∑ v : Q, (filZeroEquiv k Q z).val v := by
  rw [filInclZero, mkDGBimoduleHom_apply]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply, filZeroMkElt_vert]

private lemma filProjZero_apply (x : derivedPreprojectiveFiltrationOne k Q)
    (a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) :
    (gDblEquiv k Q (DGBimoduleCat.shiftEquiv _ 1 (filProjZero k Q x))).val a =
      (resArrHom k Q (filOneEquiv k Q x).val (gDblIdx a) : EnvAlg k Q) := by
  rw [filProjZero, mkDGBimoduleHom_apply]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private noncomputable def filProjOneVal (x : derivedPreprojectiveBimoduleRes k Q) :
    EnvelopeIdemCarrier (gVIdem k Q) where
  val v := tauL k Q (resArrHom k Q x (gLoopIdx v) : EnvAlg k Q)
  mul_idem v := by
    have hmul := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx v))).mp
      (resArrHom k Q x (gLoopIdx v)).2
    rw [← tauL_arrowIdem_loop k Q v, ← map_mul, hmul]

private noncomputable def filProjOneLM :
    derivedPreprojectiveBimoduleRes k Q →ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      (derivedPreprojectiveFiltrationZero k Q).shift 2 := by
  classical
  let eq₁ := gVEquiv k Q
  let sh₁ := DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
  exact
    { toFun := fun x => sh₁.symm (eq₁.symm (filProjOneVal k Q x))
      map_add' := fun x y => by
        apply sh₁.injective; apply eq₁.injective; apply EnvelopeIdemCarrier.ext; ext v
        simp only [LinearEquiv.apply_symm_apply, map_add, EnvelopeIdemCarrier.val_add,
          filProjOneVal, DirectSum.add_apply, Submodule.coe_add]
      map_smul' := fun b x => by
        rcases MulOpposite.op_surjective b with ⟨b, rfl⟩
        apply sh₁.injective; apply eq₁.injective; apply EnvelopeIdemCarrier.ext; ext v
        rw [RingHom.id_apply, DGBimoduleCat.shiftEquiv_smul_right, map_smul]
        simp only [sh₁, eq₁, LinearEquiv.apply_symm_apply, EnvelopeIdemCarrier.val_smul_right,
          filProjOneVal]
        rw [resArrHom_smul_right, DirectSum.smul_apply, SetLike.val_smul, smul_eq_mul,
          coneR_eq, map_mul, tauL_tmul, map_one] }

private lemma filProjOneLM_apply (x : derivedPreprojectiveBimoduleRes k Q) (v : Q) :
    (idemCellZeroEquiv (derivedPreprojectiveDGA k Q) (gVIdem k Q)
      (gVIdem_mem_piece0 k Q) (gVIdem_diff0 k Q)
      (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
        (filProjOneLM k Q x))).val v =
      tauL k Q (resArrHom k Q x (gLoopIdx v) : EnvAlg k Q) := by
  unfold filProjOneLM; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl

private lemma filProjOneLM_mem {p : ℤ} {x : derivedPreprojectiveBimoduleRes k Q}
    (hx : x ∈ (derivedPreprojectiveBimoduleRes k Q).grading p) :
    filProjOneLM k Q x ∈ ((derivedPreprojectiveFiltrationZero k Q).shift 2).grading p := by
  classical
  rw [← DGBimoduleCat.shiftEquiv_mem_grading_iff _ 2 p, idemCellZeroEquiv_mem_grading_iff]
  intro v; rw [filProjOneLM_apply]
  rw [resEquiv_mem_grading_iff, mem_conePiece_iff, ← resArrHom_apply] at hx
  have hm := (mem_arrowTensorGrading_piece_iff_forall k Q).mp hx.1 (gLoopIdx v)
  rw [ginzburgTwoDegree_loop, show p + 1 - -1 = p + 2 by omega] at hm
  exact tauL_mem_piece k Q hm

private lemma filProjOneLM_diff (x : derivedPreprojectiveBimoduleRes k Q) :
    ((derivedPreprojectiveFiltrationZero k Q).shift 2).differential (filProjOneLM k Q x) =
      filProjOneLM k Q ((derivedPreprojectiveBimoduleRes k Q).differential x) := by
  classical
  apply (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2).injective
  apply (gVEquiv k Q).injective; apply EnvelopeIdemCarrier.ext; ext v
  rw [DGBimoduleCat.shiftEquiv_differential, Units.smul_def,
    show (2 : ℤ).negOnePow = 1 by decide, Units.val_one, one_smul,
    idemCellZeroEquiv_differential]
  change envelopeDifferential _ _ 0 ((idemCellZeroEquiv _ (gVIdem k Q) _ _
    (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
      (filProjOneLM k Q x))).val v) =
    (idemCellZeroEquiv _ (gVIdem k Q) _ _
      (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
        (filProjOneLM k Q ((derivedPreprojectiveBimoduleRes k Q).differential x)))).val v
  rw [filProjOneLM_apply, filProjOneLM_apply, resArrHom_diff]
  change envelopeDifferential _ _ 0 (tauL k Q (resArrHom k Q x (gLoopIdx v) : _)) =
    tauL k Q (- ((arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
      (derivedPreprojectiveDifferential k Q) (resArrHom k Q x) (gLoopIdx v) : _) : _))
  rw [arrowTensorBimoduleDifferential_loop_comp k Q (resArrHom k Q x) v, tauL_envDiff_negOne]

private lemma filProjOneLM_smul_left (r : derivedPreprojectiveAlgebra k Q)
    (x : derivedPreprojectiveBimoduleRes k Q) :
    filProjOneLM k Q (r • x) = r • filProjOneLM k Q x := by
  classical
  apply (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2).injective
  apply (gVEquiv k Q).injective; apply EnvelopeIdemCarrier.ext; ext v
  rw [DGBimoduleCat.shiftEquiv_smul_left, idemCellZeroEquiv_smul_left,
    EnvelopeIdemCarrier.val_smul_left]
  have hktTwo : InternalGrading.koszulTwistAlgEquiv (derivedPreprojectiveGrading k Q) 2 r = r := by
    rw [← DirectSum.sum_support_decompose (derivedPreprojectiveGrading k Q) r]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [InternalGrading.koszulTwistAlgEquiv_apply_of_mem
      (𝒜 := derivedPreprojectiveGrading k Q) 2 (SetLike.coe_mem _), Int.negOnePow_two_mul,
      one_smul]
  change (idemCellZeroEquiv _ (gVIdem k Q) _ _
    (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
      (filProjOneLM k Q (r • x)))).val v =
    (InternalGrading.koszulTwistAlgEquiv (derivedPreprojectiveGrading k Q) 2 r ⊗ₜ[k]
      (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)) *
      (idemCellZeroEquiv _ (gVIdem k Q) _ _
        (DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
          (filProjOneLM k Q x))).val v
  rw [filProjOneLM_apply, filProjOneLM_apply, hktTwo,
    resArrHom_smul_left, DirectSum.smul_apply, SetLike.val_smul, smul_eq_mul, coneL_eq]
  change tauL k Q ((ktOne k Q r ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)) *
    (resArrHom k Q x (gLoopIdx v) : _)) = _
  rw [map_mul, ← op_one, tauL_tmul, ktOne_ktOne, op_one]

private noncomputable def filProjOne :
    derivedPreprojectiveBimoduleRes k Q ⟶ (derivedPreprojectiveFiltrationZero k Q).shift 2 :=
  mkDGBimoduleHom (hM := (derivedPreprojectiveBimoduleRes k Q).isDGBimodule)
    (hN := ((derivedPreprojectiveFiltrationZero k Q).shift 2).isDGBimodule)
    (filProjOneLM k Q) (fun _ _ hx => filProjOneLM_mem k Q hx)
    (fun x => filProjOneLM_diff k Q x) (fun r x => filProjOneLM_smul_left k Q r x)

private lemma filProjOne_apply (x : derivedPreprojectiveBimoduleRes k Q) (v : Q) :
    (gVEquiv k Q (DGBimoduleCat.shiftEquiv _ 2 (filProjOne k Q x))).val v =
      tauL k Q (resArrHom k Q x (gLoopIdx v) : EnvAlg k Q) := by
  rw [filProjOne, mkDGBimoduleHom_apply]; exact filProjOneLM_apply k Q x v

private lemma filInclZero_injective : Function.Injective (filInclZero k Q) := by
  intro x y hxy; let eqZ := filZeroEquiv k Q
  apply eqZ.injective; apply EnvelopeIdemCarrier.ext; ext v
  have hv : (resVertHom k Q (filOneEquiv k Q (filInclZero k Q x)).val : EnvAlg k Q) =
      (resVertHom k Q (filOneEquiv k Q (filInclZero k Q y)).val : EnvAlg k Q) :=
    congrArg (fun z : derivedPreprojectiveFiltrationOne k Q =>
      (resVertHom k Q (filOneEquiv k Q z).val : EnvAlg k Q)) hxy
  rw [filInclZero_vert k Q x, filInclZero_vert k Q y] at hv
  have hmul := congrArg (· * gVIdem k Q v) hv; simp only [Finset.sum_mul] at hmul
  have hsum_id : ∀ z : derivedPreprojectiveFiltrationZero k Q,
      ∑ w : Q, (eqZ z).val w * gVIdem k Q v = (eqZ z).val v := fun z =>
    (Finset.sum_eq_single v (fun w _ hw => by
      have hw' := (eqZ z).mul_idem w; rw [← hw', mul_assoc]
      have h0 : gVIdem k Q w * gVIdem k Q v = 0 := by
        simp [gVIdem, _root_.Algebra.TensorProduct.tmul_mul_tmul,
          vertexIdempotent_mul_vertexIdempotent_of_ne (Q := GinzburgQuiver Q) hw]
      rw [h0, mul_zero]) (fun h => absurd (Finset.mem_univ v) h)).trans ((eqZ z).mul_idem v)
  rwa [hsum_id x, hsum_id y] at hmul

private lemma filProjZero_surjective : Function.Surjective (filProjZero k Q) := by
  classical
  intro y
  let sh₀ := DGBimoduleCat.shiftEquiv (gDblCell k Q) 1
  let eq₀ := gDblEquiv k Q; let y' := eq₀ (sh₀ y)
  let arr : arrowTensorBimodule k (GinzburgQuiver Q) :=
    ∑ a : Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i), DirectSum.lof (EnvAlg k Q) _ _ (gDblIdx a)
      ⟨y'.val a, (mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) (gDblIdx a))).mpr <| by
          rw [arrowTensorIdempotent_def]; exact y'.mul_idem a⟩
  have harr_loop : ∀ v : Q, resArrHom k Q ((resEquiv k Q).symm ⟨arr, 0⟩) (gLoopIdx v) = 0 :=
    fun v => by
      rw [resArrHom_symm]; simp only [arr, DirectSum.sum_apply]
      exact Finset.sum_eq_zero fun a _ => by
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (double_ne_loop a v).symm]
  refine ⟨(filOneEquiv k Q).symm ⟨(resEquiv k Q).symm ⟨arr, 0⟩, harr_loop⟩, ?_⟩
  apply sh₀.injective; apply eq₀.injective; apply EnvelopeIdemCarrier.ext; ext a
  rw [filProjZero_apply k Q, LinearEquiv.apply_symm_apply, resArrHom_symm]
  change (arr (gDblIdx a) : EnvAlg k Q) = y'.val a
  simp only [arr, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single a (fun b _ hba => by
    have hne : gDblIdx b ≠ gDblIdx a := by
      intro h; apply hba; rcases b with ⟨bi, bj, bc⟩; rcases a with ⟨ai, aj, ac⟩
      obtain ⟨rfl, h1⟩ := Sigma.ext_iff.mp h; obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp (eq_of_heq h1)
      have h3 := GinzburgHom.double.inj (eq_of_heq h2); subst h3; rfl
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm, ZeroMemClass.coe_zero])
    (fun h => absurd (Finset.mem_univ a) h)]; simp

private lemma filInclZero_range_eq_ker :
    LinearMap.range (filInclZero k Q).val.toLinearMap =
      LinearMap.ker (filProjZero k Q).val.toLinearMap := by
  let eqD := gDblEquiv k Q; let shD := DGBimoduleCat.shiftEquiv (gDblCell k Q) 1
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, dgHom_apply]; constructor
  · rintro ⟨z, rfl⟩
    apply shD.injective; apply eqD.injective; apply EnvelopeIdemCarrier.ext; ext a
    change (eqD (shD (filProjZero k Q (filInclZero k Q z)))).val a = (eqD (shD 0)).val a
    rw [filProjZero_apply, filInclZero_arr, DirectSum.zero_apply, ZeroMemClass.coe_zero,
      map_zero, map_zero, EnvelopeIdemCarrier.val_zero]
  · intro hx
    have hx_arr : resArrHom k Q (filOneEquiv k Q x).val = 0 := by
      ext ⟨i, j, hom⟩ : 1
      cases hom with
      | double a =>
        have h0 := congrArg (fun y => (eqD (shD y)).val ⟨i, j, a⟩) hx
        change (eqD (shD (filProjZero k Q x))).val ⟨i, j, a⟩ = (eqD (shD 0)).val ⟨i, j, a⟩ at h0
        rw [filProjZero_apply, map_zero, map_zero, EnvelopeIdemCarrier.val_zero] at h0
        exact Subtype.ext h0
      | loop => exact (filOneEquiv k Q x).loop_eq_zero i
    let eq₀ := filZeroEquiv k Q
    refine ⟨eq₀.symm ⟨fun v => (resVertHom k Q (filOneEquiv k Q x).val : _) * gVIdem k Q v,
      fun v => by rw [mul_assoc, (gVIdem_isIdem k Q v).eq]⟩, ?_⟩
    apply (filOneEquiv k Q).injective; apply FiltrationOneCarrier.ext; apply res_ext
    · rw [filInclZero_arr, hx_arr]
    · rw [filInclZero_vert]; simp only [eq₀, LinearEquiv.apply_symm_apply, ← Finset.mul_sum, gVIdem]
      have hsum : (∑ i : Q, vertexIdempotent (Q := GinzburgQuiver Q) k (i : GinzburgQuiver Q) ⊗ₜ[k]
          op (vertexIdempotent (Q := GinzburgQuiver Q) k (i : GinzburgQuiver Q))) =
          vertexTensorIdempotent k (GinzburgQuiver Q) := by
        rw [vertexTensorIdempotent_def]
        exact Finset.sum_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _)
          (@Finset.mem_univ _ (instFintypeGinzburgQuiver Q) _)) fun _ _ => rfl
      rw [hsum]; exact mem_vertexTensorBimodule_iff.mp (resVertHom k Q (filOneEquiv k Q x).val).2

private lemma filProjOne_surjective : Function.Surjective (filProjOne k Q) := by
  classical
  intro y; let sh₁ := DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
  let eq₁ := gVEquiv k Q; let y' := eq₁ (sh₁ y)
  let arr : arrowTensorBimodule k (GinzburgQuiver Q) :=
    ∑ v : Q, DirectSum.lof (EnvAlg k Q) _ _ (gLoopIdx v)
      ⟨tauL k Q (y'.val v), (mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx v))).mpr <| by
        have htau : tauL k Q (gVIdem k Q v) =
            arrowTensorIdempotent k (GinzburgQuiver Q) (gLoopIdx v) := by
          have h := congrArg (tauL k Q) (tauL_arrowIdem_loop k Q v)
          rw [tauL_tauL] at h; exact h.symm
        rw [← htau, ← map_mul, y'.mul_idem v]⟩
  refine ⟨(resEquiv k Q).symm ⟨arr, 0⟩, ?_⟩
  apply sh₁.injective; apply eq₁.injective; apply EnvelopeIdemCarrier.ext; ext v
  rw [filProjOne_apply k Q, resArrHom_symm]
  change tauL k Q (arr (gLoopIdx v) : EnvAlg k Q) = y'.val v
  simp only [arr, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single v (fun w _ hw => by
    have hne : gLoopIdx w ≠ gLoopIdx v := fun h => hw (loopIdx_inj h)
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm, ZeroMemClass.coe_zero])
    (fun h => absurd (Finset.mem_univ v) h)]; simp [tauL_tauL]

private lemma filInclOne_range_eq_ker :
    LinearMap.range (filInclOne k Q).val.toLinearMap =
      LinearMap.ker (filProjOne k Q).val.toLinearMap := by
  let sh₁ := DGBimoduleCat.shiftEquiv (derivedPreprojectiveFiltrationZero k Q) 2
  let eq₁ := gVEquiv k Q
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, dgHom_apply]; constructor
  · rintro ⟨z, rfl⟩
    apply sh₁.injective; apply eq₁.injective; apply EnvelopeIdemCarrier.ext; ext v
    change (eq₁ (sh₁ (filProjOne k Q (filInclOne k Q z)))).val v = (eq₁ (sh₁ 0)).val v
    rw [filProjOne_apply k Q]
    change tauL k Q (resArrHom k Q (filOneEquiv k Q z).val (gLoopIdx v) : _) = _
    rw [(filOneEquiv k Q z).loop_eq_zero v, ZeroMemClass.coe_zero, map_zero, map_zero, map_zero,
      EnvelopeIdemCarrier.val_zero]
  · intro hx
    have hx_loop : ∀ v : Q, resArrHom k Q x (gLoopIdx v) = 0 := fun v => by
      have h0 := congrArg (fun y => (eq₁ (sh₁ y)).val v) hx
      change (eq₁ (sh₁ (filProjOne k Q x))).val v = (eq₁ (sh₁ 0)).val v at h0
      rw [filProjOne_apply k Q, map_zero, map_zero, EnvelopeIdemCarrier.val_zero] at h0
      have h1 := congrArg (tauL k Q) h0; rw [tauL_tauL, map_zero] at h1; exact Subtype.ext h1
    exact ⟨(filOneEquiv k Q).symm ⟨x, hx_loop⟩, rfl⟩

/-- **3-Step Envelope-Cell Filtration of `P(Q)`.** Exact 3-step DG bimodule filtration
`derivedPreprojectiveFiltrationZero k Q ↪ derivedPreprojectiveFiltrationOne k Q ↪
derivedPreprojectiveBimoduleRes k Q` with finite projective envelope cell initial stage and
quotients `(derivedPreprojectiveDoubledArrowCell k Q).shift 1` and
`(derivedPreprojectiveFiltrationZero k Q).shift 2`. -/
theorem derivedPreprojectiveBimoduleRes_cellFiltration :
    ∃ (ι₀ : derivedPreprojectiveFiltrationZero k Q ⟶ derivedPreprojectiveFiltrationOne k Q)
      (π₀ : derivedPreprojectiveFiltrationOne k Q ⟶
        (derivedPreprojectiveDoubledArrowCell k Q).shift 1)
      (ι₁ : derivedPreprojectiveFiltrationOne k Q ⟶ derivedPreprojectiveBimoduleRes k Q)
      (π₁ : derivedPreprojectiveBimoduleRes k Q ⟶
        (derivedPreprojectiveFiltrationZero k Q).shift 2),
      DGRightModuleCat.IsQuasiIso (DGBimoduleCat.forgetToRightModuleCat.map
        (derivedPreprojectiveBimoduleResAugmentation k Q)) ∧
      IsFiniteProjectiveEnvelopeCell.{w, max u v w} (derivedPreprojectiveDGA k Q)
        (derivedPreprojectiveFiltrationZero k Q) ∧
      IsFiniteProjectiveEnvelopeCell.{w, max u v w} (derivedPreprojectiveDGA k Q)
        ((derivedPreprojectiveDoubledArrowCell k Q).shift 1) ∧
      IsFiniteProjectiveEnvelopeCell.{w, max u v w} (derivedPreprojectiveDGA k Q)
        ((derivedPreprojectiveFiltrationZero k Q).shift 2) ∧
      (Function.Injective ι₀ ∧ Function.Surjective π₀ ∧
        LinearMap.range ι₀.val.toLinearMap = LinearMap.ker π₀.val.toLinearMap) ∧
      (Function.Injective ι₁ ∧ Function.Surjective π₁ ∧
        LinearMap.range ι₁.val.toLinearMap = LinearMap.ker π₁.val.toLinearMap) :=
  ⟨filInclZero k Q, filProjZero k Q, filInclOne k Q, filProjOne k Q,
    derivedPreprojectiveBimoduleRes_quasiIso k Q,
    isFiniteProjectiveEnvelopeCell_of_iso (DGBimoduleCat.shiftZeroIso _).symm
      (idemCellZero_shift_isFiniteProjectiveEnvelopeCell.{w, max u v w, u} _ (gVIdem k Q)
        (gVIdem_isIdem k Q) (gVIdem_mem_piece0 k Q) (gVIdem_diff0 k Q) 0),
    idemCellZero_shift_isFiniteProjectiveEnvelopeCell.{w, max u v w, max u v} _ (gDblIdem k Q)
      (gDblIdem_isIdem k Q) (gDblIdem_mem_piece0 k Q) (gDblIdem_diff0 k Q) 1,
    idemCellZero_shift_isFiniteProjectiveEnvelopeCell.{w, max u v w, u} _ (gVIdem k Q)
      (gVIdem_isIdem k Q) (gVIdem_mem_piece0 k Q) (gVIdem_diff0 k Q) 2,
    ⟨filInclZero_injective k Q, filProjZero_surjective k Q, filInclZero_range_eq_ker k Q⟩,
    ⟨fun _ _ hxy => (filOneEquiv k Q).injective (FiltrationOneCarrier.ext hxy),
      filProjOne_surjective k Q, filInclOne_range_eq_ker k Q⟩⟩

/-- **Homological Smoothness of `Π₂(Q)`.** For any commutative ring `k` and finite quiver `Q`,
the derived preprojective DG algebra `Π₂(Q)` is homologically smooth. -/
theorem isHomologicallySmooth_derivedPreprojectiveDGA :
    IsHomologicallySmoothDGA (derivedPreprojectiveDGA k Q) := by
  obtain ⟨ι₀, π₀, ι₁, π₁, hqi, hF₀, hQ₀, hQ₁, h0, h1⟩ :=
    derivedPreprojectiveBimoduleRes_cellFiltration k Q
  refine ⟨derivedPreprojectiveBimoduleRes k Q, derivedPreprojectiveBimoduleResAugmentation k Q, 2,
    ![derivedPreprojectiveFiltrationZero k Q, derivedPreprojectiveFiltrationOne k Q,
      derivedPreprojectiveBimoduleRes k Q],
    ![(derivedPreprojectiveDoubledArrowCell k Q).shift 1,
      (derivedPreprojectiveFiltrationZero k Q).shift 2],
    fun | ⟨0, _⟩ => ι₀ | ⟨1, _⟩ => ι₁, fun | ⟨0, _⟩ => π₀ | ⟨1, _⟩ => π₁, hqi, ⟨Iso.refl _⟩,
    hF₀, fun ⟨i, _⟩ => by rcases i with _ | _ | i <;> [exact hQ₀; exact hQ₁; omega],
    fun ⟨i, _⟩ => by rcases i with _ | _ | i <;> [exact h0; exact h1; omega]⟩

end FiltrationDefs
end CellFiltration
end PaperLib.DerivedPreprojective
end
