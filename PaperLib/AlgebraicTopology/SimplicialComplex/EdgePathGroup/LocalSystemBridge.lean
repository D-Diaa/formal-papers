module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization

import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Ring.Opposite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Homotopy.Path
import TauCeti.Algebra.Homology.DG.Module.Right.Category
import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.LocalCoefficient
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.Topology.PathSpace.Moore.Comparison.FundamentalGroup

import all PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Basic
import all PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization

/-!
# Classical Local Systems, Edge-Path Monodromy, and Degree-Zero DG Local System Bridge

This module bridges classical local coefficient systems (`TauCeti.LocalCoefficientSystem`),
their degree-zero DG local systems and Moore loop chain actions (`TauCeti.classicalAction`,
`TauCeti.classicalGroupAlgebraAction`, `TauCeti.classicalDGLocalSystem`,
`TauCeti.classicalDGLocalSystemFunctor`), and the combinatorial edge-path groupoid/group of an
abstract simplicial complex (`AbstractSimplicialComplex.EdgePath`,
`AbstractSimplicialComplex.EdgePathClass`, `AbstractSimplicialComplex.EdgePathGroup`,
`AbstractSimplicialComplex.edgePathGroupMulEquivFundamentalGroup`), all under standard Lean
axioms.

## Main declarations

* **Edge-path parallel transport**:
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathTransport`,
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathClassTransport`,
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePath_append_assoc_transport`, and
  naturality along morphisms of local coefficient systems.
* **Combinatorial monodromy representation and basepoint change**:
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathMonodromyRep`,
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathBasepointChangeEquiv`, and
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathMonodromyMap`.
* **Triangle homotopy invariance and trivial triangle monodromy**:
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathTransport_triangle`,
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.triangleBoundaryEdgePath`, and
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.triangleEdgePath_trivialMonodromy`.
* **Group-algebra action and chain-algebra bridge**:
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.edgePathGroupAlgebraAction`,
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.loopChainToEdgePathGroupAlgebra`,
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.classicalAction_op_eq_edgePathGroupAlgebraAction`,
  and
`PaperLib.AlgebraicTopology.EdgePathLocalSystem.classicalAction_lof_ofCube_eq_edgePathMonodromyRep`.
* **Degree-zero DG local system functoriality and faithfulness**:
  `PaperLib.AlgebraicTopology.EdgePathLocalSystem.classicalDGLocalSystem_functor_comp_simp`, and
  the edge-path-connected faithfulness theorem
  `classicalDGLocalSystem_functor_map_injective_of_edgePathConnected`.
* **Concrete non-vacuity witnesses on the standard 2-simplex**:
  private witnesses `simplexTwo_constantLocalSystem_witness` and
  `simplexTwo_functor_faithful_witness`.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe u v w

namespace PaperLib.AlgebraicTopology.EdgePathLocalSystem

/-! ### 1. Edge-path realization identities and parallel transport -/

section EdgePathTransport

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-- Explicit conjugation formula for `AbstractSimplicialComplex.edgePathGroupBasepointMulEquiv`. -/
theorem edgePathGroupBasepointMulEquiv_apply {v₀ v₁ : ι} (γ : K.EdgePathClass v₀ v₁)
    (x : K.EdgePathGroup v₀) :
    K.edgePathGroupBasepointMulEquiv γ x = γ.inv.comp (x.comp γ) := by
  rfl

/-- Explicit inverse conjugation formula for
`AbstractSimplicialComplex.edgePathGroupBasepointMulEquiv`. -/
theorem edgePathGroupBasepointMulEquiv_symm_apply {v₀ v₁ : ι} (γ : K.EdgePathClass v₀ v₁)
    (y : K.EdgePathGroup v₁) :
    (K.edgePathGroupBasepointMulEquiv γ).symm y = γ.comp (y.comp γ.inv) := by
  rfl

/-- Left inverse of combinatorial realization on `EdgePathClass`. -/
theorem homotopicQuotientToEdgePathClass_edgePathClassToHomotopicQuotient {a b : ι}
    (x : K.EdgePathClass a b) :
    K.homotopicQuotientToEdgePathClass (K.edgePathClassToHomotopicQuotient x) = x := by
  exact (K.edgePathClassEquivHomotopicQuotient a b).left_inv x

/-- Right inverse of combinatorial realization on `Path.Homotopic.Quotient`. -/
theorem edgePathClassToHomotopicQuotient_homotopicQuotientToEdgePathClass {a b : ι}
    (p : Path.Homotopic.Quotient (K.vertex a) (K.vertex b)) :
    K.edgePathClassToHomotopicQuotient (K.homotopicQuotientToEdgePathClass p) = p := by
  exact (K.edgePathClassEquivHomotopicQuotient a b).right_inv p

/-- Realization of a single-edge path as a path-homotopy class in `Realization K`. -/
theorem edgePathToHomotopicQuotient_single {a b : ι} (h : K.IsEdge a b) :
    K.edgePathToHomotopicQuotient (AbstractSimplicialComplex.EdgePath.single h) =
      Path.Homotopic.Quotient.mk (AbstractSimplicialComplex.edgeSegmentPath h) := by
  simp [AbstractSimplicialComplex.EdgePath.single_def]

/-- Realization of a concatenated edge path is the path-homotopy concatenation of the
realizations. -/
theorem edgePathToHomotopicQuotient_append {a b c : ι}
    (p : K.EdgePath a b) (q : K.EdgePath b c) :
    K.edgePathToHomotopicQuotient (p.append q) =
      (K.edgePathToHomotopicQuotient p).trans (K.edgePathToHomotopicQuotient q) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Path.Homotopic.Quotient.trans_assoc]

/-- Realization of a reversed edge path is the reversed path-homotopy class. -/
theorem edgePathToHomotopicQuotient_reverse {a b : ι} (p : K.EdgePath a b) :
    K.edgePathToHomotopicQuotient p.reverse = (K.edgePathToHomotopicQuotient p).symm := by
  have hcomp :
      (K.edgePathToHomotopicQuotient p).trans (K.edgePathToHomotopicQuotient p.reverse) =
        Path.Homotopic.Quotient.refl (K.vertex a) := by
    calc
      (K.edgePathToHomotopicQuotient p).trans (K.edgePathToHomotopicQuotient p.reverse)
          = K.edgePathClassToHomotopicQuotient
              ((AbstractSimplicialComplex.EdgePathClass.mk p).comp
                (AbstractSimplicialComplex.EdgePathClass.mk p.reverse)) := by
            rw [K.edgePathClassToHomotopicQuotient_comp,
              K.edgePathClassToHomotopicQuotient_mk, K.edgePathClassToHomotopicQuotient_mk]
      _ = K.edgePathClassToHomotopicQuotient (AbstractSimplicialComplex.EdgePathClass.id a) := by
            rw [← AbstractSimplicialComplex.EdgePathClass.inv_mk p,
              AbstractSimplicialComplex.EdgePathClass.comp_inv]
      _ = Path.Homotopic.Quotient.refl (K.vertex a) :=
            K.edgePathClassToHomotopicQuotient_id a
  calc
    K.edgePathToHomotopicQuotient p.reverse
        = (Path.Homotopic.Quotient.refl (K.vertex b)).trans
            (K.edgePathToHomotopicQuotient p.reverse) := by simp
    _ = ((K.edgePathToHomotopicQuotient p).symm.trans (K.edgePathToHomotopicQuotient p)).trans
            (K.edgePathToHomotopicQuotient p.reverse) := by
          rw [Path.Homotopic.Quotient.symm_trans]
    _ = (K.edgePathToHomotopicQuotient p).symm.trans
            ((K.edgePathToHomotopicQuotient p).trans (K.edgePathToHomotopicQuotient p.reverse)) :=
          Path.Homotopic.Quotient.trans_assoc _ _ _
    _ = (K.edgePathToHomotopicQuotient p).symm := by rw [hcomp]; simp

/-- Combinatorially homotopic edge paths induce equal path-homotopy classes in `Realization K`. -/
theorem edgePathToHomotopicQuotient_of_homotopic {a b : ι} {p q : K.EdgePath a b}
    (h : K.EdgePathHomotopic p q) :
    K.edgePathToHomotopicQuotient p = K.edgePathToHomotopicQuotient q := by
  rw [← K.edgePathClassToHomotopicQuotient_mk p, ← K.edgePathClassToHomotopicQuotient_mk q,
    AbstractSimplicialComplex.EdgePathClass.sound h]

/-- Inversion of combinatorial edge-path classes corresponds to path reversal in `Realization K`. -/
theorem edgePathClassToHomotopicQuotient_inv {a b : ι} (x : K.EdgePathClass a b) :
    K.edgePathClassToHomotopicQuotient x.inv = (K.edgePathClassToHomotopicQuotient x).symm := by
  induction x using AbstractSimplicialComplex.EdgePathClass.ind with
  | hmk p =>
    rw [AbstractSimplicialComplex.EdgePathClass.inv_mk,
      K.edgePathClassToHomotopicQuotient_mk, K.edgePathClassToHomotopicQuotient_mk,
      edgePathToHomotopicQuotient_reverse]

/-- Realization of two sides of a combinatorial triangle agrees with the third edge. -/
theorem edgePathToHomotopicQuotient_triangle {a b c : ι}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c)
    (ht : K.IsTriangle a b c) :
    K.edgePathToHomotopicQuotient
        ((AbstractSimplicialComplex.EdgePath.single hab).append
          (AbstractSimplicialComplex.EdgePath.single hbc)) =
      K.edgePathToHomotopicQuotient (AbstractSimplicialComplex.EdgePath.single hac) :=
  edgePathToHomotopicQuotient_of_homotopic
    (AbstractSimplicialComplex.EdgePathHomotopic.single_append_single hab hbc hac ht)

variable {R : Type v} [Ring R]

/-- Parallel transport along a combinatorial edge path `p : K.EdgePath a b` for a classical local
coefficient system `L` on `Realization K`. -/
def edgePathTransport
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (p : K.EdgePath a b) :
    L.obj (FundamentalGroupoid.mk (K.vertex a)) ≃ₗ[R]
      L.obj (FundamentalGroupoid.mk (K.vertex b)) :=
  TauCeti.LocalCoefficientSystem.transport L (K.edgePathToHomotopicQuotient p)

/-- Unapplied definitional formula for `edgePathTransport`. -/
theorem edgePathTransport_def
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (p : K.EdgePath a b) :
    edgePathTransport L p =
      TauCeti.LocalCoefficientSystem.transport L (K.edgePathToHomotopicQuotient p) := by
  unfold edgePathTransport
  rfl

/-- Parallel transport along an edge path acts by the functorial image of its path-homotopy
class. -/
@[simp]
theorem edgePathTransport_apply
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (p : K.EdgePath a b) (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    edgePathTransport L p m = L.map (K.edgePathToHomotopicQuotient p) m := by
  rw [edgePathTransport_def, TauCeti.LocalCoefficientSystem.transport_apply]

/-- Parallel transport along the empty edge path is the identity equivalence. -/
@[simp]
theorem edgePathTransport_nil
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (a : ι) :
    edgePathTransport L (.nil : K.EdgePath a a) = LinearEquiv.refl R _ := by
  rw [edgePathTransport_def, K.edgePathToHomotopicQuotient_nil,
    TauCeti.LocalCoefficientSystem.transport_refl]

/-- Parallel transport along a `cons` edge path factors as single-edge transport followed by tail
transport. -/
@[simp]
theorem edgePathTransport_cons
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (h : K.IsEdge a b) (p : K.EdgePath b c) :
    edgePathTransport L (.cons h p) =
      (TauCeti.LocalCoefficientSystem.transport L
        (Path.Homotopic.Quotient.mk (AbstractSimplicialComplex.edgeSegmentPath h))).trans
          (edgePathTransport L p) := by
  rw [edgePathTransport_def, K.edgePathToHomotopicQuotient_cons,
    TauCeti.LocalCoefficientSystem.transport_trans, edgePathTransport_def]

/-- Parallel transport along a single edge equals topological transport along its straight-line
edge segment. -/
theorem edgePathTransport_single
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (h : K.IsEdge a b) :
    edgePathTransport L (AbstractSimplicialComplex.EdgePath.single h) =
      TauCeti.LocalCoefficientSystem.transport L
        (Path.Homotopic.Quotient.mk (AbstractSimplicialComplex.edgeSegmentPath h)) := by
  rw [edgePathTransport_def, edgePathToHomotopicQuotient_single]

/-- Parallel transport along a concatenated edge path is the composition of transports. -/
@[simp]
theorem edgePathTransport_append
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) :
    edgePathTransport L (p.append q) = (edgePathTransport L p).trans (edgePathTransport L q) := by
  rw [edgePathTransport_def, edgePathToHomotopicQuotient_append,
    TauCeti.LocalCoefficientSystem.transport_trans, edgePathTransport_def,
    edgePathTransport_def]

/-- Associativity of edge-path parallel transport along triple path concatenations. -/
theorem edgePath_append_assoc_transport
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c d : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) (r : K.EdgePath c d) :
    edgePathTransport L ((p.append q).append r) =
      edgePathTransport L (p.append (q.append r)) := by
  rw [AbstractSimplicialComplex.EdgePath.append_assoc]

/-- Factored associativity of edge-path parallel transport along triple path concatenations. -/
theorem edgePathTransport_append_assoc_factored
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c d : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) (r : K.EdgePath c d) :
    ((edgePathTransport L p).trans (edgePathTransport L q)).trans (edgePathTransport L r) =
      (edgePathTransport L p).trans ((edgePathTransport L q).trans (edgePathTransport L r)) := by
  rw [← edgePathTransport_append, ← edgePathTransport_append,
    ← edgePathTransport_append, ← edgePathTransport_append,
    edgePath_append_assoc_transport]

/-- Parallel transport along a reversed edge path is the inverse linear equivalence. -/
@[simp]
theorem edgePathTransport_reverse
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (p : K.EdgePath a b) :
    edgePathTransport L p.reverse = (edgePathTransport L p).symm := by
  rw [edgePathTransport_def, edgePathToHomotopicQuotient_reverse,
    TauCeti.LocalCoefficientSystem.transport_symm, edgePathTransport_def]

/-- Combinatorially homotopic edge paths induce identical parallel transport maps. -/
theorem edgePathTransport_of_homotopic
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} {p q : K.EdgePath a b} (h : K.EdgePathHomotopic p q) :
    edgePathTransport L p = edgePathTransport L q := by
  rw [edgePathTransport_def, edgePathTransport_def, edgePathToHomotopicQuotient_of_homotopic h]

/-- Morphisms of local coefficient systems commute with edge-path parallel transport. -/
theorem edgePathTransport_naturality
    {L L' : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') {a b : ι} (p : K.EdgePath a b)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    (φ.app (FundamentalGroupoid.mk (K.vertex b))).hom (edgePathTransport L p m) =
      edgePathTransport L' p ((φ.app (FundamentalGroupoid.mk (K.vertex a))).hom m) :=
  TauCeti.LocalCoefficientSystem.transport_naturality φ (K.edgePathToHomotopicQuotient p) m

/-- Linear-map form of naturality for edge-path parallel transport. -/
theorem edgePathTransport_naturality_comp
    {L L' : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') {a b : ι} (p : K.EdgePath a b) :
    (φ.app (FundamentalGroupoid.mk (K.vertex b))).hom.comp
        (edgePathTransport L p).toLinearMap =
      (edgePathTransport L' p).toLinearMap.comp
        (φ.app (FundamentalGroupoid.mk (K.vertex a))).hom := by
  ext m
  exact edgePathTransport_naturality φ p m

/-- Edge-path parallel transport in a constant local coefficient system is the identity. -/
@[simp]
theorem constantFunctor_edgePathTransport (M : ModuleCat.{w} R)
    {a b : ι} (p : K.EdgePath a b) :
    edgePathTransport
        ((TauCeti.LocalCoefficientSystem.constantFunctor (R := R)
          (TopCat.of K.Realization)).obj M) p =
      LinearEquiv.refl R M := by
  ext m
  rw [edgePathTransport_apply, TauCeti.LocalCoefficientSystem.constantFunctor_obj_map]
  rfl

/-- Parallel transport along a combinatorial homotopy class `x : K.EdgePathClass a b`. -/
def edgePathClassTransport
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (x : K.EdgePathClass a b) :
    L.obj (FundamentalGroupoid.mk (K.vertex a)) ≃ₗ[R]
      L.obj (FundamentalGroupoid.mk (K.vertex b)) :=
  TauCeti.LocalCoefficientSystem.transport L (K.edgePathClassToHomotopicQuotient x)

/-- Unapplied definitional formula for `edgePathClassTransport`. -/
theorem edgePathClassTransport_def
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (x : K.EdgePathClass a b) :
    edgePathClassTransport L x =
      TauCeti.LocalCoefficientSystem.transport L (K.edgePathClassToHomotopicQuotient x) := by
  unfold edgePathClassTransport
  rfl

/-- Parallel transport along an edge-path class acts by the functorial image of its homotopy
class. -/
@[simp]
theorem edgePathClassTransport_apply
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (x : K.EdgePathClass a b)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    edgePathClassTransport L x m = L.map (K.edgePathClassToHomotopicQuotient x) m := by
  rw [edgePathClassTransport_def, TauCeti.LocalCoefficientSystem.transport_apply]

/-- Parallel transport along the class of an edge path equals transport along the edge path. -/
@[simp]
theorem edgePathClassTransport_mk
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (p : K.EdgePath a b) :
    edgePathClassTransport L (AbstractSimplicialComplex.EdgePathClass.mk p) =
      edgePathTransport L p := by
  rw [edgePathClassTransport_def, K.edgePathClassToHomotopicQuotient_mk, edgePathTransport_def]

/-- Parallel transport along the identity edge-path class is the identity equivalence. -/
@[simp]
theorem edgePathClassTransport_id
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (a : ι) :
    edgePathClassTransport L (AbstractSimplicialComplex.EdgePathClass.id a) =
      LinearEquiv.refl R _ := by
  rw [edgePathClassTransport_def, K.edgePathClassToHomotopicQuotient_id,
    TauCeti.LocalCoefficientSystem.transport_refl]

/-- Parallel transport along a single edge class equals transport along the single-step path. -/
theorem edgePathClassTransport_ofEdge
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (h : K.IsEdge a b) :
    edgePathClassTransport L (AbstractSimplicialComplex.EdgePathClass.ofEdge h) =
      edgePathTransport L (AbstractSimplicialComplex.EdgePath.single h) := by
  rw [AbstractSimplicialComplex.EdgePathClass.ofEdge_def, edgePathClassTransport_mk]

/-- Parallel transport along a composition of edge-path classes is the composite transport. -/
@[simp]
theorem edgePathClassTransport_comp
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (x : K.EdgePathClass a b) (y : K.EdgePathClass b c) :
    edgePathClassTransport L (x.comp y) =
      (edgePathClassTransport L x).trans (edgePathClassTransport L y) := by
  rw [edgePathClassTransport_def, K.edgePathClassToHomotopicQuotient_comp,
    TauCeti.LocalCoefficientSystem.transport_trans, edgePathClassTransport_def,
    edgePathClassTransport_def]

/-- Associativity of parallel transport along triple compositions of edge-path classes. -/
theorem edgePathClassTransport_comp_assoc
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c d : ι} (x : K.EdgePathClass a b) (y : K.EdgePathClass b c)
    (z : K.EdgePathClass c d) :
    edgePathClassTransport L ((x.comp y).comp z) =
      edgePathClassTransport L (x.comp (y.comp z)) := by
  rw [AbstractSimplicialComplex.EdgePathClass.comp_assoc]

/-- Parallel transport along the inverse of an edge-path class is the inverse equivalence. -/
@[simp]
theorem edgePathClassTransport_inv
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (x : K.EdgePathClass a b) :
    edgePathClassTransport L x.inv = (edgePathClassTransport L x).symm := by
  rw [edgePathClassTransport_def, edgePathClassToHomotopicQuotient_inv,
    TauCeti.LocalCoefficientSystem.transport_symm, edgePathClassTransport_def]

/-- Morphisms of local coefficient systems commute with edge-path class transport. -/
theorem edgePathClassTransport_naturality
    {L L' : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') {a b : ι} (x : K.EdgePathClass a b)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    (φ.app (FundamentalGroupoid.mk (K.vertex b))).hom (edgePathClassTransport L x m) =
      edgePathClassTransport L' x ((φ.app (FundamentalGroupoid.mk (K.vertex a))).hom m) :=
  TauCeti.LocalCoefficientSystem.transport_naturality φ
    (K.edgePathClassToHomotopicQuotient x) m

/-- Parallel transport along an edge-path class in a constant local coefficient system is the
identity. -/
@[simp]
theorem constantFunctor_edgePathClassTransport (M : ModuleCat.{w} R)
    {a b : ι} (x : K.EdgePathClass a b) :
    edgePathClassTransport
        ((TauCeti.LocalCoefficientSystem.constantFunctor (R := R)
          (TopCat.of K.Realization)).obj M) x =
      LinearEquiv.refl R M := by
  ext m
  rw [edgePathClassTransport_apply, TauCeti.LocalCoefficientSystem.constantFunctor_obj_map]
  rfl

end EdgePathTransport

/-! ### 2. Combinatorial edge-path monodromy representation and basepoint change -/

section EdgePathMonodromy

variable {ι : Type u} {K : AbstractSimplicialComplex ι}
variable {R : Type v} [Ring R]

/-- The combinatorial edge-path monodromy representation at base vertex `v₀`, obtained by
restricting `TauCeti.LocalCoefficientSystem.monodromyRepresentation` along Spanier's isomorphism
`K.edgePathGroupMulEquivFundamentalGroup v₀`. -/
def edgePathMonodromyRep
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι) :
    Representation R (K.EdgePathGroup v₀)
      (L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :=
  (TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex v₀)).comp
    (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom

/-- Unapplied definitional formula for `edgePathMonodromyRep`. -/
theorem edgePathMonodromyRep_def
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι) :
    edgePathMonodromyRep L v₀ =
      (TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex v₀)).comp
        (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom := by
  unfold edgePathMonodromyRep
  rfl

/-- Evaluation of `edgePathMonodromyRep` on an arbitrary class `x : K.EdgePathGroup v₀`. -/
theorem edgePathMonodromyRep_apply
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (x : K.EdgePathGroup v₀) (m : L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :
    edgePathMonodromyRep L v₀ x m = edgePathClassTransport L x.inv m := by
  rw [edgePathMonodromyRep_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    K.edgePathGroupMulEquivFundamentalGroup_apply,
    TauCeti.LocalCoefficientSystem.monodromyRepresentation_apply, edgePathClassTransport_apply]

/-- Linear-equivalence formula for `edgePathMonodromyRep`: an edge-path class `x` acts by
parallel transport along `x.inv`, matching the orientation of
`edgePathGroupMulEquivFundamentalGroup`. -/
theorem edgePathMonodromyRep_eq_edgePathClassTransport_inv
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (x : K.EdgePathGroup v₀) :
    edgePathMonodromyRep L v₀ x = (edgePathClassTransport L x.inv).toLinearMap := by
  ext m
  exact edgePathMonodromyRep_apply L v₀ x m

/-- A closed edge path `p : K.EdgePath v₀ v₀` acts in `edgePathMonodromyRep` by parallel
transport along its reverse `p.reverse`. -/
theorem edgePathMonodromyRep_mk_linearMap
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (p : K.EdgePath v₀ v₀) :
    edgePathMonodromyRep L v₀ (AbstractSimplicialComplex.EdgePathGroup.mk p) =
      (edgePathTransport L p.reverse).toLinearMap := by
  ext m
  rw [edgePathMonodromyRep_apply, AbstractSimplicialComplex.EdgePathGroup.mk_def,
    AbstractSimplicialComplex.EdgePathClass.inv_mk, edgePathClassTransport_mk,
    LinearEquiv.coe_coe]

/-- Evaluation of `edgePathMonodromyRep` on a closed edge path `EdgePathGroup.mk p`. -/
@[simp]
theorem edgePathMonodromyRep_mk
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (p : K.EdgePath v₀ v₀) (m : L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :
    edgePathMonodromyRep L v₀ (AbstractSimplicialComplex.EdgePathGroup.mk p) m =
      edgePathTransport L p.reverse m := by
  rw [edgePathMonodromyRep_mk_linearMap, LinearEquiv.coe_coe]

/-- The inverse class `(EdgePathGroup.mk p)⁻¹` acts in `edgePathMonodromyRep` by forward parallel
transport along `p`. -/
@[simp]
theorem edgePathMonodromyRep_mk_inv
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (p : K.EdgePath v₀ v₀) :
    edgePathMonodromyRep L v₀ (AbstractSimplicialComplex.EdgePathGroup.mk p)⁻¹ =
      (edgePathTransport L p).toLinearMap := by
  ext m
  rw [← AbstractSimplicialComplex.EdgePathGroup.mk_reverse, edgePathMonodromyRep_mk,
    AbstractSimplicialComplex.EdgePath.reverse_reverse, LinearEquiv.coe_coe]

/-- The inverse of an edge-path class `x⁻¹` acts in `edgePathMonodromyRep` by forward transport
along `x`. -/
theorem edgePathMonodromyRep_inv
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (x : K.EdgePathGroup v₀) :
    edgePathMonodromyRep L v₀ x⁻¹ = (edgePathClassTransport L x).toLinearMap := by
  ext m
  rw [edgePathMonodromyRep_apply, AbstractSimplicialComplex.EdgePathGroup.inv_def,
    AbstractSimplicialComplex.EdgePathClass.inv_inv, LinearEquiv.coe_coe]

/-- A constant local coefficient system has trivial edge-path monodromy representation. -/
@[simp]
theorem constantFunctor_edgePathMonodromyRep (M : ModuleCat.{w} R) (v₀ : ι) :
    edgePathMonodromyRep
        ((TauCeti.LocalCoefficientSystem.constantFunctor (R := R)
          (TopCat.of K.Realization)).obj M) v₀ =
      Representation.trivial R (K.EdgePathGroup v₀) M := by
  ext x m
  rw [edgePathMonodromyRep_apply, constantFunctor_edgePathClassTransport]
  rfl

/-- Spanier's isomorphism intertwines combinatorial basepoint change along `γ` with topological
basepoint change along any path representative of `γ`. -/
theorem edgePathGroupMulEquivFundamentalGroup_basepoint
    {a b : ι} (γ : K.EdgePathClass a b) (p : Path (K.vertex a) (K.vertex b))
    (hp : Path.Homotopic.Quotient.mk p = K.edgePathClassToHomotopicQuotient γ)
    (x : K.EdgePathGroup a) :
    K.edgePathGroupMulEquivFundamentalGroup b (K.edgePathGroupBasepointMulEquiv γ x) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (K.edgePathGroupMulEquivFundamentalGroup a x) := by
  ext
  rw [K.edgePathGroupMulEquivFundamentalGroup_apply,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    edgePathGroupBasepointMulEquiv_apply,
    AbstractSimplicialComplex.EdgePathClass.inv_comp_distrib,
    AbstractSimplicialComplex.EdgePathClass.inv_comp_distrib,
    AbstractSimplicialComplex.EdgePathClass.inv_inv,
    K.edgePathClassToHomotopicQuotient_comp, K.edgePathClassToHomotopicQuotient_comp,
    edgePathClassToHomotopicQuotient_inv, ← hp]
  simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    K.edgePathGroupMulEquivFundamentalGroup_apply, Path.Homotopic.Quotient.trans_assoc]

/-- Combinatorial basepoint change along `γ : K.EdgePathClass a b` intertwines
`edgePathMonodromyRep L a` and `edgePathMonodromyRep L b` via
`K.edgePathGroupBasepointMulEquiv γ`. -/
def edgePathBasepointChangeEquiv
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (γ : K.EdgePathClass a b) :
    (edgePathMonodromyRep L a).Equiv
      ((edgePathMonodromyRep L b).comp (K.edgePathGroupBasepointMulEquiv γ).toMonoidHom) :=
  Representation.Equiv.mk (edgePathClassTransport L γ) fun x ↦ by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (K.edgePathClassToHomotopicQuotient γ)
    have hb := (TauCeti.LocalCoefficientSystem.basepointChangeEquiv L p).isIntertwining'
      (K.edgePathGroupMulEquivFundamentalGroup a x)
    ext m
    have hbm := congrArg (fun f : _ →ₗ[R] _ ↦ f m) hb
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hbm
    change TauCeti.LocalCoefficientSystem.basepointChangeEquiv L p
        ((TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex a)
          (K.edgePathGroupMulEquivFundamentalGroup a x)) m) =
      (MonoidHom.comp (TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex b))
          (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom
          ((K.edgePathGroupMulEquivFundamentalGroup a) x))
        (TauCeti.LocalCoefficientSystem.basepointChangeEquiv L p m) at hbm
    rw [TauCeti.LocalCoefficientSystem.basepointChangeEquiv_apply,
      TauCeti.LocalCoefficientSystem.basepointChangeEquiv_apply, hp,
      ← edgePathClassTransport_def] at hbm
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    calc
      edgePathClassTransport L γ (edgePathMonodromyRep L a x m)
          = edgePathClassTransport L γ
              (TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex a)
                (K.edgePathGroupMulEquivFundamentalGroup a x) m) := rfl
      _ = TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex b)
              (FundamentalGroup.fundamentalGroupMulEquivOfPath p
                (K.edgePathGroupMulEquivFundamentalGroup a x))
              (edgePathClassTransport L γ m) := hbm
      _ = TauCeti.LocalCoefficientSystem.monodromyRepresentation L (K.vertex b)
              (K.edgePathGroupMulEquivFundamentalGroup b
                (K.edgePathGroupBasepointMulEquiv γ x))
              (edgePathClassTransport L γ m) := by
            rw [← edgePathGroupMulEquivFundamentalGroup_basepoint γ p hp x]
      _ = ((edgePathMonodromyRep L b).comp
            (K.edgePathGroupBasepointMulEquiv γ).toMonoidHom) x
              (edgePathClassTransport L γ m) := rfl

/-- Definitional formula for the underlying linear equivalence of `edgePathBasepointChangeEquiv`. -/
theorem edgePathBasepointChangeEquiv_toLinearEquiv
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (γ : K.EdgePathClass a b) :
    (edgePathBasepointChangeEquiv L γ).toLinearEquiv = edgePathClassTransport L γ := by
  unfold edgePathBasepointChangeEquiv
  rfl

/-- Pointwise evaluation of `edgePathBasepointChangeEquiv` is `edgePathClassTransport`. -/
@[simp]
theorem edgePathBasepointChangeEquiv_apply
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (γ : K.EdgePathClass a b)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    edgePathBasepointChangeEquiv L γ m = edgePathClassTransport L γ m := by
  unfold edgePathBasepointChangeEquiv
  rfl

/-- Pointwise evaluation of the inverse of `edgePathBasepointChangeEquiv`. -/
@[simp]
theorem edgePathBasepointChangeEquiv_symm_apply
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (γ : K.EdgePathClass a b)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex b))) :
    (edgePathBasepointChangeEquiv L γ).symm m = edgePathClassTransport L γ.inv m := by
  change (edgePathBasepointChangeEquiv L γ).toLinearEquiv.symm m = _
  rw [edgePathBasepointChangeEquiv_toLinearEquiv, ← edgePathClassTransport_inv]

/-- Intertwining equation for `edgePathBasepointChangeEquiv` on elements of `K.EdgePathGroup a`. -/
theorem edgePathBasepointChangeEquiv_intertwining
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b : ι} (γ : K.EdgePathClass a b) (x : K.EdgePathGroup a)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    edgePathClassTransport L γ (edgePathMonodromyRep L a x m) =
      edgePathMonodromyRep L b (K.edgePathGroupBasepointMulEquiv γ x)
        (edgePathClassTransport L γ m) := by
  have h := (edgePathBasepointChangeEquiv L γ).isIntertwining' x
  have hm := congrArg (fun f : _ →ₗ[R] _ ↦ f m) h
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hm
  change edgePathBasepointChangeEquiv L γ (edgePathMonodromyRep L a x m) =
    edgePathMonodromyRep L b (K.edgePathGroupBasepointMulEquiv γ x)
      (edgePathBasepointChangeEquiv L γ m) at hm
  rw [edgePathBasepointChangeEquiv_apply, edgePathBasepointChangeEquiv_apply] at hm
  exact hm

/-- A morphism `φ : L ⟶ L'` induces an intertwining map of combinatorial edge-path monodromy
representations at every base vertex `v₀`. -/
def edgePathMonodromyMap
    {L L' : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') (v₀ : ι) :
    (edgePathMonodromyRep L v₀).IntertwiningMap (edgePathMonodromyRep L' v₀) where
  toLinearMap := (φ.app (FundamentalGroupoid.mk (K.vertex v₀))).hom
  isIntertwining' x := by
    ext m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, edgePathMonodromyRep_apply,
      edgePathMonodromyRep_apply]
    exact edgePathClassTransport_naturality φ x.inv m

/-- Pointwise evaluation of `edgePathMonodromyMap`. -/
@[simp]
theorem edgePathMonodromyMap_apply
    {L L' : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') (v₀ : ι) (m : L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :
    edgePathMonodromyMap φ v₀ m = (φ.app (FundamentalGroupoid.mk (K.vertex v₀))).hom m := by
  unfold edgePathMonodromyMap
  rfl

/-- Naturality of the combinatorial edge-path monodromy representation with respect to morphisms
of local coefficient systems. -/
theorem edgePathMonodromyRep_naturality
    {L L' : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') (v₀ : ι) (x : K.EdgePathGroup v₀)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :
    (φ.app (FundamentalGroupoid.mk (K.vertex v₀))).hom (edgePathMonodromyRep L v₀ x m) =
      edgePathMonodromyRep L' v₀ x ((φ.app (FundamentalGroupoid.mk (K.vertex v₀))).hom m) := by
  rw [edgePathMonodromyRep_apply, edgePathMonodromyRep_apply]
  exact edgePathClassTransport_naturality φ x.inv m

end EdgePathMonodromy

/-! ### 3. Combinatorial triangle homotopy invariance and trivial triangle monodromy -/

section TriangleHomotopy

variable {ι : Type u} {K : AbstractSimplicialComplex ι}
variable {R : Type v} [Ring R]

/-- Combinatorial triangle homotopy invariance: parallel transport along two consecutive edges of
a `2`-simplex agrees with parallel transport along the third edge. -/
theorem edgePathTransport_triangle
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (ht : K.IsTriangle a b c)
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c) :
    edgePathTransport L
        ((AbstractSimplicialComplex.EdgePath.single hab).append
          (AbstractSimplicialComplex.EdgePath.single hbc)) =
      edgePathTransport L (AbstractSimplicialComplex.EdgePath.single hac) :=
  edgePathTransport_of_homotopic L
    (AbstractSimplicialComplex.EdgePathHomotopic.single_append_single hab hbc hac ht)

/-- Factored triangle homotopy invariance: composing single-edge transports along two sides of a
triangle equals single-edge transport along the third side. -/
theorem edgePathTransport_triangle_trans
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (ht : K.IsTriangle a b c)
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c) :
    (edgePathTransport L (AbstractSimplicialComplex.EdgePath.single hab)).trans
        (edgePathTransport L (AbstractSimplicialComplex.EdgePath.single hbc)) =
      edgePathTransport L (AbstractSimplicialComplex.EdgePath.single hac) := by
  rw [← edgePathTransport_append, edgePathTransport_triangle L ht hab hbc hac]

/-- The closed combinatorial edge path traversing the boundary `a → b → c → a` of a triangle. -/
def triangleBoundaryEdgePath {a b c : ι}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) : K.EdgePath a a :=
  .cons hab (.cons hbc (.cons hca .nil))

/-- Definitional formula for `triangleBoundaryEdgePath`. -/
theorem triangleBoundaryEdgePath_def {a b c : ι}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) :
    triangleBoundaryEdgePath hab hbc hca = .cons hab (.cons hbc (.cons hca .nil)) := by
  unfold triangleBoundaryEdgePath
  rfl

/-- Decomposition of `triangleBoundaryEdgePath` as a triple concatenation of single-edge
paths. -/
theorem triangleBoundaryEdgePath_eq_append {a b c : ι}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) :
    triangleBoundaryEdgePath hab hbc hca =
      ((AbstractSimplicialComplex.EdgePath.single hab).append
        (AbstractSimplicialComplex.EdgePath.single hbc)).append
        (AbstractSimplicialComplex.EdgePath.single hca) := by
  simp [triangleBoundaryEdgePath_def, AbstractSimplicialComplex.EdgePath.single_def]

/-- The boundary loop of a `2`-simplex in `K` is trivial in `K.EdgePathGroup`. -/
theorem edgePathGroup_mk_triangleBoundaryEdgePath_eq_one {a b c : ι} (ht : K.IsTriangle a b c)
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) :
    AbstractSimplicialComplex.EdgePathGroup.mk (triangleBoundaryEdgePath hab hbc hca) = 1 := by
  rw [AbstractSimplicialComplex.EdgePathGroup.mk_def,
    AbstractSimplicialComplex.EdgePathGroup.one_def,
    triangleBoundaryEdgePath_eq_append,
    ← AbstractSimplicialComplex.EdgePathClass.comp_mk,
    ← AbstractSimplicialComplex.EdgePathClass.comp_mk,
    ← AbstractSimplicialComplex.EdgePathClass.ofEdge_def,
    ← AbstractSimplicialComplex.EdgePathClass.ofEdge_def,
    ← AbstractSimplicialComplex.EdgePathClass.ofEdge_def,
    AbstractSimplicialComplex.EdgePathClass.ofEdge_comp_ofEdge hab hbc hca.symm ht,
    AbstractSimplicialComplex.EdgePathClass.ofEdge_comp_symm hca.symm]

/-- The boundary loop of a `2`-simplex in `K` is combinatorially null-homotopic. -/
theorem triangleBoundaryEdgePath_homotopic_nil {a b c : ι} (ht : K.IsTriangle a b c)
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) :
    K.EdgePathHomotopic (triangleBoundaryEdgePath hab hbc hca) .nil := by
  apply AbstractSimplicialComplex.EdgePathClass.exact
  rw [← AbstractSimplicialComplex.EdgePathClass.id_def,
    ← AbstractSimplicialComplex.EdgePathGroup.mk_def,
    ← AbstractSimplicialComplex.EdgePathGroup.one_def]
  exact edgePathGroup_mk_triangleBoundaryEdgePath_eq_one ht hab hbc hca

/-- Parallel transport around the boundary of a `2`-simplex in `K` is the identity equivalence. -/
theorem edgePathTransport_triangleBoundaryEdgePath
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (ht : K.IsTriangle a b c)
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) :
    edgePathTransport L (triangleBoundaryEdgePath hab hbc hca) = LinearEquiv.refl R _ := by
  rw [edgePathTransport_of_homotopic L (triangleBoundaryEdgePath_homotopic_nil ht hab hbc hca),
    edgePathTransport_nil]

/-- **Trivial triangle monodromy**: for any `2`-simplex `K.IsTriangle a b c` and any local
coefficient system `L` on `Realization K`, the combinatorial monodromy around the triangle boundary
`a → b → c → a` is trivial. -/
theorem triangleEdgePath_trivialMonodromy
    (L : TauCeti.LocalCoefficientSystem.{v, u, w} R (TopCat.of K.Realization))
    {a b c : ι} (ht : K.IsTriangle a b c)
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hca : K.IsEdge c a) :
    edgePathMonodromyRep L a
        (AbstractSimplicialComplex.EdgePathGroup.mk (triangleBoundaryEdgePath hab hbc hca)) =
      1 := by
  rw [edgePathGroup_mk_triangleBoundaryEdgePath_eq_one ht hab hbc hca, map_one]

end TriangleHomotopy

/-! ### 4. Combinatorial group-algebra right action and bridge to `TauCeti.classicalAction` -/

section ActionBridge

variable {ι : Type u} {K : AbstractSimplicialComplex ι}
variable {R : Type u} [CommRing R]

/-- Combinatorial right action of the edge-path group algebra `(R[K.EdgePathGroup v₀])ᵐᵒᵖ` on the
fiber `L.obj (FundamentalGroupoid.mk (K.vertex v₀))`, factoring through
`TauCeti.classicalGroupAlgebraAction L` via Spanier's fundamental-group isomorphism. -/
def edgePathGroupAlgebraAction
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι) :
    (MonoidAlgebra R (K.EdgePathGroup v₀))ᵐᵒᵖ →ₐ[R]
      Module.End R (L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :=
  (TauCeti.classicalGroupAlgebraAction L).comp
    (MonoidAlgebra.mapDomainAlgHom R R
      (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom).op

/-- Definitional formula for `edgePathGroupAlgebraAction` on an opposite group-algebra element. -/
theorem edgePathGroupAlgebraAction_def
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (y : MonoidAlgebra R (K.EdgePathGroup v₀)) :
    edgePathGroupAlgebraAction L v₀ (op y) =
      TauCeti.classicalGroupAlgebraAction L
        (op (MonoidAlgebra.mapDomainAlgHom R R
          (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom y)) := by
  unfold edgePathGroupAlgebraAction
  rfl

/-- Evaluation of `edgePathGroupAlgebraAction` on a single monomial `MonoidAlgebra.single x r`. -/
@[simp]
theorem edgePathGroupAlgebraAction_op_single
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (x : K.EdgePathGroup v₀) (r : R) :
    edgePathGroupAlgebraAction L v₀ (op (MonoidAlgebra.single x r)) =
      r • edgePathMonodromyRep L v₀ x⁻¹ := by
  rw [edgePathGroupAlgebraAction_def, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, TauCeti.classicalGroupAlgebraAction_op_apply,
    MonoidAlgebra.lift_single, TauCeti.LocalCoefficientSystem.fiberRightAction_apply,
    MulEquiv.coe_toMonoidHom, ← map_inv]
  ext m
  rfl

/-- A basis element `op (MonoidAlgebra.single x 1)` acts by forward class transport along `x`. -/
theorem edgePathGroupAlgebraAction_op_single_one
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (x : K.EdgePathGroup v₀) :
    edgePathGroupAlgebraAction L v₀ (op (MonoidAlgebra.single x 1)) =
      (edgePathClassTransport L x).toLinearMap := by
  rw [edgePathGroupAlgebraAction_op_single, one_smul, edgePathMonodromyRep_inv]

/-- A closed edge path basis element `op (MonoidAlgebra.single (EdgePathGroup.mk p) 1)` acts by
forward edge-path parallel transport along `p`. -/
theorem edgePathGroupAlgebraAction_op_mk
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (p : K.EdgePath v₀ v₀) :
    edgePathGroupAlgebraAction L v₀
        (op (MonoidAlgebra.single (AbstractSimplicialComplex.EdgePathGroup.mk p) 1)) =
      (edgePathTransport L p).toLinearMap := by
  rw [edgePathGroupAlgebraAction_op_single_one, AbstractSimplicialComplex.EdgePathGroup.mk_def,
    edgePathClassTransport_mk]

/-- The combinatorial group-algebra action commutes with morphisms `φ : L ⟶ L'` and the induced
morphism of degree-zero DG local systems `TauCeti.classicalDGLocalSystemMap φ`. -/
theorem edgePathGroupAlgebraAction_naturality
    {L L' : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)}
    (φ : L ⟶ L') (v₀ : ι) (y : (MonoidAlgebra R (K.EdgePathGroup v₀))ᵐᵒᵖ)
    (m : L.obj (FundamentalGroupoid.mk (K.vertex v₀))) :
    TauCeti.classicalDGLocalSystemMap (x := K.vertex v₀) φ
        (edgePathGroupAlgebraAction L v₀ y m) =
      edgePathGroupAlgebraAction L' v₀ y
        (TauCeti.classicalDGLocalSystemMap (x := K.vertex v₀) φ m) := by
  rw [TauCeti.classicalDGLocalSystemMap_apply, TauCeti.classicalDGLocalSystemMap_apply,
    ← op_unop y, edgePathGroupAlgebraAction_def, edgePathGroupAlgebraAction_def,
    TauCeti.classicalGroupAlgebraAction_op_apply,
    TauCeti.classicalGroupAlgebraAction_op_apply]
  exact TauCeti.LocalCoefficientSystem.fiberRightAction_lift_naturality φ _ m

end ActionBridge

section LoopChainBridge

variable {ι : Type u}

/-- The degree-zero algebra homomorphism from the Moore loop chain algebra
`C_*(Ω_{vertex K v₀} |K|; R)` to the combinatorial edge-path group algebra
`R[K.EdgePathGroup v₀]`. -/
def loopChainToEdgePathGroupAlgebra (K : AbstractSimplicialComplex ι) (v₀ : ι)
    (R : Type u) [CommRing R] :
    TauCeti.loopChainAlgebra (TopCat.of K.Realization) (K.vertex v₀) R →ₐ[R]
      MonoidAlgebra R (K.EdgePathGroup v₀) :=
  (MonoidAlgebra.mapDomainAlgHom R R
    (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom).comp
    (TauCeti.loopChainToGroupAlgebra (TopCat.of K.Realization) (K.vertex v₀) R)

/-- Unapplied definitional formula for `loopChainToEdgePathGroupAlgebra`. -/
theorem loopChainToEdgePathGroupAlgebra_def (K : AbstractSimplicialComplex ι) (v₀ : ι)
    (R : Type u) [CommRing R] :
    loopChainToEdgePathGroupAlgebra K v₀ R =
      (MonoidAlgebra.mapDomainAlgHom R R
        (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom).comp
        (TauCeti.loopChainToGroupAlgebra (TopCat.of K.Realization) (K.vertex v₀) R) := by
  unfold loopChainToEdgePathGroupAlgebra
  rfl

variable {K : AbstractSimplicialComplex ι} {R : Type u} [CommRing R]

/-- Application formula for `loopChainToEdgePathGroupAlgebra`. -/
theorem loopChainToEdgePathGroupAlgebra_apply (v₀ : ι)
    (a : TauCeti.loopChainAlgebra (TopCat.of K.Realization) (K.vertex v₀) R) :
    loopChainToEdgePathGroupAlgebra K v₀ R a =
      MonoidAlgebra.mapDomainAlgHom R R
        (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom
        (TauCeti.loopChainToGroupAlgebra (TopCat.of K.Realization) (K.vertex v₀) R a) := by
  unfold loopChainToEdgePathGroupAlgebra
  rfl

/-- On positive-degree Moore loop chains, `loopChainToEdgePathGroupAlgebra` vanishes. -/
@[simp]
theorem loopChainToEdgePathGroupAlgebra_lof_succ (v₀ : ι) (k : ℕ)
    (y : TauCeti.NormalizedCubicalChain
      (TauCeti.MooreLoopSpace (TopCat.of K.Realization) (K.vertex v₀)) R (k + 1)) :
    loopChainToEdgePathGroupAlgebra K v₀ R
        (TauCeti.cubicalChainLof _ R (k + 1) y) = 0 := by
  simp [loopChainToEdgePathGroupAlgebra_apply]

/-- On a `0`-cube of the Moore loop space, `loopChainToEdgePathGroupAlgebra` yields the basis
element indexed by the combinatorial edge-path class of the loop. -/
@[simp]
theorem loopChainToEdgePathGroupAlgebra_lof_ofCube (v₀ : ι)
    (c : TauCeti.SingularCube
      (TauCeti.MooreLoopSpace (TopCat.of K.Realization) (K.vertex v₀)) 0) :
    loopChainToEdgePathGroupAlgebra K v₀ R
        (TauCeti.cubicalChainLof _ R 0 (TauCeti.NormalizedCubicalChain.ofCube _ R c)) =
      MonoidAlgebra.single
        ((K.edgePathGroupMulEquivFundamentalGroup v₀).symm
          (TauCeti.MooreLoopSpace.fundamentalGroupHom (K.vertex v₀) (c 0))) 1 := by
  rw [loopChainToEdgePathGroupAlgebra_apply, TauCeti.loopChainToGroupAlgebra_lof_zero,
    TauCeti.loopZeroChainToGroupAlgebra_ofCube, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]
  rfl

/-- `loopChainToEdgePathGroupAlgebra` annihilates boundaries of the Moore loop chain algebra. -/
@[simp]
theorem loopChainToEdgePathGroupAlgebra_differential (v₀ : ι)
    (a : TauCeti.loopChainAlgebra (TopCat.of K.Realization) (K.vertex v₀) R) :
    loopChainToEdgePathGroupAlgebra K v₀ R
        (TauCeti.cubicalChainDifferential _ R a) = 0 := by
  simp [loopChainToEdgePathGroupAlgebra_apply]

/-- `loopChainToEdgePathGroupAlgebra` vanishes on homogeneous elements of nonzero degree. -/
theorem loopChainToEdgePathGroupAlgebra_eq_zero_of_mem (v₀ : ι) {i : ℤ} (hi : i ≠ 0)
    {a : TauCeti.loopChainAlgebra (TopCat.of K.Realization) (K.vertex v₀) R}
    (ha : a ∈ TauCeti.cubicalChainGrading
      (TauCeti.MooreLoopSpace (TopCat.of K.Realization) (K.vertex v₀)) R i) :
    loopChainToEdgePathGroupAlgebra K v₀ R a = 0 := by
  rw [loopChainToEdgePathGroupAlgebra_apply,
    TauCeti.loopChainToGroupAlgebra_eq_zero_of_mem hi ha, map_zero]

/-- `loopChainToEdgePathGroupAlgebra` is surjective onto the combinatorial edge-path group
algebra. -/
theorem loopChainToEdgePathGroupAlgebra_surjective (v₀ : ι) :
    Function.Surjective (loopChainToEdgePathGroupAlgebra K v₀ R) := by
  have hdom : Function.Surjective
      (MonoidAlgebra.mapDomainAlgHom R R
        (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom) := by
    intro y
    refine ⟨MonoidAlgebra.mapDomainAlgHom R R
      (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom y, ?_⟩
    rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp]
    have hcomp : (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom.comp
        (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom = MonoidHom.id _ := by
      ext g
      simp
    rw [hcomp, MonoidAlgebra.mapDomainAlgHom_id, AlgHom.id_apply]
  exact hdom.comp TauCeti.loopChainToGroupAlgebra_surjective

/-- **Bridge between `TauCeti.classicalAction` and `edgePathGroupAlgebraAction`**: for every loop
chain `a`, `TauCeti.classicalAction L (MulOpposite.op a)` agrees with `edgePathGroupAlgebraAction`
applied to the image of `loopChainToGroupAlgebra` under
`(K.edgePathGroupMulEquivFundamentalGroup v₀).symm`. -/
theorem classicalAction_op_eq_edgePathGroupAlgebraAction
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (a : TauCeti.loopChainAlgebra (TopCat.of K.Realization) (K.vertex v₀) R) :
    TauCeti.classicalAction L (op a) =
      edgePathGroupAlgebraAction L v₀
        (op (MonoidAlgebra.mapDomainAlgHom R R
          (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom
          (TauCeti.loopChainToGroupAlgebra (TopCat.of K.Realization) (K.vertex v₀) R a))) := by
  rw [TauCeti.classicalAction_op_eq, edgePathGroupAlgebraAction_def,
    ← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp]
  have hcomp : (K.edgePathGroupMulEquivFundamentalGroup v₀).toMonoidHom.comp
      (K.edgePathGroupMulEquivFundamentalGroup v₀).symm.toMonoidHom = MonoidHom.id _ := by
    ext g
    simp
  rw [hcomp, MonoidAlgebra.mapDomainAlgHom_id, AlgHom.id_apply]

/-- Bundled version of `classicalAction_op_eq_edgePathGroupAlgebraAction` using
`loopChainToEdgePathGroupAlgebra`. -/
theorem classicalAction_op_eq_loopChainToEdgePathGroupAlgebra
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (a : TauCeti.loopChainAlgebra (TopCat.of K.Realization) (K.vertex v₀) R) :
    TauCeti.classicalAction L (op a) =
      edgePathGroupAlgebraAction L v₀ (op (loopChainToEdgePathGroupAlgebra K v₀ R a)) :=
  classicalAction_op_eq_edgePathGroupAlgebraAction L v₀ a

/-- A `0`-cube loop in the Moore loop space acts under `TauCeti.classicalAction` via the
combinatorial edge-path monodromy representation. -/
theorem classicalAction_lof_ofCube_eq_edgePathMonodromyRep
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (c : TauCeti.SingularCube
      (TauCeti.MooreLoopSpace (TopCat.of K.Realization) (K.vertex v₀)) 0) :
    TauCeti.classicalAction L
        (op (TauCeti.cubicalChainLof _ R 0
          (TauCeti.NormalizedCubicalChain.ofCube _ R c))) =
      edgePathMonodromyRep L v₀
        ((K.edgePathGroupMulEquivFundamentalGroup v₀).symm
          (TauCeti.MooreLoopSpace.fundamentalGroupHom (K.vertex v₀) (c 0))⁻¹) := by
  rw [TauCeti.classicalAction_lof_ofCube, edgePathMonodromyRep_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

/-- A `0`-cube loop in the Moore loop space acts under `TauCeti.classicalAction` by combinatorial
parallel transport along the edge-path class extracted by vertex-star subdivision. -/
theorem classicalAction_lof_ofCube_eq_edgePathClassTransport
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (c : TauCeti.SingularCube
      (TauCeti.MooreLoopSpace (TopCat.of K.Realization) (K.vertex v₀)) 0) :
    TauCeti.classicalAction L
        (op (TauCeti.cubicalChainLof _ R 0
          (TauCeti.NormalizedCubicalChain.ofCube _ R c))) =
      (edgePathClassTransport L
        (K.homotopicQuotientToEdgePathClass
          (Path.Homotopic.Quotient.mk (c 0).toPath))).toLinearMap := by
  rw [classicalAction_lof_ofCube_eq_edgePathMonodromyRep,
    TauCeti.MooreLoopSpace.fundamentalGroupHom_apply, inv_inv,
    K.edgePathGroupMulEquivFundamentalGroup_symm_apply,
    edgePathMonodromyRep_eq_edgePathClassTransport_inv,
    AbstractSimplicialComplex.EdgePathClass.inv_inv]

/-- Whenever a `0`-cube Moore loop realizes a closed combinatorial edge path `p`, its
`TauCeti.classicalAction` equals parallel transport along `p`. -/
theorem classicalAction_lof_ofCube_of_edgePath
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)) (v₀ : ι)
    (c : TauCeti.SingularCube
      (TauCeti.MooreLoopSpace (TopCat.of K.Realization) (K.vertex v₀)) 0)
    (p : K.EdgePath v₀ v₀)
    (hp : Path.Homotopic.Quotient.mk (c 0).toPath = K.edgePathToHomotopicQuotient p) :
    TauCeti.classicalAction L
        (op (TauCeti.cubicalChainLof _ R 0
          (TauCeti.NormalizedCubicalChain.ofCube _ R c))) =
      (edgePathTransport L p).toLinearMap := by
  rw [classicalAction_lof_ofCube_eq_edgePathClassTransport, hp,
    ← K.edgePathClassToHomotopicQuotient_mk p,
    homotopicQuotientToEdgePathClass_edgePathClassToHomotopicQuotient,
    edgePathClassTransport_mk]

end LoopChainBridge

/-! ### 5. Degree-zero DG local system functoriality and faithfulness -/

section Functoriality

variable {R : Type u} [CommRing R]

/-- **Functor composition for `TauCeti.classicalDGLocalSystemFunctor`**: mapping a composite of
morphisms of classical local coefficient systems yields the composite of the induced DG local system
morphisms. -/
theorem classicalDGLocalSystem_functor_comp_simp
    {X : TopCat.{u}} {x : X}
    {L L' L'' : TauCeti.LocalCoefficientSystem.{u, u, w} R X}
    (φ : L ⟶ L') (ψ : L' ⟶ L'') :
    (TauCeti.classicalDGLocalSystemFunctor R x).map (φ ≫ ψ) =
      (TauCeti.classicalDGLocalSystemFunctor R x).map φ ≫
        (TauCeti.classicalDGLocalSystemFunctor R x).map ψ :=
  (TauCeti.classicalDGLocalSystemFunctor R x).map_comp φ ψ

/-- Identity preservation for `TauCeti.classicalDGLocalSystemFunctor`. -/
theorem classicalDGLocalSystem_functor_id
    {X : TopCat.{u}} {x : X}
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R X) :
    (TauCeti.classicalDGLocalSystemFunctor R x).map (𝟙 L) =
      𝟙 ((TauCeti.classicalDGLocalSystemFunctor R x).obj L) :=
  (TauCeti.classicalDGLocalSystemFunctor R x).map_id L

/-- Carrier identification for objects in the image of `TauCeti.classicalDGLocalSystemFunctor`. -/
theorem classicalDGLocalSystem_functor_obj_carrier
    {X : TopCat.{u}} {x : X}
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R X) :
    ((TauCeti.classicalDGLocalSystemFunctor R x).obj L).carrier =
      L.obj (FundamentalGroupoid.mk x) :=
  rfl

/-- Grading identification for objects in the image of `TauCeti.classicalDGLocalSystemFunctor`. -/
theorem classicalDGLocalSystem_functor_obj_grading
    {X : TopCat.{u}} {x : X}
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R X) :
    ((TauCeti.classicalDGLocalSystemFunctor R x).obj L).grading =
      TauCeti.trivialGrading R (L.obj (FundamentalGroupoid.mk x)) :=
  rfl

/-- The differential on every object in the image of `TauCeti.classicalDGLocalSystemFunctor` is
zero. -/
theorem classicalDGLocalSystem_functor_obj_differential
    {X : TopCat.{u}} {x : X}
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R X) :
    ((TauCeti.classicalDGLocalSystemFunctor R x).obj L).differential = 0 :=
  rfl

/-- Every object in the image of `TauCeti.classicalDGLocalSystemFunctor` is concentrated in degree
zero. -/
theorem classicalDGLocalSystem_functor_obj_isConcentratedInDegreeZero
    {X : TopCat.{u}} {x : X}
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R X) :
    ((TauCeti.classicalDGLocalSystemFunctor R x).obj L).IsConcentratedInDegreeZero :=
  TauCeti.isConcentratedInDegreeZero_classicalDGLocalSystem L

/-- Pointwise evaluation of morphisms under `TauCeti.classicalDGLocalSystemFunctor`. -/
theorem classicalDGLocalSystem_functor_map_apply
    {X : TopCat.{u}} {x : X}
    {L L' : TauCeti.LocalCoefficientSystem.{u, u, w} R X}
    (φ : L ⟶ L') (m : L.obj (FundamentalGroupoid.mk x)) :
    ((TauCeti.classicalDGLocalSystemFunctor R x).map φ) m =
      (φ.app (FundamentalGroupoid.mk x)).hom m := by
  rw [TauCeti.classicalDGLocalSystemFunctor_map]
  exact TauCeti.classicalDGLocalSystemMap_apply φ m

/-- Pointwise evaluation of composite morphisms under `TauCeti.classicalDGLocalSystemFunctor`. -/
theorem classicalDGLocalSystem_functor_map_comp_apply
    {X : TopCat.{u}} {x : X}
    {L L' L'' : TauCeti.LocalCoefficientSystem.{u, u, w} R X}
    (φ : L ⟶ L') (ψ : L' ⟶ L'') (m : L.obj (FundamentalGroupoid.mk x)) :
    ((TauCeti.classicalDGLocalSystemFunctor R x).map (φ ≫ ψ)) m =
      ((TauCeti.classicalDGLocalSystemFunctor R x).map ψ)
        (((TauCeti.classicalDGLocalSystemFunctor R x).map φ) m) := by
  rw [classicalDGLocalSystem_functor_comp_simp]
  exact TauCeti.DGRightModuleCat.comp_apply
    ((TauCeti.classicalDGLocalSystemFunctor R x).map φ)
    ((TauCeti.classicalDGLocalSystemFunctor R x).map ψ) m

/-- **Faithfulness on edge-path connected simplicial complexes**: if every vertex of `K` can be
reached from `v₀` by a combinatorial edge path, then `TauCeti.classicalDGLocalSystemFunctor R
(K.vertex v₀)` is injective on morphisms of local coefficient systems over `Realization K`. -/
theorem classicalDGLocalSystem_functor_map_injective_of_edgePathConnected
    {ι : Type u} (K : AbstractSimplicialComplex ι) (v₀ : ι)
    (hconn : ∀ v : ι, Nonempty (K.EdgePath v₀ v))
    {L L' : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)} :
    Function.Injective
      ((TauCeti.classicalDGLocalSystemFunctor R (K.vertex v₀)).map (X := L) (Y := L')) := by
  let _ : PathConnectedSpace K.Realization :=
    K.pathConnectedSpace_realization_of_edgePath v₀ hconn
  intro φ ψ h
  simp only [TauCeti.classicalDGLocalSystemFunctor_map] at h
  exact TauCeti.classicalDGLocalSystemMap_injective h

/-- Equivalence characterization of faithfulness on edge-path connected complexes. -/
theorem classicalDGLocalSystem_functor_map_eq_iff_of_edgePathConnected
    {ι : Type u} (K : AbstractSimplicialComplex ι) (v₀ : ι)
    (hconn : ∀ v : ι, Nonempty (K.EdgePath v₀ v))
    {L L' : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization)}
    (φ ψ : L ⟶ L') :
    (TauCeti.classicalDGLocalSystemFunctor R (K.vertex v₀)).map φ =
        (TauCeti.classicalDGLocalSystemFunctor R (K.vertex v₀)).map ψ ↔ φ = ψ :=
  (classicalDGLocalSystem_functor_map_injective_of_edgePathConnected K v₀ hconn).eq_iff

/-- Basepoint transport equivalence between fibers at edge-path joined vertices `a` and `b`,
intertwining the combinatorial group-algebra actions along `edgePathGroupBasepointMulEquiv`. -/
theorem edgePathClassTransport_intertwines_groupAlgebraAction
    {ι : Type u} {K : AbstractSimplicialComplex ι}
    (L : TauCeti.LocalCoefficientSystem.{u, u, w} R (TopCat.of K.Realization))
    {a b : ι} (γ : K.EdgePathClass a b) (y : MonoidAlgebra R (K.EdgePathGroup a))
    (m : L.obj (FundamentalGroupoid.mk (K.vertex a))) :
    edgePathClassTransport L γ (edgePathGroupAlgebraAction L a (op y) m) =
      edgePathGroupAlgebraAction L b
        (op (MonoidAlgebra.mapDomainAlgHom R R
          (K.edgePathGroupBasepointMulEquiv γ).toMonoidHom y))
        (edgePathClassTransport L γ m) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    simp only [MulOpposite.op_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single x r =>
    rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
      edgePathGroupAlgebraAction_op_single, edgePathGroupAlgebraAction_op_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      ← map_inv (K.edgePathGroupBasepointMulEquiv γ).toMonoidHom x]
    exact congrArg (r • ·) (edgePathBasepointChangeEquiv_intertwining L γ x⁻¹ m)

end Functoriality

/-! ### 6. Concrete non-vacuity witnesses on the standard 2-simplex -/

section SimplexTwoWitnesses

private theorem simplexTwo_isTriangle :
    (⊤ : AbstractSimplicialComplex (Fin 3)).IsTriangle (0 : Fin 3) 1 2 :=
  (⊤ : AbstractSimplicialComplex (Fin 3)).isTriangle_iff.mpr
    ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨0, Finset.mem_univ _⟩,
      Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩

private theorem simplexTwo_edgePathConnected (v : Fin 3) :
    Nonempty ((⊤ : AbstractSimplicialComplex (Fin 3)).EdgePath 0 v) :=
  ⟨AbstractSimplicialComplex.EdgePath.single
    ((⊤ : AbstractSimplicialComplex (Fin 3)).isEdge_iff.mpr ⟨Finset.univ,
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨0, Finset.mem_univ _⟩,
      Finset.mem_univ _, Finset.mem_univ _⟩)⟩

/-- Concrete non-vacuity witness on `Δ² = (⊤ : AbstractSimplicialComplex (Fin 3))`, coefficient ring
`ℤ`, and the constant local coefficient system with fiber `ModuleCat.of ℤ ℤ`:
1. the fiber is nontrivial (`(1 : ℤ) ≠ 0` inside `ModuleCat.of ℤ ℤ`);
2. `TauCeti.classicalDGLocalSystemFunctor` preserves composition on nontrivial scalar multiples
   `2 • 𝟙 _ ≫ 3 • 𝟙 _` and evaluates to `6` on `1 : ℤ`;
3. triangle boundary monodromy around `0 → 1 → 2 → 0` is trivial both in `edgePathMonodromyRep`
   and as `edgePathTransport = LinearEquiv.refl ℤ _`;
4. the image DG local system is concentrated in degree zero with zero differential. -/
private theorem simplexTwo_constantLocalSystem_witness :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let L : TauCeti.LocalCoefficientSystem.{0, 0, 0} ℤ (TopCat.of K.Realization) :=
      (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ)
        (TopCat.of K.Realization)).obj (ModuleCat.of ℤ ℤ)
    let φ : L ⟶ L :=
      (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
        ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    let ψ : L ⟶ L :=
      (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
        ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    let m₁ : L.obj (FundamentalGroupoid.mk (K.vertex 0)) := (1 : ModuleCat.of ℤ ℤ)
    let m₆ : L.obj (FundamentalGroupoid.mk (K.vertex 0)) := (6 : ModuleCat.of ℤ ℤ)
    (m₁ ≠ 0) ∧
    ((TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).map (φ ≫ ψ) =
        (TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).map φ ≫
          (TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).map ψ ∧
      ((TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).map (φ ≫ ψ)) m₁ = m₆) ∧
    (∃ (hab : K.IsEdge (0 : Fin 3) 1) (hbc : K.IsEdge (1 : Fin 3) 2)
        (hca : K.IsEdge (2 : Fin 3) 0),
      edgePathMonodromyRep L 0
          (AbstractSimplicialComplex.EdgePathGroup.mk
            (triangleBoundaryEdgePath hab hbc hca)) = 1 ∧
        edgePathTransport L (triangleBoundaryEdgePath hab hbc hca) = LinearEquiv.refl ℤ _) ∧
    (((TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).obj L).IsConcentratedInDegreeZero ∧
      ((TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).obj L).differential = 0) := by
  dsimp only
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let L : TauCeti.LocalCoefficientSystem.{0, 0, 0} ℤ (TopCat.of K.Realization) :=
    (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ)
      (TopCat.of K.Realization)).obj (ModuleCat.of ℤ ℤ)
  let φ : L ⟶ L :=
    (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
      ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
  let ψ : L ⟶ L :=
    (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
      ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
  let m₁ : L.obj (FundamentalGroupoid.mk (K.vertex 0)) := (1 : ModuleCat.of ℤ ℤ)
  have ht := simplexTwo_isTriangle
  refine ⟨(one_ne_zero : (1 : ℤ) ≠ 0), ?_,
    ⟨ht.isEdge₁₂, ht.isEdge₂₃, ht.isEdge₁₃.symm, ?_⟩, ?_⟩
  · refine ⟨classicalDGLocalSystem_functor_comp_simp φ ψ, ?_⟩
    refine (classicalDGLocalSystem_functor_map_comp_apply φ ψ m₁).trans ?_
    rw [classicalDGLocalSystem_functor_map_apply, classicalDGLocalSystem_functor_map_apply]
    simp only [φ, ψ, TauCeti.LocalCoefficientSystem.constantFunctor_map_app]
    change (3 : ℤ) * ((2 : ℤ) * (1 : ℤ)) = (6 : ℤ)
    norm_num
  · exact ⟨triangleEdgePath_trivialMonodromy L ht ht.isEdge₁₂ ht.isEdge₂₃ ht.isEdge₁₃.symm,
      edgePathTransport_triangleBoundaryEdgePath L ht ht.isEdge₁₂ ht.isEdge₂₃ ht.isEdge₁₃.symm⟩
  · exact ⟨classicalDGLocalSystem_functor_obj_isConcentratedInDegreeZero L,
      classicalDGLocalSystem_functor_obj_differential L⟩

/-- Non-vacuity witness for functor faithfulness and the edge-path group-algebra action on `Δ²`:
distinct endomorphisms `2 • 𝟙 _` and `3 • 𝟙 _` remain distinct under
`TauCeti.classicalDGLocalSystemFunctor`, and the triangle boundary acts trivially in
`edgePathGroupAlgebraAction`. -/
private theorem simplexTwo_functor_faithful_witness :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let L : TauCeti.LocalCoefficientSystem.{0, 0, 0} ℤ (TopCat.of K.Realization) :=
      (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ)
        (TopCat.of K.Realization)).obj (ModuleCat.of ℤ ℤ)
    let φ : L ⟶ L :=
      (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
        ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    let ψ : L ⟶ L :=
      (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
        ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    let m₁ : L.obj (FundamentalGroupoid.mk (K.vertex 0)) := (1 : ModuleCat.of ℤ ℤ)
    (φ ≠ ψ) ∧
    ((TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).map φ ≠
      (TauCeti.classicalDGLocalSystemFunctor ℤ (K.vertex 0)).map ψ) ∧
    (∃ (hab : K.IsEdge (0 : Fin 3) 1) (hbc : K.IsEdge (1 : Fin 3) 2)
        (hca : K.IsEdge (2 : Fin 3) 0),
      edgePathGroupAlgebraAction L 0
        (op (MonoidAlgebra.single
          (AbstractSimplicialComplex.EdgePathGroup.mk (triangleBoundaryEdgePath hab hbc hca))
          (1 : ℤ))) m₁ = m₁) := by
  dsimp only
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let L : TauCeti.LocalCoefficientSystem.{0, 0, 0} ℤ (TopCat.of K.Realization) :=
    (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ)
      (TopCat.of K.Realization)).obj (ModuleCat.of ℤ ℤ)
  let φ : L ⟶ L :=
    (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
      ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
  let ψ : L ⟶ L :=
    (TauCeti.LocalCoefficientSystem.constantFunctor (R := ℤ) _).map
      ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
  let m₁ : L.obj (FundamentalGroupoid.mk (K.vertex 0)) := (1 : ModuleCat.of ℤ ℤ)
  have hne : φ ≠ ψ := by
    intro h
    have hval := congrArg
      (fun f : L ⟶ L ↦ (f.app (FundamentalGroupoid.mk (K.vertex 0))).hom m₁) h
    change (2 : ℤ) = 3 at hval
    norm_num at hval
  have ht := simplexTwo_isTriangle
  refine ⟨hne, ?_, ht.isEdge₁₂, ht.isEdge₂₃, ht.isEdge₁₃.symm, ?_⟩
  · intro hmap
    exact hne (classicalDGLocalSystem_functor_map_injective_of_edgePathConnected K 0
      simplexTwo_edgePathConnected hmap)
  · rw [edgePathGroupAlgebraAction_op_mk,
      edgePathTransport_triangleBoundaryEdgePath L ht ht.isEdge₁₂ ht.isEdge₂₃ ht.isEdge₁₃.symm]
    rfl

end SimplexTwoWitnesses

end PaperLib.AlgebraicTopology.EdgePathLocalSystem
