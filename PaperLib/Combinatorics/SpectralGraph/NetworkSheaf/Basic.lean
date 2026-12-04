module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Directed Network Sheaves, Coboundaries, and Sheaf Laplacians

Hilbert-space foundations for directed network sheaves over finite graphs `(V, E)` with
real Hilbert stalk families `F_V : V → Type*` and `F_E : E → Type*` (with no finite-dimensionality
assumption on the stalks):
* `L²` cochain spaces `ZeroCochain F_V := PiLp 2 F_V` and `OneCochain F_E := PiLp 2 F_E`, together
  with coordinate projections (`evalVertex`, `evalEdge`) and coordinate inclusions
  (`singleVertex`, `singleEdge`) and their adjoint identities.
* `DirectedNetworkSheaf F_V F_E` and `ResponseSheafHom F`, including the reciprocal response
  homomorphism `ResponseSheafHom.reciprocal` and the causal response homomorphism
  `ResponseSheafHom.causal`.
* The bounded response operator `DirectedNetworkSheaf.responseOp`, coboundary
  `DirectedNetworkSheaf.coboundary`, global sections submodule
  `DirectedNetworkSheaf.globalSections`, and explicit adjoint formula `adjoint_responseOp_apply`.
* Edge-wise block-diagonal operators `blockDiagEdgeOp` (preserving self-adjointness, positivity,
  and strict positivity), `M`-weighted inner products `weightedInner` / quadratic forms
  `weightedNormSq`, and the sheaf and directed Laplacians (`sheafLaplacian`, `directedLaplacian`).
* Hodge-type kernel identification `ker_sheafLaplacian_eq_ker_coboundary` and
  `ker_sheafLaplacian_eq_globalSections` for strictly positive edge-weight operators `M`.

## Main definitions

* `PaperLib.NetworkSheaf.ZeroCochain`, `PaperLib.NetworkSheaf.OneCochain`,
  `PaperLib.NetworkSheaf.evalVertex`, `PaperLib.NetworkSheaf.evalEdge`,
  `PaperLib.NetworkSheaf.singleVertex`, `PaperLib.NetworkSheaf.singleEdge`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf`, `PaperLib.NetworkSheaf.ResponseSheafHom`,
  `PaperLib.NetworkSheaf.ResponseSheafHom.reciprocal`,
  `PaperLib.NetworkSheaf.ResponseSheafHom.causal`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.responseOp`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.coboundary`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.globalSections`.
* `PaperLib.NetworkSheaf.blockDiagEdgeOp`, `PaperLib.NetworkSheaf.weightedInner`,
  `PaperLib.NetworkSheaf.weightedNormSq`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.sheafLaplacian`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.directedLaplacian`.

## Main results

* `PaperLib.NetworkSheaf.adjoint_singleVertex`, `PaperLib.NetworkSheaf.adjoint_evalVertex`,
  `PaperLib.NetworkSheaf.adjoint_singleEdge`, `PaperLib.NetworkSheaf.adjoint_evalEdge`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isClosed_globalSections`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.adjoint_responseOp_apply`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.adjoint_responseOp_apply_const`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.adjoint_coboundary_apply`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.adjoint_responseOp_causal_apply`.
* `PaperLib.NetworkSheaf.adjoint_blockDiagEdgeOp`,
  `PaperLib.NetworkSheaf.isSelfAdjoint_blockDiagEdgeOp_iff`,
  `PaperLib.NetworkSheaf.isPositive_blockDiagEdgeOp_iff`,
  `PaperLib.NetworkSheaf.isStrictlyPositive_blockDiagEdgeOp_iff`.
* `PaperLib.NetworkSheaf.weightedInner_symm`, `PaperLib.NetworkSheaf.weightedNormSq_nonneg`,
  `PaperLib.NetworkSheaf.weightedNormSq_eq_zero_iff`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.directedLaplacian_reciprocal`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isSelfAdjoint_sheafLaplacian`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.inner_sheafLaplacian_self`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isPositive_sheafLaplacian`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.sheafLaplacian_eq_zero_iff`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.ker_sheafLaplacian_eq_ker_coboundary`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.ker_sheafLaplacian_eq_globalSections`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.sheafLaplacian_blockDiagEdgeOp_apply`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.directedLaplacian_blockDiagEdgeOp_apply`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.directedLaplacian_causal_blockDiagEdgeOp_apply`.

## References

* J. Hansen and R. Ghrist, *Toward a spectral theory of cellular sheaves*,
  J. Appl. Comput. Topol. 3 (2019), no. 4, 315–358, doi:10.1007/s41468-019-00038-7.
* J. Hansen and R. Ghrist, *Opinion dynamics on discourse sheaves*,
  SIAM J. Appl. Math. 81 (2021), no. 5, 2033–2060, doi:10.1137/20m1341088.
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics, vol. 170,
  Springer, New York, 1997, doi:10.1007/978-1-4612-0647-7.
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace PaperLib.NetworkSheaf

/-! ### Cochain Spaces, Coordinate Projections, and Inclusions -/

section Cochains

/-- The `L²` space of `0`-cochains assigning a vector in `F_V v` to each vertex `v : V`. -/
abbrev ZeroCochain {V : Type*} (F_V : V → Type*) := PiLp 2 F_V

/-- The `L²` space of `1`-cochains assigning a vector in `F_E e` to each edge `e : E`. -/
abbrev OneCochain {E : Type*} (F_E : E → Type*) := PiLp 2 F_E

section VertexCoords

variable {V : Type*} (F_V : V → Type*)
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]

/-- Continuous linear evaluation at vertex `v : V` on `0`-cochains. -/
def evalVertex (v : V) : ZeroCochain F_V →L[ℝ] F_V v :=
  PiLp.proj 2 F_V v

/-- Definitional unfolding of `evalVertex`. -/
theorem evalVertex_def (v : V) : evalVertex F_V v = PiLp.proj 2 F_V v := by rfl

/-- Evaluating `evalVertex F_V v` on `x` returns the vertex coordinate `x v`. -/
@[simp, grind =]
theorem evalVertex_apply (v : V) (x : ZeroCochain F_V) : evalVertex F_V v x = x v := by rfl

/-- Continuous linear inclusion of a single vertex stalk `F_V v` into `0`-cochains. -/
def singleVertex [DecidableEq V] (v : V) : F_V v →L[ℝ] ZeroCochain F_V :=
  (PiLp.continuousLinearEquiv 2 ℝ F_V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ F_V v

/-- Definitional unfolding of `singleVertex`. -/
theorem singleVertex_def [DecidableEq V] (v : V) :
    singleVertex F_V v =
      (PiLp.continuousLinearEquiv 2 ℝ F_V).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℝ F_V v := by rfl

/-- Applying `singleVertex F_V v` agrees with `PiLp.single 2 v`. -/
@[grind =]
theorem singleVertex_apply [DecidableEq V] (v : V) (a : F_V v) :
    singleVertex F_V v a = PiLp.single 2 v a := by rfl

/-- Coordinate value of `singleVertex F_V v a` at `v`. -/
@[simp, grind =]
theorem singleVertex_apply_same [DecidableEq V] (v : V) (a : F_V v) :
    singleVertex F_V v a v = a :=
  PiLp.single_eq_same 2 v a

/-- Coordinate value of `singleVertex F_V v a` at any `v' ≠ v`. -/
@[simp, grind =]
theorem singleVertex_apply_of_ne [DecidableEq V] {v v' : V} (hv : v' ≠ v) (a : F_V v) :
    singleVertex F_V v a v' = 0 :=
  PiLp.single_eq_of_ne 2 hv a

/-- Left `L²` inner product with a single-vertex cochain reduces to the stalk inner product. -/
theorem inner_singleVertex_left [Fintype V] [DecidableEq V] (v : V) (a : F_V v)
    (x : ZeroCochain F_V) :
    ⟪singleVertex F_V v a, x⟫_ℝ = ⟪a, x v⟫_ℝ := by
  rw [singleVertex_apply, PiLp.inner_apply, Finset.sum_eq_single v]
  · rw [PiLp.single_eq_same]
  · intro w _ hw
    rw [PiLp.single_eq_of_ne 2 hw, inner_zero_left]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- Right `L²` inner product with a single-vertex cochain reduces to the stalk inner product. -/
theorem inner_singleVertex_right [Fintype V] [DecidableEq V] (x : ZeroCochain F_V) (v : V)
    (a : F_V v) :
    ⟪x, singleVertex F_V v a⟫_ℝ = ⟪x v, a⟫_ℝ := by
  rw [real_inner_comm, inner_singleVertex_left, real_inner_comm]

/-- Decomposition of a `0`-cochain as the sum of its single-vertex embeddings. -/
theorem sum_singleVertex_apply [Fintype V] [DecidableEq V] (x : ZeroCochain F_V) :
    (∑ v : V, singleVertex F_V v (x v)) = x := by
  ext v'
  have hev := map_sum (evalVertex F_V v') (fun v ↦ singleVertex F_V v (x v)) Finset.univ
  simp only [evalVertex_apply] at hev
  rw [hev, Finset.sum_eq_single v']
  · exact singleVertex_apply_same F_V v' (x v')
  · intro v _ hv
    exact singleVertex_apply_of_ne F_V hv.symm (x v)
  · intro hv'
    exact absurd (Finset.mem_univ v') hv'

/-- On complete vertex stalks, `(singleVertex F_V v).adjoint = evalVertex F_V v`. -/
@[simp, grind =]
theorem adjoint_singleVertex [Fintype V] [DecidableEq V] [∀ v, CompleteSpace (F_V v)] (v : V) :
    (singleVertex F_V v).adjoint = evalVertex F_V v := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (evalVertex F_V v)
    (singleVertex F_V v)).mpr fun a x ↦ ?_).symm
  rw [evalVertex_apply, inner_singleVertex_right]

/-- On complete vertex stalks, `(evalVertex F_V v).adjoint = singleVertex F_V v`. -/
@[simp, grind =]
theorem adjoint_evalVertex [Fintype V] [DecidableEq V] [∀ v, CompleteSpace (F_V v)] (v : V) :
    (evalVertex F_V v).adjoint = singleVertex F_V v := by
  rw [← adjoint_singleVertex F_V v, ContinuousLinearMap.adjoint_adjoint]

end VertexCoords

section EdgeCoords

variable {E : Type*} (F_E : E → Type*)
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]

/-- Continuous linear evaluation at edge `e : E` on `1`-cochains. -/
def evalEdge (e : E) : OneCochain F_E →L[ℝ] F_E e :=
  PiLp.proj 2 F_E e

/-- Definitional unfolding of `evalEdge`. -/
theorem evalEdge_def (e : E) : evalEdge F_E e = PiLp.proj 2 F_E e := by rfl

/-- Evaluating `evalEdge F_E e` on `y` returns the edge coordinate `y e`. -/
@[simp, grind =]
theorem evalEdge_apply (e : E) (y : OneCochain F_E) : evalEdge F_E e y = y e := by rfl

/-- Continuous linear inclusion of a single edge stalk `F_E e` into `1`-cochains. -/
def singleEdge [DecidableEq E] (e : E) : F_E e →L[ℝ] OneCochain F_E :=
  (PiLp.continuousLinearEquiv 2 ℝ F_E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ F_E e

/-- Definitional unfolding of `singleEdge`. -/
theorem singleEdge_def [DecidableEq E] (e : E) :
    singleEdge F_E e =
      (PiLp.continuousLinearEquiv 2 ℝ F_E).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℝ F_E e := by rfl

/-- Applying `singleEdge F_E e` agrees with `PiLp.single 2 e`. -/
@[grind =]
theorem singleEdge_apply [DecidableEq E] (e : E) (b : F_E e) :
    singleEdge F_E e b = PiLp.single 2 e b := by rfl

/-- Coordinate value of `singleEdge F_E e b` at `e`. -/
@[simp, grind =]
theorem singleEdge_apply_same [DecidableEq E] (e : E) (b : F_E e) :
    singleEdge F_E e b e = b :=
  PiLp.single_eq_same 2 e b

/-- Coordinate value of `singleEdge F_E e b` at any `e' ≠ e`. -/
@[simp, grind =]
theorem singleEdge_apply_of_ne [DecidableEq E] {e e' : E} (he : e' ≠ e) (b : F_E e) :
    singleEdge F_E e b e' = 0 :=
  PiLp.single_eq_of_ne 2 he b

/-- Left `L²` inner product with a single-edge cochain reduces to the stalk inner product. -/
theorem inner_singleEdge_left [Fintype E] [DecidableEq E] (e : E) (b : F_E e)
    (y : OneCochain F_E) :
    ⟪singleEdge F_E e b, y⟫_ℝ = ⟪b, y e⟫_ℝ := by
  rw [singleEdge_apply, PiLp.inner_apply, Finset.sum_eq_single e]
  · rw [PiLp.single_eq_same]
  · intro e' _ he'
    rw [PiLp.single_eq_of_ne 2 he', inner_zero_left]
  · intro he
    exact absurd (Finset.mem_univ e) he

/-- Right `L²` inner product with a single-edge cochain reduces to the stalk inner product. -/
theorem inner_singleEdge_right [Fintype E] [DecidableEq E] (y : OneCochain F_E) (e : E)
    (b : F_E e) :
    ⟪y, singleEdge F_E e b⟫_ℝ = ⟪y e, b⟫_ℝ := by
  rw [real_inner_comm, inner_singleEdge_left, real_inner_comm]

/-- Decomposition of a `1`-cochain as the sum of its single-edge embeddings. -/
theorem sum_singleEdge_apply [Fintype E] [DecidableEq E] (y : OneCochain F_E) :
    (∑ e : E, singleEdge F_E e (y e)) = y := by
  ext e'
  have hev := map_sum (evalEdge F_E e') (fun e ↦ singleEdge F_E e (y e)) Finset.univ
  simp only [evalEdge_apply] at hev
  rw [hev, Finset.sum_eq_single e']
  · exact singleEdge_apply_same F_E e' (y e')
  · intro e _ he
    exact singleEdge_apply_of_ne F_E he.symm (y e)
  · intro he'
    exact absurd (Finset.mem_univ e') he'

/-- On complete edge stalks, `(singleEdge F_E e).adjoint = evalEdge F_E e`. -/
@[simp, grind =]
theorem adjoint_singleEdge [Fintype E] [DecidableEq E] [∀ e, CompleteSpace (F_E e)] (e : E) :
    (singleEdge F_E e).adjoint = evalEdge F_E e := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (evalEdge F_E e)
    (singleEdge F_E e)).mpr fun b y ↦ ?_).symm
  rw [evalEdge_apply, inner_singleEdge_right]

/-- On complete edge stalks, `(evalEdge F_E e).adjoint = singleEdge F_E e`. -/
@[simp, grind =]
theorem adjoint_evalEdge [Fintype E] [DecidableEq E] [∀ e, CompleteSpace (F_E e)] (e : E) :
    (evalEdge F_E e).adjoint = singleEdge F_E e := by
  rw [← adjoint_singleEdge F_E e, ContinuousLinearMap.adjoint_adjoint]

end EdgeCoords

end Cochains

/-! ### Directed Network Sheaves and Response Homomorphisms -/

section SheafDefs

/-- A directed cellular sheaf over a directed multigraph `(V, E)` with real inner-product vertex
stalks `F_V v` and edge stalks `F_E e`, equipped with bounded linear restriction maps from the
source and target vertex stalks into each edge stalk. -/
@[ext]
structure DirectedNetworkSheaf {V E : Type*} (F_V : V → Type*) (F_E : E → Type*)
    [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
    [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)] where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Target vertex of each directed edge. -/
  tgt : E → V
  /-- Restriction map from the source stalk `F_V (src e)` to the edge stalk `F_E e`. -/
  srcMap : (e : E) → F_V (src e) →L[ℝ] F_E e
  /-- Restriction map from the target stalk `F_V (tgt e)` to the edge stalk `F_E e`. -/
  tgtMap : (e : E) → F_V (tgt e) →L[ℝ] F_E e

/-- A response sheaf homomorphism attached to a directed network sheaf `F`, pairing bounded linear
source-response maps `srcResp e` and target-response maps `tgtResp e` on each edge `e`. -/
@[ext]
structure ResponseSheafHom {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
    [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
    [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
    (F : DirectedNetworkSheaf F_V F_E) where
  /-- Source-side response map along each edge `e`. -/
  srcResp : (e : E) → F_V (F.src e) →L[ℝ] F_E e
  /-- Target-side response map along each edge `e`. -/
  tgtResp : (e : E) → F_V (F.tgt e) →L[ℝ] F_E e

namespace ResponseSheafHom

variable {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
  (F : DirectedNetworkSheaf F_V F_E)

/-- The reciprocal response homomorphism using both `F.srcMap` and `F.tgtMap`. -/
def reciprocal : ResponseSheafHom F where
  srcResp := F.srcMap
  tgtResp := F.tgtMap

/-- Source response maps of `ResponseSheafHom.reciprocal F` equal `F.srcMap`. -/
@[simp, grind =]
theorem reciprocal_srcResp : (reciprocal F).srcResp = F.srcMap := by rfl

/-- Target response maps of `ResponseSheafHom.reciprocal F` equal `F.tgtMap`. -/
@[simp, grind =]
theorem reciprocal_tgtResp : (reciprocal F).tgtResp = F.tgtMap := by rfl

/-- The causal (one-way) response homomorphism with zero source response and `F.tgtMap` on
targets. -/
def causal : ResponseSheafHom F where
  srcResp := 0
  tgtResp := F.tgtMap

/-- Source response maps of `ResponseSheafHom.causal F` vanish. -/
@[simp, grind =]
theorem causal_srcResp : (causal F).srcResp = 0 := by rfl

/-- Target response maps of `ResponseSheafHom.causal F` equal `F.tgtMap`. -/
@[simp, grind =]
theorem causal_tgtResp : (causal F).tgtResp = F.tgtMap := by rfl

end ResponseSheafHom

end SheafDefs

/-! ### Coboundary, Response Operators, Global Sections, and Adjoints -/

namespace DirectedNetworkSheaf

section Operators

variable {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]

/-- The bounded linear response operator `B_R : C⁰(F) →L[ℝ] C¹(F)` sending `x` to
`e ↦ R.tgtResp e (x (F.tgt e)) - R.srcResp e (x (F.src e))`. -/
def responseOp (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F) :
    ZeroCochain F_V →L[ℝ] OneCochain F_E :=
  (PiLp.continuousLinearEquiv 2 ℝ F_E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun e ↦
      (R.tgtResp e).comp (evalVertex F_V (F.tgt e)) -
        (R.srcResp e).comp (evalVertex F_V (F.src e))

/-- Definitional unfolding of `DirectedNetworkSheaf.responseOp`. -/
theorem responseOp_def (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F) :
    F.responseOp R =
      (PiLp.continuousLinearEquiv 2 ℝ F_E).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun e ↦
          (R.tgtResp e).comp (evalVertex F_V (F.tgt e)) -
            (R.srcResp e).comp (evalVertex F_V (F.src e)) := by rfl

/-- Coordinate evaluation of `F.responseOp R x` on an edge `e : E`. -/
@[simp, grind =]
theorem responseOp_apply (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F)
    (x : ZeroCochain F_V) (e : E) :
    F.responseOp R x e = R.tgtResp e (x (F.tgt e)) - R.srcResp e (x (F.src e)) := by rfl

/-- The sheaf coboundary operator `δ = B_{reciprocal} : C⁰(F) →L[ℝ] C¹(F)`. -/
def coboundary (F : DirectedNetworkSheaf F_V F_E) : ZeroCochain F_V →L[ℝ] OneCochain F_E :=
  F.responseOp (ResponseSheafHom.reciprocal F)

/-- The response operator of `ResponseSheafHom.reciprocal F` is `F.coboundary`. -/
@[simp, grind =]
theorem responseOp_reciprocal (F : DirectedNetworkSheaf F_V F_E) :
    F.responseOp (ResponseSheafHom.reciprocal F) = F.coboundary := by rfl

/-- Coordinate evaluation of the sheaf coboundary `F.coboundary x` on an edge `e : E`. -/
@[simp, grind =]
theorem coboundary_apply (F : DirectedNetworkSheaf F_V F_E) (x : ZeroCochain F_V) (e : E) :
    F.coboundary x e = F.tgtMap e (x (F.tgt e)) - F.srcMap e (x (F.src e)) := by rfl

/-- Coordinate evaluation of the causal response operator `F.responseOp (causal F) x` on `e`. -/
theorem responseOp_causal_apply (F : DirectedNetworkSheaf F_V F_E) (x : ZeroCochain F_V) (e : E) :
    F.responseOp (ResponseSheafHom.causal F) x e = F.tgtMap e (x (F.tgt e)) := by
  simp

/-- The submodule `H⁰(F) = ker δ` of global sections of `F`. -/
def globalSections (F : DirectedNetworkSheaf F_V F_E) : Submodule ℝ (ZeroCochain F_V) :=
  LinearMap.ker F.coboundary.toLinearMap

/-- Definitional unfolding of `DirectedNetworkSheaf.globalSections`. -/
theorem globalSections_def (F : DirectedNetworkSheaf F_V F_E) :
    F.globalSections = LinearMap.ker F.coboundary.toLinearMap := by rfl

/-- A `0`-cochain `x` is a global section iff the source and target restriction maps agree on
every edge. -/
@[grind =]
theorem mem_globalSections_iff (F : DirectedNetworkSheaf F_V F_E) {x : ZeroCochain F_V} :
    x ∈ F.globalSections ↔ ∀ e : E, F.tgtMap e (x (F.tgt e)) = F.srcMap e (x (F.src e)) := by
  rw [globalSections_def, LinearMap.mem_ker]
  change F.coboundary x = 0 ↔ _
  rw [PiLp.ext_iff]
  refine forall_congr' fun e ↦ ?_
  rw [PiLp.zero_apply, coboundary_apply, sub_eq_zero]

/-- A `0`-cochain `x` is a global section iff `F.coboundary x = 0`. -/
theorem mem_globalSections_iff_coboundary_eq_zero (F : DirectedNetworkSheaf F_V F_E)
    {x : ZeroCochain F_V} :
    x ∈ F.globalSections ↔ F.coboundary x = 0 :=
  Iff.rfl

/-- The submodule of global sections `H⁰(F) = ker δ` is closed in `C⁰(F)`. -/
theorem isClosed_globalSections (F : DirectedNetworkSheaf F_V F_E) :
    IsClosed (F.globalSections : Set (ZeroCochain F_V)) := by
  rw [globalSections_def]
  exact isClosed_singleton.preimage F.coboundary.continuous

private lemma inner_singleVertex_dite [DecidableEq V] {v w : V} (u : F_V v) (z : F_V w) :
    ⟪singleVertex F_V v u w, z⟫_ℝ = ⟪u, if h : w = v then h ▸ z else 0⟫_ℝ := by
  by_cases h : w = v
  · subst h
    simp
  · simp [h]

/-- Coordinatewise formula for the adjoint `(F.responseOp R).adjoint y v` over a finite directed
network with complete Hilbert stalks. -/
theorem adjoint_responseOp_apply [Fintype V] [Fintype E] [DecidableEq V]
    [∀ v, CompleteSpace (F_V v)] [∀ e, CompleteSpace (F_E e)]
    (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F)
    (y : OneCochain F_E) (v : V) :
    (F.responseOp R).adjoint y v =
      (∑ e : E, if h : F.tgt e = v then h ▸ (R.tgtResp e).adjoint (y e) else 0) -
        (∑ e : E, if h : F.src e = v then h ▸ (R.srcResp e).adjoint (y e) else 0) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [← inner_singleVertex_left F_V v u ((F.responseOp R).adjoint y),
    ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  simp_rw [responseOp_apply, inner_sub_left, Finset.sum_sub_distrib,
    ← ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_sum,
    inner_singleVertex_dite]

/-- Coordinatewise formula for `(F.responseOp R).adjoint y v` when the vertex stalks are a
constant Hilbert space `H`. -/
theorem adjoint_responseOp_apply_const [Fintype V] [Fintype E] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ e, CompleteSpace (F_E e)]
    (F : DirectedNetworkSheaf (fun _ : V ↦ H) F_E) (R : ResponseSheafHom F)
    (y : OneCochain F_E) (v : V) :
    (F.responseOp R).adjoint y v =
      (∑ e ∈ Finset.univ.filter (fun e ↦ F.tgt e = v), (R.tgtResp e).adjoint (y e)) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ F.src e = v), (R.srcResp e).adjoint (y e)) := by
  rw [F.adjoint_responseOp_apply R y v]
  congr 1 <;>
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp

/-- Coordinatewise formula for the coboundary adjoint `F.coboundary.adjoint y v`. -/
theorem adjoint_coboundary_apply [Fintype V] [Fintype E] [DecidableEq V]
    [∀ v, CompleteSpace (F_V v)] [∀ e, CompleteSpace (F_E e)]
    (F : DirectedNetworkSheaf F_V F_E) (y : OneCochain F_E) (v : V) :
    F.coboundary.adjoint y v =
      (∑ e : E, if h : F.tgt e = v then h ▸ (F.tgtMap e).adjoint (y e) else 0) -
        (∑ e : E, if h : F.src e = v then h ▸ (F.srcMap e).adjoint (y e) else 0) :=
  F.adjoint_responseOp_apply (ResponseSheafHom.reciprocal F) y v

/-- Coordinatewise formula for the causal response adjoint
`(F.responseOp (ResponseSheafHom.causal F)).adjoint y v`. -/
theorem adjoint_responseOp_causal_apply [Fintype V] [Fintype E] [DecidableEq V]
    [∀ v, CompleteSpace (F_V v)] [∀ e, CompleteSpace (F_E e)]
    (F : DirectedNetworkSheaf F_V F_E) (y : OneCochain F_E) (v : V) :
    (F.responseOp (ResponseSheafHom.causal F)).adjoint y v =
      ∑ e : E, if h : F.tgt e = v then h ▸ (F.tgtMap e).adjoint (y e) else 0 := by
  have hzero : ∀ (w : V) (h : w = v), h ▸ (0 : F_V w) = 0 := by
    rintro _ rfl
    rfl
  rw [F.adjoint_responseOp_apply (ResponseSheafHom.causal F) y v]
  simp only [ResponseSheafHom.causal_tgtResp, ResponseSheafHom.causal_srcResp, Pi.zero_apply,
    map_zero, zero_apply]
  have hsum : (∑ e : E, if h : F.src e = v then h ▸ (0 : F_V (F.src e)) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      split_ifs with h
      · exact hzero _ h
      · rfl
  rw [hsum, sub_zero]

end Operators

end DirectedNetworkSheaf

/-! ### Edge-Wise Block-Diagonal Operators and Weighted Quadratic Forms -/

section BlockDiagEdgeOp

variable {E : Type*} {F_E : E → Type*}
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]

/-- Edge-wise block-diagonal continuous linear operator on `OneCochain F_E` acting independently
by `M_e e` on each edge stalk `F_E e`. -/
def blockDiagEdgeOp (M_e : (e : E) → F_E e →L[ℝ] F_E e) :
    OneCochain F_E →L[ℝ] OneCochain F_E :=
  (PiLp.continuousLinearEquiv 2 ℝ F_E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun e ↦ (M_e e).comp (evalEdge F_E e)

/-- Definitional unfolding of `blockDiagEdgeOp`. -/
theorem blockDiagEdgeOp_def (M_e : (e : E) → F_E e →L[ℝ] F_E e) :
    blockDiagEdgeOp M_e =
      (PiLp.continuousLinearEquiv 2 ℝ F_E).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun e ↦ (M_e e).comp (evalEdge F_E e) := by rfl

/-- Evaluating `blockDiagEdgeOp M_e u` at edge `e` returns `M_e e (u e)`. -/
@[simp, grind =]
theorem blockDiagEdgeOp_apply (M_e : (e : E) → F_E e →L[ℝ] F_E e) (u : OneCochain F_E) (e : E) :
    blockDiagEdgeOp M_e u e = M_e e (u e) := by rfl

/-- The block-diagonal operator of identity maps is the identity on `OneCochain F_E`. -/
@[simp, grind =]
theorem blockDiagEdgeOp_one :
    blockDiagEdgeOp (fun e : E ↦ (1 : F_E e →L[ℝ] F_E e)) = 1 := by
  ext u e; rfl

/-- Composition of edge-wise block-diagonal operators is edge-wise composition. -/
theorem blockDiagEdgeOp_comp (M₁ M₂ : (e : E) → F_E e →L[ℝ] F_E e) :
    blockDiagEdgeOp M₁ ∘L blockDiagEdgeOp M₂ = blockDiagEdgeOp (fun e ↦ M₁ e ∘L M₂ e) := by
  ext u e; rfl

/-- Action of `blockDiagEdgeOp M_e` on a single-edge `1`-cochain. -/
@[simp, grind =]
theorem blockDiagEdgeOp_singleEdge [DecidableEq E] (M_e : (e : E) → F_E e →L[ℝ] F_E e)
    (e : E) (b : F_E e) :
    blockDiagEdgeOp M_e (singleEdge F_E e b) = singleEdge F_E e (M_e e b) := by
  ext e'
  by_cases he : e' = e
  · subst he
    simp
  · simp [he]

/-- Injectivity characterization for `blockDiagEdgeOp`. -/
theorem blockDiagEdgeOp_eq_iff {M₁ M₂ : (e : E) → F_E e →L[ℝ] F_E e} :
    blockDiagEdgeOp M₁ = blockDiagEdgeOp M₂ ↔ ∀ e, M₁ e = M₂ e := by
  classical
  refine ⟨fun h e ↦ ?_, fun h ↦ by ext u e; rw [blockDiagEdgeOp_apply, blockDiagEdgeOp_apply, h]⟩
  ext b
  have h1 := congrArg (fun z : OneCochain F_E ↦ z e) (DFunLike.congr_fun h (singleEdge F_E e b))
  simpa using h1

section InnerAndPositivity

variable [Fintype E]

/-- Inner product expansion for `blockDiagEdgeOp M_e` on `OneCochain F_E`. -/
theorem inner_blockDiagEdgeOp (M_e : (e : E) → F_E e →L[ℝ] F_E e) (u v : OneCochain F_E) :
    ⟪u, blockDiagEdgeOp M_e v⟫_ℝ = ∑ e : E, ⟪u e, M_e e (v e)⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [blockDiagEdgeOp_apply]

/-- On complete edge stalks, the adjoint of `blockDiagEdgeOp M_e` is the block-diagonal operator
of edge-wise adjoints. -/
@[simp, grind =]
theorem adjoint_blockDiagEdgeOp [∀ e, CompleteSpace (F_E e)]
    (M_e : (e : E) → F_E e →L[ℝ] F_E e) :
    (blockDiagEdgeOp M_e).adjoint = blockDiagEdgeOp (fun e ↦ (M_e e).adjoint) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  simp only [PiLp.inner_apply, blockDiagEdgeOp_apply]
  exact Finset.sum_congr rfl fun e _ ↦ ContinuousLinearMap.adjoint_inner_left _ _ _

/-- `blockDiagEdgeOp M_e` is self-adjoint iff every edge block `M_e e` is self-adjoint. -/
theorem isSelfAdjoint_blockDiagEdgeOp_iff [∀ e, CompleteSpace (F_E e)]
    {M_e : (e : E) → F_E e →L[ℝ] F_E e} :
    IsSelfAdjoint (blockDiagEdgeOp M_e) ↔ ∀ e, IsSelfAdjoint (M_e e) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_blockDiagEdgeOp, blockDiagEdgeOp_eq_iff]
  simp_rw [ContinuousLinearMap.isSelfAdjoint_iff']

/-- `blockDiagEdgeOp M_e` is positive iff every edge block `M_e e` is positive. -/
theorem isPositive_blockDiagEdgeOp_iff {M_e : (e : E) → F_E e →L[ℝ] F_E e} :
    (blockDiagEdgeOp M_e).IsPositive ↔ ∀ e, (M_e e).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  constructor
  · rintro ⟨hsym, hpos⟩ e
    classical
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · have h := hsym (singleEdge F_E e x) (singleEdge F_E e y)
      simp only [ContinuousLinearMap.coe_coe, blockDiagEdgeOp_singleEdge] at h
      rwa [inner_singleEdge_left, inner_singleEdge_right, singleEdge_apply_same,
        singleEdge_apply_same] at h
    · have h := hpos (singleEdge F_E e x)
      change 0 ≤ ⟪blockDiagEdgeOp M_e (singleEdge F_E e x), singleEdge F_E e x⟫_ℝ at h
      rwa [blockDiagEdgeOp_singleEdge, inner_singleEdge_left, singleEdge_apply_same] at h
  · intro hM
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, blockDiagEdgeOp_apply]
      exact Finset.sum_congr rfl fun e _ ↦ (hM e).isSymmetric _ _
    · change 0 ≤ ⟪blockDiagEdgeOp M_e u, u⟫_ℝ
      rw [real_inner_comm, inner_blockDiagEdgeOp]
      exact Finset.sum_nonneg fun e _ ↦ (hM e).re_inner_nonneg_right (u e)

/-- `blockDiagEdgeOp M_e` is strictly positive iff every edge block `M_e e` is strictly
positive. -/
theorem isStrictlyPositive_blockDiagEdgeOp_iff [∀ e, CompleteSpace (F_E e)]
    {M_e : (e : E) → F_E e →L[ℝ] F_E e} :
    IsStrictlyPositive (blockDiagEdgeOp M_e) ↔ ∀ e, IsStrictlyPositive (M_e e) := by
  constructor
  · intro hM e
    classical
    obtain ⟨hMsa, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hM
    refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
      ⟨isSelfAdjoint_blockDiagEdgeOp_iff.mp hMsa e, c, hc, fun b ↦ ?_⟩
    have hb := hcoer (singleEdge F_E e b)
    rw [singleEdge_apply, PiLp.norm_single, ← singleEdge_apply, blockDiagEdgeOp_singleEdge,
      inner_singleEdge_left, singleEdge_apply_same] at hb
    exact hb
  · intro hM
    refine IsStrictlyPositive.iff_of_unital.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (isPositive_blockDiagEdgeOp_iff.mpr fun e ↦
          ContinuousLinearMap.nonneg_iff_isPositive.mp (hM e).nonneg),
      isUnit_iff_exists.mpr ⟨blockDiagEdgeOp (fun e ↦ Ring.inverse (M_e e)), ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.mul_def, blockDiagEdgeOp_comp]
      have hmul : (fun e ↦ M_e e ∘L Ring.inverse (M_e e)) =
          fun e ↦ (1 : F_E e →L[ℝ] F_E e) := by
        funext e
        exact Ring.mul_inverse_cancel (M_e e) (hM e).isUnit
      rw [hmul, blockDiagEdgeOp_one]
    · rw [ContinuousLinearMap.mul_def, blockDiagEdgeOp_comp]
      have hmul : (fun e ↦ Ring.inverse (M_e e) ∘L M_e e) =
          fun e ↦ (1 : F_E e →L[ℝ] F_E e) := by
        funext e
        exact Ring.inverse_mul_cancel (M_e e) (hM e).isUnit
      rw [hmul, blockDiagEdgeOp_one]

end InnerAndPositivity

end BlockDiagEdgeOp

section WeightedForms

variable {E : Type*} [Fintype E] {F_E : E → Type*}
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]

/-- The `M`-weighted bilinear pairing `⟪u, M v⟫_ℝ` on `1`-cochains. -/
def weightedInner (M : OneCochain F_E →L[ℝ] OneCochain F_E) (u v : OneCochain F_E) : ℝ :=
  ⟪u, M v⟫_ℝ

/-- Evaluation of `weightedInner M u v`. -/
@[grind =]
theorem weightedInner_apply (M : OneCochain F_E →L[ℝ] OneCochain F_E) (u v : OneCochain F_E) :
    weightedInner M u v = ⟪u, M v⟫_ℝ := by rfl

/-- Symmetry of the `M`-weighted pairing when `M` is self-adjoint. -/
theorem weightedInner_symm [∀ e, CompleteSpace (F_E e)]
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : IsSelfAdjoint M)
    (u v : OneCochain F_E) :
    weightedInner M u v = weightedInner M v u := by
  rw [weightedInner_apply, weightedInner_apply]
  conv_lhs => rw [← hM.adjoint_eq]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- The `M`-weighted quadratic form `⟪u, M u⟫_ℝ` on `1`-cochains. -/
def weightedNormSq (M : OneCochain F_E →L[ℝ] OneCochain F_E) (u : OneCochain F_E) : ℝ :=
  ⟪u, M u⟫_ℝ

/-- Evaluation of `weightedNormSq M u`. -/
@[grind =]
theorem weightedNormSq_apply (M : OneCochain F_E →L[ℝ] OneCochain F_E) (u : OneCochain F_E) :
    weightedNormSq M u = ⟪u, M u⟫_ℝ := by rfl

/-- Nonnegativity of `weightedNormSq M u` when `M` is positive. -/
theorem weightedNormSq_nonneg {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : M.IsPositive)
    (u : OneCochain F_E) :
    0 ≤ weightedNormSq M u :=
  hM.re_inner_nonneg_right u

/-- Definiteness of `weightedNormSq M u` when `M` is strictly positive: `⟪u, M u⟫ = 0 ↔ u = 0`. -/
theorem weightedNormSq_eq_zero_iff [∀ e, CompleteSpace (F_E e)]
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : IsStrictlyPositive M)
    {u : OneCochain F_E} :
    weightedNormSq M u = 0 ↔ u = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hu ↦ by simp [weightedNormSq_apply, hu]⟩
  obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hM
  have hzero' : ⟪u, M u⟫_ℝ = 0 := hzero
  have hle : c * ‖u‖ ^ 2 ≤ 0 := by
    simpa [hzero'] using hcoer u
  have hsq : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc
  have hnorm : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.mp hnorm

end WeightedForms

/-! ### Sheaf Laplacians and Directed Laplacians -/

namespace DirectedNetworkSheaf

section Laplacians

variable {V E : Type*} [Fintype V] [Fintype E] {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ v, CompleteSpace (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
  [∀ e, CompleteSpace (F_E e)]

/-- The `M`-weighted sheaf Laplacian `L_F(M) = δ† ∘L M ∘L δ : C⁰(F) →L[ℝ] C⁰(F)`. -/
def sheafLaplacian (F : DirectedNetworkSheaf F_V F_E)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) : ZeroCochain F_V →L[ℝ] ZeroCochain F_V :=
  F.coboundary.adjoint ∘L M ∘L F.coboundary

/-- Definitional unfolding of `DirectedNetworkSheaf.sheafLaplacian`. -/
theorem sheafLaplacian_def (F : DirectedNetworkSheaf F_V F_E)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) :
    F.sheafLaplacian M = F.coboundary.adjoint ∘L M ∘L F.coboundary := by rfl

/-- Applying `F.sheafLaplacian M` to a `0`-cochain `x`. -/
@[simp, grind =]
theorem sheafLaplacian_apply (F : DirectedNetworkSheaf F_V F_E)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) (x : ZeroCochain F_V) :
    F.sheafLaplacian M x = F.coboundary.adjoint (M (F.coboundary x)) := by rfl

/-- The `M`-weighted directed sheaf Laplacian `-(B_R)† ∘L M ∘L δ : C⁰(F) →L[ℝ] C⁰(F)`. -/
def directedLaplacian (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) : ZeroCochain F_V →L[ℝ] ZeroCochain F_V :=
  -((F.responseOp R).adjoint ∘L M ∘L F.coboundary)

/-- Definitional unfolding of `DirectedNetworkSheaf.directedLaplacian`. -/
theorem directedLaplacian_def (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) :
    F.directedLaplacian R M = -((F.responseOp R).adjoint ∘L M ∘L F.coboundary) := by rfl

/-- Applying `F.directedLaplacian R M` to a `0`-cochain `x`. -/
@[simp, grind =]
theorem directedLaplacian_apply (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) (x : ZeroCochain F_V) :
    F.directedLaplacian R M x = -((F.responseOp R).adjoint (M (F.coboundary x))) := by rfl

/-- For the reciprocal response homomorphism, `directedLaplacian` reduces to `-sheafLaplacian`. -/
@[simp, grind =]
theorem directedLaplacian_reciprocal (F : DirectedNetworkSheaf F_V F_E)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) :
    F.directedLaplacian (ResponseSheafHom.reciprocal F) M = -F.sheafLaplacian M := by rfl

/-- The `M`-weighted sheaf Laplacian is self-adjoint whenever `M` is self-adjoint. -/
theorem isSelfAdjoint_sheafLaplacian (F : DirectedNetworkSheaf F_V F_E)
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (F.sheafLaplacian M) := by
  rw [sheafLaplacian_def, ContinuousLinearMap.isSelfAdjoint_iff',
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hM.adjoint_eq, ContinuousLinearMap.comp_assoc]

/-- Quadratic-form identity `⟪x, L_F(M) x⟫ = ⟪δ x, M (δ x)⟫ = weightedNormSq M (δ x)`. -/
theorem inner_sheafLaplacian_self (F : DirectedNetworkSheaf F_V F_E)
    (M : OneCochain F_E →L[ℝ] OneCochain F_E) (x : ZeroCochain F_V) :
    ⟪x, F.sheafLaplacian M x⟫_ℝ = weightedNormSq M (F.coboundary x) := by
  rw [sheafLaplacian_apply, ContinuousLinearMap.adjoint_inner_right, weightedNormSq_apply]

/-- The `M`-weighted sheaf Laplacian is positive whenever `M` is positive. -/
theorem isPositive_sheafLaplacian (F : DirectedNetworkSheaf F_V F_E)
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : M.IsPositive) :
    (F.sheafLaplacian M).IsPositive :=
  hM.adjoint_conj F.coboundary

/-- For strictly positive `M`, `F.sheafLaplacian M x = 0 ↔ F.coboundary x = 0`. -/
theorem sheafLaplacian_eq_zero_iff (F : DirectedNetworkSheaf F_V F_E)
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : IsStrictlyPositive M)
    {x : ZeroCochain F_V} :
    F.sheafLaplacian M x = 0 ↔ F.coboundary x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hnorm : weightedNormSq M (F.coboundary x) = 0 := by
    rw [← F.inner_sheafLaplacian_self M x, hx, inner_zero_right]
  exact (weightedNormSq_eq_zero_iff hM).mp hnorm

/-- Hodge-type kernel identification: `ker (F.sheafLaplacian M) = ker F.coboundary` when `M` is
strictly positive. -/
theorem ker_sheafLaplacian_eq_ker_coboundary (F : DirectedNetworkSheaf F_V F_E)
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : IsStrictlyPositive M) :
    LinearMap.ker (F.sheafLaplacian M).toLinearMap = LinearMap.ker F.coboundary.toLinearMap := by
  ext x
  exact F.sheafLaplacian_eq_zero_iff hM

/-- Hodge-type global-section identification: `ker (F.sheafLaplacian M) = F.globalSections` when
`M` is strictly positive. -/
theorem ker_sheafLaplacian_eq_globalSections (F : DirectedNetworkSheaf F_V F_E)
    {M : OneCochain F_E →L[ℝ] OneCochain F_E} (hM : IsStrictlyPositive M) :
    LinearMap.ker (F.sheafLaplacian M).toLinearMap = F.globalSections :=
  F.ker_sheafLaplacian_eq_ker_coboundary hM

/-- Vertexwise expansion of `F.sheafLaplacian (blockDiagEdgeOp M_e) x v`. -/
theorem sheafLaplacian_blockDiagEdgeOp_apply [DecidableEq V] (F : DirectedNetworkSheaf F_V F_E)
    (M_e : (e : E) → F_E e →L[ℝ] F_E e) (x : ZeroCochain F_V) (v : V) :
    F.sheafLaplacian (blockDiagEdgeOp M_e) x v =
      (∑ e : E, if h : F.tgt e = v then
        h ▸ (F.tgtMap e).adjoint (M_e e (F.tgtMap e (x (F.tgt e)) - F.srcMap e (x (F.src e))))
        else 0) -
      (∑ e : E, if h : F.src e = v then
        h ▸ (F.srcMap e).adjoint (M_e e (F.tgtMap e (x (F.tgt e)) - F.srcMap e (x (F.src e))))
        else 0) := by
  rw [sheafLaplacian_apply, F.adjoint_coboundary_apply]
  simp only [blockDiagEdgeOp_apply, coboundary_apply]

/-- Vertexwise expansion of the general directed Laplacian
`F.directedLaplacian R (blockDiagEdgeOp M_e) x v`. -/
theorem directedLaplacian_blockDiagEdgeOp_apply [DecidableEq V]
    (F : DirectedNetworkSheaf F_V F_E) (R : ResponseSheafHom F)
    (M_e : (e : E) → F_E e →L[ℝ] F_E e) (x : ZeroCochain F_V) (v : V) :
    F.directedLaplacian R (blockDiagEdgeOp M_e) x v =
      -(∑ e : E, if h : F.tgt e = v then
        h ▸ (R.tgtResp e).adjoint (M_e e (F.tgtMap e (x (F.tgt e)) - F.srcMap e (x (F.src e))))
        else 0) +
      (∑ e : E, if h : F.src e = v then
        h ▸ (R.srcResp e).adjoint (M_e e (F.tgtMap e (x (F.tgt e)) - F.srcMap e (x (F.src e))))
        else 0) := by
  rw [directedLaplacian_apply, PiLp.neg_apply, F.adjoint_responseOp_apply, sub_eq_add_neg, neg_add,
    neg_neg]
  simp only [blockDiagEdgeOp_apply, coboundary_apply]

/-- Vertexwise expansion of the causal directed Laplacian
`F.directedLaplacian (ResponseSheafHom.causal F) (blockDiagEdgeOp M_e) x v`. -/
theorem directedLaplacian_causal_blockDiagEdgeOp_apply [DecidableEq V]
    (F : DirectedNetworkSheaf F_V F_E) (M_e : (e : E) → F_E e →L[ℝ] F_E e)
    (x : ZeroCochain F_V) (v : V) :
    F.directedLaplacian (ResponseSheafHom.causal F) (blockDiagEdgeOp M_e) x v =
      -(∑ e : E, if h : F.tgt e = v then
        h ▸ (F.tgtMap e).adjoint (M_e e (F.tgtMap e (x (F.tgt e)) - F.srcMap e (x (F.src e))))
        else 0) := by
  rw [directedLaplacian_apply, PiLp.neg_apply, F.adjoint_responseOp_causal_apply]
  simp only [blockDiagEdgeOp_apply, coboundary_apply]

end Laplacians

end DirectedNetworkSheaf

/-! ### Concrete Finite Witnesses -/

section Witnesses

private def finTwoPathSheaf : DirectedNetworkSheaf (fun _ : Fin 2 ↦ ℝ) (fun _ : Fin 1 ↦ ℝ) where
  src _ := 0
  tgt _ := 1
  srcMap _ := 1
  tgtMap _ := 1

private lemma isStrictlyPositive_one_finOne :
    IsStrictlyPositive (1 : OneCochain (fun _ : Fin 1 ↦ ℝ) →L[ℝ]
      OneCochain (fun _ : Fin 1 ↦ ℝ)) :=
  IsStrictlyPositive.iff_of_unital.mpr
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one, isUnit_one⟩

/-- Active `Fin 2` witness: a non-degenerate directed network sheaf with a strictly positive edge
weight operator `M`, nonzero coboundary and sheaf Laplacian, and a nonzero global section in
`ker (F.sheafLaplacian M) = F.globalSections`. -/
private theorem exists_reciprocal_nontrivial_globalSections_witness_finTwo :
    ∃ (F : DirectedNetworkSheaf (fun _ : Fin 2 ↦ ℝ) (fun _ : Fin 1 ↦ ℝ))
      (M : OneCochain (fun _ : Fin 1 ↦ ℝ) →L[ℝ] OneCochain (fun _ : Fin 1 ↦ ℝ)),
      IsStrictlyPositive M ∧ F.coboundary ≠ 0 ∧ F.sheafLaplacian M ≠ 0 ∧
        (∃ x : ZeroCochain (fun _ : Fin 2 ↦ ℝ),
          x ≠ 0 ∧ x ∈ F.globalSections ∧ F.sheafLaplacian M x = 0) := by
  refine ⟨finTwoPathSheaf, 1, isStrictlyPositive_one_finOne, ?_, ?_, ?_⟩
  · intro h0
    have he := congrArg (fun z : OneCochain (fun _ : Fin 1 ↦ ℝ) ↦ z 0)
      (DFunLike.congr_fun h0 (singleVertex (fun _ : Fin 2 ↦ ℝ) 0 1))
    simp [finTwoPathSheaf] at he
  · intro h0
    have hv := congrArg (fun z : ZeroCochain (fun _ : Fin 2 ↦ ℝ) ↦ z 0)
      (DFunLike.congr_fun h0 (singleVertex (fun _ : Fin 2 ↦ ℝ) 0 1))
    rw [DirectedNetworkSheaf.sheafLaplacian_apply, one_apply_eq_self,
      DirectedNetworkSheaf.adjoint_coboundary_apply] at hv
    simp [finTwoPathSheaf, ContinuousLinearMap.adjoint_one] at hv
  · refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), ?_, ?_, ?_⟩
    · intro h0
      have h00 := congrArg (fun z : ZeroCochain (fun _ : Fin 2 ↦ ℝ) ↦ z 0) h0
      norm_num at h00
    · rw [DirectedNetworkSheaf.mem_globalSections_iff]
      intro e
      simp [finTwoPathSheaf]
    · change WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
        LinearMap.ker (finTwoPathSheaf.sheafLaplacian 1).toLinearMap
      rw [DirectedNetworkSheaf.ker_sheafLaplacian_eq_globalSections finTwoPathSheaf
        isStrictlyPositive_one_finOne, DirectedNetworkSheaf.mem_globalSections_iff]
      intro e
      simp [finTwoPathSheaf]

/-- Witness on `Fin 2` separating the causal directed Laplacian from `-F.sheafLaplacian M` (and
showing `F.directedLaplacian (ResponseSheafHom.causal F) M` fails to be self-adjoint). -/
private theorem exists_causal_directedLaplacian_ne_neg_sheafLaplacian_finTwo :
    ∃ (F : DirectedNetworkSheaf (fun _ : Fin 2 ↦ ℝ) (fun _ : Fin 1 ↦ ℝ))
      (M : OneCochain (fun _ : Fin 1 ↦ ℝ) →L[ℝ] OneCochain (fun _ : Fin 1 ↦ ℝ)),
      IsStrictlyPositive M ∧
        F.directedLaplacian (ResponseSheafHom.causal F) M ≠ -F.sheafLaplacian M ∧
        ¬ IsSelfAdjoint (F.directedLaplacian (ResponseSheafHom.causal F) M) := by
  refine ⟨finTwoPathSheaf, 1, isStrictlyPositive_one_finOne, ?_, ?_⟩
  · intro heq
    have hv := congrArg (fun z : ZeroCochain (fun _ : Fin 2 ↦ ℝ) ↦ z 0)
      (DFunLike.congr_fun heq (singleVertex (fun _ : Fin 2 ↦ ℝ) 0 1))
    rw [DirectedNetworkSheaf.directedLaplacian_apply, neg_apply,
      DirectedNetworkSheaf.sheafLaplacian_apply, PiLp.neg_apply, PiLp.neg_apply,
      one_apply_eq_self, DirectedNetworkSheaf.adjoint_responseOp_apply,
      DirectedNetworkSheaf.adjoint_coboundary_apply] at hv
    simp [finTwoPathSheaf, ContinuousLinearMap.adjoint_one] at hv
  · intro hsa
    have hcomm := congrArg (fun T : ZeroCochain (fun _ : Fin 2 ↦ ℝ) →L[ℝ]
        ZeroCochain (fun _ : Fin 2 ↦ ℝ) ↦
        ⟪singleVertex (fun _ : Fin 2 ↦ ℝ) 1 1,
          T (singleVertex (fun _ : Fin 2 ↦ ℝ) 0 1)⟫_ℝ)
      hsa.adjoint_eq
    rw [ContinuousLinearMap.adjoint_inner_right] at hcomm
    have hL : ⟪(finTwoPathSheaf.directedLaplacian (ResponseSheafHom.causal finTwoPathSheaf) 1)
        (singleVertex (fun _ : Fin 2 ↦ ℝ) 1 1),
        singleVertex (fun _ : Fin 2 ↦ ℝ) 0 1⟫_ℝ = 0 := by
      rw [DirectedNetworkSheaf.directedLaplacian_apply, inner_neg_left, inner_singleVertex_right,
        one_apply_eq_self, DirectedNetworkSheaf.adjoint_responseOp_apply]
      simp [finTwoPathSheaf]
    have hR : ⟪singleVertex (fun _ : Fin 2 ↦ ℝ) 1 1,
        finTwoPathSheaf.directedLaplacian (ResponseSheafHom.causal finTwoPathSheaf) 1
          (singleVertex (fun _ : Fin 2 ↦ ℝ) 0 1)⟫_ℝ = 1 := by
      rw [DirectedNetworkSheaf.directedLaplacian_apply, inner_neg_right, inner_singleVertex_left,
        one_apply_eq_self, DirectedNetworkSheaf.adjoint_responseOp_apply]
      simp [finTwoPathSheaf, ContinuousLinearMap.adjoint_one]
    rw [hL, hR] at hcomm
    norm_num at hcomm

end Witnesses

end PaperLib.NetworkSheaf
