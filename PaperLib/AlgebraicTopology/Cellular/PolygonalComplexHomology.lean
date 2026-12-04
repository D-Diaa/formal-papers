module

public import TauCeti.Combinatorics.PolygonalComplex.Basic
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Coefficients
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Cellular Chain Complex, First Homology, and Universal Coefficients for Polygonal Complexes

This module develops the cellular $1$-cochain calculus, cellular chain complex $(C_2, C_1, C_0)$,
first cellular homology $H_1(C; R)$, orientation isomorphism with
`TauCeti.SerreGraph.incidenceBoundary` and `TauCeti.SerreGraph.IsSpanningForest.cycleBasis`,
rational universal coefficients $\mathbb{Q} \otimes_{\mathbb{Z}} H_1(C; \mathbb{Z}) \simeq
H_1(C; \mathbb{Q})$, finite-dimensionality and Euler–cycle rank identities, and the abelian
cohomology universal coefficient isomorphism
$H^1(C; G) \simeq \mathrm{Hom}(H_1(C; \mathbb{Z}), G)$ for an arbitrary commutative group $G$,
built on `TauCeti.PolygonalComplex`.

## Main definitions

- `PaperLib.PolygonalComplex.dartPath`, `PaperLib.PolygonalComplex.faceBoundary`: oriented dart
  paths and closed polygonal face boundary paths in `C.graph`.
- `PaperLib.PolygonalComplex.Cochain1`, `PaperLib.PolygonalComplex.evalPath`,
  `PaperLib.PolygonalComplex.coboundary0`, `PaperLib.PolygonalComplex.coboundary1`,
  `PaperLib.PolygonalComplex.IsCocycle1`, `PaperLib.PolygonalComplex.IsCoboundary1`: $1$-cochains,
  path holonomy, $0$- and $1$-coboundaries, cocycles, and coboundaries.
- `PaperLib.PolygonalComplex.Chain0`, `PaperLib.PolygonalComplex.dartRel`,
  `PaperLib.PolygonalComplex.Chain1`, `PaperLib.PolygonalComplex.chain1Dart`,
  `PaperLib.PolygonalComplex.Chain2`, `PaperLib.PolygonalComplex.boundary1`,
  `PaperLib.PolygonalComplex.pathChain1`, `PaperLib.PolygonalComplex.faceBoundaryChain1`,
  `PaperLib.PolygonalComplex.boundary2`, `PaperLib.PolygonalComplex.Cycle1`,
  `PaperLib.PolygonalComplex.Boundary1`, `PaperLib.PolygonalComplex.Boundary1Sub`,
  `PaperLib.PolygonalComplex.FirstHomology`, `PaperLib.PolygonalComplex.firstHomologyMk`:
  cellular chain complex and first homology over an arbitrary ring `R`.
- `PaperLib.PolygonalComplex.chain1EquivFinsupp`,
  `PaperLib.PolygonalComplex.cycle1EquivIncidenceKer`: orientation isomorphism with
  `TauCeti.SerreGraph.incidenceBoundary`.
- `PaperLib.PolygonalComplex.firstHomologyBaseChangeRatEquiv`: rational universal coefficients.
- `PaperLib.PolygonalComplex.Cochain1.evalChain1`,
  `PaperLib.PolygonalComplex.Cocycle1Subgroup`,
  `PaperLib.PolygonalComplex.Coboundary1Subgroup`,
  `PaperLib.PolygonalComplex.cohomology1MulEquivHomFirstHomology`: abelian cohomology universal
  coefficient isomorphism $H^1(C; G) \simeq \mathrm{Hom}(H_1(C; \mathbb{Z}), G)$.

## Main results

- `PaperLib.PolygonalComplex.boundary1_comp_boundary2`: chain complex identity
  $\partial_1 \circ \partial_2 = 0$.
- `PaperLib.PolygonalComplex.finrank_cycle1_add_card`,
  `PaperLib.PolygonalComplex.finrank_firstHomology_add_finrank_boundary1Sub`,
  `PaperLib.PolygonalComplex.finrank_firstHomology_le`: cycle rank identity and Betti number
  bounds.
- `PaperLib.PolygonalComplex.isCocycle1_iff_evalChain1_boundary1_eq_one`,
  `PaperLib.PolygonalComplex.isCoboundary1_iff_forall_evalChain1_cycle1_eq_one`,
  `PaperLib.PolygonalComplex.exists_cocycle1_not_isCoboundary1_iff_exists_hom_ne_one`,
  `PaperLib.PolygonalComplex.finrank_firstHomology_pos_iff_exists_cocycle1_not_isCoboundary1`:
  cohomological detection of nontrivial first homology.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §§2.1–2.2, 3.1 (cellular
  homology and the universal coefficient theorem).
- R. Diestel, *Graph Theory*, Springer, 2017, §1.9 (cycle spaces and fundamental cycle bases).
- J. Gallier and D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer,
  2013, Chapter 6 (polygonal complexes).
-/

public section

open scoped TensorProduct
open TauCeti

universe u v w r z

namespace PaperLib.PolygonalComplex

/-! ### 1. Dart Paths, Face Boundaries, and 1-Cochains -/

section Cochain1

variable (C : TauCeti.PolygonalComplex.{u, v, w})

/-- The single-dart path associated with an oriented dart `e` from `u` to `v`. -/
@[expose] def dartPath (e : C.graph.E) {u v : C.graph.V} (hs : C.graph.src e = u)
    (ht : C.graph.tgt e = v) : C.graph.Path u v :=
  Quiver.Hom.toPath ⟨e, hs, ht⟩

private def faceBoundaryPrefix (f : C.Face) :
    (k : ℕ) → (hk : k ≤ C.sides f) →
      C.graph.Path (C.graph.src (C.side f ⟨0, C.sides_pos f⟩))
        (C.graph.src (C.side f ⟨k % C.sides f, Nat.mod_lt _ (C.sides_pos f)⟩))
  | 0, _ =>
      (Quiver.Path.nil : C.graph.Path _ _).cast rfl (by simp)
  | k + 1, hk => by
      have hk' : k < C.sides f := Nat.lt_of_succ_le hk
      have hprev : k % C.sides f = k := Nat.mod_eq_of_lt hk'
      let i : Fin (C.sides f) := ⟨k, hk'⟩
      have ht : C.graph.tgt (C.side f i) =
          C.graph.src (C.side f ⟨(k + 1) % C.sides f, Nat.mod_lt _ (C.sides_pos f)⟩) := by
        rw [C.tgt_side f i]; congr 2; apply Fin.ext; rw [Fin.coe_finRotate_eq_ite]; dsimp only [i]
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact (Nat.mod_eq_of_lt (by omega)).symm
      exact ((faceBoundaryPrefix f k (Nat.le_of_lt hk')).cast rfl (by simp [i, hprev])).cons
        ⟨C.side f i, rfl, ht⟩

private theorem darts_path_cast {a b b' : C.graph.V} (hb : b = b') (q : C.graph.Path a b) :
    SerreGraph.Path.darts C.graph (q.cast rfl hb) = SerreGraph.Path.darts C.graph q := by
  subst hb; rfl

private theorem darts_faceBoundaryPrefix (f : C.Face) :
    ∀ (k : ℕ) (hk : k ≤ C.sides f),
      SerreGraph.Path.darts C.graph (faceBoundaryPrefix C f k hk) = (List.ofFn (C.side f)).take k
  | 0, _ => by
      simp [faceBoundaryPrefix]
  | k + 1, hk => by
      have hk' : k < C.sides f := Nat.lt_of_succ_le hk
      simp only [faceBoundaryPrefix, SerreGraph.Path.darts_cons, darts_path_cast,
        darts_faceBoundaryPrefix f k (Nat.le_of_lt hk')]
      rw [List.take_add_one, List.getElem?_ofFn]; simp [hk']

/-- The closed boundary path of a face `f`, traversing `C.side f 0`, ..., `C.side f (sides f - 1)`
in cyclic order. -/
def faceBoundary (f : C.Face) :
    C.graph.Path (C.graph.src (C.side f ⟨0, C.sides_pos f⟩))
      (C.graph.src (C.side f ⟨0, C.sides_pos f⟩)) :=
  (faceBoundaryPrefix C f (C.sides f) le_rfl).cast rfl (by simp)

/-- The dart list of `faceBoundary C f` is `List.ofFn (C.side f)`. -/
theorem darts_faceBoundary (f : C.Face) :
    SerreGraph.Path.darts C.graph (faceBoundary C f) = List.ofFn (C.side f) := by
  have hcast : ∀ {a b b' : C.graph.V} (hb : b = b') (q : C.graph.Path a b),
      SerreGraph.Path.darts C.graph (q.cast rfl hb) = SerreGraph.Path.darts C.graph q := by
    intro _ _ _ hb _; subst hb; rfl
  rw [faceBoundary, hcast, darts_faceBoundaryPrefix, List.take_of_length_le (by simp)]

variable {C}

/-- A $1$-cochain on a polygonal complex `C` with values in a group `G`: an assignment of elements
of `G` to oriented darts reversing to inverses. -/
@[ext]
structure Cochain1 (C : TauCeti.PolygonalComplex.{u, v, w}) (G : Type z) [Group G] where
  /-- The value of the $1$-cochain on an oriented dart. -/
  toFun : C.graph.E → G
  /-- Reversing a dart inverts the cochain value. -/
  map_rev' : ∀ e : C.graph.E, toFun (C.graph.rev e) = (toFun e)⁻¹

instance (G : Type z) [Group G] : FunLike (Cochain1 C G) C.graph.E G where
  coe α := α.toFun
  coe_injective := fun _ _ h => Cochain1.ext h

/-- Reversing a dart inverts the value of a $1$-cochain. -/
@[simp] theorem Cochain1.map_rev {G : Type z} [Group G] (α : Cochain1 C G) (e : C.graph.E) :
    α (C.graph.rev e) = (α e)⁻¹ :=
  α.map_rev' e

/-- The trivial $1$-cochain assigning `1` to every dart. -/
instance (G : Type z) [Group G] : One (Cochain1 C G) :=
  ⟨⟨fun _ => 1, fun _ => inv_one.symm⟩⟩

@[simp] theorem Cochain1.one_apply {G : Type z} [Group G] (e : C.graph.E) :
    (1 : Cochain1 C G) e = 1 := rfl

/-- Ordered holonomy (path evaluation) of a $1$-cochain along a Serre-graph path. -/
def evalPath {G : Type z} [Group G] (α : Cochain1 C G) {a b : C.graph.V} :
    C.graph.Path a b → G
  | .nil => 1
  | .cons p e => evalPath α p * α e.1

@[simp] theorem evalPath_nil {G : Type z} [Group G] (α : Cochain1 C G) (a : C.graph.V) :
    evalPath α (Quiver.Path.nil : C.graph.Path a a) = 1 := by rfl

@[simp] theorem evalPath_cons {G : Type z} [Group G] (α : Cochain1 C G) {a b c : C.graph.V}
    (p : C.graph.Path a b) (e : @Quiver.Hom C.graph.V C.graph.toQuiver b c) :
    evalPath α (p.cons e) = evalPath α p * α e.1 := by rfl

@[simp] theorem evalPath_toPath {G : Type z} [Group G] (α : Cochain1 C G) {a b : C.graph.V}
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver a b) :
    evalPath α e.toPath = α e.1 := by
  rw [Quiver.Hom.toPath, evalPath_cons, evalPath_nil, one_mul]

@[simp] theorem evalPath_comp {G : Type z} [Group G] (α : Cochain1 C G) {a b c : C.graph.V}
    (p : C.graph.Path a b) (q : C.graph.Path b c) :
    evalPath α (p.comp q) = evalPath α p * evalPath α q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Quiver.Path.comp_cons, evalPath_cons, evalPath_cons, ih, mul_assoc]

@[simp] theorem evalPath_reverse {G : Type z} [Group G] (α : Cochain1 C G) {a b : C.graph.V}
    (p : C.graph.Path a b) : evalPath α p.reverse = (evalPath α p)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [Quiver.Path.reverse, evalPath_comp, evalPath_toPath, C.graph.reverse_val,
        Cochain1.map_rev, ih, evalPath_cons, mul_inv_rev]

@[simp] theorem evalPath_cast {G : Type z} [Group G] (α : Cochain1 C G) {a b a' b' : C.graph.V}
    (ha : a = a') (hb : b = b') (p : C.graph.Path a b) :
    evalPath α (p.cast ha hb) = evalPath α p := by
  subst ha hb; rfl

/-- The $0$-coboundary of a vertex potential `β : C.graph.V → G` on an oriented dart `e`. -/
def coboundary0 {G : Type z} [Group G] (β : C.graph.V → G) : Cochain1 C G where
  toFun e := β (C.graph.src e) * (β (C.graph.tgt e))⁻¹
  map_rev' e := by rw [C.graph.src_rev, C.graph.tgt_rev, mul_inv_rev, inv_inv]

@[simp] theorem coboundary0_apply {G : Type z} [Group G] (β : C.graph.V → G) (e : C.graph.E) :
    coboundary0 (C := C) β e = β (C.graph.src e) * (β (C.graph.tgt e))⁻¹ := by rfl

@[simp] theorem evalPath_coboundary0 {G : Type z} [Group G] (β : C.graph.V → G)
    {a b : C.graph.V} (p : C.graph.Path a b) :
    evalPath (coboundary0 (C := C) β) p = β a * (β b)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rcases e with ⟨d, rfl, rfl⟩
      rw [evalPath_cons, ih, coboundary0_apply, mul_assoc, inv_mul_cancel_left]

/-- The $1$-coboundary of a $1$-cochain `α` on a face `f`: the holonomy along `faceBoundary C f`. -/
@[expose] def coboundary1 {G : Type z} [Group G] (α : Cochain1 C G) (f : C.Face) : G :=
  evalPath α (faceBoundary C f)

theorem coboundary1_eq_evalPath {G : Type z} [Group G] (α : Cochain1 C G) (f : C.Face) :
    coboundary1 α f = evalPath α (faceBoundary C f) := rfl

/-- A $1$-cochain is a $1$-cocycle when its holonomy vanishes along every face boundary. -/
@[expose] def IsCocycle1 {G : Type z} [Group G] (α : Cochain1 C G) : Prop :=
  ∀ f : C.Face, coboundary1 α f = 1

/-- A $1$-cochain is a $1$-coboundary when it equals `coboundary0 β` for some vertex potential. -/
@[expose] def IsCoboundary1 {G : Type z} [Group G] (α : Cochain1 C G) : Prop :=
  ∃ β : C.graph.V → G, α = coboundary0 β

theorem isCocycle1_one {G : Type z} [Group G] : IsCocycle1 (1 : Cochain1 C G) := fun f => by
  have h : ∀ {a b : C.graph.V} (p : C.graph.Path a b), evalPath (1 : Cochain1 C G) p = 1 := by
    intro a b p
    induction p with
    | nil => exact evalPath_nil _ _
    | cons _ _ ih => rw [evalPath_cons, ih, Cochain1.one_apply, one_mul]
  exact h (faceBoundary C f)

theorem isCoboundary1_one {G : Type z} [Group G] : IsCoboundary1 (1 : Cochain1 C G) :=
  ⟨fun _ => 1, Cochain1.ext (funext fun e => by
    change (1 : Cochain1 C G) e = coboundary0 (fun _ => 1) e; simp)⟩

theorem IsCoboundary1.isCocycle1 {G : Type z} [Group G] {α : Cochain1 C G}
    (h : IsCoboundary1 α) : IsCocycle1 α := by
  rcases h with ⟨β, rfl⟩; intro f; rw [coboundary1, evalPath_coboundary0, mul_inv_cancel]

end Cochain1

/-! ### 2. Cellular Chain Complex and First Homology -/

section CellularComplex

variable (C : TauCeti.PolygonalComplex.{u, v, w}) (R : Type r) [Ring R]

/-- The module of cellular $0$-chains on `C` with coefficients in `R`. -/
abbrev Chain0 : Type (max u r) := C.graph.V →₀ R

/-- The dart-reversal submodule identifying `rev e` with `-e` in cellular $1$-chains. -/
noncomputable def dartRel : Submodule R (C.graph.E →₀ R) :=
  Submodule.span R (Set.range fun e : C.graph.E =>
    Finsupp.single e 1 + Finsupp.single (C.graph.rev e) 1)

theorem single_add_single_rev_mem_dartRel (e : C.graph.E) :
    Finsupp.single e (1 : R) + Finsupp.single (C.graph.rev e) 1 ∈ dartRel C R :=
  Submodule.subset_span ⟨e, rfl⟩

/-- The module of cellular $1$-chains on `C` with coefficients in `R`. -/
abbrev Chain1 : Type (max v r) := (C.graph.E →₀ R) ⧸ dartRel C R

/-- The cellular $1$-chain represented by a single oriented dart `e`. -/
noncomputable def chain1Dart (e : C.graph.E) : Chain1 C R :=
  Submodule.Quotient.mk (Finsupp.single e 1)

/-- Reversing a dart negates its cellular $1$-chain class. -/
@[simp, grind =] theorem chain1Dart_rev (e : C.graph.E) :
    chain1Dart C R (C.graph.rev e) = -chain1Dart C R e := by
  refine eq_neg_of_add_eq_zero_left ?_
  change Submodule.Quotient.mk (Finsupp.single (C.graph.rev e) (1 : R) + Finsupp.single e 1) = 0
  rw [add_comm, Submodule.Quotient.mk_eq_zero]; exact single_add_single_rev_mem_dartRel C R e

private theorem single_eq_smul_one {ι : Type*} (e : ι) (a : R) :
    Finsupp.single e a = a • Finsupp.single e (1 : R) := by
  ext e'; by_cases h : e = e' <;> simp [h]

/-- Two `R`-linear maps out of `Chain1 C R` agree whenever they agree on every `chain1Dart`. -/
theorem chain1_lhom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : Chain1 C R →ₗ[R] M}
    (h : ∀ e : C.graph.E, f (chain1Dart C R e) = g (chain1Dart C R e)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := (dartRel C R).mkQ_surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp only [Submodule.mkQ_apply] at ih₁ ih₂; simp [ih₁, ih₂]
  | single e a =>
      change f (Submodule.Quotient.mk (Finsupp.single e a)) =
        g (Submodule.Quotient.mk (Finsupp.single e a))
      rw [single_eq_smul_one, Submodule.Quotient.mk_smul, map_smul, map_smul]
      exact congrArg (a • ·) (h e)

/-- Universal lift of a reversal-antisymmetric function on darts to a linear map out of
`Chain1 C R`. -/
protected noncomputable def chain1Lift {M : Type*} [AddCommGroup M] [Module R M]
    (f : C.graph.E → M) (hf : ∀ e : C.graph.E, f e + f (C.graph.rev e) = 0) :
    Chain1 C R →ₗ[R] M :=
  Submodule.liftQ (dartRel C R) (Finsupp.linearCombination R f) <| by
    rw [dartRel, Submodule.span_le]; rintro _ ⟨e, rfl⟩; simp [hf e]

@[simp] theorem chain1Lift_chain1Dart {M : Type*} [AddCommGroup M] [Module R M]
    (f : C.graph.E → M) (hf : ∀ e : C.graph.E, f e + f (C.graph.rev e) = 0) (e : C.graph.E) :
    PolygonalComplex.chain1Lift C R f hf (chain1Dart C R e) = f e := by
  simp [PolygonalComplex.chain1Lift, chain1Dart]

/-- The module of cellular $2$-chains on `C` with coefficients in `R`. -/
abbrev Chain2 : Type (max w r) := C.Face →₀ R

/-- The cellular boundary map $\partial_1 : C_1(C; R) \to C_0(C; R)$ sending `e` to
`tgt e - src e`. -/
noncomputable def boundary1 : Chain1 C R →ₗ[R] Chain0 C R :=
  PolygonalComplex.chain1Lift C R
    (fun e => Finsupp.single (C.graph.tgt e) 1 - Finsupp.single (C.graph.src e) 1)
    fun e => by simp only [C.graph.tgt_rev, C.graph.src_rev]; abel

@[simp, grind =] theorem boundary1_chain1Dart (e : C.graph.E) :
    boundary1 C R (chain1Dart C R e) =
      Finsupp.single (C.graph.tgt e) 1 - Finsupp.single (C.graph.src e) 1 :=
  chain1Lift_chain1Dart C R _ _ e

/-- The cellular $1$-chain traversed by a Serre-graph edge path `p`. -/
noncomputable def pathChain1 {a b : C.graph.V} : C.graph.Path a b → Chain1 C R
  | .nil => 0
  | .cons p e => pathChain1 p + chain1Dart C R e.1

@[simp, grind =] theorem pathChain1_nil (a : C.graph.V) :
    pathChain1 C R (Quiver.Path.nil : C.graph.Path a a) = 0 := by rfl

@[simp, grind =] theorem pathChain1_cons {a b c : C.graph.V} (p : C.graph.Path a b)
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver b c) :
    pathChain1 C R (p.cons e) = pathChain1 C R p + chain1Dart C R e.1 := by rfl

@[simp, grind =] theorem pathChain1_toPath {a b : C.graph.V}
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver a b) :
    pathChain1 C R e.toPath = chain1Dart C R e.1 := by
  rw [Quiver.Hom.toPath, pathChain1_cons, pathChain1_nil, zero_add]

@[simp, grind =] theorem pathChain1_dartPath (e : C.graph.E) {a b : C.graph.V}
    (hs : C.graph.src e = a) (ht : C.graph.tgt e = b) :
    pathChain1 C R (dartPath C e hs ht) = chain1Dart C R e :=
  pathChain1_toPath C R ⟨e, hs, ht⟩

@[simp, grind =] theorem pathChain1_comp {a b c : C.graph.V}
    (p : C.graph.Path a b) (q : C.graph.Path b c) :
    pathChain1 C R (p.comp q) = pathChain1 C R p + pathChain1 C R q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Quiver.Path.comp_cons, pathChain1_cons, pathChain1_cons, ih, add_assoc]

@[simp, grind =] theorem pathChain1_reverse {a b : C.graph.V} (p : C.graph.Path a b) :
    pathChain1 C R p.reverse = -pathChain1 C R p := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [Quiver.Path.reverse, pathChain1_comp, pathChain1_toPath, C.graph.reverse_val,
        chain1Dart_rev, ih, pathChain1_cons]; abel

@[simp] theorem pathChain1_cast {a b a' b' : C.graph.V} (ha : a = a') (hb : b = b')
    (p : C.graph.Path a b) : pathChain1 C R (p.cast ha hb) = pathChain1 C R p := by
  subst ha hb; rfl

theorem pathChain1_eq_sum_darts {a b : C.graph.V} (p : C.graph.Path a b) :
    pathChain1 C R p = ((SerreGraph.Path.darts C.graph p).map (chain1Dart C R)).sum := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [pathChain1_cons, SerreGraph.Path.darts_cons, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]

/-- The cellular boundary of `pathChain1 C R p` is `δ_b - δ_a`. -/
@[simp, grind =] theorem boundary1_pathChain1 {a b : C.graph.V} (p : C.graph.Path a b) :
    boundary1 C R (pathChain1 C R p) = Finsupp.single b 1 - Finsupp.single a 1 := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rcases e with ⟨d, rfl, rfl⟩; rw [pathChain1_cons, map_add, ih, boundary1_chain1Dart]; abel

/-- The cellular $1$-chain along the boundary path of a face `f`. -/
noncomputable def faceBoundaryChain1 (f : C.Face) : Chain1 C R :=
  pathChain1 C R (faceBoundary C f)

private theorem list_sum_map_ofFn {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (g : Fin n → M), ((List.ofFn g).map id).sum = ∑ i : Fin n, g i
  | 0, _ => by simp
  | _ + 1, g => by
      rw [List.ofFn_succ, List.map_cons, List.sum_cons, id_eq, Fin.sum_univ_succ,
        list_sum_map_ofFn (fun i => g i.succ)]

theorem faceBoundaryChain1_eq_sum_side (f : C.Face) :
    faceBoundaryChain1 C R f = ∑ i : Fin (C.sides f), chain1Dart C R (C.side f i) := by
  rw [faceBoundaryChain1, pathChain1_eq_sum_darts, darts_faceBoundary]
  simpa [List.map_ofFn, Function.comp_def] using
    list_sum_map_ofFn (fun i : Fin (C.sides f) => chain1Dart C R (C.side f i))

@[simp] theorem boundary1_faceBoundaryChain1 (f : C.Face) :
    boundary1 C R (faceBoundaryChain1 C R f) = 0 := by
  rw [faceBoundaryChain1, boundary1_pathChain1, sub_self]

/-- The cellular boundary map $\partial_2 : C_2(C; R) \to C_1(C; R)$ sending each face to
`faceBoundaryChain1 C R f`. -/
noncomputable def boundary2 : Chain2 C R →ₗ[R] Chain1 C R :=
  Finsupp.linearCombination R (faceBoundaryChain1 C R)

@[simp, grind =] theorem boundary2_single (f : C.Face) (a : R) :
    boundary2 C R (Finsupp.single f a) = a • faceBoundaryChain1 C R f := by
  rw [boundary2, Finsupp.linearCombination_single]

/-- The cellular chain complex identity $\partial_1 \circ \partial_2 = 0$. -/
theorem boundary1_comp_boundary2 : (boundary1 C R).comp (boundary2 C R) = 0 := by
  apply Finsupp.lhom_ext; intro f a; simp [boundary2_single, map_smul]

@[simp] theorem boundary1_boundary2 (c : Chain2 C R) : boundary1 C R (boundary2 C R c) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    congrArg (fun l : Chain2 C R →ₗ[R] Chain0 C R => l c) (boundary1_comp_boundary2 C R)

/-- The $R$-submodule of cellular $1$-cycles $Z_1(C; R) = \ker \partial_1$. -/
noncomputable abbrev Cycle1 : Submodule R (Chain1 C R) := LinearMap.ker (boundary1 C R)

theorem mem_cycle1_iff (x : Chain1 C R) : x ∈ Cycle1 C R ↔ boundary1 C R x = 0 :=
  LinearMap.mem_ker

/-- The $R$-submodule of cellular $1$-boundaries $B_1(C; R) = \mathrm{im}\, \partial_2$. -/
noncomputable abbrev Boundary1 : Submodule R (Chain1 C R) :=
  LinearMap.range (boundary2 C R)

theorem mem_boundary1_iff (x : Chain1 C R) :
    x ∈ Boundary1 C R ↔ ∃ c : Chain2 C R, boundary2 C R c = x := LinearMap.mem_range

/-- Every cellular $1$-boundary is a cellular $1$-cycle. -/
theorem boundary1_le_cycle1 : Boundary1 C R ≤ Cycle1 C R := by
  intro x hx; obtain ⟨c, rfl⟩ := (mem_boundary1_iff C R x).mp hx
  exact (mem_cycle1_iff C R _).mpr (boundary1_boundary2 C R c)

/-- The submodule of $1$-boundaries inside `Cycle1 C R`. -/
noncomputable abbrev Boundary1Sub : Submodule R (Cycle1 C R) :=
  (Boundary1 C R).comap (Cycle1 C R).subtype

/-- The first cellular homology module $H_1(C; R) = Z_1(C; R) / B_1(C; R)$. -/
abbrev FirstHomology : Type (max v r) := Cycle1 C R ⧸ Boundary1Sub C R

/-- Canonical quotient projection $Z_1(C; R) \to H_1(C; R)$. -/
noncomputable abbrev firstHomologyMk : Cycle1 C R →ₗ[R] FirstHomology C R :=
  (Boundary1Sub C R).mkQ

theorem firstHomologyMk_eq_zero_iff (z : Cycle1 C R) :
    firstHomologyMk C R z = 0 ↔ (z : Chain1 C R) ∈ Boundary1 C R :=
  (Submodule.Quotient.mk_eq_zero (Boundary1Sub C R)).trans Iff.rfl

theorem firstHomologyMk_surjective : Function.Surjective (firstHomologyMk C R) :=
  (Boundary1Sub C R).mkQ_surjective

variable {C R}

theorem pathChain1_closed_mem_cycle1 {a : C.graph.V} (p : C.graph.Path a a) :
    pathChain1 C R p ∈ Cycle1 C R :=
  (mem_cycle1_iff C R _).mpr (by rw [boundary1_pathChain1, sub_self])

theorem faceBoundaryChain1_mem_boundary1 (f : C.Face) :
    faceBoundaryChain1 C R f ∈ Boundary1 C R :=
  (mem_boundary1_iff C R _).mpr ⟨Finsupp.single f 1, by simp⟩

end CellularComplex

/-! ### 3. Orientation Bridge to `SerreGraph.cycleBasis` and Dimension Bounds -/

section OrientationBridge

/-- Every Serre graph admits an orientation choosing exactly one dart from each reverse pair. -/
theorem exists_isOrientation (Γ : SerreGraph.{u, v}) : ∃ O : Set Γ.E, Γ.IsOrientation O := by
  classical
  let rep : Γ.GeomEdge → Γ.E := fun x => (Γ.toGeomEdge_surjective x).choose
  have hrep : ∀ x, Γ.toGeomEdge (rep x) = x := fun x => (Γ.toGeomEdge_surjective x).choose_spec
  refine ⟨{e : Γ.E | rep (Γ.toGeomEdge e) = e}, (Γ.isOrientation_iff _).mpr fun e => ?_⟩
  have hmem : rep (Γ.toGeomEdge e) = e ∨ rep (Γ.toGeomEdge e) = Γ.rev e :=
    (Γ.toGeomEdge_eq_toGeomEdge_iff).mp (hrep (Γ.toGeomEdge e)).symm
  change rep (Γ.toGeomEdge e) = e ↔ rep (Γ.toGeomEdge (Γ.rev e)) ≠ Γ.rev e
  rw [Γ.toGeomEdge_rev e]
  exact ⟨fun he hre => Γ.rev_ne e (he.symm.trans hre).symm, hmem.resolve_right⟩

/-- Any orientation `O` is in bijection with the geometric edges `Γ.GeomEdge`. -/
noncomputable def geomEdgeEquivOfIsOrientation {Γ : SerreGraph.{u, v}} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) : O ≃ Γ.GeomEdge where
  toFun e := Γ.toGeomEdge e.1
  invFun x := by
    classical
    let r := (Γ.toGeomEdge_surjective x).choose
    exact if h : r ∈ O then ⟨r, h⟩
      else ⟨Γ.rev r, (SerreGraph.IsOrientation.mem_rev_iff Γ hO r).mpr h⟩
  left_inv e := by
    classical
    dsimp only
    set r := (Γ.toGeomEdge_surjective (Γ.toGeomEdge e.1)).choose
    have hr_spec : Γ.toGeomEdge r = Γ.toGeomEdge e.1 :=
      (Γ.toGeomEdge_surjective (Γ.toGeomEdge e.1)).choose_spec
    have hc : r = e.1 ∨ r = Γ.rev e.1 := (Γ.toGeomEdge_eq_toGeomEdge_iff).mp hr_spec.symm
    split_ifs with hr
    · exact Subtype.ext (hc.resolve_right fun h =>
        absurd (h ▸ hr) (SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2))
    · refine Subtype.ext ?_
      change Γ.rev r = e.1
      rw [hc.resolve_left fun h => absurd (h ▸ e.2) hr, Γ.rev_rev]
  right_inv x := by
    classical
    dsimp only
    set r := (Γ.toGeomEdge_surjective x).choose
    have hr_spec : Γ.toGeomEdge r = x := (Γ.toGeomEdge_surjective x).choose_spec
    split_ifs
    · exact hr_spec
    · rw [Γ.toGeomEdge_rev]; exact hr_spec

@[simp] theorem geomEdgeEquivOfIsOrientation_apply {Γ : SerreGraph.{u, v}} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (e : O) :
    geomEdgeEquivOfIsOrientation hO e = Γ.toGeomEdge e.1 := by rfl

/-- The simple support graph of an orientation equals the support graph of all darts. -/
theorem supportGraph_eq_univ_of_isOrientation {Γ : SerreGraph.{u, v}} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) : Γ.supportGraph O = Γ.supportGraph Set.univ := by
  ext x y
  rw [SerreGraph.supportGraph_adj, SerreGraph.supportGraph_adj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨e, _, hs, ht⟩ | ⟨e, _, hs, ht⟩)
    · exact Or.inl ⟨e, Set.mem_univ _, hs, ht⟩
    · exact Or.inr ⟨e, Set.mem_univ _, hs, ht⟩
  · rintro (⟨e, _, hs, ht⟩ | ⟨e, _, hs, ht⟩) <;> by_cases he : e ∈ O
    · exact Or.inl ⟨e, he, hs, ht⟩
    · exact Or.inr ⟨Γ.rev e, (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he,
        by rw [Γ.src_rev, ht], by rw [Γ.tgt_rev, hs]⟩
    · exact Or.inr ⟨e, he, hs, ht⟩
    · exact Or.inl ⟨Γ.rev e, (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he,
        by rw [Γ.src_rev, ht], by rw [Γ.tgt_rev, hs]⟩

section Chain1FinsuppEquiv

variable {C : TauCeti.PolygonalComplex.{u, v, w}} {R : Type r} [Ring R]
variable {O : Set C.graph.E}

private noncomputable def dartToOrientChain (hO : C.graph.IsOrientation O)
    (e : C.graph.E) : O →₀ R := by
  classical
  exact if h : e ∈ O then Finsupp.single ⟨e, h⟩ 1
    else -Finsupp.single ⟨C.graph.rev e, (SerreGraph.IsOrientation.mem_rev_iff _ hO e).mpr h⟩ 1

private theorem dartToOrientChain_rev (hO : C.graph.IsOrientation O) (e : C.graph.E) :
    dartToOrientChain (C := C) (R := R) hO (C.graph.rev e) =
      -dartToOrientChain (C := C) (R := R) hO e := by
  classical
  by_cases he : e ∈ O
  · have hre : C.graph.rev e ∉ O :=
      SerreGraph.IsOrientation.rev_notMem_of_mem C.graph hO e he
    simp only [dartToOrientChain]; split_ifs
    congr 2; exact Subtype.ext (C.graph.rev_rev e)
  · have hre : C.graph.rev e ∈ O := (SerreGraph.IsOrientation.mem_rev_iff _ hO e).mpr he
    simp only [dartToOrientChain]; split_ifs; rw [neg_neg]

private noncomputable def orientToFunLinear (hO : C.graph.IsOrientation O) :
    Chain1 C R →ₗ[R] (O →₀ R) :=
  PolygonalComplex.chain1Lift C R (dartToOrientChain (R := R) hO) fun e => by
    rw [dartToOrientChain_rev, add_neg_cancel]

/-- An orientation `O` identifies `Chain1 C R` linearly with `O →₀ R`. -/
noncomputable def chain1EquivFinsupp (hO : C.graph.IsOrientation O) :
    Chain1 C R ≃ₗ[R] (O →₀ R) :=
  let invFun : (O →₀ R) →ₗ[R] Chain1 C R :=
    (dartRel C R).mkQ.comp (Finsupp.lmapDomain R R (Subtype.val : O → C.graph.E))
  LinearEquiv.ofLinearMap (orientToFunLinear hO) invFun
    (by
      apply Finsupp.lhom_ext; intro e a
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Submodule.mkQ_apply]
      rw [single_eq_smul_one, Submodule.Quotient.mk_smul, ← chain1Dart, map_smul,
        orientToFunLinear, chain1Lift_chain1Dart, dartToOrientChain]
      split_ifs with he
      · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      · exact absurd e.2 he)
    (by
      apply chain1_lhom_ext; intro e
      simp only [LinearMap.comp_apply, LinearMap.id_apply, orientToFunLinear,
        chain1Lift_chain1Dart, dartToOrientChain]
      split_ifs with he
      · simp [invFun, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, chain1Dart]
      · simp only [map_neg, invFun, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Submodule.mkQ_apply]
        rw [← chain1Dart, chain1Dart_rev, neg_neg])

@[simp] theorem chain1EquivFinsupp_chain1Dart_of_mem (hO : C.graph.IsOrientation O)
    {e : C.graph.E} (he : e ∈ O) :
    chain1EquivFinsupp (C := C) (R := R) hO (chain1Dart C R e) = Finsupp.single ⟨e, he⟩ 1 := by
  classical
  change orientToFunLinear hO (chain1Dart C R e) = _
  rw [orientToFunLinear, chain1Lift_chain1Dart, dartToOrientChain]; split_ifs; rfl

@[simp] theorem chain1EquivFinsupp_chain1Dart_of_notMem (hO : C.graph.IsOrientation O)
    {e : C.graph.E} (he : e ∉ O) :
    chain1EquivFinsupp (C := C) (R := R) hO (chain1Dart C R e) =
      -Finsupp.single ⟨C.graph.rev e, (SerreGraph.IsOrientation.mem_rev_iff _ hO e).mpr he⟩ 1 := by
  classical
  change orientToFunLinear hO (chain1Dart C R e) = _
  rw [orientToFunLinear, chain1Lift_chain1Dart, dartToOrientChain]; split_ifs; rfl

@[simp] theorem chain1EquivFinsupp_symm_single (hO : C.graph.IsOrientation O) (e : O) (a : R) :
    (chain1EquivFinsupp (C := C) (R :=
      R) hO).symm (Finsupp.single e a) = a • chain1Dart C R e.1 := by
  change (dartRel C R).mkQ (Finsupp.lmapDomain R R Subtype.val (Finsupp.single e a)) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Submodule.mkQ_apply,
    single_eq_smul_one, Submodule.Quotient.mk_smul, chain1Dart]

/-- Under `chain1EquivFinsupp hO`, `boundary1` corresponds to `SerreGraph.incidenceBoundary`. -/
theorem boundary1_comp_chain1EquivFinsupp_symm (hO : C.graph.IsOrientation O) :
    (boundary1 C R).comp (chain1EquivFinsupp (C := C) (R := R) hO).symm.toLinearMap =
      C.graph.incidenceBoundary O R := by
  apply Finsupp.lhom_ext; intro e a
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, chain1EquivFinsupp_symm_single, map_smul,
    boundary1_chain1Dart, SerreGraph.incidenceBoundary_single]

theorem incidenceBoundary_comp_chain1EquivFinsupp (hO : C.graph.IsOrientation O) :
    (C.graph.incidenceBoundary O R).comp (chain1EquivFinsupp (C := C) (R := R) hO).toLinearMap =
      boundary1 C R := by
  rw [← boundary1_comp_chain1EquivFinsupp_symm hO, LinearMap.comp_assoc]; simp

/-- An orientation `O` identifies `Cycle1 C R` with `(C.graph.incidenceBoundary O R).ker`. -/
noncomputable def cycle1EquivIncidenceKer (hO : C.graph.IsOrientation O) :
    Cycle1 C R ≃ₗ[R] (C.graph.incidenceBoundary O R).ker :=
  (chain1EquivFinsupp (C := C) (R := R) hO).ofSubmodules
    (Cycle1 C R) (C.graph.incidenceBoundary O R).ker <| by
    refine SetLike.coe_injective ?_; ext y
    change y ∈ (Cycle1 C R).map _ ↔ y ∈ (C.graph.incidenceBoundary O R).ker
    rw [Submodule.mem_map_equiv, mem_cycle1_iff, LinearMap.mem_ker]
    exact (congrArg (fun l : (O →₀ R) →ₗ[R] Chain0 C R => l y)
      (boundary1_comp_chain1EquivFinsupp_symm (C := C) (R := R) hO)).symm ▸ Iff.rfl

@[simp] theorem cycle1EquivIncidenceKer_apply_val (hO : C.graph.IsOrientation O) (c : Cycle1 C R) :
    (cycle1EquivIncidenceKer (C := C) (R := R) hO c).1 = chain1EquivFinsupp hO c.1 := by rfl

@[simp] theorem cycle1EquivIncidenceKer_symm_apply_val (hO : C.graph.IsOrientation O)
    (c : (C.graph.incidenceBoundary O R).ker) :
    ((cycle1EquivIncidenceKer (C := C) (R := R) hO).symm c).1 =
      (chain1EquivFinsupp hO).symm c.1 := by rfl

end Chain1FinsuppEquiv

section FinitenessAndRank

/-- When `C.graph.E` is finite, `Chain1 C R` is finitely generated over any ring `R`. -/
instance instModuleFiniteChain1 (C : TauCeti.PolygonalComplex.{u, v, w}) (R : Type r) [Ring R]
    [Finite C.graph.E] : Module.Finite R (Chain1 C R) :=
  Module.Finite.quotient R (dartRel C R)

/-- When `C.graph.E` is finite and `R` is Noetherian, `FirstHomology C R` is finitely generated
(without requiring `C.Face` to be finite). -/
instance instModuleFiniteFirstHomology (C : TauCeti.PolygonalComplex.{u, v, w}) (R : Type r)
    [Ring R] [IsNoetherianRing R] [Finite C.graph.E] :
    Module.Finite R (FirstHomology C R) :=
  have : Module.Finite R (Cycle1 C R) := Module.IsNoetherian.finite R (Cycle1 C R)
  Module.Finite.quotient R (Boundary1Sub C R)

/-- Graph cycle rank identity:
`finrank R (Cycle1 C R) + |V| = |GeomEdge| + |ConnectedComponent|`. -/
theorem finrank_cycle1_add_card (C : TauCeti.PolygonalComplex.{u, v, w}) (R : Type r)
    [Ring R] [StrongRankCondition R] [Finite C.graph.V] [Finite C.graph.E] :
    Module.finrank R (Cycle1 C R) + Nat.card C.graph.V =
      Nat.card C.graph.GeomEdge +
        Nat.card (C.graph.supportGraph Set.univ).ConnectedComponent := by
  obtain ⟨O, hO⟩ := exists_isOrientation C.graph
  rw [LinearEquiv.finrank_eq (cycle1EquivIncidenceKer (C := C) (R := R) hO),
    C.graph.finrank_ker_incidenceBoundary_add_card,
    Nat.card_congr (geomEdgeEquivOfIsOrientation hO),
    supportGraph_eq_univ_of_isOrientation hO]

theorem finrank_firstHomology_add_finrank_boundary1Sub (C : TauCeti.PolygonalComplex.{u, v, w})
    (K : Type r) [DivisionRing K] [Finite C.graph.E] :
    Module.finrank K (FirstHomology C K) + Module.finrank K (Boundary1Sub C K) =
      Module.finrank K (Cycle1 C K) :=
  have : Module.Finite K (Cycle1 C K) := Module.IsNoetherian.finite K (Cycle1 C K)
  Submodule.finrank_quotient_add_finrank (Boundary1Sub C K)

/-- For a complex with no faces, the first homology rank equals the cycle space rank. -/
theorem finrank_firstHomology_eq_of_isEmpty_face (C : TauCeti.PolygonalComplex.{u, v, w})
    (K : Type r) [DivisionRing K] [IsEmpty C.Face] :
    Module.finrank K (FirstHomology C K) = Module.finrank K (Cycle1 C K) := by
  have hbot : Boundary1Sub C K = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    obtain ⟨c, hc⟩ := (mem_boundary1_iff C K z.1).mp hz
    have hc0 : c = 0 := by ext f; exact IsEmpty.false f |>.elim
    subst hc0; rw [map_zero] at hc; exact Subtype.ext hc.symm
  exact LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot (Boundary1Sub C K) hbot)

theorem finrank_firstHomology_le_cycle1 (C : TauCeti.PolygonalComplex.{u, v, w})
    (K : Type r) [DivisionRing K] [Finite C.graph.E] :
    Module.finrank K (FirstHomology C K) ≤ Module.finrank K (Cycle1 C K) := by
  rw [← finrank_firstHomology_add_finrank_boundary1Sub C K]; exact Nat.le_add_right _ _

/-- Upper bound on the Betti number $\dim_K H_1(C; K)$ via geometric edges. -/
theorem finrank_firstHomology_le (C : TauCeti.PolygonalComplex.{u, v, w})
    (K : Type r) [DivisionRing K] [Finite C.graph.E] :
    Module.finrank K (FirstHomology C K) ≤ Nat.card C.graph.GeomEdge := by
  obtain ⟨O, hO⟩ := exists_isOrientation C.graph
  have : Finite C.graph.GeomEdge :=
    Finite.of_surjective C.graph.toGeomEdge C.graph.toGeomEdge_surjective
  have : Fintype O := Fintype.ofFinite O
  have : Fintype C.graph.GeomEdge := Fintype.ofFinite C.graph.GeomEdge
  refine (finrank_firstHomology_le_cycle1 C K).trans
    ((Submodule.finrank_le (Cycle1 C K)).trans_eq ?_)
  rw [LinearEquiv.finrank_eq (chain1EquivFinsupp (C := C) (R := K) hO),
    Module.finrank_finsupp_self, Fintype.card_congr (geomEdgeEquivOfIsOrientation hO),
    Nat.card_eq_fintype_card]

theorem finrank_firstHomology_add_card_le (C : TauCeti.PolygonalComplex.{u, v, w})
    (K : Type r) [DivisionRing K] [Finite C.graph.V] [Finite C.graph.E] :
    Module.finrank K (FirstHomology C K) + Nat.card C.graph.V ≤
      Nat.card C.graph.GeomEdge +
        Nat.card (C.graph.supportGraph Set.univ).ConnectedComponent :=
  (Nat.add_le_add_right (finrank_firstHomology_le_cycle1 C K) _).trans_eq
    (finrank_cycle1_add_card C K)

end FinitenessAndRank

end OrientationBridge

/-! ### 4. Rational Base Change -/

section RationalBaseChange

variable (C : TauCeti.PolygonalComplex.{u, v, w})

/-- Canonical scalar-extension map `Chain1 C ℤ →ₗ[ℤ] Chain1 C ℚ`. -/
noncomputable def castChain1Rat : Chain1 C ℤ →ₗ[ℤ] Chain1 C ℚ :=
  PolygonalComplex.chain1Lift C ℤ (chain1Dart C ℚ) fun e => by rw [chain1Dart_rev, add_neg_cancel]

@[simp] theorem castChain1Rat_chain1Dart (e : C.graph.E) :
    castChain1Rat C (chain1Dart C ℤ e) = chain1Dart C ℚ e :=
  chain1Lift_chain1Dart C ℤ _ _ e

theorem castChain1Rat_pathChain1 {a b : C.graph.V} (p : C.graph.Path a b) :
    castChain1Rat C (pathChain1 C ℤ p) = pathChain1 C ℚ p := by
  induction p with
  | nil => simp
  | cons p e ih => simp [map_add, ih]

theorem castChain1Rat_faceBoundaryChain1 (f : C.Face) :
    castChain1Rat C (faceBoundaryChain1 C ℤ f) = faceBoundaryChain1 C ℚ f := by
  rw [faceBoundaryChain1, faceBoundaryChain1, castChain1Rat_pathChain1]

theorem castChain1Rat_boundary2 (c : Chain2 C ℤ) :
    castChain1Rat C (boundary2 C ℤ c) = boundary2 C ℚ (c.mapRange Int.cast Int.cast_zero) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
      simp only [Finsupp.mapRange_add (f := (Int.cast : ℤ → ℚ)) Int.cast_add, map_add, ih₁, ih₂]
  | single f n =>
      simp only [boundary2_single, map_zsmul, Finsupp.mapRange_single,
        castChain1Rat_faceBoundaryChain1, Int.cast_smul_eq_zsmul]

theorem boundary1_castChain1Rat (x : Chain1 C ℤ) :
    boundary1 C ℚ (castChain1Rat C x) = (boundary1 C ℤ x).mapRange Int.cast Int.cast_zero := by
  have heq : ((boundary1 C ℚ).restrictScalars ℤ).comp (castChain1Rat C) =
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)).toIntLinearMap.comp (boundary1 C ℤ) := by
    apply chain1_lhom_ext; intro e
    simp [boundary1_chain1Dart, Finsupp.mapRange_sub, Finsupp.mapRange_single]
  exact congrArg (fun l : Chain1 C ℤ →ₗ[ℤ] Chain0 C ℚ => l x) heq

theorem castChain1Rat_injective : Function.Injective (castChain1Rat C) := by
  obtain ⟨O, hO⟩ := exists_isOrientation C.graph
  have heq : ((chain1EquivFinsupp (C := C) (R := ℚ) hO).toLinearMap.restrictScalars ℤ).comp
      (castChain1Rat C) =
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)).toIntLinearMap.comp
        (chain1EquivFinsupp (C := C) (R := ℤ) hO).toLinearMap := by
    apply chain1_lhom_ext; intro e
    by_cases he : e ∈ O
    · simp [chain1EquivFinsupp_chain1Dart_of_mem hO he]
    · have hneg (x : O →₀ ℤ) :
          (-x).mapRange (Int.cast : ℤ → ℚ) Int.cast_zero =
            -(x.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero) := by ext d; simp
      simp [chain1EquivFinsupp_chain1Dart_of_notMem hO he, hneg]
  intro x₁ x₂ hx
  have h1 : (chain1EquivFinsupp (C := C) (R := ℤ) hO x₁).mapRange (Int.cast : ℤ → ℚ) Int.cast_zero =
      (chain1EquivFinsupp (C := C) (R := ℤ) hO x₂).mapRange (Int.cast : ℤ → ℚ) Int.cast_zero := by
    have ha := congrArg (fun l : Chain1 C ℤ →ₗ[ℤ] (O →₀ ℚ) => l x₁) heq
    have hb := congrArg (fun l : Chain1 C ℤ →ₗ[ℤ] (O →₀ ℚ) => l x₂) heq
    exact ha.symm.trans ((congrArg (chain1EquivFinsupp (C := C) (R := ℚ) hO) hx).trans hb)
  apply (chain1EquivFinsupp (C := C) (R := ℤ) hO).injective
  ext e; exact Int.cast_injective (DFunLike.congr_fun h1 e)

/-- Canonical scalar-extension map on cellular $1$-cycles `Cycle1 C ℤ →ₗ[ℤ] Cycle1 C ℚ`. -/
protected noncomputable def castCycle1Rat : Cycle1 C ℤ →ₗ[ℤ] Cycle1 C ℚ where
  toFun z := ⟨castChain1Rat C z.1, (mem_cycle1_iff C ℚ _).mpr <| by
    rw [boundary1_castChain1Rat, (mem_cycle1_iff C ℤ _).mp z.2, Finsupp.mapRange_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Canonical scalar-extension map `FirstHomology C ℤ →ₗ[ℤ] FirstHomology C ℚ`. -/
noncomputable def castFirstHomologyRat : FirstHomology C ℤ →ₗ[ℤ] FirstHomology C ℚ :=
  Submodule.liftQ (Boundary1Sub C ℤ)
    (((firstHomologyMk C ℚ).restrictScalars ℤ).comp (PolygonalComplex.castCycle1Rat C)) <| by
    rintro z ⟨c, hc⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      firstHomologyMk_eq_zero_iff]
    exact ⟨c.mapRange Int.cast Int.cast_zero,
      (castChain1Rat_boundary2 C c).symm.trans (congrArg (castChain1Rat C) hc)⟩

theorem castFirstHomologyRat_mk (z : Cycle1 C ℤ) :
    castFirstHomologyRat C (firstHomologyMk C ℤ z) =
      firstHomologyMk C ℚ (PolygonalComplex.castCycle1Rat C z) := by rfl

private theorem exists_pos_nat_smul_finsupp_eq_mapRange {ι : Type*} (c : ι →₀ ℚ) :
    ∃ (D : ℕ) (cℤ : ι →₀ ℤ), 0 < D ∧ (D : ℚ) • c = cℤ.mapRange Int.cast Int.cast_zero := by
  classical
  let D : ℕ := ∏ i ∈ c.support, (c i).den
  have hDpos : 0 < D := by
    change 0 < ∏ i ∈ c.support, (c i).den
    induction c.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact Nat.mul_pos (c a).pos ih
  let f : ι → ℤ := fun i => if i ∈ c.support then ((D / (c i).den : ℕ) : ℤ) * (c i).num else 0
  let cℤ : ι →₀ ℤ := Finsupp.onFinset c.support f fun i hi => by
    by_contra hnot; simp only [f, hnot, ite_false] at hi; exact hi rfl
  refine ⟨D, cℤ, hDpos, ?_⟩
  ext i
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  change (D : ℚ) * c i = (cℤ i : ℚ)
  by_cases hi : i ∈ c.support
  · have hmul : D = (D / (c i).den) * (c i).den :=
      (Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hi)).symm
    have hden : ((c i).den : ℚ) * c i = ((c i).num : ℚ) := by
      have hne : ((c i).den : ℚ) ≠ 0 := mod_cast (c i).den_nz
      conv_lhs => rhs; rw [← Rat.num_div_den (c i)]
      exact mul_div_cancel₀ _ hne
    simp only [cℤ, Finsupp.onFinset_apply, f]
    split_ifs
    simp only [Int.cast_mul, Int.cast_natCast]
    conv_lhs => rw [hmul, Nat.cast_mul, mul_assoc, hden]
  · have hci : c i = 0 := Finsupp.notMem_support_iff.mp hi
    by_cases hs : i ∈ c.support
    · exact absurd hs hi
    · simp [cℤ, f, hci]

private theorem exists_inv_nat_tmul {M : Type*} [AddCommGroup M] (t : ℚ ⊗[ℤ] M) :
    ∃ (D : ℕ) (m : M), 0 < D ∧ t = (D : ℚ)⁻¹ ⊗ₜ[ℤ] m := by
  induction t using TensorProduct.inductionOn with
  | tmul q m =>
      refine ⟨q.den, q.num • m, q.pos, ?_⟩
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den]
  | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨D₁, m₁, hD₁, rfl⟩ := ih₁
      obtain ⟨D₂, m₂, hD₂, rfl⟩ := ih₂
      have hne1 : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁.ne'
      have hne2 : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₂.ne'
      have h1 : ((D₁ : ℚ)⁻¹) = (D₂ : ℤ) • ((D₁ * D₂ : ℕ) : ℚ)⁻¹ := by
        rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, mul_inv]; field_simp
      have h2 : ((D₂ : ℚ)⁻¹) = (D₁ : ℤ) • ((D₁ * D₂ : ℕ) : ℚ)⁻¹ := by
        rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, mul_inv]; field_simp
      refine ⟨D₁ * D₂, (D₂ : ℤ) • m₁ + (D₁ : ℤ) • m₂, Nat.mul_pos hD₁ hD₂, ?_⟩
      rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, h1, h2]

/-- When `castFirstHomologyRat C x = 0`, `x` is torsion in `FirstHomology C ℤ`. -/
theorem exists_pos_nsmul_eq_zero_of_castFirstHomologyRat_eq_zero
    {x : FirstHomology C ℤ} (hx : castFirstHomologyRat C x = 0) :
    ∃ N : ℕ, 0 < N ∧ N • x = 0 := by
  obtain ⟨z, rfl⟩ := firstHomologyMk_surjective C ℤ x
  rw [castFirstHomologyRat_mk, firstHomologyMk_eq_zero_iff] at hx
  obtain ⟨c₂, hc₂⟩ := hx
  change boundary2 C ℚ c₂ = castChain1Rat C z.1 at hc₂
  obtain ⟨N, c₂ℤ, hNpos, hN⟩ := exists_pos_nat_smul_finsupp_eq_mapRange c₂
  have hchain : castChain1Rat C ((N : ℤ) • z.1) = castChain1Rat C (boundary2 C ℤ c₂ℤ) := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ (N : ℤ) (castChain1Rat C z.1), Int.cast_natCast,
      ← hc₂, ← map_smul, hN, castChain1Rat_boundary2]
  refine ⟨N, hNpos, ?_⟩
  rw [← natCast_zsmul, ← map_zsmul, firstHomologyMk_eq_zero_iff]
  exact ⟨c₂ℤ, (castChain1Rat_injective C hchain).symm⟩

private noncomputable def ratBaseChangeHom :
    ℚ ⊗[ℤ] FirstHomology C ℤ →ₗ[ℚ] FirstHomology C ℚ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun q := ((LinearMap.lsmul ℚ (FirstHomology C ℚ) q).restrictScalars ℤ).comp
        (castFirstHomologyRat C)
      map_add' _ _ := by ext x; simp
      map_smul' a q := by ext x; simp [mul_smul] }

/-- Rational Universal Coefficients Theorem:
$\mathbb{Q} \otimes_{\mathbb{Z}} H_1(C; \mathbb{Z}) \simeq_{\mathbb{Q}} H_1(C; \mathbb{Q})$. -/
noncomputable def firstHomologyBaseChangeRatEquiv :
    ℚ ⊗[ℤ] FirstHomology C ℤ ≃ₗ[ℚ] FirstHomology C ℚ :=
  LinearEquiv.ofBijective (ratBaseChangeHom C)
    ⟨by
      rw [injective_iff_map_eq_zero]; intro t ht
      obtain ⟨D, x, hDpos, rfl⟩ := exists_inv_nat_tmul t
      change (D : ℚ)⁻¹ • castFirstHomologyRat C x = 0 at ht
      have hDne : (D : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hDpos.ne')
      obtain ⟨N, hNpos, hNx⟩ := exists_pos_nsmul_eq_zero_of_castFirstHomologyRat_eq_zero C
        ((smul_eq_zero.mp ht).resolve_left hDne)
      have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      have hdiv : ((D : ℚ)⁻¹) = (N : ℤ) • ((N * D : ℕ) : ℚ)⁻¹ := by
        rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, mul_inv]; field_simp
      rw [hdiv, TensorProduct.smul_tmul, natCast_zsmul, hNx, TensorProduct.tmul_zero],
    by
      intro y
      obtain ⟨z, rfl⟩ := firstHomologyMk_surjective C ℚ y
      obtain ⟨c, hc⟩ := (dartRel C ℚ).mkQ_surjective z.1
      obtain ⟨D, cℤ, hDpos, hD⟩ := exists_pos_nat_smul_finsupp_eq_mapRange c
      let xℤ : Chain1 C ℤ := (dartRel C ℤ).mkQ cℤ
      have hx : castChain1Rat C xℤ = (D : ℚ) • z.1 := by
        have hlift : castChain1Rat C xℤ =
            (dartRel C ℚ).mkQ (cℤ.mapRange Int.cast Int.cast_zero) := by
          clear hD hc; induction cℤ using Finsupp.induction_linear with
          | zero => simp [xℤ]
          | add a b ih₁ ih₂ =>
              simp only [xℤ, map_add,
                Finsupp.mapRange_add (f := (Int.cast : ℤ → ℚ)) Int.cast_add] at ih₁ ih₂ ⊢
              rw [ih₁, ih₂]
          | single e n =>
              simp only [xℤ, Submodule.mkQ_apply, Finsupp.mapRange_single]
              rw [single_eq_smul_one (R := ℤ), Submodule.Quotient.mk_smul, ← chain1Dart,
                map_zsmul, castChain1Rat_chain1Dart, single_eq_smul_one (R := ℚ),
                Submodule.Quotient.mk_smul, ← chain1Dart, Int.cast_smul_eq_zsmul ℚ]
        rw [hlift, ← hD, map_smul, hc]
      have hxcyc : xℤ ∈ Cycle1 C ℤ := by
        rw [mem_cycle1_iff]
        have hb : (boundary1 C ℤ xℤ).mapRange (Int.cast : ℤ → ℚ) Int.cast_zero = 0 := by
          rw [← boundary1_castChain1Rat, hx, map_smul, (mem_cycle1_iff C ℚ _).mp z.2, smul_zero]
        ext v; exact Int.cast_injective (DFunLike.congr_fun hb v)
      refine ⟨(D : ℚ)⁻¹ ⊗ₜ[ℤ] firstHomologyMk C ℤ ⟨xℤ, hxcyc⟩, ?_⟩
      change (D : ℚ)⁻¹ • castFirstHomologyRat C (firstHomologyMk C ℤ ⟨xℤ, hxcyc⟩) = _
      rw [castFirstHomologyRat_mk]
      have hDeq : firstHomologyMk C ℚ (PolygonalComplex.castCycle1Rat C ⟨xℤ, hxcyc⟩) =
          (D : ℚ) • firstHomologyMk C ℚ z := by
        rw [← map_smul]; exact congrArg (firstHomologyMk C ℚ) (Subtype.ext hx)
      rw [hDeq, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hDpos.ne'), one_smul]⟩

@[simp] theorem firstHomologyBaseChangeRatEquiv_tmul (q : ℚ) (x : FirstHomology C ℤ) :
    firstHomologyBaseChangeRatEquiv C (q ⊗ₜ[ℤ] x) = q • castFirstHomologyRat C x := by
  change ratBaseChangeHom C (q ⊗ₜ[ℤ] x) = q • castFirstHomologyRat C x
  rw [ratBaseChangeHom, TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

end RationalBaseChange

/-! ### 5. Abelian Cohomology Pairing and Universal Coefficient Theorem -/

section AbelianUniversalCoefficients

section Pairing

variable {C : TauCeti.PolygonalComplex.{u, v, w}} {G : Type z} [CommGroup G]

private noncomputable def evalChain1Add (α : Cochain1 C G) : Chain1 C ℤ →ₗ[ℤ] Additive G :=
  PolygonalComplex.chain1Lift C ℤ (fun e => Additive.ofMul (α e)) fun e => by
    change Additive.ofMul (α e * α (C.graph.rev e)) = 0
    rw [α.map_rev, mul_inv_cancel, ofMul_one]

/-- Evaluation pairing of an abelian $1$-cochain `α : Cochain1 C G` against integral cellular
$1$-chains, as a group homomorphism `Multiplicative (Chain1 C ℤ) →* G`. -/
noncomputable def Cochain1.evalChain1 (α : Cochain1 C G) :
    Multiplicative (Chain1 C ℤ) →* G where
  toFun x := Additive.toMul (evalChain1Add α (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul]

@[simp, grind =] theorem Cochain1.evalChain1_chain1Dart (α : Cochain1 C G) (e : C.graph.E) :
    α.evalChain1 (Multiplicative.ofAdd (chain1Dart C ℤ e)) = α e := by
  simp [Cochain1.evalChain1, evalChain1Add]

@[simp, grind =] theorem Cochain1.evalChain1_pathChain1 (α : Cochain1 C G)
    {a b : C.graph.V} (p : C.graph.Path a b) :
    α.evalChain1 (Multiplicative.ofAdd (pathChain1 C ℤ p)) = evalPath α p := by
  induction p with
  | nil => rfl
  | cons p e ih => rw [pathChain1_cons, ofAdd_add, map_mul, ih, Cochain1.evalChain1_chain1Dart,
    evalPath_cons]

@[simp, grind =] theorem Cochain1.evalChain1_faceBoundaryChain1 (α : Cochain1 C G) (f : C.Face) :
    α.evalChain1 (Multiplicative.ofAdd (faceBoundaryChain1 C ℤ f)) = coboundary1 α f := by
  rw [faceBoundaryChain1, Cochain1.evalChain1_pathChain1, coboundary1]

/-- A $1$-cochain into an abelian group `G` is a $1$-cocycle iff its `evalChain1` pairing
vanishes on `Boundary1 C ℤ`. -/
theorem isCocycle1_iff_evalChain1_boundary1_eq_one (α : Cochain1 C G) :
    IsCocycle1 α ↔ ∀ c ∈ Boundary1 C ℤ, α.evalChain1 (Multiplicative.ofAdd c) = 1 := by
  constructor
  · intro hα c hc
    obtain ⟨d, rfl⟩ := (mem_boundary1_iff C ℤ c).mp hc; clear hc
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d₁ d₂ ih₁ ih₂ => rw [map_add, ofAdd_add, map_mul, ih₁, ih₂, mul_one]
    | single f n =>
        rw [boundary2_single, ofAdd_zsmul, map_zpow,
          Cochain1.evalChain1_faceBoundaryChain1, hα f, one_zpow]
  · intro hc f; rw [← Cochain1.evalChain1_faceBoundaryChain1]
    exact hc (faceBoundaryChain1 C ℤ f) (faceBoundaryChain1_mem_boundary1 f)

private noncomputable def evalVertex0Add (β : C.graph.V → G) : Chain0 C ℤ →ₗ[ℤ] Additive G :=
  Finsupp.linearCombination ℤ fun v => Additive.ofMul (β v)

private theorem evalChain1Add_coboundary0 (β : C.graph.V → G) :
    evalChain1Add (coboundary0 (C := C) β) =
      -(evalVertex0Add β).comp (boundary1 C ℤ) := by
  apply chain1_lhom_ext; intro e
  simp only [evalChain1Add, chain1Lift_chain1Dart, LinearMap.neg_apply,
    LinearMap.comp_apply, boundary1_chain1Dart, coboundary0_apply]
  change Additive.ofMul (β (C.graph.src e) * (β (C.graph.tgt e))⁻¹) =
    -(evalVertex0Add β (Finsupp.single (C.graph.tgt e) 1 - Finsupp.single (C.graph.src e) 1))
  simp only [evalVertex0Add, map_sub, Finsupp.linearCombination_single, one_smul]
  change Additive.ofMul (β (C.graph.src e) * (β (C.graph.tgt e))⁻¹) =
    -(Additive.ofMul (β (C.graph.tgt e)) - Additive.ofMul (β (C.graph.src e)))
  rw [sub_eq_add_neg, neg_add, neg_neg, ← ofMul_inv, ← ofMul_mul, mul_comm]

private noncomputable def walkToPath {S : Set C.graph.E} :
    ∀ {a b : C.graph.V}, (C.graph.supportGraph S).Walk a b → C.graph.Path a b
  | _, _, .nil => .nil
  | a, _, .cons (v := b) hadj w => by
      classical
      have hex : ∃ e : C.graph.E, C.graph.src e = a ∧ C.graph.tgt e = b := by
        rcases (C.graph.supportGraph_adj S a b).mp hadj with
          ⟨_, ⟨e, _, hs, ht⟩ | ⟨e, _, hs, ht⟩⟩
        · exact ⟨e, hs, ht⟩
        · exact ⟨C.graph.rev e, by rw [C.graph.src_rev, ht], by rw [C.graph.tgt_rev, hs]⟩
      exact (dartPath C hex.choose hex.choose_spec.1 hex.choose_spec.2).comp (walkToPath w)

/-- An abelian $1$-cochain `α` is a $1$-coboundary iff `evalChain1` vanishes on all integral
$1$-cycles (without any connectedness hypothesis). -/
theorem isCoboundary1_iff_forall_evalChain1_cycle1_eq_one (α : Cochain1 C G) :
    IsCoboundary1 α ↔ ∀ c : Cycle1 C ℤ, α.evalChain1 (Multiplicative.ofAdd c.1) = 1 := by
  constructor
  · rintro ⟨β, rfl⟩ c
    have h := congrArg (fun l : Chain1 C ℤ →ₗ[ℤ] Additive G => l c.1)
      (evalChain1Add_coboundary0 (C := C) β)
    dsimp [Cochain1.evalChain1]
    rw [h, LinearMap.neg_apply, LinearMap.comp_apply,
      (mem_cycle1_iff C ℤ c.1).mp c.2, map_zero, neg_zero, toMul_zero]
  · intro hc
    classical
    let H := C.graph.supportGraph Set.univ
    let rep : C.graph.V → C.graph.V := fun v => (H.connectedComponentMk v).exists_rep.choose
    have hreach : ∀ v : C.graph.V, H.Reachable (rep v) v := fun v =>
      SimpleGraph.ConnectedComponent.exact (H.connectedComponentMk v).exists_rep.choose_spec
    let p : ∀ v : C.graph.V, C.graph.Path (rep v) v := fun v => walkToPath (hreach v).some
    refine ⟨fun v => (evalPath α (p v))⁻¹, ?_⟩
    ext e
    have huv : H.Reachable (C.graph.src e) (C.graph.tgt e) := by
      by_cases h : C.graph.src e = C.graph.tgt e
      · rw [h]
      · exact ((C.graph.supportGraph_adj Set.univ _ _).mpr
          ⟨h, Or.inl ⟨e, Set.mem_univ _, rfl, rfl⟩⟩).reachable
    have hrep : rep (C.graph.src e) = rep (C.graph.tgt e) := by
      dsimp [rep]; rw [SimpleGraph.ConnectedComponent.eq.mpr huv]
    let q : C.graph.Path (rep (C.graph.src e)) (rep (C.graph.src e)) :=
      ((p (C.graph.src e)).cons (C.graph.dart e)).comp
        ((p (C.graph.tgt e)).cast hrep.symm rfl).reverse
    have hq1 : evalPath α q = 1 := by
      rw [← Cochain1.evalChain1_pathChain1]
      exact hc ⟨pathChain1 C ℤ q, pathChain1_closed_mem_cycle1 q⟩
    rw [evalPath_comp, evalPath_cons, SerreGraph.dart_val, evalPath_reverse, evalPath_cast] at hq1
    change α e = coboundary0 (fun v => (evalPath α (p v))⁻¹) e
    rw [coboundary0_apply]
    have hmul := congrArg (fun x => (evalPath α (p (C.graph.src e)))⁻¹ * x *
      evalPath α (p (C.graph.tgt e))) hq1
    simpa [mul_assoc] using hmul

/-- Universal cycle-vanishing criterion for abelian $1$-coboundaries (without connectedness). -/
theorem isCoboundary1_iff_evalChain1_cycle1_eq_one (α : Cochain1 C G) :
    IsCoboundary1 α ↔
      IsCocycle1 α ∧ ∀ c : Cycle1 C ℤ, α.evalChain1 (Multiplicative.ofAdd c.1) = 1 :=
  ⟨fun h => ⟨h.isCocycle1, (isCoboundary1_iff_forall_evalChain1_cycle1_eq_one α).mp h⟩,
    fun h => (isCoboundary1_iff_forall_evalChain1_cycle1_eq_one α).mpr h.2⟩

end Pairing

section CohomologyGroup

variable (C : TauCeti.PolygonalComplex.{u, v, w}) (G : Type z) [CommGroup G]

/-- Pointwise `CommGroup` structure on `Cochain1 C G` when `G` is commutative. -/
instance instCommGroupCochain1 : CommGroup (Cochain1 C G) where
  mul α₁ α₂ := ⟨fun e => α₁ e * α₂ e, fun e => by
    rw [α₁.map_rev, α₂.map_rev, mul_inv_rev, mul_comm]⟩
  inv α := ⟨fun e => (α e)⁻¹, fun e => by rw [α.map_rev, inv_inv]⟩
  div α₁ α₂ := ⟨fun e => α₁ e / α₂ e, fun e => by
    simp only [α₁.map_rev, α₂.map_rev, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm]⟩
  mul_assoc _ _ _ := by ext e; exact mul_assoc _ _ _
  one_mul _ := by ext e; exact one_mul _
  mul_one _ := by ext e; exact mul_one _
  inv_mul_cancel _ := by ext e; exact inv_mul_cancel _
  mul_comm _ _ := by ext e; exact mul_comm _ _
  div_eq_mul_inv _ _ := by ext e; exact div_eq_mul_inv _ _

section GroupHomLemmas

variable {C G}

@[simp, grind =] theorem Cochain1.mul_apply (α₁ α₂ : Cochain1 C G) (e : C.graph.E) :
    (α₁ * α₂) e = α₁ e * α₂ e := rfl

@[simp, grind =] theorem Cochain1.inv_apply (α : Cochain1 C G) (e : C.graph.E) :
    α⁻¹ e = (α e)⁻¹ := rfl

@[simp, grind =] theorem Cochain1.div_apply (α₁ α₂ : Cochain1 C G) (e : C.graph.E) :
    (α₁ / α₂) e = α₁ e / α₂ e := rfl

@[simp] theorem evalPath_mul (α₁ α₂ : Cochain1 C G) {a b : C.graph.V} (p : C.graph.Path a b) :
    evalPath (α₁ * α₂) p = evalPath α₁ p * evalPath α₂ p := by
  induction p with
  | nil => simp
  | cons p e ih => simp [evalPath_cons, ih, mul_mul_mul_comm]

@[simp] theorem evalPath_inv (α : Cochain1 C G) {a b : C.graph.V} (p : C.graph.Path a b) :
    evalPath α⁻¹ p = (evalPath α p)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih => simp [evalPath_cons, ih, mul_inv_rev, mul_comm]

@[simp] theorem coboundary1_mul (α₁ α₂ : Cochain1 C G) (f : C.Face) :
    coboundary1 (α₁ * α₂) f = coboundary1 α₁ f * coboundary1 α₂ f := by
  rw [coboundary1, coboundary1, coboundary1, evalPath_mul]

@[simp] theorem coboundary1_inv (α : Cochain1 C G) (f : C.Face) :
    coboundary1 α⁻¹ f = (coboundary1 α f)⁻¹ := by
  rw [coboundary1, coboundary1, evalPath_inv]

@[simp] theorem Cochain1.evalChain1_one (x : Multiplicative (Chain1 C ℤ)) :
    (1 : Cochain1 C G).evalChain1 x = 1 := by
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨c, rfl⟩ := (dartRel C ℤ).mkQ_surjective y
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, ofAdd_add, map_mul, ih₁, ih₂, mul_one]
  | single e n =>
      rw [single_eq_smul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← chain1Dart,
        ofAdd_zsmul, map_zpow, Cochain1.evalChain1_chain1Dart, Cochain1.one_apply, one_zpow]

@[simp] theorem Cochain1.evalChain1_mul (α₁ α₂ : Cochain1 C G) (x : Multiplicative (Chain1 C ℤ)) :
    (α₁ * α₂).evalChain1 x = α₁.evalChain1 x * α₂.evalChain1 x := by
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨c, rfl⟩ := (dartRel C ℤ).mkQ_surjective y
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ofAdd_add, map_mul, ih₁, ih₂]; ac_rfl
  | single e n =>
      rw [single_eq_smul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← chain1Dart,
        ofAdd_zsmul]
      simp only [map_zpow, Cochain1.evalChain1_chain1Dart, Cochain1.mul_apply, mul_zpow]

@[simp] theorem Cochain1.evalChain1_inv (α : Cochain1 C G) (x : Multiplicative (Chain1 C ℤ)) :
    α⁻¹.evalChain1 x = (α.evalChain1 x)⁻¹ := by
  have h := Cochain1.evalChain1_mul α⁻¹ α x
  rw [inv_mul_cancel, Cochain1.evalChain1_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end GroupHomLemmas

/-- The subgroup `Z¹(C, G) ≤ Cochain1 C G` of abelian $1$-cocycles. -/
def Cocycle1Subgroup : Subgroup (Cochain1 C G) where
  carrier := {α | IsCocycle1 α}
  one_mem' := isCocycle1_one
  mul_mem' h₁ h₂ f := by rw [coboundary1_mul, h₁ f, h₂ f, mul_one]
  inv_mem' h f := by rw [coboundary1_inv, h f, inv_one]

@[simp] theorem mem_cocycle1Subgroup_iff (α : Cochain1 C G) :
    α ∈ Cocycle1Subgroup C G ↔ IsCocycle1 α := Iff.rfl

/-- The subgroup `B¹(C, G) ≤ Z¹(C, G)` of abelian $1$-coboundaries. -/
def Coboundary1Subgroup : Subgroup (Cocycle1Subgroup C G) where
  carrier := {α | IsCoboundary1 α.1}
  one_mem' := isCoboundary1_one
  mul_mem' := by
    rintro ⟨α₁, _⟩ ⟨α₂, _⟩ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
    refine ⟨β₁ * β₂, ?_⟩
    ext e
    change α₁ e * α₂ e = coboundary0 (β₁ * β₂) e
    rw [congrArg (fun α : Cochain1 C G => α e) h₁, congrArg (fun α : Cochain1 C G => α e) h₂,
      coboundary0_apply, coboundary0_apply, coboundary0_apply, Pi.mul_apply, Pi.mul_apply,
      mul_inv_rev, mul_comm (β₂ (C.graph.tgt e))⁻¹]
    ac_rfl
  inv_mem' := by
    rintro ⟨α, _⟩ ⟨β, h⟩
    refine ⟨β⁻¹, ?_⟩
    ext e
    change (α e)⁻¹ = coboundary0 β⁻¹ e
    rw [congrArg (fun ω : Cochain1 C G => ω e) h, coboundary0_apply, coboundary0_apply,
      Pi.inv_apply, Pi.inv_apply, mul_inv_rev, inv_inv, mul_comm]

@[simp] theorem mem_coboundary1Subgroup_iff (α : Cocycle1Subgroup C G) :
    α ∈ Coboundary1Subgroup C G ↔ IsCoboundary1 α.1 := Iff.rfl

private noncomputable def cocycleToFirstHomologyHom :
    Cocycle1Subgroup C G →* (Multiplicative (FirstHomology C ℤ) →* G) where
  toFun α :=
    let evalCyc : Cycle1 C ℤ →ₗ[ℤ] Additive G :=
      (evalChain1Add α.1).comp (Cycle1 C ℤ).subtype
    have hker : Boundary1Sub C ℤ ≤ LinearMap.ker evalCyc := fun c hc => by
      rw [LinearMap.mem_ker]
      have hev : α.1.evalChain1 (Multiplicative.ofAdd c.1) = 1 :=
        (isCocycle1_iff_evalChain1_boundary1_eq_one α.1).mp α.2 c.1 hc
      simpa [Cochain1.evalChain1, evalCyc] using congrArg Additive.ofMul hev
    let evalH : FirstHomology C ℤ →ₗ[ℤ] Additive G :=
      Submodule.liftQ (Boundary1Sub C ℤ) evalCyc hker
    { toFun x := Additive.toMul (evalH (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' x y := by simp [toAdd_mul] }
  map_one' := by
    ext x; obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨c, rfl⟩ := firstHomologyMk_surjective C ℤ z
    change Additive.toMul (evalChain1Add (1 : Cochain1 C G) c.1) = 1
    simpa [Cochain1.evalChain1] using
      Cochain1.evalChain1_one (C := C) (G := G) (Multiplicative.ofAdd c.1)
  map_mul' α₁ α₂ := by
    ext x; obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨c, rfl⟩ := firstHomologyMk_surjective C ℤ z
    change Additive.toMul (evalChain1Add (α₁.1 * α₂.1) c.1) =
      Additive.toMul (evalChain1Add α₁.1 c.1) *
        Additive.toMul (evalChain1Add α₂.1 c.1)
    simpa [Cochain1.evalChain1] using
      Cochain1.evalChain1_mul α₁.1 α₂.1 (Multiplicative.ofAdd c.1)

private theorem cocycleToFirstHomologyHom_mk (α : Cocycle1Subgroup C G) (z : Cycle1 C ℤ) :
    cocycleToFirstHomologyHom C G α
        (Multiplicative.ofAdd (firstHomologyMk C ℤ z)) =
      α.1.evalChain1 (Multiplicative.ofAdd z.1) := rfl

private noncomputable def cohomology1ToHomFirstHomology :
    (Cocycle1Subgroup C G ⧸ Coboundary1Subgroup C G) →*
      (Multiplicative (FirstHomology C ℤ) →* G) :=
  QuotientGroup.lift (Coboundary1Subgroup C G) (cocycleToFirstHomologyHom C G)
    fun α hα => by
      rw [MonoidHom.mem_ker]; ext x
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨c, rfl⟩ := firstHomologyMk_surjective C ℤ z
      change cocycleToFirstHomologyHom C G α
        (Multiplicative.ofAdd (firstHomologyMk C ℤ c)) = 1
      rw [cocycleToFirstHomologyHom_mk]
      exact ((isCoboundary1_iff_evalChain1_cycle1_eq_one α.1).mp hα).2 c

/-- Universal Coefficient Theorem for abelian $1$-cohomology:
$H^1(C; G) \simeq \mathrm{Hom}(H_1(C; \mathbb{Z}), G)$ for every polygonal complex `C` and every
commutative group `G` (without finiteness or connectedness hypotheses). -/
noncomputable def cohomology1MulEquivHomFirstHomology :
    (Cocycle1Subgroup C G ⧸ Coboundary1Subgroup C G) ≃*
      (Multiplicative (FirstHomology C ℤ) →* G) :=
  MulEquiv.ofBijective (cohomology1ToHomFirstHomology C G)
    ⟨by
      rw [injective_iff_map_eq_one]; intro q hq
      obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.eq_one_iff, mem_coboundary1Subgroup_iff,
        isCoboundary1_iff_forall_evalChain1_cycle1_eq_one]
      intro c
      have h1 : (cohomology1ToHomFirstHomology C G (QuotientGroup.mk α))
          (Multiplicative.ofAdd (firstHomologyMk C ℤ c)) = 1 := by
        rw [hq]; rfl
      simpa only [cohomology1ToHomFirstHomology, QuotientGroup.lift_mk,
        cocycleToFirstHomologyHom_mk] using h1,
    by
      intro ψ
      obtain ⟨O, hO⟩ := exists_isOrientation C.graph
      obtain ⟨F, hF⟩ := C.graph.exists_spanningForest O
      let toChord : Chain1 C ℤ →ₗ[ℤ] (↥(O \ F) →₀ ℤ) :=
        (Finsupp.lcomapDomain (Set.inclusion Set.sdiff_subset)
          (Set.inclusion_injective Set.sdiff_subset)).comp
            (chain1EquivFinsupp (C := C) (R := ℤ) hO).toLinearMap
      let fromChord : (↥(O \ F) →₀ ℤ) →ₗ[ℤ] Cycle1 C ℤ :=
        (cycle1EquivIncidenceKer (C := C) (R := ℤ) hO).symm.toLinearMap.comp
          (hF.cycleEquiv ℤ).symm.toLinearMap
      let split : Chain1 C ℤ →ₗ[ℤ] Cycle1 C ℤ := fromChord.comp toChord
      have hsplit : ∀ c : Cycle1 C ℤ, split c.1 = c := fun c => by
        have hch : toChord c.1 = hF.cycleEquiv ℤ (cycle1EquivIncidenceKer hO c) := by
          ext e
          simp [toChord, hF.cycleEquiv_apply]
        dsimp [split, fromChord]
        rw [hch, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      let ψAdd : FirstHomology C ℤ →ₗ[ℤ] Additive G :=
        { toFun x := Additive.ofMul (ψ (Multiplicative.ofAdd x))
          map_add' x₁ x₂ := by rw [ofAdd_add, map_mul, ofMul_mul]
          map_smul' n x := by rw [RingHom.id_apply, ofAdd_zsmul, map_zpow, ofMul_zpow] }
      let ψChain : Chain1 C ℤ →ₗ[ℤ] Additive G := (ψAdd.comp (firstHomologyMk C ℤ)).comp split
      let α : Cochain1 C G :=
        { toFun e := Additive.toMul (ψChain (chain1Dart C ℤ e))
          map_rev' e := by rw [chain1Dart_rev, map_neg, toMul_neg] }
      have heval : evalChain1Add α = ψChain := by
        apply chain1_lhom_ext; intro e
        simp only [evalChain1Add, chain1Lift_chain1Dart]
        change Additive.ofMul (Additive.toMul (ψChain (chain1Dart C ℤ e))) = _
        simp
      have hcocyc : IsCocycle1 α := by
        rw [isCocycle1_iff_evalChain1_boundary1_eq_one]; intro c hc
        have hcy : c ∈ Cycle1 C ℤ := boundary1_le_cycle1 C ℤ hc
        have heq := congrArg (fun l : Chain1 C ℤ →ₗ[ℤ] Additive G => l c) heval
        dsimp [Cochain1.evalChain1]; rw [heq]
        change Additive.toMul (ψChain (⟨c, hcy⟩ : Cycle1 C ℤ).1) = 1
        simp only [ψChain, LinearMap.comp_apply, hsplit ⟨c, hcy⟩, ψAdd, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [(firstHomologyMk_eq_zero_iff C ℤ ⟨c, hcy⟩).mpr hc, ofAdd_zero, map_one, toMul_ofMul]
      refine ⟨QuotientGroup.mk ⟨α, hcocyc⟩, ?_⟩
      ext x; obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨c, rfl⟩ := firstHomologyMk_surjective C ℤ z
      change α.evalChain1 (Multiplicative.ofAdd c.1) =
        ψ (Multiplicative.ofAdd (firstHomologyMk C ℤ c))
      have heq := congrArg (fun l : Chain1 C ℤ →ₗ[ℤ] Additive G => l c.1) heval
      dsimp [Cochain1.evalChain1]
      rw [heq]; simp [ψChain, hsplit c, ψAdd]⟩

theorem cohomology1MulEquivHomFirstHomology_mk (α : Cocycle1Subgroup C G)
    (z : Cycle1 C ℤ) :
    cohomology1MulEquivHomFirstHomology C G (QuotientGroup.mk α)
        (Multiplicative.ofAdd (firstHomologyMk C ℤ z)) =
      α.1.evalChain1 (Multiplicative.ofAdd z.1) := by rfl

/-- Universal coefficient detection of non-coboundary cocycles: there exists a $1$-cocycle in
`Z¹(C, G) \ B¹(C, G)` iff there exists a nontrivial homomorphism `H₁(C; ℤ) →* G`. -/
theorem exists_cocycle1_not_isCoboundary1_iff_exists_hom_ne_one :
    (∃ α : Cochain1 C G, IsCocycle1 α ∧ ¬ IsCoboundary1 α) ↔
      ∃ φ : Multiplicative (FirstHomology C ℤ) →* G, φ ≠ 1 := by
  constructor
  · rintro ⟨α, hα, hnot⟩
    refine ⟨cohomology1MulEquivHomFirstHomology C G (QuotientGroup.mk ⟨α, hα⟩), fun h1 => ?_⟩
    have hq : (QuotientGroup.mk ⟨α, hα⟩ : Cocycle1Subgroup C G ⧸ Coboundary1Subgroup C G) = 1 :=
      (cohomology1MulEquivHomFirstHomology C G).injective (h1.trans (map_one _).symm)
    exact hnot ((mem_coboundary1Subgroup_iff C G ⟨α, hα⟩).mp ((QuotientGroup.eq_one_iff _).mp hq))
  · rintro ⟨φ, hne⟩
    obtain ⟨q, hq⟩ := (cohomology1MulEquivHomFirstHomology C G).surjective φ
    obtain ⟨⟨α, hα⟩, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨α, hα, fun hcob => hne ?_⟩
    rw [← hq, (QuotientGroup.eq_one_iff _).mpr hcob, map_one]

/-- When `H₁(C; ℤ)` is trivial, every abelian $1$-cocycle into `G` is a $1$-coboundary. -/
theorem isCocycle1_iff_isCoboundary1_of_subsingleton_firstHomology
    [Subsingleton (FirstHomology C ℤ)] (α : Cochain1 C G) : IsCocycle1 α ↔ IsCoboundary1 α := by
  refine ⟨fun hα => ?_, IsCoboundary1.isCocycle1⟩
  rw [isCoboundary1_iff_evalChain1_cycle1_eq_one]
  refine ⟨hα, fun c => ?_⟩
  have h1 := cohomology1MulEquivHomFirstHomology_mk C G ⟨α, hα⟩ c
  rw [Subsingleton.elim (firstHomologyMk C ℤ c) 0, ofAdd_zero, map_one] at h1; exact h1.symm

end CohomologyGroup

section RationalAndHomologyLink

variable (C : TauCeti.PolygonalComplex.{u, v, w})

/-- If `x : FirstHomology C ℚ` is nonzero, then `FirstHomology C ℤ` admits a nontrivial
homomorphism into `Multiplicative ℚ`. -/
theorem nonempty_firstHomology_hom_of_ne_zero {x : FirstHomology C ℚ} (hx : x ≠ 0) :
    ∃ φ : Multiplicative (FirstHomology C ℤ) →* Multiplicative ℚ, φ ≠ 1 := by
  let b := Module.Free.chooseBasis ℚ (FirstHomology C ℚ)
  have hne : b.repr x ≠ 0 := fun h => hx (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  let f : FirstHomology C ℚ →ₗ[ℚ] ℚ := b.coord i
  let g : FirstHomology C ℤ →ₗ[ℤ] ℚ := (f.restrictScalars ℤ).comp (castFirstHomologyRat C)
  let φ : Multiplicative (FirstHomology C ℤ) →* Multiplicative ℚ :=
    { toFun y := Multiplicative.ofAdd (g (Multiplicative.toAdd y))
      map_one' := by simp
      map_mul' y₁ y₂ := by simp [toAdd_mul] }
  refine ⟨φ, fun h1 => hi ?_⟩
  have h0 : ∀ t : ℚ ⊗[ℤ] FirstHomology C ℤ, f (firstHomologyBaseChangeRatEquiv C t) = 0 :=
    fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul q y =>
        have hy0 : g y = 0 := Multiplicative.ofAdd.injective (congrArg
          (fun ψ : Multiplicative (FirstHomology C ℤ) →* Multiplicative ℚ =>
            ψ (Multiplicative.ofAdd y)) h1)
        rw [firstHomologyBaseChangeRatEquiv_tmul, map_smul, smul_eq_mul]
        change q * g y = 0; rw [hy0, mul_zero]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  obtain ⟨t, ht⟩ := (firstHomologyBaseChangeRatEquiv C).surjective x; exact ht ▸ h0 t

/-- If `0 < finrank ℚ (FirstHomology C ℚ)`, there exists an abelian $1$-cocycle with coefficients
in `Multiplicative ℚ` that is not a $1$-coboundary. -/
theorem exists_cocycle1_not_isCoboundary1_of_finrank_pos
    (hpos : 0 < Module.finrank ℚ (FirstHomology C ℚ)) :
    ∃ α : Cochain1 C (Multiplicative ℚ), IsCocycle1 α ∧ ¬ IsCoboundary1 α := by
  have : Nontrivial (FirstHomology C ℚ) := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hpos.ne' Module.finrank_zero_of_subsingleton
  obtain ⟨x, hx⟩ := exists_ne (0 : FirstHomology C ℚ)
  exact (exists_cocycle1_not_isCoboundary1_iff_exists_hom_ne_one C (Multiplicative ℚ)).mpr
    (nonempty_firstHomology_hom_of_ne_zero C hx)

/-- When `FirstHomology C ℚ` is finite-dimensional with dimension `0`, every class in
`FirstHomology C ℤ` is torsion. -/
theorem torsion_firstHomology_of_finrank_eq_zero [Module.Finite ℚ (FirstHomology C ℚ)]
    (hz : Module.finrank ℚ (FirstHomology C ℚ) = 0) (x : FirstHomology C ℤ) :
    ∃ N : ℕ, 0 < N ∧ N • x = 0 :=
  have : Subsingleton (FirstHomology C ℚ) := Module.finrank_zero_iff.mp hz
  exists_pos_nsmul_eq_zero_of_castFirstHomologyRat_eq_zero C (Subsingleton.elim _ 0)

/-- When `C.graph.E` is finite, `0 < finrank ℚ (FirstHomology C ℚ)` iff there exists a
non-coboundary $1$-cocycle with coefficients in `Multiplicative ℚ`. -/
theorem finrank_firstHomology_pos_iff_exists_cocycle1_not_isCoboundary1 [Finite C.graph.E] :
    0 < Module.finrank ℚ (FirstHomology C ℚ) ↔
      ∃ α : Cochain1 C (Multiplicative ℚ), IsCocycle1 α ∧ ¬ IsCoboundary1 α := by
  refine ⟨exists_cocycle1_not_isCoboundary1_of_finrank_pos C, ?_⟩
  rintro ⟨α, hα, hnot⟩; by_contra hle
  have hz : Module.finrank ℚ (FirstHomology C ℚ) = 0 := Nat.eq_zero_of_not_pos hle
  obtain ⟨φ, hφne⟩ := (exists_cocycle1_not_isCoboundary1_iff_exists_hom_ne_one C
    (Multiplicative ℚ)).mp ⟨α, hα, hnot⟩
  apply hφne; ext y; obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective y
  obtain ⟨N, hNpos, hNx⟩ :=
    @torsion_firstHomology_of_finrank_eq_zero C (instModuleFiniteFirstHomology C ℚ) hz x
  have hpow : (φ (Multiplicative.ofAdd x)) ^ N = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, hNx, ofAdd_zero, map_one]
  have hmul : (N : ℚ) * Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) = 0 := by
    simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
  exact Multiplicative.toAdd.injective
    (((mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hNpos.ne')).trans toAdd_one.symm)

/-- Rational dual of first homology identifies with integral linear maps into `ℚ`. -/
noncomputable def homFirstHomologyRatEquivDual :
    (FirstHomology C ℚ →ₗ[ℚ] ℚ) ≃ₗ[ℚ] (FirstHomology C ℤ →ₗ[ℤ] ℚ) :=
  { toFun f := (f.restrictScalars ℤ).comp (castFirstHomologyRat C)
    invFun g :=
      (TensorProduct.AlgebraTensorModule.lift
        { toFun q := (LinearMap.lsmul ℚ ℚ q).restrictScalars ℤ |>.comp g
          map_add' _ _ := by ext x; simp
          map_smul' a q := by ext x; simp [mul_assoc] }).comp
        (firstHomologyBaseChangeRatEquiv C).symm.toLinearMap
    map_add' _ _ := by ext x; simp
    map_smul' _ _ := by ext x; simp
    left_inv f := LinearMap.ext fun y => by
      obtain ⟨t, rfl⟩ := (firstHomologyBaseChangeRatEquiv C).surjective y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      induction t using TensorProduct.inductionOn with
      | tmul q x =>
          rw [TensorProduct.AlgebraTensorModule.lift_tmul]
          simp [firstHomologyBaseChangeRatEquiv_tmul]
      | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    right_inv g := LinearMap.ext fun x => by
      have h1 : (firstHomologyBaseChangeRatEquiv C).symm (castFirstHomologyRat C x) =
          (1 : ℚ) ⊗ₜ[ℤ] x := (firstHomologyBaseChangeRatEquiv C).injective (by simp)
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, h1]
      simp }

end RationalAndHomologyLink

end AbelianUniversalCoefficients

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

example : ∃ (C : TauCeti.PolygonalComplex.{0, 0, 0}) (_ : Finite C.graph.E),
    Module.finrank ℚ (FirstHomology C ℚ) = 1 := by
  let G : SerreGraph.{0, 0} :=
    ⟨Bool, Bool × Bool, fun e => e.2, fun e => (e.1, !e.2),
      fun _ => by simp, fun _ => by simp [Prod.ext_iff]⟩
  let C : TauCeti.PolygonalComplex.{0, 0, 0} :=
    ⟨G, PEmpty, fun f => f.elim, fun f => f.elim, fun f => f.elim, fun f => f.elim⟩
  have hE : Finite C.graph.E := inferInstanceAs (Finite (Bool × Bool))
  refine ⟨C, hE, ?_⟩
  have hcomp : Nat.card (C.graph.supportGraph Set.univ).ConnectedComponent = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ => ?_⟩, ⟨(C.graph.supportGraph Set.univ).connectedComponentMk false⟩⟩
    obtain ⟨v₁, rfl⟩ := c₁.exists_rep; obtain ⟨v₂, rfl⟩ := c₂.exists_rep
    refine SimpleGraph.ConnectedComponent.sound ?_
    have hadj : (C.graph.supportGraph Set.univ).Adj false true :=
      (C.graph.supportGraph_adj Set.univ false true).mpr
        ⟨by decide, Or.inl ⟨(false, false), Set.mem_univ _, rfl, rfl⟩⟩
    cases v₁ <;> cases v₂
    · exact .refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact .refl _
  have hgeom : C.graph.GeomEdge ≃ Bool :=
    { toFun := SerreGraph.GeomEdge.lift G Prod.fst (fun _ => rfl)
      invFun b := G.toGeomEdge (b, false)
      left_inv x := by
        obtain ⟨⟨b, v⟩, rfl⟩ := G.toGeomEdge_surjective x
        rw [SerreGraph.GeomEdge.lift_toGeomEdge G Prod.fst (fun _ => rfl) (b, v)]
        cases v
        · rfl
        · exact (G.toGeomEdge_eq_toGeomEdge_iff).mpr (Or.inr rfl)
      right_inv b := SerreGraph.GeomEdge.lift_toGeomEdge G Prod.fst (fun _ => rfl) (b, false) }
  have : Finite C.graph.V := inferInstanceAs (Finite Bool)
  have : IsEmpty C.Face := inferInstanceAs (IsEmpty PEmpty)
  have hrank := finrank_cycle1_add_card C ℚ
  rw [← finrank_firstHomology_eq_of_isEmpty_face C ℚ, Nat.card_congr hgeom, hcomp] at hrank
  have hV : Nat.card C.graph.V = 2 := by change Nat.card Bool = 2; simp
  rw [hV] at hrank; omega

end Witnesses

end PaperLib.PolygonalComplex
