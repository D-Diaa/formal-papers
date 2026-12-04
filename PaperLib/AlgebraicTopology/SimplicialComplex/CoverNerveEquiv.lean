module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import PaperLib.AlgebraicTopology.Homotopy.PosetFiberHomotopy

import Mathlib.Algebra.Category.ModuleCat.Colimits
import PaperLib.Topology.Homotopy.CofiberGluing
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Homotopy Nerve Theorems for Subcomplex and Open Covers

This module develops the homotopy nerve theorems for covers of abstract simplicial complexes and
topological spaces, building on Quillen's poset fiber theorem (`PosetFiberHomotopy`) and cofiber
gluing (`CofiberGluing`), together with positive non-vacuity and negative sharpness witnesses.
For the `k`-connected and `k`-acyclic homological nerve theorems via the truncated Čech–singular
double complex, see `PaperLib.AlgebraicTopology.SimplicialComplex.HomologicalNerve`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `subcomplexInter`, `subcomplexCoverNerve`, `CoverIncidencePoset`, `incidenceProjLeft`,
  `incidenceProjRight`: finite subcomplex intersections, cover nerve, and incidence poset.
- `incidenceProjLeftHomotopyEquiv`, `lowerFiberIncidenceProjRightHomotopyEquiv`: homotopy
  equivalences on the cover incidence poset and its fibers.
- `bjornerSubcomplexHomotopyNerveEquiv`, `bjornerSubcomplexNerveHomologyIso`: Björner's
  subcomplex homotopy nerve equivalence `|K| ≃ₕ |N(U)|` and singular homology isomorphism.
- `openCoverNerve`, `OpenCoverHomotopyColimit`, `openCoverHomotopyColimitChart`,
  `openCoverHomotopyColimitProjSpace`, `openCoverHomotopyColimitProjNerve`,
  `partitionOfUnityNerveMap`: open cover nerve, homotopy colimit bar space, and nerve maps.

## Main results

- `contractibleSpace_upperFiber_incidenceProjLeft`: contractibility of upper fibers.
- `partitionOfUnityNerveMap_homotopic`: homotopy uniqueness of partition-of-unity nerve maps.
- `openCoverHomotopyColimit_homotopyEquiv_space`,
  `openCoverHomotopyColimit_homotopyEquiv_realization`,
  `paracompactGoodOpenCoverHomotopyNerveEquiv`: paracompact good open cover nerve theorem.
- `standardSuccSimplexBoundaryFacetCoverNerveEquivSphere`, `not_homotopyEquiv_triangleTwoArcCover`:
  positive non-vacuity and negative sharpness witnesses.

## References

- A. Björner, *Posets, Regular CW Complexes and Bruhat Order*, European J. Combin. 5 (1984),
  no. 1, 7–16, `doi:10.1016/s0195-6698(84)80012-8`.
- K. Borsuk, *On the imbedding of systems of compacta in simplicial complexes*, Fund. Math. 35
  (1948), 217–234, `doi:10.4064/fm-35-1-217-234`.
- D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), no. 2, 101–128, `doi:10.1016/0001-8708(78)90058-0`.
- D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, `doi:10.1007/978-3-540-71962-5`.
- A. Hatcher, *Algebraic topology*, Cambridge University Press, 2002, `ISBN:0-521-79540-0`.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap TopologicalSpace AlgebraicTopology
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.AlgebraicTopology.PosetFiberHomotopy
open scoped Topology

namespace PaperLib.AlgebraicTopology.CoverNerve

universe u v w

/-! ### 1. Finite Subcomplex Cover Nerve and Björner's Homotopy Nerve Theorem -/

section SubcomplexNerve

section SubcomplexDefs

variable {ι : Type u} {α : Type v} (U : ι → PreAbstractSimplicialComplex α)

/-- The intersection `⋂ i ∈ s, U i` of a finite subfamily of pre-abstract simplicial complexes. -/
def subcomplexInter (s : Finset ι) : PreAbstractSimplicialComplex α where
  faces := {σ : Finset α | σ.Nonempty ∧ ∀ i ∈ s, σ ∈ U i}
  isRelLowerSet_faces := fun _ hσ ↦
    ⟨hσ.1, fun _ hτ hne ↦ ⟨hne, fun i hi ↦ ((U i).isRelLowerSet_faces (hσ.2 i hi)).2 hτ hne⟩⟩

@[grind =]
theorem mem_subcomplexInter_iff (s : Finset ι) {σ : Finset α} :
    σ ∈ subcomplexInter U s ↔ σ.Nonempty ∧ ∀ i ∈ s, σ ∈ U i := by rfl

theorem mem_subcomplexInter_of_nonempty {s : Finset ι} (hs : s.Nonempty) {σ : Finset α} :
    σ ∈ subcomplexInter U s ↔ ∀ i ∈ s, σ ∈ U i :=
  ⟨fun h ↦ h.2, fun h ↦ let ⟨i, hi⟩ := hs; ⟨((U i).isRelLowerSet_faces (h i hi)).1, h⟩⟩

theorem subcomplexInter_le_of_mem {s : Finset ι} {i : ι} (hi : i ∈ s) :
    subcomplexInter U s ≤ U i := fun _ hσ ↦ hσ.2 i hi

theorem subcomplexInter_anti {s t : Finset ι} (hst : s ⊆ t) :
    subcomplexInter U t ≤ subcomplexInter U s := fun _ hσ ↦ ⟨hσ.1, fun i hi ↦ hσ.2 i (hst hi)⟩

/-- The nerve of a family of nonempty pre-abstract simplicial complexes `U`:
its faces are nonempty finite sets `s` of indices for which `⋂ i ∈ s, U i` has a face. -/
def subcomplexCoverNerve (hne : ∀ i, (U i).faces.Nonempty) : AbstractSimplicialComplex ι where
  faces := {s : Finset ι | s.Nonempty ∧ ∃ σ : Finset α, ∀ i ∈ s, σ ∈ U i}
  isRelLowerSet_faces := fun _ ⟨hs, σ, hσ⟩ ↦
    ⟨hs, fun _ hts ht ↦ ⟨ht, σ, fun i hi ↦ hσ i (hts hi)⟩⟩
  singleton_mem i := let ⟨σ, hσ⟩ := hne i
    ⟨Finset.singleton_nonempty i, σ, fun _ hj ↦ by rwa [Finset.mem_singleton.mp hj]⟩

@[grind =]
theorem mem_subcomplexCoverNerve_iff (hne : ∀ i, (U i).faces.Nonempty) {s : Finset ι} :
    s ∈ subcomplexCoverNerve U hne ↔ s.Nonempty ∧ ∃ σ : Finset α, ∀ i ∈ s, σ ∈ U i := by rfl

end SubcomplexDefs

/-- The cover incidence poset `{(σ, sᵒᵈ) | ∀ i ∈ s, σ ∈ U i}` associated to a subcomplex cover `U`
of `K`, ordered by the product order on `Face K × (Face (subcomplexCoverNerve U hne))ᵒᵈ`. -/
@[ext]
structure CoverIncidencePoset {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) : Type (max u v) where
  /-- The face of the covered simplicial complex `K`. -/
  face : TauCeti.SetLike.Face K
  /-- The dual face of the cover nerve `subcomplexCoverNerve U hne`. -/
  nerveFace : (TauCeti.SetLike.Face (subcomplexCoverNerve U hne))ᵒᵈ
  /-- Incidence condition: `face` belongs to `U i` for every index `i` in `nerveFace`. -/
  mem_inter : ∀ i ∈ (OrderDual.ofDual nerveFace).1, face.1 ∈ U i

instance instPartialOrderCoverIncidencePoset {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) : PartialOrder (CoverIncidencePoset K U hne) :=
  PartialOrder.lift (fun p ↦ (p.face, p.nerveFace)) fun _ _ h ↦
    CoverIncidencePoset.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

@[grind =]
theorem coverIncidencePoset_le_iff {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (p q : CoverIncidencePoset K U hne) :
    p ≤ q ↔ p.face ≤ q.face ∧ p.nerveFace ≤ q.nerveFace := Iff.rfl

/-- First projection `CoverIncidencePoset K U hne →o Face K`. -/
def incidenceProjLeft {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) :
    CoverIncidencePoset K U hne →o TauCeti.SetLike.Face K := ⟨fun p ↦ p.face, fun _ _ h ↦ h.1⟩

/-- Second projection `CoverIncidencePoset K U hne →o (Face (subcomplexCoverNerve U hne))ᵒᵈ`. -/
def incidenceProjRight {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) :
    CoverIncidencePoset K U hne →o (TauCeti.SetLike.Face (subcomplexCoverNerve U hne))ᵒᵈ :=
  ⟨fun p ↦ p.nerveFace, fun _ _ h ↦ h.2⟩

@[simp, grind =]
theorem incidenceProjLeft_apply {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (p : CoverIncidencePoset K U hne) :
    incidenceProjLeft K U hne p = p.face := by rfl

@[simp, grind =]
theorem incidenceProjRight_apply {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (p : CoverIncidencePoset K U hne) :
    incidenceProjRight K U hne p = p.nerveFace := by rfl

private def uliftOrderIso (P : Type u) [Preorder P] : ULift.{v, u} P ≃o P where
  toFun := ULift.down; invFun := ULift.up
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def coverIndexFinset {ι : Type u} {α : Type v} [Finite ι]
    (U : ι → PreAbstractSimplicialComplex α) (σ : Finset α) : Finset ι :=
  (Set.toFinite {i : ι | σ ∈ U i}).toFinset

private theorem mem_coverIndexFinset {ι : Type u} {α : Type v} [Finite ι]
    (U : ι → PreAbstractSimplicialComplex α) (σ : Finset α) {i : ι} :
    i ∈ coverIndexFinset U σ ↔ σ ∈ U i := Set.Finite.mem_toFinset _

private def incidenceLeftSection {ι : Type u} {α : Type v} [Finite ι]
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (hcov : ∀ σ ∈ K, ∃ i, σ ∈ U i) :
    TauCeti.SetLike.Face K →o CoverIncidencePoset K U hne where
  toFun σ :=
    have hs : coverIndexFinset U σ.1 ∈ subcomplexCoverNerve U hne := by
      obtain ⟨i, hi⟩ := hcov σ.1 σ.2
      exact ⟨⟨i, (mem_coverIndexFinset U σ.1).mpr hi⟩,
        σ.1, fun j hj ↦ (mem_coverIndexFinset U σ.1).mp hj⟩
    ⟨σ, OrderDual.toDual ⟨coverIndexFinset U σ.1, hs⟩,
      fun i hi ↦ (mem_coverIndexFinset U σ.1).mp hi⟩
  monotone' σ₁ σ₂ hle := ⟨hle, fun i hi ↦ (mem_coverIndexFinset U σ₁.1).mpr
    (((U i).isRelLowerSet_faces ((mem_coverIndexFinset U σ₂.1).mp hi)).2 hle
      (K.isRelLowerSet_faces σ₁.2).1)⟩

/-- Every upper fiber of `incidenceProjLeft` has a unique minimum `(σ₀, {i | σ₀ ∈ U i}ᵒᵈ)` and
therefore has a contractible order complex. -/
theorem contractibleSpace_upperFiber_incidenceProjLeft {ι : Type u} {α : Type v} [Finite ι]
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (hcov : ∀ σ ∈ K, ∃ i, σ ∈ U i)
    (σ₀ : TauCeti.SetLike.Face K) :
    ContractibleSpace
      (Realization (orderComplex (UpperFiber (incidenceProjLeft K U hne) σ₀))) :=
  contractibleSpace_orderComplex_of_isLeast
    (p₀ := ⟨incidenceLeftSection K U hne hcov σ₀, le_rfl⟩) fun p ↦
    ⟨p.2, fun i hi ↦ (mem_coverIndexFinset U σ₀.1).mpr
      (((U i).isRelLowerSet_faces (p.1.mem_inter i hi)).2 p.2 (K.isRelLowerSet_faces σ₀.2).1)⟩

/-- The left projection `incidenceProjLeft` induces an explicit homotopy equivalence
`|Δ(CoverIncidencePoset K U hne)| ≃ₕ |Δ(Face K)|` via its left adjoint `incidenceLeftSection`. -/
def incidenceProjLeftHomotopyEquiv {ι : Type u} {α : Type v} [Finite ι]
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (hcov : ∀ σ ∈ K, ∃ i, σ ∈ U i) :
    Realization (orderComplex (CoverIncidencePoset K U hne)) ≃ₕ
      Realization (orderComplex (TauCeti.SetLike.Face K)) := by
  classical
  let eL : ULift.{u, v} (TauCeti.SetLike.Face K) ≃o TauCeti.SetLike.Face K :=
    uliftOrderIso.{v, u} (TauCeti.SetLike.Face K)
  let l : ULift.{u, v} (TauCeti.SetLike.Face K) →o CoverIncidencePoset K U hne :=
    (incidenceLeftSection K U hne hcov).comp eL.toOrderEmbedding.toOrderHom
  let u : CoverIncidencePoset K U hne →o ULift.{u, v} (TauCeti.SetLike.Face K) :=
    eL.symm.toOrderEmbedding.toOrderHom.comp (incidenceProjLeft K U hne)
  have hGC : GaloisConnection l u := fun σ p ↦ ⟨fun h ↦ h.1, fun h ↦
    ⟨h, fun i hi ↦ (mem_coverIndexFinset U σ.down.1).mpr
      (((U i).isRelLowerSet_faces (p.mem_inter i hi)).2 h (K.isRelLowerSet_faces σ.down.2).1)⟩⟩
  exact (galoisConnectionHomotopyEquiv hGC).symm.trans
    (orderComplexIsoHomeomorph eL).toHomotopyEquiv

/-- Every lower fiber of `incidenceProjRight` over `sᵒᵈ` is homotopy equivalent to the realization
of the subcomplex intersection `(subcomplexInter U s).Realization`. -/
def lowerFiberIncidenceProjRightHomotopyEquiv {ι : Type u} {α : Type v}
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (hsub : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (s : (TauCeti.SetLike.Face (subcomplexCoverNerve U hne))ᵒᵈ) :
    Realization (orderComplex (LowerFiber (incidenceProjRight K U hne) s)) ≃ₕ
      (subcomplexInter U (OrderDual.ofDual s).1).Realization := by
  classical
  let L := LowerFiber (incidenceProjRight K U hne) s
  let c : L →o L := ⟨fun p ↦ ⟨⟨p.1.face, s, fun i hi ↦ p.1.mem_inter i (p.2 hi)⟩, le_rfl⟩,
    fun _ _ h ↦ ⟨h.1, le_rfl⟩⟩
  let eClos := closureOperatorHomotopyEquiv c (fun p ↦ ⟨le_rfl, p.2⟩) (fun _ ↦ rfl)
  let eFix :
      {p : L // c p = p} ≃o
        TauCeti.SetLike.Face (subcomplexInter U (OrderDual.ofDual s).1) :=
    { toFun := fun p ↦ ⟨p.1.1.face.1,
        (mem_subcomplexInter_of_nonempty U (OrderDual.ofDual s).2.1).mpr
          (fun i hi ↦ p.1.1.mem_inter i (p.1.2 hi))⟩
      invFun := fun σ ↦
        have hσK : σ.1 ∈ K := let ⟨i, hi⟩ := (OrderDual.ofDual s).2.1; hsub i (σ.2.2 i hi)
        ⟨⟨⟨⟨σ.1, hσK⟩, s, fun i hi ↦ σ.2.2 i hi⟩, le_rfl⟩, rfl⟩
      left_inv := fun ⟨⟨⟨σ, t, _⟩, _⟩, hfix⟩ ↦ by
        have ht : s = t := congrArg (fun x : L ↦ x.1.nerveFace) hfix; subst ht; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨⟨⟨σ₁, t₁, _⟩, _⟩, hfix₁⟩ ⟨⟨⟨σ₂, t₂, _⟩, _⟩, hfix₂⟩
        have h1 : s = t₁ := congrArg (fun x : L ↦ x.1.nerveFace) hfix₁
        have h2 : s = t₂ := congrArg (fun x : L ↦ x.1.nerveFace) hfix₂
        subst h1; subst h2; exact ⟨fun h ↦ ⟨h, le_rfl⟩, fun h ↦ h.1⟩ }
  exact (eClos.trans (orderComplexIsoHomeomorph eFix).toHomotopyEquiv).trans
    (subcomplexOrderComplexHomeomorph (subcomplexInter U (OrderDual.ofDual s).1)).toHomotopyEquiv

/-- **Björner's Homotopy Nerve Theorem for Finite Subcomplex Covers**: if a finite family `U` of
nonempty subcomplexes covers an abstract simplicial complex `K` and every nonempty finite
intersection `subcomplexInter U s` has a contractible geometric realization, then `|K|` is homotopy
equivalent to `|subcomplexCoverNerve U hne|`. -/
def bjornerSubcomplexHomotopyNerveEquiv {ι : Type u} {α : Type v} [Finite ι]
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (hsub : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcov : ∀ σ ∈ K, ∃ i, σ ∈ U i)
    (hcontract : ∀ s ∈ subcomplexCoverNerve U hne,
      ContractibleSpace (subcomplexInter U s).Realization) :
    Realization K ≃ₕ Realization (subcomplexCoverNerve U hne) := by
  classical
  let N := subcomplexCoverNerve U hne
  let Q := ULift.{v, u} (TauCeti.SetLike.Face N)ᵒᵈ
  let eQ : Q ≃o (TauCeti.SetLike.Face N)ᵒᵈ := uliftOrderIso.{u, v} _
  let f : CoverIncidencePoset K U hne →o Q :=
    eQ.symm.toOrderEmbedding.toOrderHom.comp (incidenceProjRight K U hne)
  have hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q))) := fun q ↦ by
    have : ContractibleSpace (subcomplexInter U (OrderDual.ofDual (eQ q)).1).Realization :=
      hcontract _ (OrderDual.ofDual (eQ q)).2
    have eFib : LowerFiber f q ≃o LowerFiber (incidenceProjRight K U hne) (eQ q) :=
      ⟨⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact ((orderComplexIsoHomeomorph eFib).toHomotopyEquiv.trans
      (lowerFiberIncidenceProjRightHomotopyEquiv K U hne hsub (eQ q))).contractibleSpace
  let eRight := (quillenPosetFiberHomotopyEquiv f hf).trans
    (orderComplexIsoHomeomorph eQ).toHomotopyEquiv
  exact (((barycentricSubdivisionOrderComplexHomeomorph K).symm.toHomotopyEquiv.trans
    (incidenceProjLeftHomotopyEquiv K U hne hcov).symm).trans eRight).trans
    ((orderComplexDualHomeomorph (TauCeti.SetLike.Face N)).trans
      (barycentricSubdivisionOrderComplexHomeomorph N)).toHomotopyEquiv

/-- Homological corollary of Björner's subcomplex nerve theorem: under the same hypotheses,
`|K|` and `|subcomplexCoverNerve U hne|` have isomorphic singular homology in every degree `n`
over any ring `R`. -/
def bjornerSubcomplexNerveHomologyIso {ι α : Type u} [Finite ι]
    (K : AbstractSimplicialComplex α) (U : ι → PreAbstractSimplicialComplex α)
    (hne : ∀ i, (U i).faces.Nonempty) (hsub : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcov : ∀ σ ∈ K, ∃ i, σ ∈ U i)
    (hcontract : ∀ s ∈ subcomplexCoverNerve U hne,
      ContractibleSpace (subcomplexInter U s).Realization)
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization K)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (subcomplexCoverNerve U hne))) :=
  (bjornerSubcomplexHomotopyNerveEquiv K U hne hsub hcov hcontract).singularHomologyIso
    (ModuleCat.of R R) n

end SubcomplexNerve

/-! ### 2. Paracompact Good Open Cover Homotopy Nerve Theorem -/

section OpenCoverNerve

private theorem mem_finset_inf_opens {ι : Type u} {X : Type v} [TopologicalSpace X]
    {U : ι → Opens X} {s : Finset ι} {x : X} :
    x ∈ (s.inf U : Opens X) ↔ ∀ i ∈ s, x ∈ U i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.inf_cons, ih]

section OpenCoverDefs

variable {ι : Type u} {X : Type v} [TopologicalSpace X]
  (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)

/-- The nerve of a family of nonempty open sets `U : ι → Opens X`: its faces are nonempty finite
sets `s` of indices whose finite intersection `s.inf U` is nonempty. -/
def openCoverNerve : AbstractSimplicialComplex ι where
  faces := {s : Finset ι | s.Nonempty ∧ ((s.inf U : Opens X) : Set X).Nonempty}
  isRelLowerSet_faces := fun _ ⟨hs, x, hx⟩ ↦
    ⟨hs, fun _ hts ht ↦ ⟨ht, x, (Finset.inf_mono (f := U) hts) hx⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, by simpa using hU i⟩

@[grind =]
theorem mem_openCoverNerve_iff {s : Finset ι} :
    s ∈ openCoverNerve U hU ↔ s.Nonempty ∧ ((s.inf U : Opens X) : Set X).Nonempty := by rfl

theorem mem_openCoverNerve_iff_exists {s : Finset ι} :
    s ∈ openCoverNerve U hU ↔ s.Nonempty ∧ ∃ x : X, ∀ i ∈ s, x ∈ U i := by
  simp only [mem_openCoverNerve_iff, Set.Nonempty, SetLike.mem_coe, mem_finset_inf_opens]

/-- The homotopy colimit (bar space) `{(x, y) ∈ X × |N(U)| | ∀ i ∈ supp(y), x ∈ U i}` of an open
cover `U : ι → Opens X`, equipped with the coherent face-chart topology. -/
@[ext]
structure OpenCoverHomotopyColimit where
  /-- The underlying point of `X`. -/
  spacePt : X
  /-- The underlying point of the nerve realization `|N(U)|`. -/
  nervePt : Realization (openCoverNerve U hU)
  /-- Compatibility: `spacePt` lies in every open set indexing the carrier of `nervePt`. -/
  mem_cover : ∀ i ∈ nervePt.1.support, spacePt ∈ U i

/-- Face chart `(σ.inf U) × Δ_σ → OpenCoverHomotopyColimit U hU` for a face `σ` of
`openCoverNerve U hU`. -/
def openCoverHomotopyColimitChart (σ : TauCeti.SetLike.Face (openCoverNerve U hU)) :
    ↥(σ.1.inf U) × StandardSimplex σ.1 → OpenCoverHomotopyColimit U hU :=
  fun p ↦ ⟨p.1.1, faceInclusion (openCoverNerve U hU) σ p.2, fun i hi ↦ by
    have hsub : (faceInclusion (openCoverNerve U hU) σ p.2).1.support ⊆ σ.1 := by
      simpa only [faceInclusion_val] using StandardSimplex.support_subset p.2
    exact (mem_finset_inf_opens.mp p.1.2) i (hsub hi)⟩

/-- The coherent face-chart (weak/final) topology on `OpenCoverHomotopyColimit U hU`. -/
instance instTopologicalSpaceOpenCoverHomotopyColimit :
    TopologicalSpace (OpenCoverHomotopyColimit U hU) :=
  ⨆ σ : TauCeti.SetLike.Face (openCoverNerve U hU),
    TopologicalSpace.coinduced (openCoverHomotopyColimitChart U hU σ) inferInstance

theorem continuous_openCoverHomotopyColimitChart
    (σ : TauCeti.SetLike.Face (openCoverNerve U hU)) :
    Continuous (openCoverHomotopyColimitChart U hU σ) :=
  continuous_iff_coinduced_le.mpr
    (le_iSup (fun τ : TauCeti.SetLike.Face (openCoverNerve U hU) ↦
      TopologicalSpace.coinduced (openCoverHomotopyColimitChart U hU τ) inferInstance) σ)

theorem continuous_iff_openCoverHomotopyColimitChart {Z : Type*} [TopologicalSpace Z]
    {f : OpenCoverHomotopyColimit U hU → Z} :
    Continuous f ↔ ∀ σ, Continuous (f ∘ openCoverHomotopyColimitChart U hU σ) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- Continuous projection `OpenCoverHomotopyColimit U hU → X`. -/
def openCoverHomotopyColimitProjSpace : C(OpenCoverHomotopyColimit U hU, X) where
  toFun e := e.spacePt
  continuous_toFun := (continuous_iff_openCoverHomotopyColimitChart U hU).mpr fun _ ↦
    continuous_subtype_val.comp continuous_fst

/-- Continuous projection `OpenCoverHomotopyColimit U hU → |openCoverNerve U hU|`. -/
def openCoverHomotopyColimitProjNerve :
    C(OpenCoverHomotopyColimit U hU, Realization (openCoverNerve U hU)) where
  toFun e := e.nervePt
  continuous_toFun := (continuous_iff_openCoverHomotopyColimitChart U hU).mpr fun σ ↦
    (continuous_faceInclusion _ σ).comp continuous_snd

@[simp, grind =]
theorem openCoverHomotopyColimitProjSpace_apply (e : OpenCoverHomotopyColimit U hU) :
    openCoverHomotopyColimitProjSpace U hU e = e.spacePt := by rfl

@[simp, grind =]
theorem openCoverHomotopyColimitProjNerve_apply (e : OpenCoverHomotopyColimit U hU) :
    openCoverHomotopyColimitProjNerve U hU e = e.nervePt := by rfl

private def pouFinsupp (ρ : PartitionOfUnity ι X Set.univ) (x : X) : ι →₀ ℝ :=
  Finsupp.onFinset (ρ.finsupport x) (fun i ↦ ρ i x) (fun _ hi ↦ (ρ.mem_finsupport x).mpr hi)

private theorem pouFinsupp_support (ρ : PartitionOfUnity ι X Set.univ) (x : X) :
    (pouFinsupp ρ x).support = ρ.finsupport x := by ext i; simp [pouFinsupp, ρ.mem_finsupport]

private theorem pouFinsupp_sum (ρ : PartitionOfUnity ι X Set.univ) (x : X) :
    (pouFinsupp ρ x).sum (fun _ r ↦ r) = 1 := by
  rw [Finsupp.sum, pouFinsupp_support]; exact ρ.sum_finsupport (Set.mem_univ x)

private theorem pouFinsupp_mem_space {ρ : PartitionOfUnity ι X Set.univ}
    (hρ : ρ.IsSubordinate (fun i ↦ (U i : Set X))) (x : X) :
    pouFinsupp ρ x ∈ (standardGeometricComplex (openCoverNerve U hU)).space := by
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨ρ.finsupport x, ?_, ?_⟩
  · rw [mem_openCoverNerve_iff_exists]
    obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ x)
    exact ⟨⟨i, (ρ.mem_finsupport x).mpr (ne_of_gt hi)⟩, x, fun j hj ↦
      hρ j (subset_closure ((ρ.mem_finsupport x).mp hj))⟩
  · simp only [Finset.coe_image]
    exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
      ⟨fun i ↦ ρ.nonneg i x, pouFinsupp_sum ρ x, by rw [pouFinsupp_support]⟩

private theorem lineComb_mem_space {x : X} {y₁ y₂ : Realization (openCoverNerve U hU)}
    (hy₁ : ∀ i ∈ y₁.1.support, x ∈ U i) (hy₂ : ∀ i ∈ y₂.1.support, x ∈ U i) (t : unitInterval) :
    (1 - (t : ℝ)) • y₁.1 + (t : ℝ) • y₂.1 ∈
      (standardGeometricComplex (openCoverNerve U hU)).space := by
  classical
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨y₁.1.support ∪ y₂.1.support, ?_, ?_⟩
  · rw [mem_openCoverNerve_iff_exists]
    obtain ⟨i₀, hi₀⟩ := (AbstractSimplicialComplex.support_mem _ y₁).1
    refine ⟨⟨i₀, Finset.mem_union_left _ hi₀⟩, x, fun i hi ↦ ?_⟩
    rcases Finset.mem_union.mp hi with h | h <;> [exact hy₁ i h; exact hy₂ i h]
  · simp only [Finset.coe_image]
    refine AbstractSimplicialComplex.mem_standardSimplex_iff.mpr ⟨fun i ↦
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (Realization.nonneg _ y₁ i))
        (mul_nonneg t.2.1 (Realization.nonneg _ y₂ i)), ?_, fun i hi ↦ ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum_smul_index' (fun _ ↦ by simp)]
      simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one]; ring
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hi
      by_contra hnot; rw [Finset.mem_union, not_or] at hnot
      simp [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2] at hi

private def pouHocolimSection (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (U i : Set X))) :
    C(X, OpenCoverHomotopyColimit U hU) where
  toFun x := ⟨x, ⟨pouFinsupp ρ x, pouFinsupp_mem_space U hU hρ x⟩, fun i hi ↦ by
    rw [pouFinsupp_support, ρ.mem_finsupport] at hi; exact hρ i (subset_closure hi)⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro x₀
    obtain ⟨s, W, hWnhds, hWsub, hWsupp⟩ :=
      ρ.exists_finset_nhds_support_subset hρ (fun i ↦ (U i).isOpen) x₀
    obtain ⟨i₀, hi₀⟩ := ρ.exists_pos (Set.mem_univ x₀)
    have hs : s ∈ openCoverNerve U hU := (mem_openCoverNerve_iff_exists U hU).mpr
      ⟨⟨i₀, hWsupp x₀ (mem_of_mem_nhds hWnhds) (ne_of_gt hi₀)⟩, x₀, fun j hj ↦
        Set.mem_iInter₂.mp (hWsub (mem_of_mem_nhds hWnhds)) j hj⟩
    let σ : TauCeti.SetLike.Face (openCoverNerve U hU) := ⟨s, hs⟩
    let loc : W → ↥(σ.1.inf U) × StandardSimplex σ.1 := fun z ↦
      (⟨z.1, mem_finset_inf_opens.mpr fun j hj ↦ Set.mem_iInter₂.mp (hWsub z.2) j hj⟩,
       ⟨pouFinsupp ρ z.1, by
         simp only [Finset.coe_image]
         exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
           ⟨fun i ↦ ρ.nonneg i z.1, pouFinsupp_sum ρ z.1, fun i hi ↦
             hWsupp z.1 z.2 ((ρ.mem_finsupport z.1).mp (pouFinsupp_support ρ z.1 ▸ hi))⟩⟩)
    have hloc : Continuous loc :=
      (continuous_subtype_val.subtype_mk _).prodMk (continuous_induced_rng.mpr
        (continuous_pi fun i ↦ (ρ i).continuous.comp continuous_subtype_val))
    have hwa : ContinuousWithinAt (fun x : X ↦ (⟨x, ⟨pouFinsupp ρ x,
        pouFinsupp_mem_space U hU hρ x⟩, fun i hi ↦ hρ i (subset_closure
          ((ρ.mem_finsupport x).mp (pouFinsupp_support ρ x ▸ hi)))⟩ :
        OpenCoverHomotopyColimit U hU)) W x₀ := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ (mem_of_mem_nhds hWnhds)]
      refine (((continuous_openCoverHomotopyColimitChart U hU σ).comp hloc).continuousAt
        (x := ⟨x₀, mem_of_mem_nhds hWnhds⟩)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      exact OpenCoverHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ σ (loc z).2))
    exact hwa.continuousAt hWnhds

/-- The canonical continuous nerve map `X → |N(U)|` induced by a partition of unity `ρ` subordinate
to an open cover `U`. -/
def partitionOfUnityNerveMap (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (U i : Set X))) :
    C(X, Realization (openCoverNerve U hU)) :=
  (openCoverHomotopyColimitProjNerve U hU).comp (pouHocolimSection U hU ρ hρ)

@[simp, grind =]
theorem partitionOfUnityNerveMap_val (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (U i : Set X))) (x : X) (i : ι) :
    (partitionOfUnityNerveMap U hU ρ hρ x : ι →₀ ℝ) i = ρ i x := by rfl

private theorem continuous_unitInterval_prod_hocolim {Z : Type*} [TopologicalSpace Z]
    {F : unitInterval × OpenCoverHomotopyColimit U hU → Z}
    (hF : ∀ σ : TauCeti.SetLike.Face (openCoverNerve U hU),
      Continuous (fun p : unitInterval × (↥(σ.1.inf U) × StandardSimplex σ.1) ↦
        F (p.1, openCoverHomotopyColimitChart U hU σ p.2))) :
    Continuous F := by
  have hcur : Continuous (fun e : OpenCoverHomotopyColimit U hU ↦
      (⟨fun t ↦ F (t, e), by
        let σ : TauCeti.SetLike.Face (openCoverNerve U hU) :=
          ⟨e.nervePt.1.support, AbstractSimplicialComplex.support_mem _ e.nervePt⟩
        let x₀ : ↥(σ.1.inf U) := ⟨e.spacePt, mem_finset_inf_opens.mpr e.mem_cover⟩
        let u₀ : StandardSimplex σ.1 := ⟨e.nervePt.1, by
          simp only [Finset.coe_image]
          exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
            ⟨Realization.nonneg _ e.nervePt, Realization.sum_eq_one _ e.nervePt,
              Finset.Subset.refl _⟩⟩
        have heq : openCoverHomotopyColimitChart U hU σ (x₀, u₀) = e :=
          OpenCoverHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ σ u₀))
        have hc := (hF σ).comp (continuous_id.prodMk (continuous_const (y := (x₀, u₀))))
        exact hc.congr fun t ↦ congrArg (fun z ↦ F (t, z)) heq⟩ : C(unitInterval, Z))) := by
    rw [continuous_iff_openCoverHomotopyColimitChart]; intro σ
    let g : C((↥(σ.1.inf U) × StandardSimplex σ.1) × unitInterval, Z) :=
      ⟨fun p ↦ F (p.2, openCoverHomotopyColimitChart U hU σ p.1),
        (hF σ).comp (continuous_snd.prodMk continuous_fst)⟩
    exact (ContinuousMap.curry g).continuous
  exact continuous_eval.comp ((hcur.comp continuous_snd).prodMk continuous_fst)

private theorem pouSection_homotopic_id (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (U i : Set X))) :
    ((pouHocolimSection U hU ρ hρ).comp (openCoverHomotopyColimitProjSpace U hU)).Homotopic
      (ContinuousMap.id (OpenCoverHomotopyColimit U hU)) := by
  classical
  let Hfun : unitInterval × OpenCoverHomotopyColimit U hU → OpenCoverHomotopyColimit U hU :=
    fun p ↦ ⟨p.2.spacePt,
      ⟨(1 - (p.1 : ℝ)) • (partitionOfUnityNerveMap U hU ρ hρ p.2.spacePt).1 +
          (p.1 : ℝ) • p.2.nervePt.1,
        lineComb_mem_space U hU (fun i hi ↦ by
          rw [Finsupp.mem_support_iff, partitionOfUnityNerveMap_val] at hi
          exact hρ i (subset_closure hi)) p.2.mem_cover p.1⟩,
      fun i hi ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.smul_apply] at hi
        by_cases h0 : ρ i p.2.spacePt ≠ 0
        · exact hρ i (subset_closure h0)
        · push Not at h0
          refine p.2.mem_cover i (Finsupp.mem_support_iff.mpr fun h1 ↦ ?_)
          simp [partitionOfUnityNerveMap_val, h0, h1] at hi⟩
  have hHcont : Continuous Hfun := by
    refine continuous_unitInterval_prod_hocolim U hU fun σ ↦ ?_
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, ⟨x₀, u₀⟩⟩
    obtain ⟨s, W, hWnhds, hWsub, hWsupp⟩ :=
      ρ.exists_finset_nhds_support_subset hρ (fun i ↦ (U i).isOpen) x₀.1
    have hs : s ∪ σ.1 ∈ openCoverNerve U hU := by
      rw [mem_openCoverNerve_iff_exists]; obtain ⟨i₀, hi₀⟩ := σ.2.1
      refine ⟨⟨i₀, Finset.mem_union_right _ hi₀⟩, x₀.1, fun j hj ↦ ?_⟩
      rcases Finset.mem_union.mp hj with h | h
      · exact Set.mem_iInter₂.mp (hWsub (mem_of_mem_nhds hWnhds)) j h
      · exact (mem_finset_inf_opens.mp x₀.2) j h
    let τ : TauCeti.SetLike.Face (openCoverNerve U hU) := ⟨s ∪ σ.1, hs⟩
    let NB : Set (unitInterval × (↥(σ.1.inf U) × StandardSimplex σ.1)) :=
      Set.univ ×ˢ (((Subtype.val ⁻¹' W) : Set ↥(σ.1.inf U)) ×ˢ Set.univ)
    have hNB : NB ∈ 𝓝 (t₀, (x₀, u₀)) := prod_mem_nhds Filter.univ_mem
      (prod_mem_nhds (continuous_subtype_val.continuousAt hWnhds) Filter.univ_mem)
    let loc : NB → ↥(τ.1.inf U) × StandardSimplex τ.1 := fun q ↦
      (⟨q.1.2.1.1, mem_finset_inf_opens.mpr fun j hj ↦ by
          rcases Finset.mem_union.mp hj with h | h
          · exact Set.mem_iInter₂.mp (hWsub q.2.2.1) j h
          · exact (mem_finset_inf_opens.mp q.1.2.1.2) j h⟩,
       ⟨(Hfun (q.1.1, openCoverHomotopyColimitChart U hU σ q.1.2)).nervePt.1, by
          simp only [Finset.coe_image]
          refine AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
            ⟨Realization.nonneg _ _, Realization.sum_eq_one _ _, fun i hi ↦ ?_⟩
          rw [Finsupp.mem_support_iff] at hi; by_contra hnot; rw [Finset.mem_union, not_or] at hnot
          have h0 : ρ i q.1.2.1.1 = 0 := by
            by_contra hne; exact hnot.1 (hWsupp q.1.2.1.1 q.2.2.1 hne)
          have h1 : q.1.2.2.1 i = 0 := Finsupp.notMem_support_iff.mp fun hsup ↦
            hnot.2 (StandardSimplex.support_subset q.1.2.2 hsup)
          simp [Hfun, openCoverHomotopyColimitChart, faceInclusion_val, h0, h1] at hi⟩)
    have hloc : Continuous loc :=
      ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
          continuous_subtype_val))).subtype_mk _).prodMk
        (continuous_induced_rng.mpr (continuous_pi fun i ↦ by
          have hval : (fun q : NB ↦
              ((Hfun (q.1.1, openCoverHomotopyColimitChart U hU σ q.1.2)).nervePt.1 : ι → ℝ) i) =
              fun q : NB ↦ (1 - (q.1.1 : ℝ)) * ρ i q.1.2.1.1 + (q.1.1 : ℝ) * q.1.2.2.1 i := by
            funext q; simp [Hfun, openCoverHomotopyColimitChart, faceInclusion_val]
          change Continuous (fun q : NB ↦
            ((Hfun (q.1.1, openCoverHomotopyColimitChart U hU σ q.1.2)).nervePt.1 : ι → ℝ) i)
          rw [hval]
          have hdom : Continuous (fun u : StandardSimplex σ.1 ↦ (u.1 : ι → ℝ)) :=
            continuous_induced_dom
          have hcoord : Continuous (fun q : NB ↦ q.1.2.2.1 i) :=
            (continuous_apply i).comp
              (hdom.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
          fun_prop))
    have hwa : ContinuousWithinAt
        (fun p : unitInterval × (↥(σ.1.inf U) × StandardSimplex σ.1) ↦
          Hfun (p.1, openCoverHomotopyColimitChart U hU σ p.2)) NB (t₀, (x₀, u₀)) := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ (mem_of_mem_nhds hNB)]
      refine (((continuous_openCoverHomotopyColimitChart U hU τ).comp hloc).continuousAt
        (x := ⟨(t₀, (x₀, u₀)), mem_of_mem_nhds hNB⟩)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
      exact OpenCoverHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ τ (loc q).2))
    exact hwa.continuousAt hNB
  exact ⟨⟨⟨Hfun, hHcont⟩,
    fun e ↦ OpenCoverHomotopyColimit.ext rfl (Subtype.ext (Finsupp.ext fun i ↦ by
      simp [Hfun, pouHocolimSection, pouFinsupp])),
    fun e ↦ OpenCoverHomotopyColimit.ext rfl (Subtype.ext (by simp [Hfun]))⟩⟩

/-- Any two partitions of unity subordinate to the same open cover `U` induce homotopic nerve maps
via straight-line homotopy in barycentric coordinates. -/
theorem partitionOfUnityNerveMap_homotopic (ρ₀ ρ₁ : PartitionOfUnity ι X Set.univ)
    (hρ₀ : ρ₀.IsSubordinate (fun i ↦ (U i : Set X)))
    (hρ₁ : ρ₁.IsSubordinate (fun i ↦ (U i : Set X))) :
    (partitionOfUnityNerveMap U hU ρ₀ hρ₀).Homotopic
      (partitionOfUnityNerveMap U hU ρ₁ hρ₁) :=
  ((ContinuousMap.Homotopic.refl (openCoverHomotopyColimitProjNerve U hU)).comp
    (pouSection_homotopic_id U hU ρ₀ hρ₀)).comp
    (ContinuousMap.Homotopic.refl (pouHocolimSection U hU ρ₁ hρ₁))

/-- For a paracompact normal space `X` and an open cover `U` of `X`, the projection
`openCoverHomotopyColimitProjSpace U hU : OpenCoverHomotopyColimit U hU → X` is a homotopy
equivalence. -/
theorem openCoverHomotopyColimit_homotopyEquiv_space [ParacompactSpace X] [NormalSpace X]
    (hcov : ⋃ i, (U i : Set X) = Set.univ) :
    ∃ e : OpenCoverHomotopyColimit U hU ≃ₕ X,
      e.toFun = openCoverHomotopyColimitProjSpace U hU := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := X) (s := Set.univ)
    isClosed_univ (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) (by rw [hcov])
  have hr : ((openCoverHomotopyColimitProjSpace U hU).comp (pouHocolimSection U hU ρ hρ)) =
      ContinuousMap.id X := ContinuousMap.ext fun _ ↦ rfl
  exact ⟨⟨openCoverHomotopyColimitProjSpace U hU, pouHocolimSection U hU ρ hρ,
    pouSection_homotopic_id U hU ρ hρ, hr ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id X)⟩,
    rfl⟩

end OpenCoverDefs

/-! #### Inductive Cofiber-Gluing Proof of `OpenCoverHomotopyColimit U hU ≃ₕ |N(U)|` -/

private structure SubcomplexHocolim {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (L : PreAbstractSimplicialComplex ι) where
  spacePt : X
  nervePt : Realization (openCoverNerve U hU)
  support_mem : nervePt.1.support ∈ L
  mem_cover : ∀ i ∈ nervePt.1.support, spacePt ∈ U i

private theorem SubcomplexHocolim.ext' {ι : Type u} {X : Type v} [TopologicalSpace X]
    {U : ι → Opens X} {hU : ∀ i, (U i : Set X).Nonempty}
    {L : PreAbstractSimplicialComplex ι} {a b : SubcomplexHocolim U hU L}
    (h₁ : a.spacePt = b.spacePt) (h₂ : a.nervePt = b.nervePt) : a = b := by
  cases a; cases b; simp only at h₁ h₂; subst h₁; subst h₂; rfl

private def subcomplexHocolimChart {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (L : PreAbstractSimplicialComplex ι)
    (σ : {s : Finset ι // s ∈ L ∧ s ∈ openCoverNerve U hU}) :
    ↥(σ.1.inf U) × StandardSimplex σ.1 → SubcomplexHocolim U hU L :=
  fun p ↦ ⟨p.1.1, faceInclusion (openCoverNerve U hU) ⟨σ.1, σ.2.2⟩ p.2,
    (L.isRelLowerSet_faces σ.2.1).2 (by
      simpa only [faceInclusion_val] using StandardSimplex.support_subset p.2)
      ((openCoverNerve U hU).isRelLowerSet_faces
        (AbstractSimplicialComplex.support_mem (openCoverNerve U hU) _)).1,
    fun i hi ↦ (mem_finset_inf_opens.mp p.1.2) i (StandardSimplex.support_subset p.2
      (by simpa only [faceInclusion_val] using hi))⟩

private local instance instTopSubcomplexHocolim {ι : Type u} {X : Type v} [TopologicalSpace X]
    {U : ι → Opens X} {hU : ∀ i, (U i : Set X).Nonempty}
    {L : PreAbstractSimplicialComplex ι} :
    TopologicalSpace (SubcomplexHocolim U hU L) :=
  ⨆ σ : {s : Finset ι // s ∈ L ∧ s ∈ openCoverNerve U hU},
    TopologicalSpace.coinduced (subcomplexHocolimChart U hU L σ) inferInstance

private theorem continuous_subChart {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (L : PreAbstractSimplicialComplex ι)
    (σ : {s : Finset ι // s ∈ L ∧ s ∈ openCoverNerve U hU}) :
    Continuous (subcomplexHocolimChart U hU L σ) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun τ ↦
    TopologicalSpace.coinduced (subcomplexHocolimChart U hU L τ) inferInstance) σ)

private theorem continuous_iff_subChart {ι : Type u} {X : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (L : PreAbstractSimplicialComplex ι)
    {f : SubcomplexHocolim U hU L → Z} :
    Continuous f ↔ ∀ σ : {s : Finset ι // s ∈ L ∧ s ∈ openCoverNerve U hU},
      Continuous (f ∘ subcomplexHocolimChart U hU L σ) := by
  change @Continuous _ _ (⨆ σ, _) _ f ↔ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

private abbrev SubcomplexNerveSubspace {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (L : PreAbstractSimplicialComplex ι) : Type u :=
  {y : Realization (openCoverNerve U hU) // y.1.support ∈ L}

private abbrev SimplexBoundarySub {ι : Type u} (σ : Finset ι) : Type u :=
  {u : StandardSimplex σ // u.1.support ⊂ σ}

private theorem isClosed_simplexBoundary {ι : Type u} (σ : Finset ι) :
    IsClosed {u : StandardSimplex σ | u.1.support ⊂ σ} := by
  have hEq : {u : StandardSimplex σ | u.1.support ⊂ σ} =
      ⋃ i ∈ σ, {u : StandardSimplex σ | u.1 i = 0} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ let ⟨i, hiσ, hinot⟩ := Finset.exists_of_ssubset h
      ⟨i, hiσ, Finsupp.notMem_support_iff.mp hinot⟩,
      fun ⟨i, hiσ, hi0⟩ ↦ Finset.ssubset_iff_subset_ne.mpr ⟨StandardSimplex.support_subset u,
        fun hEq ↦ (Finsupp.mem_support_iff.mp (hEq.symm ▸ hiσ)) hi0⟩⟩
  rw [hEq]
  exact Set.Finite.isClosed_biUnion σ.finite_toSet fun i _ ↦
    isClosed_eq ((continuous_apply i).comp continuous_induced_dom) continuous_const

private theorem hasHomotopyExtensionProperty_simplexBoundary {ι : Type u}
    {σ : Finset ι} (hσ : σ.Nonempty) :
    TauCeti.HasHomotopyExtensionProperty {u : StandardSimplex σ | u.1.support ⊂ σ} := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hσ)
  let eFin : Fin (n + 1) ≃ σ :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hn)).symm
  let f : Fin (n + 1) ↪ ι := ⟨fun i ↦ (eFin i).1, fun a b h ↦ eFin.injective (Subtype.ext h)⟩
  have hImg : Finset.univ.image f = σ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (eFin i).2, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by
      change (eFin (eFin.symm ⟨x, hx⟩)).1 = x; simp⟩⟩
  have hfTop : Finset.univ.image f ∈ (⊤ : AbstractSimplicialComplex ι) := hImg.symm ▸ hσ
  let hBall := AbstractSimplicialComplex.simplexClosedBallHomeomorph
    (⊤ : AbstractSimplicialComplex ι) f hfTop
  let hSimp := AbstractSimplicialComplex.simplexRealizationHomeomorph
    (⊤ : AbstractSimplicialComplex ι) σ hσ
  let eSet : {x : Realization (⊤ : AbstractSimplicialComplex ι) //
      x.1.support ⊆ Finset.univ.image f} ≃ₜ
      {x : Realization (⊤ : AbstractSimplicialComplex ι) //
        x.1.support ∈ PreAbstractSimplicialComplex.simplex σ} :=
    { toFun := fun x ↦ ⟨x.1, PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨AbstractSimplicialComplex.support_mem _ x.1, hImg ▸ x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, hImg.symm ▸ (PreAbstractSimplicialComplex.mem_simplex.mp x.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let hTotal : Metric.closedBall (0 : Fin n → ℝ) 1 ≃ₜ StandardSimplex σ :=
    (hBall.trans eSet).trans hSimp.symm
  have hval : ∀ x, (hTotal x).1 = (hBall x).1.1 := fun x ↦
    AbstractSimplicialComplex.simplexRealizationHomeomorph_symm_val _ σ hσ (eSet (hBall x))
  have hImgSph : hTotal '' (Subtype.val ⁻¹' Metric.sphere (0 : Fin n → ℝ) 1) =
      {u : StandardSimplex σ | u.1.support ⊂ σ} := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨StandardSimplex.support_subset _, fun hEq ↦ ?_⟩
      have hlt : ‖(x : Fin n → ℝ)‖ < 1 :=
        (AbstractSimplicialComplex.simplexClosedBallHomeomorph_support_eq_iff _ f hfTop x).mp
          (by rw [← hval x, hImg]; exact hEq)
      have heq1 : ‖(x : Fin n → ℝ)‖ = 1 := by simpa [Metric.mem_sphere] using hx
      linarith
    · intro hu
      have hu' : u.1.support ⊂ σ := hu
      refine ⟨hTotal.symm u, ?_, hTotal.apply_symm_apply u⟩
      change (hTotal.symm u : Fin n → ℝ) ∈ Metric.sphere 0 1
      rw [Metric.mem_sphere, dist_zero_right]
      refine le_antisymm (mem_closedBall_zero_iff.mp (hTotal.symm u).2)
        (not_lt.mp fun hlt ↦ hu'.ne ?_)
      have h1 := (AbstractSimplicialComplex.simplexClosedBallHomeomorph_support_eq_iff
        _ f hfTop (hTotal.symm u)).mpr hlt
      have h2 : u.1 = (hBall (hTotal.symm u)).1.1 := by
        simpa only [hTotal.apply_symm_apply] using hval (hTotal.symm u)
      rw [h2, h1, hImg]
  rw [← hImgSph]
  exact TauCeti.hasHomotopyExtensionProperty_sphere_closedBall.image_of_isClosed hTotal
    (Metric.isClosed_sphere.preimage continuous_subtype_val)

private theorem hasHomotopyExtensionProperty_prod_simplexBoundary {ι : Type u} {Y : Type v}
    [TopologicalSpace Y] {σ : Finset ι} (hσ : σ.Nonempty) :
    TauCeti.HasHomotopyExtensionProperty {p : Y × StandardSimplex σ | p.2.1.support ⊂ σ} := by
  obtain ⟨r, hr_mem, hr_fix⟩ := (hasHomotopyExtensionProperty_simplexBoundary hσ).exists_retraction
  let r' : C(unitInterval × (Y × StandardSimplex σ), unitInterval × (Y × StandardSimplex σ)) :=
    ⟨fun p ↦ ((r (p.1, p.2.2)).1, (p.2.1, (r (p.1, p.2.2)).2)), by fun_prop⟩
  refine TauCeti.hasHomotopyExtensionProperty_of_retraction (r := r')
    ((isClosed_simplexBoundary σ).preimage continuous_snd) (fun p ↦ ?_) (fun p hp ↦ ?_)
  · have h1 := TauCeti.mem_cylinderExtensionDomain_iff.mp (hr_mem (p.1, p.2.2))
    exact TauCeti.mem_cylinderExtensionDomain_iff.mpr h1
  · have h1 : p.1 = 0 ∨ p.2.2 ∈ {u : StandardSimplex σ | u.1.support ⊂ σ} :=
      TauCeti.mem_cylinderExtensionDomain_iff.mp hp
    have hfix : r (p.1, p.2.2) = (p.1, p.2.2) :=
      hr_fix (p.1, p.2.2) (TauCeti.mem_cylinderExtensionDomain_iff.mpr h1)
    change ((r (p.1, p.2.2)).1, (p.2.1, (r (p.1, p.2.2)).2)) = (p.1, (p.2.1, p.2.2)); rw [hfix]

private theorem pushoutGluingEquiv {A X Y Z : Type w} {A' X' Y' Z' : Type u}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace A'] [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
    {i : C(A, X)} {g : C(A, Y)} {j : C(X, Z)} {k : C(Y, Z)}
    {i' : C(A', X')} {g' : C(A', Y')} {j' : C(X', Z')} {k' : C(Y', Z')}
    (hZ : IsPushout (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom j) (TopCat.ofHom k))
    (hZ' : IsPushout (TopCat.ofHom i') (TopCat.ofHom g') (TopCat.ofHom j') (TopCat.ofHom k'))
    (hi : Topology.IsEmbedding i) (hiHEP : TauCeti.HasHomotopyExtensionProperty (Set.range i))
    (hi' : Topology.IsEmbedding i') (hi'HEP : TauCeti.HasHomotopyExtensionProperty (Set.range i'))
    (eu : A ≃ₕ A') (ev : X ≃ₕ X') (ew : Y ≃ₕ Y') (φ : C(Z, Z'))
    (hi_comm : ev.toFun.comp i = i'.comp eu.toFun)
    (hg_comm : ew.toFun.comp g = g'.comp eu.toFun)
    (hj_comm : φ.comp j = j'.comp ev.toFun) (hk_comm : φ.comp k = k'.comp ew.toFun) :
    ∃ e : Z ≃ₕ Z', e.toFun = φ := by
  let hpZ := HomotopyPushout.homotopyEquivPushoutOfLeft hZ hi hiHEP
  let hpZ' := HomotopyPushout.homotopyEquivPushoutOfLeft hZ' hi' hi'HEP
  let eL := HomotopyPushout.homotopyEquivLeft i g ev
  let eR := ((HomotopyPushout.symmHomeomorph (ev.toFun.comp i) g).toHomotopyEquiv.trans
    (HomotopyPushout.homotopyEquivLeft g (ev.toFun.comp i) ew)).trans
    (HomotopyPushout.symmHomeomorph (ew.toFun.comp g) (ev.toFun.comp i)).toHomotopyEquiv
  let castHP : HomotopyPushout (ev.toFun.comp i) (ew.toFun.comp g) ≃ₕ
      HomotopyPushout (i'.comp eu.toFun) (g'.comp eu.toFun) :=
    hi_comm ▸ hg_comm ▸ ContinuousMap.HomotopyEquiv.refl _
  let eHP := ((eL.trans eR).trans castHP).trans (HomotopyPushout.homotopyEquivMid i' g' eu)
  have hsq : hpZ'.toFun.comp eHP.toFun = φ.comp hpZ.toFun := by
    refine ContinuousMap.ext fun p ↦ ?_
    induction p using HomotopyPushout.ind with
    | left x =>
      have hc : ∀ {f₁ f₂ : C(A, X')} {g₁ g₂ : C(A, Y')} (hf : f₁ = f₂) (hg : g₁ = g₂) (x' : X'),
          (hf ▸ hg ▸ ContinuousMap.HomotopyEquiv.refl _ :
            HomotopyPushout f₁ g₁ ≃ₕ HomotopyPushout f₂ g₂) (HomotopyPushout.inl f₁ g₁ x') =
            HomotopyPushout.inl f₂ g₂ x' := by rintro _ _ _ _ rfl rfl _; rfl
      change hpZ' (HomotopyPushout.homotopyEquivMid i' g' eu
        (castHP (HomotopyPushout.symmHomeomorph _ _
          (HomotopyPushout.homotopyEquivLeft g (ev.toFun.comp i) ew
            (HomotopyPushout.symmHomeomorph _ _ (eL (HomotopyPushout.inl _ _ x))))))) = φ (hpZ _)
      rw [HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        hc hi_comm hg_comm, HomotopyPushout.homotopyEquivMid_inl,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun]
      exact (HomotopyPushout.toPushout_inl hZ' (ev x)).trans
        ((DFunLike.congr_fun hj_comm x).symm.trans
          (congrArg φ (HomotopyPushout.toPushout_inl hZ x).symm))
    | right y =>
      have hc : ∀ {f₁ f₂ : C(A, X')} {g₁ g₂ : C(A, Y')} (hf : f₁ = f₂) (hg : g₁ = g₂) (y' : Y'),
          (hf ▸ hg ▸ ContinuousMap.HomotopyEquiv.refl _ :
            HomotopyPushout f₁ g₁ ≃ₕ HomotopyPushout f₂ g₂) (HomotopyPushout.inr f₁ g₁ y') =
            HomotopyPushout.inr f₂ g₂ y' := by rintro _ _ _ _ rfl rfl _; rfl
      change hpZ' (HomotopyPushout.homotopyEquivMid i' g' eu
        (castHP (HomotopyPushout.symmHomeomorph _ _
          (HomotopyPushout.homotopyEquivLeft g (ev.toFun.comp i) ew
            (HomotopyPushout.symmHomeomorph _ _ (eL (HomotopyPushout.inr _ _ y))))))) = φ (hpZ _)
      rw [HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        hc hi_comm hg_comm, HomotopyPushout.homotopyEquivMid_inr,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun]
      exact (HomotopyPushout.toPushout_inr hZ' (ew y)).trans
        ((DFunLike.congr_fun hk_comm y).symm.trans
          (congrArg φ (HomotopyPushout.toPushout_inr hZ y).symm))
    | cyl q =>
      have hc : ∀ {f₁ f₂ : C(A, X')} {g₁ g₂ : C(A, Y')} (hf : f₁ = f₂) (hg : g₁ = g₂)
          (q' : unitInterval × A),
          (hf ▸ hg ▸ ContinuousMap.HomotopyEquiv.refl _ :
            HomotopyPushout f₁ g₁ ≃ₕ HomotopyPushout f₂ g₂) (HomotopyPushout.mkCyl f₁ g₁ q') =
            HomotopyPushout.mkCyl f₂ g₂ q' := by rintro _ _ _ _ rfl rfl _; rfl
      change hpZ' (HomotopyPushout.homotopyEquivMid i' g' eu
        (castHP (HomotopyPushout.symmHomeomorph _ _
          (HomotopyPushout.homotopyEquivLeft g (ev.toFun.comp i) ew
            (HomotopyPushout.symmHomeomorph _ _ (eL (HomotopyPushout.mkCyl _ _ q))))))) = φ (hpZ _)
      rw [HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        hc hi_comm hg_comm, HomotopyPushout.homotopyEquivMid_mkCyl,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun]
      exact (HomotopyPushout.toPushout_mkCyl hZ' _).trans
        (((congrArg j' (DFunLike.congr_fun hi_comm q.2).symm).trans
          (DFunLike.congr_fun hj_comm (i q.2)).symm).trans
          (congrArg φ (HomotopyPushout.toPushout_mkCyl hZ q).symm))
  let eTotal : Z ≃ₕ Z' := (hpZ.symm.trans eHP).trans hpZ'
  have hhom : eTotal.toFun.Homotopic φ := by
    have hEq : eTotal.toFun = (φ.comp hpZ.toFun).comp hpZ.invFun := by
      change (hpZ'.toFun.comp eHP.toFun).comp hpZ.invFun = _; rw [hsq]
    rw [hEq, ContinuousMap.comp_assoc]
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl φ).comp hpZ.right_inv
  exact ⟨⟨φ, eTotal.invFun, ((ContinuousMap.Homotopic.refl eTotal.invFun).comp hhom.symm).trans
    eTotal.left_inv, (hhom.symm.comp (ContinuousMap.Homotopic.refl eTotal.invFun)).trans
    eTotal.right_inv⟩, rfl⟩

private def prodSndHomotopyEquiv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] : Y × Z ≃ₕ Z where
  toFun := ContinuousMap.snd
  invFun := ⟨fun z ↦ (Classical.arbitrary Y, z), continuous_const.prodMk continuous_id⟩
  left_inv := by
    rcases ContinuousMap.homotopic_of_contractibleSpace (ContinuousMap.id Y)
      (ContinuousMap.const Y (Classical.arbitrary Y)) with ⟨H⟩
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p ↦ (H (p.1, p.2.1), p.2.2), by fun_prop⟩,
      fun p ↦ Prod.ext (H.apply_zero p.1) rfl, fun p ↦ Prod.ext (H.apply_one p.1) rfl⟩⟩
  right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id Z)

private theorem continuous_of_finset_isClosed_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} (s : Finset ι) (C : ι → Set X) (f : X → Y)
    (hclosed : ∀ i ∈ s, IsClosed (C i)) (hcov : ∀ x : X, ∃ i ∈ s, x ∈ C i)
    (hcont : ∀ i ∈ s, ContinuousOn f (C i)) : Continuous f := by
  classical
  rw [← continuousOn_univ]
  refine (?_ : ContinuousOn f (⋃ i ∈ s, C i)).mono fun x _ ↦
    let ⟨i, hi, hxi⟩ := hcov x; Set.mem_biUnion hi hxi
  clear hcov
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hcont a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)))
      (hclosed a (Finset.mem_insert_self a s))
      (Set.Finite.isClosed_biUnion s.finite_toSet fun i hi ↦
        hclosed i (Finset.mem_insert_of_mem hi))

private theorem isPushout_topCat_of_decomp {A B Y Z : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
    {i : C(A, B)} {g : C(A, Y)} {j : C(B, Z)} {k : C(Y, Z)}
    (hcomm : ∀ a, j (i a) = k (g a)) (P : Z → Prop)
    (leftInv : (z : Z) → P z → B) (rightInv : (z : Z) → ¬ P z → Y)
    (hj_left : ∀ (z : Z) (h : P z), j (leftInv z h) = z)
    (hk_right : ∀ (z : Z) (h : ¬ P z), k (rightInv z h) = z)
    (hleft_j : ∀ (b : B) (h : P (j b)), leftInv (j b) h = b)
    (hright_j : ∀ (b : B) (h : ¬ P (j b)), ∃ a : A, i a = b ∧ g a = rightInv (j b) h)
    (hP_k : ∀ y : Y, ¬ P (k y)) (hright_k : ∀ y : Y, rightInv (k y) (hP_k y) = y)
    (hcont : ∀ {W : Type w} [TopologicalSpace W] (f : Z → W),
      Continuous (f ∘ j) → Continuous (f ∘ k) → Continuous f) :
    IsPushout (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom j) (TopCat.ofHom k) := by
  classical
  refine ⟨⟨by ext a; exact hcomm a⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s ↦
    let descFun : Z → s.pt := fun z ↦ if h : P z then s.inl (leftInv z h) else s.inr (rightInv z h)
    have hdj : ∀ b : B, descFun (j b) = s.inl b := fun b ↦ by
      dsimp only [descFun]; split_ifs with h
      · exact congrArg s.inl (hleft_j b h)
      · obtain ⟨a, rfl, ha2⟩ := hright_j b h
        rw [← ha2]; exact (congrArg (fun f : TopCat.of A ⟶ s.pt ↦ f a) s.condition).symm
    have hdk : ∀ y : Y, descFun (k y) = s.inr y := fun y ↦ by
      dsimp only [descFun]; split_ifs with h
      · exact absurd h (hP_k y)
      · exact congrArg s.inr (hright_k y)
    TopCat.ofHom ⟨descFun, hcont descFun
      (s.inl.hom.continuous.congr fun b ↦ (hdj b).symm)
      (s.inr.hom.continuous.congr fun y ↦ (hdk y).symm)⟩)
    (fun s ↦ by
      ext b; change (if h : P (j b) then s.inl (leftInv (j b) h) else s.inr (rightInv (j b) h)) = _
      split_ifs with h
      · exact congrArg s.inl (hleft_j b h)
      · obtain ⟨a, rfl, ha2⟩ := hright_j b h
        rw [← ha2]; exact (congrArg (fun f : TopCat.of A ⟶ s.pt ↦ f a) s.condition).symm)
    (fun s ↦ by
      ext y; change (if h : P (k y) then s.inl (leftInv (k y) h) else s.inr (rightInv (k y) h)) = _
      split_ifs with h
      · exact absurd h (hP_k y)
      · exact congrArg s.inr (hright_k y))
    (fun s m hm₁ hm₂ ↦ by
      ext z; change m z = if h : P z then s.inl (leftInv z h) else s.inr (rightInv z h)
      split_ifs with h
      · rw [← hm₁]; exact congrArg m (hj_left z h).symm
      · rw [← hm₂]; exact congrArg m (hk_right z h).symm)⟩⟩

private def removeMaxFace {ι : Type u} (L : PreAbstractSimplicialComplex ι)
    {σ₀ : Finset ι} (hmax : ∀ τ ∈ L, σ₀ ⊆ τ → τ = σ₀) : PreAbstractSimplicialComplex ι where
  faces := L.faces \ {σ₀}
  isRelLowerSet_faces := fun _ ⟨hτL, hτne⟩ ↦
    ⟨(L.isRelLowerSet_faces hτL).1, fun _ hρτ hρne ↦
      ⟨(L.isRelLowerSet_faces hτL).2 hρτ hρne, fun hEq ↦ hτne (hmax _ hτL (hEq ▸ hρτ))⟩⟩

private theorem continuous_subcomplexBoundaryAttach {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ (openCoverNerve U hU).toPreAbstractSimplicialComplex)
    {σ₀ : Finset ι} (hσ₀L : σ₀ ∈ L) (hmax : ∀ τ ∈ L, σ₀ ⊆ τ → τ = σ₀) :
    Continuous (fun p : ↥(σ₀.inf U) × SimplexBoundarySub σ₀ ↦
      (⟨p.1.1, faceInclusion (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ p.2.1,
        ⟨AbstractSimplicialComplex.support_faceInclusion_mem hL hσ₀L p.2.1,
          by simpa only [faceInclusion_val, Set.mem_singleton_iff] using p.2.2.ne⟩,
        fun idx hidx ↦ (mem_finset_inf_opens.mp p.1.2) idx (StandardSimplex.support_subset p.2.1
          (by simpa only [faceInclusion_val] using hidx))⟩ :
        SubcomplexHocolim U hU (removeMaxFace L hmax))) := by
  classical
  by_cases hcard1 : σ₀.card ≤ 1
  · have : IsEmpty (↥(σ₀.inf U) × SimplexBoundarySub σ₀) := ⟨fun p ↦ by
      have hne_s : p.2.1.1.support.Nonempty := by
        have := (AbstractSimplicialComplex.support_mem _
          (faceInclusion (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ p.2.1)).1
        simpa only [faceInclusion_val] using this
      have := Finset.card_lt_card p.2.2; have := Finset.card_pos.mpr hne_s; omega⟩
    exact continuous_of_discreteTopology
  · push Not at hcard1
    refine continuous_of_finset_isClosed_cover σ₀
      (fun idx ↦ {p : ↥(σ₀.inf U) × SimplexBoundarySub σ₀ | p.2.1.1 idx = 0}) _
      (fun idx _ ↦ isClosed_eq ((continuous_apply idx).comp
        ((continuous_induced_dom : Continuous fun u : StandardSimplex σ₀ ↦ (u.1 : ι → ℝ)).comp
          (continuous_subtype_val.comp continuous_snd))) continuous_const)
      (fun p ↦ let ⟨idx, h1, h2⟩ := Finset.exists_of_ssubset p.2.2
        ⟨idx, h1, Finsupp.notMem_support_iff.mp h2⟩)
      (fun idx hidx ↦ ?_)
    have hτL' : σ₀.erase idx ∈ removeMaxFace L hmax :=
      ⟨(L.isRelLowerSet_faces hσ₀L).2 (Finset.erase_subset idx σ₀)
        (by rw [← Finset.card_pos, Finset.card_erase_of_mem hidx]; omega),
       fun hEq ↦ Finset.notMem_erase idx σ₀ (hEq.symm ▸ hidx)⟩
    let lift : {p : ↥(σ₀.inf U) × SimplexBoundarySub σ₀ | p.2.1.1 idx = 0} →
        ↥((σ₀.erase idx).inf U) × StandardSimplex (σ₀.erase idx) := fun p ↦
      (⟨p.1.1.1, (Finset.inf_mono (f := U) (Finset.erase_subset idx σ₀)) p.1.1.2⟩,
       ⟨p.1.2.1.1, by
         simp only [Finset.coe_image]
         exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
           ⟨StandardSimplex.nonneg p.1.2.1, StandardSimplex.sum_eq_one p.1.2.1,
            fun j hj ↦ Finset.mem_erase.mpr ⟨fun hEq ↦
              (Finsupp.mem_support_iff.mp hj) (hEq ▸ p.2),
              StandardSimplex.support_subset p.1.2.1 hj⟩⟩⟩)
    have hliftCont : Continuous lift :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        _).prodMk (continuous_induced_rng.mpr
          ((continuous_induced_dom : Continuous fun u : StandardSimplex σ₀ ↦ (u.1 : ι → ℝ)).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subChart U hU (removeMaxFace L hmax)
      ⟨σ₀.erase idx, hτL', hL hτL'.1⟩).comp hliftCont).congr fun p ↦ SubcomplexHocolim.ext' rfl
        (Subtype.ext (by simp [subcomplexHocolimChart, lift, faceInclusion_val]))

private theorem isPushout_subcomplexNerve {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ (openCoverNerve U hU).toPreAbstractSimplicialComplex)
    {σ₀ : Finset ι} (hσ₀L : σ₀ ∈ L) (hmax : ∀ τ ∈ L, σ₀ ⊆ τ → τ = σ₀) :
    IsPushout
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(SimplexBoundarySub σ₀, StandardSimplex σ₀)))
      (TopCat.ofHom (⟨fun u ↦ ⟨faceInclusion (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ u.1,
        ⟨AbstractSimplicialComplex.support_faceInclusion_mem hL hσ₀L u.1,
         by simpa only [faceInclusion_val, Set.mem_singleton_iff] using u.2.ne⟩⟩,
        ((continuous_faceInclusion _ ⟨σ₀, hL hσ₀L⟩).comp continuous_subtype_val).subtype_mk _⟩ :
        C(SimplexBoundarySub σ₀, SubcomplexNerveSubspace U hU (removeMaxFace L hmax))))
      (TopCat.ofHom (⟨fun u ↦ ⟨faceInclusion (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ u,
        AbstractSimplicialComplex.support_faceInclusion_mem hL hσ₀L u⟩,
        (continuous_faceInclusion _ ⟨σ₀, hL hσ₀L⟩).subtype_mk _⟩ :
        C(StandardSimplex σ₀, SubcomplexNerveSubspace U hU L)))
      (TopCat.ofHom (⟨fun y ↦ ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩ :
        C(SubcomplexNerveSubspace U hU (removeMaxFace L hmax),
          SubcomplexNerveSubspace U hU L))) :=
  isPushout_topCat_of_decomp (fun _ ↦ rfl) (fun y ↦ y.1.1.support = σ₀)
    (fun y h ↦ ⟨y.1.1, by
      simp only [Finset.coe_image]
      exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
        ⟨Realization.nonneg _ y.1, Realization.sum_eq_one _ y.1, h.le⟩⟩)
    (fun y h ↦ ⟨y.1, ⟨y.2, h⟩⟩)
    (fun _ _ ↦ Subtype.ext (Subtype.ext
      (faceInclusion_val (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ _)))
    (fun _ _ ↦ rfl)
    (fun u _ ↦ Subtype.ext (faceInclusion_val (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ u))
    (fun u h ↦ ⟨⟨u, Finset.ssubset_iff_subset_ne.mpr ⟨StandardSimplex.support_subset u,
      fun hEq ↦ h (by
        change (faceInclusion (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ u).1.support = σ₀
        rwa [faceInclusion_val])⟩⟩, rfl, Subtype.ext rfl⟩)
    (fun y ↦ y.2.2) (fun _ ↦ rfl)
    (fun f hfj hfk ↦ by
      rw [AbstractSimplicialComplex.continuous_subtype_iff_faceInclusion hL]; intro τ hτ
      by_cases hτ₀ : τ = σ₀
      · subst hτ₀; exact hfj
      · refine (hfk.comp ((continuous_faceInclusion (openCoverNerve U hU) ⟨τ, hL hτ⟩).subtype_mk
          fun u ↦ ⟨AbstractSimplicialComplex.support_faceInclusion_mem hL hτ u,
            fun hEq ↦ hτ₀ (hmax τ hτ (hEq ▸ (by
              simpa only [faceInclusion_val] using StandardSimplex.support_subset u)))⟩)).congr
          fun _ ↦ rfl)

private theorem subcomplexHocolim_step_equiv {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ (openCoverNerve U hU).toPreAbstractSimplicialComplex)
    {σ₀ : Finset ι} (hσ₀L : σ₀ ∈ L) (hmax : ∀ τ ∈ L, σ₀ ⊆ τ → τ = σ₀)
    [ContractibleSpace ↥(σ₀.inf U)]
    (ew : SubcomplexHocolim U hU (removeMaxFace L hmax) ≃ₕ
      SubcomplexNerveSubspace U hU (removeMaxFace L hmax))
    (hew : ∀ p, ew p = ⟨p.nervePt, p.support_mem⟩) :
    ∃ e : SubcomplexHocolim U hU L ≃ₕ SubcomplexNerveSubspace U hU L,
      ∀ p, e p = ⟨p.nervePt, p.support_mem⟩ := by
  let L' := removeMaxFace L hmax
  let i : C(↥(σ₀.inf U) × SimplexBoundarySub σ₀, ↥(σ₀.inf U) × StandardSimplex σ₀) :=
    ⟨fun p ↦ (p.1, p.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  let g : C(↥(σ₀.inf U) × SimplexBoundarySub σ₀, SubcomplexHocolim U hU L') :=
    ⟨_, continuous_subcomplexBoundaryAttach U hU hL hσ₀L hmax⟩
  let j : C(↥(σ₀.inf U) × StandardSimplex σ₀, SubcomplexHocolim U hU L) :=
    ⟨subcomplexHocolimChart U hU L ⟨σ₀, hσ₀L, hL hσ₀L⟩,
     continuous_subChart U hU L ⟨σ₀, hσ₀L, hL hσ₀L⟩⟩
  let k : C(SubcomplexHocolim U hU L', SubcomplexHocolim U hU L) :=
    ⟨fun p ↦ ⟨p.spacePt, p.nervePt, p.support_mem.1, p.mem_cover⟩,
     (continuous_iff_subChart U hU L').mpr fun σ ↦ continuous_subChart U hU L ⟨σ.1, σ.2.1.1, σ.2.2⟩⟩
  have hPO : IsPushout (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom j) (TopCat.ofHom k) :=
    isPushout_topCat_of_decomp (fun _ ↦ SubcomplexHocolim.ext' rfl rfl)
      (fun e ↦ e.nervePt.1.support = σ₀)
      (fun e h ↦ (⟨e.spacePt, mem_finset_inf_opens.mpr fun idx hidx ↦
        e.mem_cover idx (h.symm ▸ hidx)⟩, ⟨e.nervePt.1, by
          simp only [Finset.coe_image]
          exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
            ⟨Realization.nonneg _ e.nervePt, Realization.sum_eq_one _ e.nervePt, h.le⟩⟩))
      (fun e h ↦ ⟨e.spacePt, e.nervePt, ⟨e.support_mem, h⟩, e.mem_cover⟩)
      (fun _ _ ↦ SubcomplexHocolim.ext' rfl (Subtype.ext
        (faceInclusion_val (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ _)))
      (fun _ _ ↦ rfl)
      (fun p _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext
        (faceInclusion_val (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ p.2)))
      (fun p h ↦ ⟨(p.1, ⟨p.2, Finset.ssubset_iff_subset_ne.mpr
        ⟨StandardSimplex.support_subset p.2, fun hEq ↦ h (by
          change (faceInclusion (openCoverNerve U hU) ⟨σ₀, hL hσ₀L⟩ p.2).1.support = σ₀
          rwa [faceInclusion_val])⟩⟩),
        rfl, SubcomplexHocolim.ext' rfl rfl⟩)
      (fun p ↦ p.support_mem.2) (fun _ ↦ rfl)
      (fun f hfj hfk ↦ (continuous_iff_subChart U hU L).mpr fun σ ↦ by
        by_cases hσ : σ.1 = σ₀
        · rcases σ with ⟨τ, hτ⟩; dsimp only at hσ; subst hσ; exact hfj
        · exact hfk.comp (continuous_subChart U hU L' ⟨σ.1, ⟨σ.2.1, hσ⟩, σ.2.2⟩))
  have hiHEP : TauCeti.HasHomotopyExtensionProperty (Set.range i) := by
    have hr : Set.range i = {p : ↥(σ₀.inf U) × StandardSimplex σ₀ | p.2.1.support ⊂ σ₀} := by
      ext p; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2.2, fun hp ↦ ⟨(p.1, ⟨p.2, hp⟩), rfl⟩⟩
    rw [hr]; exact hasHomotopyExtensionProperty_prod_simplexBoundary (hL hσ₀L).1
  have hi'HEP : TauCeti.HasHomotopyExtensionProperty
      (Set.range (Subtype.val : SimplexBoundarySub σ₀ → StandardSimplex σ₀)) := by
    simpa [Subtype.range_coe_subtype] using hasHomotopyExtensionProperty_simplexBoundary (hL hσ₀L).1
  let φ : C(SubcomplexHocolim U hU L, SubcomplexNerveSubspace U hU L) :=
    ⟨fun p ↦ ⟨p.nervePt, p.support_mem⟩, (continuous_iff_subChart U hU L).mpr fun σ ↦
      ((continuous_faceInclusion _ ⟨σ.1, σ.2.2⟩).comp continuous_snd).subtype_mk _⟩
  obtain ⟨e, he⟩ := pushoutGluingEquiv hPO (isPushout_subcomplexNerve U hU hL hσ₀L hmax)
    (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal) hiHEP
    Topology.IsEmbedding.subtypeVal hi'HEP prodSndHomotopyEquiv prodSndHomotopyEquiv ew φ
    (ContinuousMap.ext fun _ ↦ rfl)
    (ContinuousMap.ext fun p ↦ by change ew (g p) = _; rw [hew]; rfl)
    (ContinuousMap.ext fun _ ↦ rfl)
    (ContinuousMap.ext fun p ↦ Subtype.ext (congrArg Subtype.val (hew p)).symm)
  exact ⟨e, fun p ↦ by rw [he]; rfl⟩

private theorem exists_subcomplexHocolim_homotopyEquiv {ι : Type u} {X : Type v}
    [TopologicalSpace X] [Finite ι] (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hgood : ∀ s ∈ openCoverNerve U hU, ContractibleSpace ↥(s.inf U)) :
    ∀ (n : ℕ) (L : PreAbstractSimplicialComplex ι)
      (_hL : L ≤ (openCoverNerve U hU).toPreAbstractSimplicialComplex),
      (Set.toFinite L.faces).toFinset.card = n →
      ∃ e : SubcomplexHocolim U hU L ≃ₕ SubcomplexNerveSubspace U hU L,
        ∀ p, e p = ⟨p.nervePt, p.support_mem⟩ := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hL hcard
    let F : Finset (Finset ι) := (Set.toFinite L.faces).toFinset
    by_cases hne : F.Nonempty
    · obtain ⟨σ₀, hσ₀F, hmax⟩ := Finset.exists_max_image F Finset.card hne
      have hσ₀L : σ₀ ∈ L := (Set.Finite.mem_toFinset _).mp hσ₀F
      have hσ₀_max : ∀ τ ∈ L, σ₀ ⊆ τ → τ = σ₀ := fun τ hτ hsub ↦
        (Finset.eq_of_subset_of_card_le hsub (hmax τ ((Set.Finite.mem_toFinset _).mpr hτ))).symm
      let L' := removeMaxFace L hσ₀_max
      have hcard' : (Set.toFinite L'.faces).toFinset.card < n := by
        rw [← hcard]; refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ by
            rw [Set.Finite.mem_toFinset] at hτ ⊢; exact hτ.1, fun hEq ↦ by
            have hmem : σ₀ ∈ (Set.toFinite L'.faces).toFinset :=
              hEq.symm ▸ (show σ₀ ∈ (Set.toFinite L.faces).toFinset from hσ₀F)
            exact ((Set.Finite.mem_toFinset _).mp hmem).2 rfl⟩)
      obtain ⟨ew, hew⟩ := ih _ hcard' L' (fun _ h ↦ hL h.1) rfl
      have : ContractibleSpace ↥(σ₀.inf U) := hgood σ₀ (hL hσ₀L)
      exact subcomplexHocolim_step_equiv U hU hL hσ₀L hσ₀_max ew hew
    · have hLempty : ∀ τ, τ ∉ L := fun τ hτ ↦ hne ⟨τ, (Set.Finite.mem_toFinset _).mpr hτ⟩
      have hE : IsEmpty (SubcomplexHocolim U hU L) := ⟨fun p ↦ hLempty _ p.support_mem⟩
      have hY : IsEmpty (SubcomplexNerveSubspace U hU L) := ⟨fun p ↦ hLempty _ p.2⟩
      exact ⟨{ toFun := ⟨fun p ↦ ⟨p.nervePt, p.support_mem⟩, continuous_of_discreteTopology⟩
               invFun := ⟨fun y ↦ hY.elim y, continuous_of_discreteTopology⟩
               left_inv := ⟨⟨⟨fun tp ↦ hE.elim tp.2, continuous_of_discreteTopology⟩,
                 fun x ↦ hE.elim x, fun x ↦ hE.elim x⟩⟩
               right_inv := ⟨⟨⟨fun ty ↦ hY.elim ty.2, continuous_of_discreteTopology⟩,
                 fun y ↦ hY.elim y, fun y ↦ hY.elim y⟩⟩ }, fun _ ↦ rfl⟩

/-- For a finite good open cover `U` (every nonempty finite intersection `s.inf U` is contractible),
the nerve projection `openCoverHomotopyColimitProjNerve U hU : OpenCoverHomotopyColimit U hU →
|openCoverNerve U hU|` is a homotopy equivalence. -/
theorem openCoverHomotopyColimit_homotopyEquiv_realization {ι : Type u} {X : Type v}
    [TopologicalSpace X] [Finite ι]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hgood : ∀ s ∈ openCoverNerve U hU, ContractibleSpace ↥(s.inf U)) :
    ∃ e : OpenCoverHomotopyColimit U hU ≃ₕ Realization (openCoverNerve U hU),
      e.toFun = openCoverHomotopyColimitProjNerve U hU := by
  let L := (openCoverNerve U hU).toPreAbstractSimplicialComplex
  obtain ⟨e, he⟩ := exists_subcomplexHocolim_homotopyEquiv U hU hgood _ L le_rfl rfl
  let eDom : OpenCoverHomotopyColimit U hU ≃ₜ SubcomplexHocolim U hU L :=
    { toFun := fun p ↦ ⟨p.spacePt, p.nervePt,
        AbstractSimplicialComplex.support_mem _ p.nervePt, p.mem_cover⟩
      invFun := fun p ↦ ⟨p.spacePt, p.nervePt, p.mem_cover⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_iff_openCoverHomotopyColimitChart U hU).mpr fun σ ↦
        continuous_subChart U hU L ⟨σ.1, σ.2, σ.2⟩
      continuous_invFun := (continuous_iff_subChart U hU L).mpr fun σ ↦
        continuous_openCoverHomotopyColimitChart U hU ⟨σ.1, σ.2.2⟩ }
  let eCod : SubcomplexNerveSubspace U hU L ≃ₜ Realization (openCoverNerve U hU) :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, AbstractSimplicialComplex.support_mem _ y⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨(eDom.toHomotopyEquiv.trans e).trans eCod.toHomotopyEquiv, ContinuousMap.ext fun p ↦ ?_⟩
  exact congrArg Subtype.val (he (eDom p))

/-- **Paracompact Good Open Cover Homotopy Nerve Theorem**: for a paracompact normal space `X`
covered by finitely many nonempty open sets `U : ι → Opens X` whose nonempty finite intersections
are contractible, `X` is homotopy equivalent to the geometric realization of the open cover nerve
`|openCoverNerve U hU|`. -/
theorem paracompactGoodOpenCoverHomotopyNerveEquiv {ι : Type u} {X : Type v}
    [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X] [Finite ι]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hcov : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s ∈ openCoverNerve U hU, ContractibleSpace ↥(s.inf U)) :
    Nonempty (X ≃ₕ Realization (openCoverNerve U hU)) := by
  obtain ⟨e₁, _⟩ := openCoverHomotopyColimit_homotopyEquiv_space U hU hcov
  obtain ⟨e₂, _⟩ := openCoverHomotopyColimit_homotopyEquiv_realization U hU hgood
  exact ⟨e₁.symm.trans e₂⟩

end OpenCoverNerve

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The facet cover of the standard simplex boundary `∂Δ^{m+1}`: for each `i : Fin (m + 2)`,
the `i`-th facet is the `(m + 1)`-vertex simplex on `Finset.univ.erase i`. -/
def standardSuccSimplexBoundaryFacetCover (m : ℕ) (i : Fin (m + 2)) :
    PreAbstractSimplicialComplex (Fin (m + 2)) :=
  PreAbstractSimplicialComplex.simplex (Finset.univ.erase i)

@[grind =]
theorem mem_standardSuccSimplexBoundaryFacetCover_iff (m : ℕ) (i : Fin (m + 2))
    {σ : Finset (Fin (m + 2))} :
    σ ∈ standardSuccSimplexBoundaryFacetCover m i ↔ σ.Nonempty ∧ σ ⊆ Finset.univ.erase i :=
  PreAbstractSimplicialComplex.mem_simplex

/-- Every facet in `standardSuccSimplexBoundaryFacetCover m` has a face. -/
theorem standardSuccSimplexBoundaryFacetCover_nonempty (m : ℕ) (i : Fin (m + 2)) :
    (standardSuccSimplexBoundaryFacetCover m i).faces.Nonempty := by
  refine ⟨Finset.univ.erase i, PreAbstractSimplicialComplex.self_mem_simplex.mpr ?_⟩
  exact Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)

/-- Every facet of `∂Δ^{m+1}` is a subcomplex of `standardSuccSimplexBoundary m`. -/
theorem standardSuccSimplexBoundaryFacetCover_le (m : ℕ) (i : Fin (m + 2)) :
    standardSuccSimplexBoundaryFacetCover m i ≤
      (standardSuccSimplexBoundary m).toPreAbstractSimplicialComplex := by
  intro σ hσ
  obtain ⟨hne, hsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hσ
  change σ ∈ standardSuccSimplexBoundary m
  rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
  refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, fun hEq ↦ ?_⟩⟩
  exact (Finset.notMem_erase i Finset.univ) (hsub (hEq.symm ▸ Finset.mem_univ i))

/-- The facets cover `standardSuccSimplexBoundary m`. -/
theorem standardSuccSimplexBoundaryFacetCover_covers (m : ℕ) :
    ∀ σ ∈ standardSuccSimplexBoundary m,
      ∃ i : Fin (m + 2), σ ∈ standardSuccSimplexBoundaryFacetCover m i := by
  intro σ hσ
  obtain ⟨hne, hssub⟩ := AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hσ
  obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hssub
  refine ⟨i, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, fun j hj ↦ ?_⟩⟩
  exact Finset.mem_erase.mpr ⟨fun hEq ↦ hi (hEq ▸ hj), Finset.mem_univ j⟩

/-- The nerve of the facet cover of `∂Δ^{m+1}` is equal to `standardSuccSimplexBoundary m`. -/
theorem subcomplexCoverNerve_standardSuccSimplexBoundaryFacetCover (m : ℕ) :
    subcomplexCoverNerve (standardSuccSimplexBoundaryFacetCover m)
      (standardSuccSimplexBoundaryFacetCover_nonempty m) = standardSuccSimplexBoundary m := by
  refine SetLike.ext fun s ↦ ?_
  rw [mem_subcomplexCoverNerve_iff, AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
  constructor
  · rintro ⟨hs, σ, hσ⟩
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨j, hj⟩ := (PreAbstractSimplicialComplex.mem_simplex.mp (hσ i₀ hi₀)).1
    refine ⟨⟨i₀, hi₀⟩, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, fun hEq ↦ ?_⟩⟩
    have hj_mem : j ∈ s := hEq.symm ▸ Finset.mem_univ j
    exact (Finset.mem_erase.mp ((PreAbstractSimplicialComplex.mem_simplex.mp (hσ j hj_mem)).2 hj)).1
      rfl
  · rintro ⟨hs, hssub⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hssub
    refine ⟨hs, {j}, fun i hi ↦ PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨Finset.singleton_nonempty j, Finset.singleton_subset_iff.mpr
        (Finset.mem_erase.mpr ⟨fun hEq ↦ hj (hEq ▸ hi), Finset.mem_univ j⟩)⟩⟩

/-- For any index subset `s`, the intersection of the facets indexed by `s` is `simplex sᶜ`. -/
theorem subcomplexInter_standardSuccSimplexBoundaryFacetCover (m : ℕ) (s : Finset (Fin (m + 2))) :
    subcomplexInter (standardSuccSimplexBoundaryFacetCover m) s =
      PreAbstractSimplicialComplex.simplex sᶜ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_subcomplexInter_iff, PreAbstractSimplicialComplex.mem_simplex]
  refine ⟨fun ⟨hne, hσ⟩ ↦ ⟨hne, fun j hj ↦ Finset.mem_compl.mpr fun hjs ↦
      (Finset.mem_erase.mp ((PreAbstractSimplicialComplex.mem_simplex.mp (hσ j hjs)).2 hj)).1 rfl⟩,
    fun ⟨hne, hsub⟩ ↦ ⟨hne, fun i hi ↦ PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨hne, fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ (Finset.mem_compl.mp (hsub hj)) (hEq ▸ hi), Finset.mem_univ j⟩⟩⟩⟩

/-- Every nonempty intersection of facets of `∂Δ^{m+1}` is a simplex and therefore has a
contractible geometric realization. -/
theorem contractibleSpace_subcomplexInter_standardSuccSimplexBoundaryFacetCover (m : ℕ) :
    ∀ s ∈ subcomplexCoverNerve (standardSuccSimplexBoundaryFacetCover m)
      (standardSuccSimplexBoundaryFacetCover_nonempty m),
      ContractibleSpace
        (subcomplexInter (standardSuccSimplexBoundaryFacetCover m) s).Realization := by
  intro s hs
  rw [subcomplexCoverNerve_standardSuccSimplexBoundaryFacetCover,
    AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff] at hs
  rw [subcomplexInter_standardSuccSimplexBoundaryFacetCover]
  obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hs.2
  have : ContractibleSpace (Realization (orderComplex
      (TauCeti.SetLike.Face (PreAbstractSimplicialComplex.simplex sᶜ)))) :=
    contractibleSpace_orderComplex_of_isGreatest
      (p₀ := ⟨sᶜ, PreAbstractSimplicialComplex.self_mem_simplex.mpr ⟨j, Finset.mem_compl.mpr hj⟩⟩)
      fun τ ↦ (PreAbstractSimplicialComplex.mem_simplex.mp τ.2).2
  exact (subcomplexOrderComplexHomeomorph
    (PreAbstractSimplicialComplex.simplex sᶜ)).symm.toHomotopyEquiv.contractibleSpace

/-- Positive non-vacuity witness: applying Björner's subcomplex homotopy nerve theorem to the facet
cover of `∂Δ^{m+1}` yields an explicit homotopy equivalence `|∂Δ^{m+1}| ≃ₕ |N(U)|`. -/
def standardSuccSimplexBoundaryFacetCoverNerveEquiv (m : ℕ) :
    Realization (standardSuccSimplexBoundary m) ≃ₕ
      Realization (subcomplexCoverNerve (standardSuccSimplexBoundaryFacetCover m)
        (standardSuccSimplexBoundaryFacetCover_nonempty m)) :=
  bjornerSubcomplexHomotopyNerveEquiv (standardSuccSimplexBoundary m)
    (standardSuccSimplexBoundaryFacetCover m) (standardSuccSimplexBoundaryFacetCover_nonempty m)
    (standardSuccSimplexBoundaryFacetCover_le m) (standardSuccSimplexBoundaryFacetCover_covers m)
    (contractibleSpace_subcomplexInter_standardSuccSimplexBoundaryFacetCover m)

/-- Positive non-vacuity witness: the realization of the facet-cover nerve of `∂Δ^{m+1}` is
homotopy equivalent to the `m`-sphere `S^m`. -/
def standardSuccSimplexBoundaryFacetCoverNerveEquivSphere (m : ℕ) :
    Realization (subcomplexCoverNerve (standardSuccSimplexBoundaryFacetCover m)
        (standardSuccSimplexBoundaryFacetCover_nonempty m)) ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  (standardSuccSimplexBoundaryFacetCoverNerveEquiv m).symm.trans
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere m).toHomotopyEquiv

/-- Two-arc subcomplex cover of `∂Δ^2`: `U 0` is the edge `{0, 1}` and `U 1` is the union of the
edges `{0, 2}` and `{1, 2}` (negative sharpness witness for Björner's nerve theorem). -/
def triangleTwoArcCover (i : Fin 2) : PreAbstractSimplicialComplex (Fin 3) :=
  if i = 0 then PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 3))
  else
    { faces := {σ : Finset (Fin 3) |
        σ.Nonempty ∧ (σ ⊆ ({0, 2} : Finset (Fin 3)) ∨ σ ⊆ ({1, 2} : Finset (Fin 3)))}
      isRelLowerSet_faces := fun _ ⟨hne, hsub⟩ ↦
        ⟨hne, fun _ hτσ hτne ↦ ⟨hτne, hsub.imp (hτσ.trans ·) (hτσ.trans ·)⟩⟩ }

/-- Both subcomplexes in `triangleTwoArcCover` are nonempty. -/
theorem triangleTwoArcCover_nonempty (i : Fin 2) : (triangleTwoArcCover i).faces.Nonempty := by
  fin_cases i
  · exact ⟨{0}, PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨Finset.singleton_nonempty 0, by decide⟩⟩
  · exact ⟨{0}, Finset.singleton_nonempty 0, Or.inl (by decide)⟩

/-- Both arcs of `triangleTwoArcCover` are subcomplexes of `∂Δ^2`. -/
theorem triangleTwoArcCover_le (i : Fin 2) :
    triangleTwoArcCover i ≤ (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex := by
  intro σ hσ
  change σ ∈ standardSuccSimplexBoundary 1
  rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
  fin_cases i
  · obtain ⟨hne, hsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hσ
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, fun hEq ↦ ?_⟩⟩
    exact absurd (hsub (hEq.symm ▸ Finset.mem_univ (2 : Fin 3))) (by decide)
  · obtain ⟨hne, hsub | hsub⟩ := hσ
    · refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, fun hEq ↦ ?_⟩⟩
      exact absurd (hsub (hEq.symm ▸ Finset.mem_univ (1 : Fin 3))) (by decide)
    · refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, fun hEq ↦ ?_⟩⟩
      exact absurd (hsub (hEq.symm ▸ Finset.mem_univ (0 : Fin 3))) (by decide)

/-- The two arcs cover `standardSuccSimplexBoundary 1`. -/
theorem triangleTwoArcCover_covers :
    ∀ σ ∈ standardSuccSimplexBoundary 1, ∃ i : Fin 2, σ ∈ triangleTwoArcCover i := by
  intro σ hσ
  obtain ⟨hne, hssub⟩ := AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hσ
  obtain ⟨v, _, hv⟩ := Finset.exists_of_ssubset hssub
  fin_cases v
  · exact ⟨1, hne, Or.inr fun x hx ↦ by fin_cases x <;> simp_all⟩
  · exact ⟨1, hne, Or.inl fun x hx ↦ by fin_cases x <;> simp_all⟩
  · exact ⟨0, PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨hne, fun x hx ↦ by fin_cases x <;> simp_all⟩⟩

/-- The intersection `U 0 ∩ U 1` consists solely of the two disjoint vertices `{0}` and `{1}`. -/
theorem mem_subcomplexInter_triangleTwoArcCover_univ_iff {σ : Finset (Fin 3)} :
    σ ∈ subcomplexInter triangleTwoArcCover Finset.univ ↔ σ = {0} ∨ σ = {1} := by
  rw [mem_subcomplexInter_iff]
  constructor
  · rintro ⟨hne, h⟩
    have h0 : σ ⊆ ({0, 1} : Finset (Fin 3)) :=
      (PreAbstractSimplicialComplex.mem_simplex.mp (h 0 (Finset.mem_univ 0))).2
    rcases (h 1 (Finset.mem_univ 1)).2 with h02 | h12
    · exact Or.inl (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun x hx ↦ by
        have := h0 hx; have := h02 hx; fin_cases x <;> simp_all⟩)
    · exact Or.inr (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun x hx ↦ by
        have := h0 hx; have := h12 hx; fin_cases x <;> simp_all⟩)
  · rintro (rfl | rfl)
    · refine ⟨Finset.singleton_nonempty 0, fun i _ ↦ ?_⟩
      fin_cases i
      · exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty 0, by decide⟩
      · exact ⟨Finset.singleton_nonempty 0, Or.inl (by decide)⟩
    · refine ⟨Finset.singleton_nonempty 1, fun i _ ↦ ?_⟩
      fin_cases i
      · exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty 1, by decide⟩
      · exact ⟨Finset.singleton_nonempty 1, Or.inr (by decide)⟩

/-- The intersection `U 0 ∩ U 1` of the two-arc cover of `∂Δ^2` is discrete on two points and
therefore not contractible. -/
theorem not_contractibleSpace_subcomplexInter_triangleTwoArcCover :
    ¬ ContractibleSpace (subcomplexInter triangleTwoArcCover Finset.univ).Realization := by
  intro _
  let L := subcomplexInter triangleTwoArcCover Finset.univ
  have h0L : ({0} : Finset (Fin 3)) ∈ L :=
    mem_subcomplexInter_triangleTwoArcCover_univ_iff.mpr (Or.inl rfl)
  have h1L : ({1} : Finset (Fin 3)) ∈ L :=
    mem_subcomplexInter_triangleTwoArcCover_univ_iff.mpr (Or.inr rfl)
  let eFace : TauCeti.SetLike.Face L ≃o DiscretePosetTwo :=
    { toFun := fun σ ↦ if (0 : Fin 3) ∈ σ.1 then ⟨0⟩ else ⟨1⟩
      invFun := fun p ↦ if p.val = 0 then ⟨{0}, h0L⟩ else ⟨{1}, h1L⟩
      left_inv := fun σ ↦ by
        rcases mem_subcomplexInter_triangleTwoArcCover_univ_iff.mp σ.2 with h | h <;>
          exact Subtype.ext (by simp [h])
      right_inv := fun ⟨v⟩ ↦ by fin_cases v <;> simp
      map_rel_iff' := by
        intro a b
        change (if (0 : Fin 3) ∈ a.1 then DiscretePosetTwo.mk 0 else ⟨1⟩) ≤
          (if (0 : Fin 3) ∈ b.1 then ⟨0⟩ else ⟨1⟩) ↔ a.1 ⊆ b.1
        rcases mem_subcomplexInter_triangleTwoArcCover_univ_iff.mp a.2 with ha | ha <;>
          rcases mem_subcomplexInter_triangleTwoArcCover_univ_iff.mp b.2 with hb | hb <;>
          simp [ha, hb] }
  exact not_contractibleSpace_orderComplex_discretePosetTwo
    (((orderComplexIsoHomeomorph eFace).symm.trans
      (subcomplexOrderComplexHomeomorph L)).toHomotopyEquiv.contractibleSpace)

/-- The cover nerve of `triangleTwoArcCover` is the full `1`-simplex `⊤` on `Fin 2`. -/
theorem subcomplexCoverNerve_triangleTwoArcCover :
    subcomplexCoverNerve triangleTwoArcCover triangleTwoArcCover_nonempty =
      (⊤ : AbstractSimplicialComplex (Fin 2)) := by
  refine SetLike.ext fun s ↦ ?_
  rw [mem_subcomplexCoverNerve_iff]
  change (s.Nonempty ∧ ∃ σ, ∀ i ∈ s, σ ∈ triangleTwoArcCover i) ↔ s.Nonempty
  refine ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, {0}, fun i _ ↦ ?_⟩⟩
  fin_cases i
  · exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty 0, by decide⟩
  · exact ⟨Finset.singleton_nonempty 0, Or.inl (by decide)⟩

/-- The realization of the cover nerve of `triangleTwoArcCover` is contractible. -/
theorem contractibleSpace_realization_subcomplexCoverNerve_triangleTwoArcCover :
    ContractibleSpace
      (Realization (subcomplexCoverNerve triangleTwoArcCover triangleTwoArcCover_nonempty)) := by
  rw [subcomplexCoverNerve_triangleTwoArcCover]
  have : ContractibleSpace (Realization
      (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2))))) :=
    contractibleSpace_orderComplex_of_isGreatest
      (p₀ := ⟨Finset.univ, Finset.univ_nonempty⟩) fun τ ↦ Finset.subset_univ τ.1
  exact (barycentricSubdivisionOrderComplexHomeomorph
    (⊤ : AbstractSimplicialComplex (Fin 2))).symm.toHomotopyEquiv.contractibleSpace

/-- Negative sharpness witness: for `triangleTwoArcCover` of `∂Δ^2 ≃ₜ S^1`, whose intersection
`U 0 ∩ U 1` is disconnected, `|∂Δ^2|` is not homotopy equivalent to `|N(U)|`. -/
theorem not_homotopyEquiv_triangleTwoArcCover :
    ¬ Nonempty (Realization (standardSuccSimplexBoundary 1) ≃ₕ
      Realization (subcomplexCoverNerve triangleTwoArcCover triangleTwoArcCover_nonempty)) := by
  rintro ⟨e⟩
  have : ContractibleSpace
      (Realization (subcomplexCoverNerve triangleTwoArcCover triangleTwoArcCover_nonempty)) :=
    contractibleSpace_realization_subcomplexCoverNerve_triangleTwoArcCover
  have : ContractibleSpace (Realization (standardSuccSimplexBoundary 1)) := e.contractibleSpace
  have hSph : ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((realizationStandardSuccSimplexBoundaryHomeomorphSphere
      1).symm.toHomotopyEquiv).contractibleSpace
  exact TauCeti.not_contractibleSpace_sphere hSph

/-- Positive open-cover witness: the two overlapping open rays `(-∞, 1)` and `(0, ∞)` form a
finite good open cover of `ℝ`, instantiating `paracompactGoodOpenCoverHomotopyNerveEquiv`. -/
private theorem realTwoRaysOpenCover_homotopyNerve_witness :
    let U : Fin 2 → Opens ℝ := fun i ↦
      if i = 0 then ⟨Set.Iio 1, isOpen_Iio⟩ else ⟨Set.Ioi 0, isOpen_Ioi⟩
    ∃ (hU : ∀ i, (U i : Set ℝ).Nonempty),
      (⋃ i, (U i : Set ℝ) = Set.univ) ∧
      (∀ s ∈ openCoverNerve U hU, ContractibleSpace ↥(s.inf U)) ∧
      Nonempty (ℝ ≃ₕ Realization (openCoverNerve U hU)) := by
  intro U
  have hU : ∀ i, (U i : Set ℝ).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp [U]⟩
    · exact ⟨1, by simp [U]⟩
  have hcov : ⋃ i, (U i : Set ℝ) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x < 1
    · exact ⟨0, by simp [U, hx]⟩
    · exact ⟨1, by simp [U]; linarith⟩
  have hgood : ∀ s ∈ openCoverNerve U hU, ContractibleSpace ↥(s.inf U) := fun s hs ↦ by
    have hconv : Convex ℝ ((s.inf U : Opens ℝ) : Set ℝ) := by
      rw [Opens.coe_finset_inf, Finset.inf_eq_iInf, Set.iInf_eq_iInter]
      refine convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_
      fin_cases i
      · simpa [U] using convex_Iio (1 : ℝ)
      · simpa [U] using convex_Ioi (0 : ℝ)
    exact hconv.contractibleSpace ((mem_openCoverNerve_iff U hU).mp hs).2
  exact ⟨hU, hcov, hgood,
    paracompactGoodOpenCoverHomotopyNerveEquiv U hU hcov hgood⟩

end Witnesses

end PaperLib.AlgebraicTopology.CoverNerve

end
