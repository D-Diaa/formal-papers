/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ToricTopology.MomentAngle
public import PaperLib.Topology.ComplementPolyhedralProduct.Functoriality
public import PaperLib.Topology.ComplementPolyhedralProduct.JoinProduct
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.Topology.Covering.BalancedProduct.Basic

import Mathlib.Topology.LocalAtTarget
import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible

/-!
# Borel Constructions on Polyhedral Products and Classifying-Space Davis--Januszkiewicz Spaces

For arbitrary $\iota$, $(G_i)_{i \in \iota}$, and $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$,
this module develops Borel subspaces on `TauCeti.BalancedProduct`, Milnor classifying-space
Davis--Januszkiewicz spaces $\mathcal{DJ}_F(\underline{G})$ and moment-angle covers
$\widetilde{\mathcal{Z}}_F(\underline{G})$, open-quotient polyhedral orbit descent,
Borel--polyhedral commutation, contractible total-space projections, Borel disk retractions and
boundary torsors, principal quotient coverings over finite $\iota$, join products, functoriality,
and `Nontrivial` witnesses on $\partial \Delta^1$. All results are proved under standard Lean
axioms.

## Main definitions

- `PaperLib.BalancedProduct.subspace`: Borel subspace $E \times_G^{\mathrm{sub}} A \subseteq
  E \times_G X$.
- `PaperLib.TopologicalSpace.davisJanuszkiewiczSpace`,
  `PaperLib.TopologicalSpace.milnorMomentAngleCover`: Milnor classifying-space
  Davis--Januszkiewicz space $\mathcal{DJ}_F(\underline{G})$ and moment-angle cover
  $\widetilde{\mathcal{Z}}_F(\underline{G})$ (with precomplex and abstract simplicial complex
  specializations in `PaperLib.PreAbstractSimplicialComplex` and
  `PaperLib.AbstractSimplicialComplex`).
- `PaperLib.TopologicalSpace.polyhedralProductOrbitHomeomorph`,
  `PaperLib.TopologicalSpace.complementPolyhedralProductOrbitHomeomorph`: orbit-quotient descent
  homeomorphisms for coordinatewise open quotient maps with $G_i$-orbit fibers.
- `PaperLib.TopologicalSpace.borelPolyhedralProductHomeomorph`,
  `PaperLib.TopologicalSpace.borelComplementPolyhedralProductHomeomorph`: Borel--polyhedral
  commutation homeomorphisms.
- `PaperLib.TopologicalSpace.milnorToDavisJanuszkiewicz`,
  `PaperLib.TopologicalSpace.milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz`,
  `PaperLib.TopologicalSpace.milnorMomentAngleCoverMap`,
  `PaperLib.TopologicalSpace.davisJanuszkiewiczMap`: classifying projections, orbit
  identifications, and homomorphism functoriality.

## Main results

- `PaperLib.TopologicalSpace.isOpenQuotientMap_polyhedralProductFun`,
  `PaperLib.TopologicalSpace.isOpenQuotientMap_complementPolyhedralProductFun`: saturated
  open-quotient descent for polyhedral and complement polyhedral products.
- `PaperLib.TopologicalSpace.contractibleProdPolyhedralProductHomotopyEquiv`,
  `PaperLib.TopologicalSpace.contractibleProdComplementPolyhedralProductHomotopyEquiv`:
  homotopy invariance under products with arbitrary Tychonoff products of contractible spaces.
- `PaperLib.TopologicalSpace.borelComplexDiskHomotopyEquiv`,
  `PaperLib.TopologicalSpace.borelRealDiskHomotopyEquiv`,
  `PaperLib.TopologicalSpace.borelUnitComplexCircleHomeomorph`,
  `PaperLib.TopologicalSpace.borelUnitIntervalBoundaryHomeomorph`: Borel disk retractions and
  boundary torsor homeomorphisms.
- `PaperLib.TopologicalSpace.isQuotientCoveringMap_milnorToDavisJanuszkiewicz`,
  `PaperLib.TopologicalSpace.isCoveringMap_milnorToDavisJanuszkiewicz`,
  `PaperLib.TopologicalSpace.davisJanuszkiewiczSumJoinHomeomorph`,
  `PaperLib.TopologicalSpace.milnorMomentAngleCoverSumJoinHomeomorph`: principal covering
  structure over finite $\iota$ and join product decompositions.

## References

- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Mathematical Surveys and Monographs,
  vol. 204, American Mathematical Society, 2015, doi:10.1090/surv/204.
- M. W. Davis and T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*,
  Duke Math. J. **62** (1991), no. 2, 417--451, doi:10.1215/s0012-7094-91-06217-4.
- A. Bahri, M. Bendersky, F. R. Cohen, and S. Gitler, *The polyhedral product functor: a method
  of decomposition for moment-angle complexes, arrangements and related spaces*, Adv. Math.
  **225** (2010), no. 3, 1634--1668, doi:10.1016/j.aim.2010.03.026.
-/

public section

namespace PaperLib

namespace Sum
universe u
/-- Coordinatewise `Group` structure on `Sum.elim G H`. -/
@[to_additive /-- Coordinatewise `AddGroup` structure on `Sum.elim G H`. -/]
scoped instance instGroupElim {ι₁ ι₂ : Type*} {G : ι₁ → Type u} {H : ι₂ → Type u}
    [∀ i, Group (G i)] [∀ j, Group (H j)] : ∀ k : ι₁ ⊕ ι₂, Group (Sum.elim G H k)
  | .inl i => inferInstanceAs (Group (G i)) | .inr j => inferInstanceAs (Group (H j))
end Sum

namespace BalancedProduct
open Topology
variable (G E : Type*) {X : Type*} [Group G] [MulAction G E] [MulAction G X]
/-- Borel subspace $E \times_G^{\mathrm{sub}} A \subseteq E \times_G X$. -/
def subspace (A : Set X) : Set (TauCeti.BalancedProduct G E X) :=
  Quotient.mk (MulAction.orbitRel G (E × X)) '' (Set.univ ×ˢ A)

/-- Definitional unfolding of `PaperLib.BalancedProduct.subspace`. -/
lemma subspace_def (A : Set X) : subspace G E A =
    Quotient.mk (MulAction.orbitRel G (E × X)) '' (Set.univ ×ˢ A) := (rfl)
variable {G E}
/-- Membership criterion for `PaperLib.BalancedProduct.subspace`. -/
@[grind =] theorem mem_subspace_iff {A : Set X} {z : TauCeti.BalancedProduct G E X} :
    z ∈ subspace G E A ↔ ∃ e : E, ∃ a ∈ A, TauCeti.BalancedProduct.mk G e a = z := by
  simp only [subspace_def, Set.mem_image, Prod.exists, Set.mem_prod, Set.mem_univ, true_and]

/-- For $e \in E$ and $x \in A$, `TauCeti.BalancedProduct.mk G e x ∈ subspace G E A`. -/
theorem mk_mem_subspace {A : Set X} (e : E) {x : X} (hx : x ∈ A) :
    TauCeti.BalancedProduct.mk G e x ∈ subspace G E A := mem_subspace_iff.mpr ⟨e, x, hx, rfl⟩

/-- When $A$ is $G$-invariant, `TauCeti.BalancedProduct.mk G e x ∈ subspace G E A ↔ x ∈ A`. -/
theorem mk_mem_subspace_iff {A : Set X} (hA : ∀ g : G, Set.MapsTo (g • ·) A A) (e : E) (x : X) :
    TauCeti.BalancedProduct.mk G e x ∈ subspace G E A ↔ x ∈ A := by
  refine ⟨fun h ↦ ?_, mk_mem_subspace e⟩; obtain ⟨_, a, ha, heq⟩ := mem_subspace_iff.mp h
  obtain ⟨g, _, hga⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp heq.symm; exact hga ▸ hA g ha

/-- When $A$ is $G$-invariant, `Quotient.mk ⁻¹' subspace G E A = Set.univ ×ˢ A`. -/
theorem preimage_mk_subspace {A : Set X} (hA : ∀ g : G, Set.MapsTo (g • ·) A A) :
    Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹' subspace G E A = Set.univ ×ˢ A := by
  ext ⟨e, x⟩; simpa using mk_mem_subspace_iff hA e x
end BalancedProduct

open TopologicalSpace

namespace TopologicalSpace
open scoped Topology ContinuousMap
section DavisJanuszkiewiczDefs
variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (F : LowerSet (Set ι))
/-- Classifying-space Davis--Januszkiewicz space $\mathcal{DJ}_F(\underline{G})$. -/
@[expose] noncomputable def davisJanuszkiewiczSpace : Set (∀ i, TauCeti.classifyingSpace (G i)) :=
  polyhedralProduct (fun i ↦ {TauCeti.classifyingSpaceBasepoint (G i)}) F

/-- Definitional unfolding of `PaperLib.TopologicalSpace.davisJanuszkiewiczSpace`. -/
lemma davisJanuszkiewiczSpace_def : davisJanuszkiewiczSpace G F =
    polyhedralProduct (fun i ↦ {TauCeti.classifyingSpaceBasepoint (G i)}) F := (rfl)

/-- Milnor moment-angle cover $\widetilde{\mathcal{Z}}_F(\underline{G})$. -/
@[expose] noncomputable def milnorMomentAngleCover : Set (∀ i, TauCeti.universalGSpace (G i)) :=
  polyhedralProduct (fun i ↦ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))) F

/-- Definitional unfolding of `PaperLib.TopologicalSpace.milnorMomentAngleCover`. -/
lemma milnorMomentAngleCover_def : milnorMomentAngleCover G F = polyhedralProduct
    (fun i ↦ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))) F := (rfl)

/-- Basepoint orbits $G_i \cdot e_{0, i} \subseteq EG_i$ form a $G_i$-invariant pair. -/
instance instIsInvariantPairOrbitUniversalGSpaceBasepoint :
    IsInvariantPair G (fun i ↦ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))) :=
  ⟨fun _ g _ hx ↦ let ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hx
    hh ▸ MulAction.mem_orbit_iff.mpr ⟨g * h, mul_smul g h _⟩⟩

/-- Coordinatewise action of $\prod_i G_i$ on `milnorMomentAngleCover G F`. -/
noncomputable instance instMulActionMilnorMomentAngleCover :
    MulAction (∀ i, G i) (milnorMomentAngleCover G F) := inferInstanceAs (MulAction (∀ i, G i)
  (polyhedralProduct (fun i ↦ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))) F))

/-- Continuous-translation action of $\prod_i G_i$ on `milnorMomentAngleCover G F`. -/
instance instContinuousConstSMulMilnorMomentAngleCover :
    ContinuousConstSMul (∀ i, G i) (milnorMomentAngleCover G F) :=
  inferInstanceAs (ContinuousConstSMul (∀ i, G i) (polyhedralProduct
    (fun i ↦ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))) F))
variable {G F}
/-- Membership criterion for `PaperLib.TopologicalSpace.davisJanuszkiewiczSpace`. -/
@[simp, grind =] theorem mem_davisJanuszkiewiczSpace_iff
    {b : ∀ i, TauCeti.classifyingSpace (G i)} : b ∈ davisJanuszkiewiczSpace G F ↔
      {i : ι | b i ≠ TauCeti.classifyingSpaceBasepoint (G i)} ∈ F := by
  rw [davisJanuszkiewiczSpace_def, mem_polyhedralProduct_iff]; congr! 1

/-- Membership criterion for `PaperLib.TopologicalSpace.milnorMomentAngleCover`. -/
@[simp, grind =] theorem mem_milnorMomentAngleCover_iff {e : ∀ i, TauCeti.universalGSpace (G i)} :
    e ∈ milnorMomentAngleCover G F ↔ {i : ι |
      e i ∉ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))} ∈ F :=
  mem_polyhedralProduct_iff

/-- Coercion from `milnorMomentAngleCover G F` commutes with the $(\prod_i G_i)$-action. -/
@[simp, grind =] lemma coe_smul_milnorMomentAngleCover (F : LowerSet (Set ι)) (g : ∀ i, G i)
    (e : milnorMomentAngleCover G F) :
    ((g • e : milnorMomentAngleCover G F) : ∀ i, TauCeti.universalGSpace (G i)) =
      g • (e : ∀ i, TauCeti.universalGSpace (G i)) := (rfl)
end DavisJanuszkiewiczDefs
section SaturatedPreimageAndDescent
variable {ι : Type*} {E B : ι → Type*} {p : ∀ i, E i → B i} {A : ∀ i, Set (E i)}
  {B' : ∀ i, Set (B i)}
/-- Outside-subspace support of `Pi.map p e` equals the preimage-subspace support of `e`. -/
@[simp, grind =] theorem polyhedralSupport_piMap_preimage (p : ∀ i, E i → B i)
    (B' : ∀ i, Set (B i)) (e : ∀ i, E i) :
    polyhedralSupport B' (Pi.map p e) = polyhedralSupport (fun i ↦ p i ⁻¹' B' i) e := by ext i; simp

/-- When $A_i = p_i^{-1}(B'_i)$, `Pi.map p` preserves outside-subspace coordinate supports. -/
theorem polyhedralSupport_piMap (hA : ∀ i, A i = p i ⁻¹' B' i) (e : ∀ i, E i) :
    polyhedralSupport B' (Pi.map p e) = polyhedralSupport A e := by ext i; simp [hA i]

/-- When $A_i = p_i^{-1}(B'_i)$, `Pi.map p ⁻¹' polyhedralProduct B' F = polyhedralProduct A F`. -/
theorem preimage_piMap_polyhedralProduct (hA : ∀ i, A i = p i ⁻¹' B' i) (F : LowerSet (Set ι)) :
    Pi.map p ⁻¹' polyhedralProduct B' F = polyhedralProduct A F :=
  Set.ext fun e ↦ by simp [polyhedralSupport_piMap hA]

/-- When $A_i = p_i^{-1}(B'_i)$, `Pi.map p` pulls back `complementPolyhedralProduct B' F`. -/
theorem preimage_piMap_complementPolyhedralProduct (hA : ∀ i, A i = p i ⁻¹' B' i)
    (F : LowerSet (Set ι)) :
    Pi.map p ⁻¹' complementPolyhedralProduct B' F = complementPolyhedralProduct A F :=
  Set.ext fun e ↦ by simp [polyhedralSupport_piMap hA]

/-- Saturated restriction of open quotient maps on `polyhedralProduct`. -/
theorem isOpenQuotientMap_polyhedralProductFun [∀ i, TopologicalSpace (E i)]
    [∀ i, TopologicalSpace (B i)] (F : LowerSet (Set ι)) (hp : ∀ i, IsOpenQuotientMap (p i))
    (hA : ∀ i, A i = p i ⁻¹' B' i)
    (hf : ∀ i, Set.MapsTo (p i) (A i) (B' i) := fun i _ hx ↦ by rwa [hA i] at hx) :
    IsOpenQuotientMap (polyhedralProductFun F p hf) :=
  ((IsOpenQuotientMap.piMap hp).restrictPreimage (polyhedralProduct B' F)).comp
    (Homeomorph.setCongr (preimage_piMap_polyhedralProduct hA F).symm).isOpenQuotientMap

/-- Saturated restriction of open quotient maps on `complementPolyhedralProduct`. -/
theorem isOpenQuotientMap_complementPolyhedralProductFun [∀ i, TopologicalSpace (E i)]
    [∀ i, TopologicalSpace (B i)] (F : LowerSet (Set ι)) (hp : ∀ i, IsOpenQuotientMap (p i))
    (hA : ∀ i, A i = p i ⁻¹' B' i) (hf : ∀ i, p i ⁻¹' B' i ⊆ A i := fun i ↦ (hA i).symm.subset) :
    IsOpenQuotientMap (complementPolyhedralProductFun F p hf) :=
  ((IsOpenQuotientMap.piMap hp).restrictPreimage (complementPolyhedralProduct B' F)).comp
    (Homeomorph.setCongr (preimage_piMap_complementPolyhedralProduct hA F).symm).isOpenQuotientMap
end SaturatedPreimageAndDescent
section OrbitDescentHomeomorph
private noncomputable def orbitQuotientHomeomorph {H Z W : Type*} [Group H] [TopologicalSpace Z]
    [TopologicalSpace W] [MulAction H Z] {f : Z → W} (hf : IsOpenQuotientMap f)
    (hfib : ∀ x y : Z, f x = f y ↔ MulAction.orbitRel H Z x y) :
    MulAction.orbitRel.Quotient H Z ≃ₜ W :=
  (Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hfib x y).mpr h)
    ⟨Quotient.ind₂ fun x y h ↦ Quotient.sound ((hfib x y).mp h),
      fun w ↦ let ⟨x, hx⟩ := hf.surjective w; ⟨Quotient.mk'' x, hx⟩⟩).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ hf.continuous)
    (IsOpenMap.of_comp continuous_quot_mk Quotient.mk''_surjective hf.isOpenMap)
variable {ι : Type*} {G E B : ι → Type*} [∀ i, Group (G i)] [∀ i, MulAction (G i) (E i)]
  {p : ∀ i, E i → B i} {A : ∀ i, Set (E i)} {B' : ∀ i, Set (B i)}
/-- If $A_i = p_i^{-1}(B'_i)$ and fibers of $p_i$ are $G_i$-orbits, $(E_i, A_i)$ is invariant. -/
theorem isInvariantPair_of_eq_iff_mem_orbit (hA : ∀ i, A i = p i ⁻¹' B' i)
    (horb : ∀ i (e e' : E i), p i e = p i e' ↔ e ∈ MulAction.orbit (G i) e') :
    IsInvariantPair G A := ⟨fun i g e he ↦ by
  rw [hA i, Set.mem_preimage] at he ⊢; rwa [(horb i (g • e) e).mpr (MulAction.mem_orbit e g)]⟩

/-- When fibers of each $p_i$ are $G_i$-orbits, fibers of `Pi.map p` are $(\prod_i G_i)$-orbits. -/
theorem piMap_eq_iff_orbitRel
    (horb : ∀ i (e e' : E i), p i e = p i e' ↔ e ∈ MulAction.orbit (G i) e') (e e' : ∀ i, E i) :
    Pi.map p e = Pi.map p e' ↔ MulAction.orbitRel (∀ i, G i) (∀ i, E i) e e' := by
  rw [funext_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ i ↦ hg ▸ (horb i _ _).mpr (MulAction.mem_orbit (e' i) (g i))⟩
  choose g hg using fun i ↦ MulAction.mem_orbit_iff.mp ((horb i (e i) (e' i)).mp (h i))
  exact ⟨g, funext hg⟩

private lemma subtype_piMap_eq_iff_orbitRel
    (horb : ∀ i (e e' : E i), p i e = p i e' ↔ e ∈ MulAction.orbit (G i) e')
    {S : Set (∀ i, E i)} {T : Set (∀ i, B i)} [MulAction (∀ i, G i) S]
    (hsmul : ∀ (g : ∀ i, G i) (x : S), (g • x : S).1 = g • x.1) {f : S → T}
    (hf : ∀ x : S, (f x : ∀ i, B i) = Pi.map p x.1) (x y : S) :
    f x = f y ↔ MulAction.orbitRel (∀ i, G i) S x y := by
  rw [Subtype.ext_iff, hf, hf, piMap_eq_iff_orbitRel horb, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact exists_congr fun g ↦ by rw [Subtype.ext_iff, hsmul]
section TopologicalOrbitDescent
variable [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [IsInvariantPair G A]
  (F : LowerSet (Set ι)) (hp : ∀ i, IsOpenQuotientMap (p i)) (hA : ∀ i, A i = p i ⁻¹' B' i)
  (horb : ∀ i (e e' : E i), p i e = p i e' ↔ e ∈ MulAction.orbit (G i) e')
/-- Orbit homeomorphism on `polyhedralProduct` for open quotient $p_i$ with $G_i$-orbit fibers. -/
noncomputable def polyhedralProductOrbitHomeomorph :
    MulAction.orbitRel.Quotient (∀ i, G i) (polyhedralProduct A F) ≃ₜ polyhedralProduct B' F :=
  orbitQuotientHomeomorph (isOpenQuotientMap_polyhedralProductFun F hp hA)
    (subtype_piMap_eq_iff_orbitRel horb (coe_smul_polyhedralProduct F) fun _ ↦ rfl)

/-- Evaluation of `polyhedralProductOrbitHomeomorph` on an orbit class `Quotient.mk'' x`. -/
@[simp, grind =] lemma polyhedralProductOrbitHomeomorph_mk (x : polyhedralProduct A F) :
    (polyhedralProductOrbitHomeomorph F hp hA horb (Quotient.mk'' x) : ∀ i, B i) =
      fun i ↦ p i (x.1 i) := (rfl)

/-- Evaluation of `(polyhedralProductOrbitHomeomorph ...).symm` on `polyhedralProductFun`. -/
@[simp, grind =] theorem polyhedralProductOrbitHomeomorph_symm_polyhedralProductFun
    (hf : ∀ i, Set.MapsTo (p i) (A i) (B' i)) (e : polyhedralProduct A F) :
    (polyhedralProductOrbitHomeomorph F hp hA horb).symm (polyhedralProductFun F p hf e) =
      Quotient.mk'' e := by rw [Homeomorph.symm_apply_eq]; exact Subtype.ext rfl

/-- Orbit homeomorphism on `complementPolyhedralProduct` for open quotient $G_i$-orbit maps. -/
noncomputable def complementPolyhedralProductOrbitHomeomorph :
    MulAction.orbitRel.Quotient (∀ i, G i) (complementPolyhedralProduct A F) ≃ₜ
      complementPolyhedralProduct B' F :=
  orbitQuotientHomeomorph (isOpenQuotientMap_complementPolyhedralProductFun F hp hA)
    (subtype_piMap_eq_iff_orbitRel horb (coe_smul_complementPolyhedralProduct F) fun _ ↦ rfl)

/-- Evaluation of `complementPolyhedralProductOrbitHomeomorph` on `Quotient.mk'' x`. -/
@[simp, grind =] lemma complementPolyhedralProductOrbitHomeomorph_mk
    (x : complementPolyhedralProduct A F) :
    (complementPolyhedralProductOrbitHomeomorph F hp hA horb (Quotient.mk'' x) : ∀ i, B i) =
      fun i ↦ p i (x.1 i) := (rfl)

/-- Evaluation of `(complementPolyhedralProductOrbitHomeomorph ...).symm` on
`complementPolyhedralProductFun`. -/
@[simp, grind =]
theorem complementPolyhedralProductOrbitHomeomorph_symm_complementPolyhedralProductFun
    (hf : ∀ i, p i ⁻¹' B' i ⊆ A i) (e : complementPolyhedralProduct A F) :
    (complementPolyhedralProductOrbitHomeomorph F hp hA horb).symm
        (complementPolyhedralProductFun F p hf e) = Quotient.mk'' e := by
  rw [Homeomorph.symm_apply_eq]; exact Subtype.ext rfl
end TopologicalOrbitDescent
end OrbitDescentHomeomorph
section CommutationHomeomorph
private lemma polyhedralSupport_univProd {ι : Type*} {E X : ι → Type*} {A : ∀ i, Set (X i)}
    (q : ∀ i, E i × X i) : polyhedralSupport (fun i ↦ (Set.univ : Set (E i)) ×ˢ A i) q =
      polyhedralSupport A (fun i ↦ (q i).2) := by ext i; simp
variable {ι : Type*} {G : ι → Type*} (E : ι → Type*) {X : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (X i)] [∀ i, MulAction (G i) (E i)]
  [∀ i, MulAction (G i) (X i)]
private def balancedProductPiShuffle {S : Set (∀ i, X i)} {T : Set (∀ i, E i × X i)}
    [MulAction (∀ i, G i) S] [MulAction (∀ i, G i) T]
    (hS : ∀ (g : ∀ i, G i) (s : S), (g • s : S).1 = g • s.1)
    (hT : ∀ (g : ∀ i, G i) (t : T), (g • t : T).1 = g • t.1)
    (hST : ∀ (e : ∀ i, E i) (x : S), (fun i ↦ (e i, x.1 i)) ∈ T)
    (hTS : ∀ q : T, (fun i ↦ (q.1 i).2) ∈ S) :
    TauCeti.BalancedProduct (∀ i, G i) (∀ i, E i) S ≃ₜ MulAction.orbitRel.Quotient (∀ i, G i) T :=
  Homeomorph.Quotient.congr
    { toFun := fun p ↦ ⟨fun i ↦ (p.1 i, p.2.1 i), hST p.1 p.2⟩
      invFun := fun q ↦ (fun i ↦ (q.1 i).1, ⟨fun i ↦ (q.1 i).2, hTS q⟩)
      left_inv := fun _ ↦ Prod.ext rfl (Subtype.ext rfl)
      right_inv := fun q ↦ Subtype.ext (funext fun i ↦ Prod.eta (q.1 i))
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_fst).prodMk
          (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd)) _
      continuous_invFun := (continuous_pi fun i ↦
        continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_pi fun i ↦
          continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)) _) }
    fun _ _ ↦ by
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, MulAction.orbitRel_apply,
        MulAction.mem_orbit_iff]; refine exists_congr fun g ↦ ?_
      rw [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Subtype.ext_iff, Subtype.ext_iff, hS, hT,
        funext_iff, funext_iff, funext_iff]
      exact ⟨fun ⟨he, hx⟩ i ↦ Prod.ext (he i) (hx i),
        fun h ↦ ⟨fun i ↦ congrArg Prod.fst (h i), fun i ↦ congrArg Prod.snd (h i)⟩⟩

private lemma isInvariantPair_univProd {ι : Type*} {G : ι → Type*} (E : ι → Type*)
    {X : ι → Type*} [∀ i, Group (G i)] [∀ i, MulAction (G i) (E i)]
    [∀ i, MulAction (G i) (X i)] (A : ∀ i, Set (X i)) [IsInvariantPair G A] :
    IsInvariantPair G (fun i ↦ (Set.univ : Set (E i)) ×ˢ A i) :=
  ⟨fun i g _ hp ↦ ⟨trivial, IsInvariantPair.mapsTo i g hp.2⟩⟩
variable [∀ i, ContinuousConstSMul (G i) (E i)] [∀ i, ContinuousConstSMul (G i) (X i)]
  (A : ∀ i, Set (X i)) [IsInvariantPair G A] (F : LowerSet (Set ι))
/-- Borel--polyhedral commutation homeomorphism on `polyhedralProduct` for arbitrary `ι`. -/
noncomputable def borelPolyhedralProductHomeomorph :
    TauCeti.BalancedProduct (∀ i, G i) (∀ i, E i) (polyhedralProduct A F) ≃ₜ
      polyhedralProduct (fun i ↦ BalancedProduct.subspace (G i) (E i) (A i)) F :=
  let _ : IsInvariantPair G (fun i ↦ (Set.univ : Set (E i)) ×ˢ A i) :=
    isInvariantPair_univProd E A
  (balancedProductPiShuffle E (T := polyhedralProduct (fun i ↦ (Set.univ : Set (E i)) ×ˢ A i) F)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ x ↦ mem_polyhedralProduct_iff.mpr
      ((polyhedralSupport_univProd _).symm ▸ mem_polyhedralProduct_iff.mp x.2))
    (fun q ↦ mem_polyhedralProduct_iff.mpr
      (polyhedralSupport_univProd q.1 ▸ mem_polyhedralProduct_iff.mp q.2))).trans
    (polyhedralProductOrbitHomeomorph (G := G)
      (p := fun i ↦ Quotient.mk (MulAction.orbitRel (G i) (E i × X i))) F
      (fun _ ↦ MulAction.isOpenQuotientMap_quotientMk)
      (fun i ↦ (BalancedProduct.preimage_mk_subspace (IsInvariantPair.mapsTo i)).symm)
      (fun _ _ _ ↦ Quotient.eq''.trans MulAction.orbitRel_apply))

/-- Coordinate formula for `borelPolyhedralProductHomeomorph` on a balanced product class. -/
@[simp, grind =] lemma coe_borelPolyhedralProductHomeomorph_mk (e : ∀ i, E i)
    (x : polyhedralProduct A F) (i : ι) :
    (borelPolyhedralProductHomeomorph E A F (TauCeti.BalancedProduct.mk (∀ i, G i) e x) :
        ∀ i, TauCeti.BalancedProduct (G i) (E i) (X i)) i =
      TauCeti.BalancedProduct.mk (G i) (e i) (x.1 i) := (rfl)

/-- Evaluation of `(borelPolyhedralProductHomeomorph E A F).symm` on coordinatewise classes. -/
@[simp, grind =] theorem borelPolyhedralProductHomeomorph_symm_mk (e : ∀ i, E i)
    (x : polyhedralProduct A F)
    (hy : (fun i ↦ TauCeti.BalancedProduct.mk (G i) (e i) (x.1 i)) ∈
      polyhedralProduct (fun i ↦ BalancedProduct.subspace (G i) (E i) (A i)) F) :
    (borelPolyhedralProductHomeomorph E A F).symm
        ⟨fun i ↦ TauCeti.BalancedProduct.mk (G i) (e i) (x.1 i), hy⟩ =
      TauCeti.BalancedProduct.mk (∀ i, G i) e x := by
  rw [Homeomorph.symm_apply_eq]; exact Subtype.ext rfl

/-- Borel--complement-polyhedral commutation homeomorphism for arbitrary `ι`. -/
noncomputable def borelComplementPolyhedralProductHomeomorph :
    TauCeti.BalancedProduct (∀ i, G i) (∀ i, E i) (complementPolyhedralProduct A F) ≃ₜ
      complementPolyhedralProduct (fun i ↦ BalancedProduct.subspace (G i) (E i) (A i)) F :=
  let _ : IsInvariantPair G (fun i ↦ (Set.univ : Set (E i)) ×ˢ A i) :=
    isInvariantPair_univProd E A
  (balancedProductPiShuffle E
    (T := complementPolyhedralProduct (fun i ↦ (Set.univ : Set (E i)) ×ˢ A i) F)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ x ↦ mem_complementPolyhedralProduct_iff.mpr
      ((polyhedralSupport_univProd _).symm ▸ mem_complementPolyhedralProduct_iff.mp x.2))
    (fun q ↦ mem_complementPolyhedralProduct_iff.mpr
      (polyhedralSupport_univProd q.1 ▸ mem_complementPolyhedralProduct_iff.mp q.2))).trans
    (complementPolyhedralProductOrbitHomeomorph (G := G)
      (p := fun i ↦ Quotient.mk (MulAction.orbitRel (G i) (E i × X i))) F
      (fun _ ↦ MulAction.isOpenQuotientMap_quotientMk)
      (fun i ↦ (BalancedProduct.preimage_mk_subspace (IsInvariantPair.mapsTo i)).symm)
      (fun _ _ _ ↦ Quotient.eq''.trans MulAction.orbitRel_apply))

/-- Coordinate formula for `borelComplementPolyhedralProductHomeomorph` on a balanced class. -/
@[simp, grind =] lemma coe_borelComplementPolyhedralProductHomeomorph_mk (e : ∀ i, E i)
    (x : complementPolyhedralProduct A F) (i : ι) :
    (borelComplementPolyhedralProductHomeomorph E A F (TauCeti.BalancedProduct.mk (∀ i, G i) e x) :
        ∀ i, TauCeti.BalancedProduct (G i) (E i) (X i)) i =
      TauCeti.BalancedProduct.mk (G i) (e i) (x.1 i) := (rfl)

/-- Evaluation of `(borelComplementPolyhedralProductHomeomorph E A F).symm` on classes. -/
@[simp, grind =] theorem borelComplementPolyhedralProductHomeomorph_symm_mk (e : ∀ i, E i)
    (x : complementPolyhedralProduct A F)
    (hy : (fun i ↦ TauCeti.BalancedProduct.mk (G i) (e i) (x.1 i)) ∈
      complementPolyhedralProduct (fun i ↦ BalancedProduct.subspace (G i) (E i) (A i)) F) :
    (borelComplementPolyhedralProductHomeomorph E A F).symm
        ⟨fun i ↦ TauCeti.BalancedProduct.mk (G i) (e i) (x.1 i), hy⟩ =
      TauCeti.BalancedProduct.mk (∀ i, G i) e x := by
  rw [Homeomorph.symm_apply_eq]; exact Subtype.ext rfl
end CommutationHomeomorph
section ContractibleTotalSpace
/-- Arbitrary Tychonoff products of contractible spaces are contractible. -/
scoped instance instContractibleSpacePi {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, ContractibleSpace (E i)] : ContractibleSpace (∀ i, E i) :=
  (ContinuousMap.HomotopyEquiv.piCongrRight
    fun i ↦ (ContractibleSpace.hequiv_unit (E i)).some).contractibleSpace

private noncomputable def contractibleProdLeftHomotopyEquiv (W Y : Type*) [TopologicalSpace W]
    [TopologicalSpace Y] [ContractibleSpace W] : (W × Y) ≃ₕ Y :=
  let e₀ := (Homeomorph.prodComm W Y).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible Y W)
  let sec : C(Y, W × Y) := (ContinuousMap.const Y (Classical.arbitrary W)).prodMk (.id Y)
  have he₀ : e₀.toFun = ContinuousMap.snd := ContinuousMap.ext fun _ ↦ by simp [e₀]
  { toFun := ContinuousMap.snd, invFun := sec, right_inv := .refl _
    left_inv := he₀ ▸ ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id
      (he₀.symm ▸ ContinuousMap.Homotopic.refl (.id Y)) e₀.left_inv }
variable {ι : Type*} (E : ι → Type*) {X : ι → Type*} [∀ i, TopologicalSpace (E i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, ContractibleSpace (E i)] (A : ∀ i, Set (X i))
  (F : LowerSet (Set ι))
/-- Second-factor projection homotopy equivalence on `polyhedralProduct` for contractible $E_i$. -/
noncomputable def contractibleProdPolyhedralProductHomotopyEquiv :
    ((∀ i, E i) × polyhedralProduct A F) ≃ₕ polyhedralProduct A F :=
  contractibleProdLeftHomotopyEquiv (∀ i, E i) (polyhedralProduct A F)

/-- Forward map of `contractibleProdPolyhedralProductHomotopyEquiv` is second projection. -/
@[simp, grind =] lemma contractibleProdPolyhedralProductHomotopyEquiv_apply
    (p : (∀ i, E i) × polyhedralProduct A F) :
    contractibleProdPolyhedralProductHomotopyEquiv E A F p = p.2 := (rfl)

/-- Homotopy inverse of `contractibleProdPolyhedralProductHomotopyEquiv` pairs with a basepoint. -/
@[simp, grind =] lemma contractibleProdPolyhedralProductHomotopyEquiv_symm_apply
    (y : polyhedralProduct A F) :
    (contractibleProdPolyhedralProductHomotopyEquiv E A F).symm y =
      (Classical.arbitrary (∀ i, E i), y) := (rfl)

/-- Second-factor projection on `complementPolyhedralProduct` for contractible $E_i$. -/
noncomputable def contractibleProdComplementPolyhedralProductHomotopyEquiv :
    ((∀ i, E i) × complementPolyhedralProduct A F) ≃ₕ complementPolyhedralProduct A F :=
  contractibleProdLeftHomotopyEquiv (∀ i, E i) (complementPolyhedralProduct A F)

/-- Forward map of `contractibleProdComplementPolyhedralProductHomotopyEquiv` is `Prod.snd`. -/
@[simp, grind =] lemma contractibleProdComplementPolyhedralProductHomotopyEquiv_apply
    (p : (∀ i, E i) × complementPolyhedralProduct A F) :
    contractibleProdComplementPolyhedralProductHomotopyEquiv E A F p = p.2 := (rfl)

/-- Homotopy inverse of `contractibleProdComplementPolyhedralProductHomotopyEquiv`. -/
@[simp, grind =] lemma contractibleProdComplementPolyhedralProductHomotopyEquiv_symm_apply
    (y : complementPolyhedralProduct A F) :
    (contractibleProdComplementPolyhedralProductHomotopyEquiv E A F).symm y =
      (Classical.arbitrary (∀ i, E i), y) := (rfl)
end ContractibleTotalSpace
section DiskRetractionsAndBoundaryTorsors
private noncomputable def borelRadialHomotopyEquiv (G E D : Type*) [Group G] [TopologicalSpace E]
    [TopologicalSpace D] [MulAction G E] [MulAction G D] [ContinuousConstSMul G E]
    [ContinuousConstSMul G D] (d₀ : D) (hd₀ : ∀ g : G, g • d₀ = d₀)
    (scale : unitInterval → D → D) (hcont : Continuous fun p : unitInterval × D ↦ scale p.1 p.2)
    (hsmul : ∀ (t : unitInterval) (g : G) (d : D), scale t (g • d) = g • scale t d)
    (h0 : ∀ d : D, scale 0 d = d) (h1 : ∀ d : D, scale 1 d = d₀) :
    TauCeti.BalancedProduct G E D ≃ₕ MulAction.orbitRel.Quotient G E :=
  let hq : ∀ (g : G) (e : E), Quotient.mk (MulAction.orbitRel G E) (g • e) =
      Quotient.mk (MulAction.orbitRel G E) e := fun g _ ↦ Quotient.sound ⟨g, rfl⟩
  let pr : C(TauCeti.BalancedProduct G E D, MulAction.orbitRel.Quotient G E) :=
    ⟨TauCeti.BalancedProduct.proj D hq,
      TauCeti.BalancedProduct.continuous_proj D hq continuous_quotient_mk'⟩
  let sec : C(MulAction.orbitRel.Quotient G E, TauCeti.BalancedProduct G E D) :=
    ⟨Quotient.lift (fun e : E ↦ TauCeti.BalancedProduct.mk G e d₀) fun _ _ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      rw [TauCeti.BalancedProduct.mk_smul_left, hd₀],
      continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))⟩
  { toFun := pr, invFun := sec, left_inv := by
      let Hfun : unitInterval × TauCeti.BalancedProduct G E D → TauCeti.BalancedProduct G E D :=
        fun tp ↦ Quotient.liftOn tp.2 (fun ed ↦ TauCeti.BalancedProduct.mk G ed.1 (scale tp.1 ed.2))
          fun _ _ h ↦ by
            obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
            obtain ⟨hge, hgd⟩ := Prod.mk.inj hg; rw [← hge, ← hgd, hsmul]
            exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
      refine ContinuousMap.Homotopic.symm ⟨⟨⟨Hfun, (IsOpenQuotientMap.id.prodMap
          MulAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous_iff.mpr <|
          continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
            (hcont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩,
        Quotient.ind fun ⟨e, d⟩ ↦ congrArg (TauCeti.BalancedProduct.mk G e) (h0 d),
        Quotient.ind fun ⟨e, d⟩ ↦ ?_⟩⟩
      change TauCeti.BalancedProduct.mk G e (scale 1 d) =
        sec (TauCeti.BalancedProduct.proj D hq (TauCeti.BalancedProduct.mk G e d))
      rw [TauCeti.BalancedProduct.proj_mk, h1]; rfl
    right_inv := by rw [show pr.comp sec = ContinuousMap.id _ from
      ContinuousMap.ext (Quotient.ind fun e ↦ TauCeti.BalancedProduct.proj_mk D hq e d₀)] }
section ComplexDisk
variable (E : Type*) [TopologicalSpace E] [MulAction Circle E] [ContinuousConstSMul Circle E]
/-- Projection on $E \times_{S^1} \mathbb{D}^2$ under `[ContinuousConstSMul Circle E]`. -/
noncomputable def borelComplexDiskHomotopyEquiv :
    TauCeti.BalancedProduct Circle E unitComplexDisk ≃ₕ MulAction.orbitRel.Quotient Circle E :=
  borelRadialHomotopyEquiv Circle E unitComplexDisk ⟨0, by simp⟩ (fun _ ↦ Subtype.ext (by simp))
    (fun t z ↦ ⟨(((1 : ℝ) - (t : ℝ) : ℝ) : ℂ) * (z : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
      nlinarith [t.2.1, t.2.2, norm_nonneg (z : ℂ), norm_coe_unitComplexDisk_le_one z]⟩)
    (Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)) _)
    (fun _ _ _ ↦ Subtype.ext (mul_left_comm _ _ _))
    (fun _ ↦ Subtype.ext (by simp)) (fun _ ↦ Subtype.ext (by simp))

/-- Evaluation of `borelComplexDiskHomotopyEquiv E` on a balanced product class. -/
@[simp, grind =] lemma borelComplexDiskHomotopyEquiv_mk (e : E) (z : unitComplexDisk) :
    borelComplexDiskHomotopyEquiv E (TauCeti.BalancedProduct.mk Circle e z) =
      Quotient.mk (MulAction.orbitRel Circle E) e := TauCeti.BalancedProduct.proj_mk _ _ e z

/-- Evaluation of `(borelComplexDiskHomotopyEquiv E).symm` as the zero-section. -/
@[simp, grind =] lemma borelComplexDiskHomotopyEquiv_symm_mk (e : E) :
    (borelComplexDiskHomotopyEquiv E).symm (Quotient.mk (MulAction.orbitRel Circle E) e) =
      TauCeti.BalancedProduct.mk Circle e ⟨0, by simp⟩ := (rfl)
end ComplexDisk
section RealDisk
variable (E : Type*) [TopologicalSpace E] [MulAction ℤˣ E] [ContinuousConstSMul ℤˣ E]
/-- Projection on $E \times_{\mathbb{Z}^\times} [-1, 1]$ under `[ContinuousConstSMul ℤˣ E]`. -/
noncomputable def borelRealDiskHomotopyEquiv :
    TauCeti.BalancedProduct ℤˣ E (Set.Icc (-1 : ℝ) 1) ≃ₕ MulAction.orbitRel.Quotient ℤˣ E :=
  borelRadialHomotopyEquiv ℤˣ E (Set.Icc (-1 : ℝ) 1) ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    (fun _ ↦ Subtype.ext (by simp)) (fun t x ↦ ⟨((1 : ℝ) - (t : ℝ)) * (x : ℝ),
      ⟨by nlinarith [t.2.1, t.2.2, x.2.1, x.2.2], by nlinarith [t.2.1, t.2.2, x.2.1, x.2.2]⟩⟩)
    (Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)) _)
    (fun _ _ _ ↦ Subtype.ext (mul_left_comm _ _ _))
    (fun _ ↦ Subtype.ext (by simp)) (fun _ ↦ Subtype.ext (by simp))

/-- Evaluation of `borelRealDiskHomotopyEquiv E` on a balanced product class. -/
@[simp, grind =] lemma borelRealDiskHomotopyEquiv_mk (e : E) (x : Set.Icc (-1 : ℝ) 1) :
    borelRealDiskHomotopyEquiv E (TauCeti.BalancedProduct.mk ℤˣ e x) =
      Quotient.mk (MulAction.orbitRel ℤˣ E) e := TauCeti.BalancedProduct.proj_mk _ _ e x

/-- Evaluation of `(borelRealDiskHomotopyEquiv E).symm` as the zero-section. -/
@[simp, grind =] lemma borelRealDiskHomotopyEquiv_symm_mk (e : E) :
    (borelRealDiskHomotopyEquiv E).symm (Quotient.mk (MulAction.orbitRel ℤˣ E) e) =
      TauCeti.BalancedProduct.mk ℤˣ e ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ := (rfl)
end RealDisk
private def balancedProductHomeomorphSelf {G E X : Type*} [Group G] [TopologicalSpace E]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousInv G] [MulAction G E] [MulAction G X]
    [ContinuousSMul G E] (φ : X ≃ₜ G) (hφ : ∀ (g : G) (x : X), φ (g • x) = g * φ x) :
    TauCeti.BalancedProduct G E X ≃ₜ E :=
  (Homeomorph.Quotient.congr ((Homeomorph.refl E).prodCongr φ) fun ⟨_, x₁⟩ ⟨_, x₂⟩ ↦ by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Prod.ext_iff, Prod.smul_fst,
      Prod.smul_snd]
    exact exists_congr fun g ↦ and_congr_right fun _ ↦ by
      change g • x₂ = x₁ ↔ g * φ x₂ = φ x₁
      rw [← hφ, φ.injective.eq_iff]).trans TauCeti.BalancedProduct.homeomorphSelf

/-- Multiplicative `Circle`-action on `unitComplexCircle`. -/
noncomputable scoped instance instMulActionCircleUnitComplexCircle :
    MulAction Circle unitComplexCircle where
  smul u z := ⟨u • z.1, by
    rw [mem_unitComplexCircle_iff, coe_smul_unitComplexDisk, norm_mul, Circle.norm_coe, one_mul]
    exact mem_unitComplexCircle_iff.mp z.2⟩
  one_smul z := Subtype.ext (one_smul Circle z.1)
  mul_smul u v z := Subtype.ext (mul_smul u v z.1)

/-- Coercion of the `Circle`-action on `unitComplexCircle` to `ℂ`. -/
@[simp, grind =] lemma coe_smul_unitComplexCircle (u : Circle) (z : unitComplexCircle) :
    (((u • z : unitComplexCircle) : unitComplexDisk) : ℂ) = (u : ℂ) * (z.1 : ℂ) := (rfl)

/-- Jointly continuous `Circle`-action on `unitComplexCircle`. -/
scoped instance instContinuousSMulCircleUnitComplexCircle :
    ContinuousSMul Circle unitComplexCircle :=
  Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl

private def unitComplexCircleHomeomorphCircle : unitComplexCircle ≃ₜ Circle where
  toFun z := ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.mpr (mem_unitComplexCircle_iff.mp z.2)⟩
  invFun u := ⟨⟨(u : ℂ), by simp⟩, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val fun u : Circle ↦ by simp)
    fun u : Circle ↦ by simp
section ComplexCircleTorsor
variable (E : Type*) [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
/-- Torsor homeomorphism on `unitComplexCircle` under `[ContinuousSMul Circle E]`. -/
noncomputable def borelUnitComplexCircleHomeomorph :
    TauCeti.BalancedProduct Circle E unitComplexCircle ≃ₜ E :=
  balancedProductHomeomorphSelf unitComplexCircleHomeomorphCircle fun u z ↦
    Circle.ext (by rw [Circle.coe_mul]; exact coe_smul_unitComplexCircle u z)

/-- Evaluation of `borelUnitComplexCircleHomeomorph E` on a balanced product class. -/
@[simp, grind =] lemma borelUnitComplexCircleHomeomorph_mk (e : E) (z : unitComplexCircle) :
    borelUnitComplexCircleHomeomorph E (TauCeti.BalancedProduct.mk Circle e z) =
      Inv.inv (α := Circle)
        ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.mpr (mem_unitComplexCircle_iff.mp z.2)⟩ • e :=
  TauCeti.BalancedProduct.homeomorphSelf_mk e (unitComplexCircleHomeomorphCircle z)

/-- Evaluation of `(borelUnitComplexCircleHomeomorph E).symm` at `e : E`. -/
@[simp, grind =] lemma borelUnitComplexCircleHomeomorph_symm_apply (e : E) :
    (borelUnitComplexCircleHomeomorph E).symm e =
      TauCeti.BalancedProduct.mk Circle e ⟨⟨1, by simp⟩, by simp⟩ := by
  rw [borelUnitComplexCircleHomeomorph, balancedProductHomeomorphSelf, Homeomorph.symm_trans_apply,
    TauCeti.BalancedProduct.homeomorphSelf_symm_apply]; rfl
end ComplexCircleTorsor
/-- Contractibility transfer to $E \times_{S^1} \mathbb{S}^1$ for contractible $E$. -/
theorem contractibleSpace_borelUnitComplexCircle (E : Type*) [TopologicalSpace E]
    [MulAction Circle E] [ContinuousSMul Circle E] [ContractibleSpace E] :
    ContractibleSpace (TauCeti.BalancedProduct Circle E unitComplexCircle) :=
  (borelUnitComplexCircleHomeomorph E).contractibleSpace

/-- Sign-multiplication `ℤˣ`-action on `unitIntervalBoundary`. -/
noncomputable scoped instance instMulActionIntUnitsUnitIntervalBoundary :
    MulAction ℤˣ unitIntervalBoundary where
  smul u x := ⟨u • x.1, by
    rw [mem_unitIntervalBoundary_iff_abs_eq_one, coe_smul_intUnits_Icc, abs_mul]
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      simpa [Units.val_neg] using mem_unitIntervalBoundary_iff_abs_eq_one.mp x.2⟩
  one_smul x := Subtype.ext (one_smul ℤˣ x.1)
  mul_smul u v x := Subtype.ext (mul_smul u v x.1)

/-- Coercion of the `ℤˣ`-action on `unitIntervalBoundary` to `ℝ`. -/
@[simp, grind =] lemma coe_smul_intUnits_unitIntervalBoundary (u : ℤˣ) (x : unitIntervalBoundary) :
    (((u • x : unitIntervalBoundary) : Set.Icc (-1 : ℝ) 1) : ℝ) = ((u : ℤ) : ℝ) * (x.1 : ℝ) := (rfl)

/-- Continuous-translation `ℤˣ`-action on `unitIntervalBoundary`. -/
scoped instance instContinuousConstSMulIntUnitsUnitIntervalBoundary :
    ContinuousConstSMul ℤˣ unitIntervalBoundary :=
  ⟨fun u ↦ Continuous.subtype_mk ((continuous_const_smul u).comp continuous_subtype_val) _⟩

private noncomputable def unitIntervalBoundaryEquivIntUnits : unitIntervalBoundary ≃ ℤˣ where
  toFun x := @ite _ ((x.1 : ℝ) = 1) (Classical.propDecidable _) (1 : ℤˣ) (-1 : ℤˣ)
  invFun u := ⟨⟨((u : ℤ) : ℝ), by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num⟩, by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [mem_unitIntervalBoundary_iff]⟩
  left_inv x := by rcases mem_unitIntervalBoundary_iff.mp x.2 with hx | hx <;> ext <;> norm_num [hx]
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
section RealBoundaryTorsor
variable (E : Type*) [TopologicalSpace E] [MulAction ℤˣ E] [ContinuousConstSMul ℤˣ E]
/-- Torsor homeomorphism on `unitIntervalBoundary` requiring only `[ContinuousConstSMul ℤˣ E]`. -/
noncomputable def borelUnitIntervalBoundaryHomeomorph :
    TauCeti.BalancedProduct ℤˣ E unitIntervalBoundary ≃ₜ E :=
  let _ : TopologicalSpace ℤˣ := ⊥; let _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  let _ : ContinuousInv ℤˣ := ⟨continuous_of_discreteTopology⟩
  let _ : ContinuousSMul ℤˣ E := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  let e := unitIntervalBoundaryEquivIntUnits
  let _ : Finite unitIntervalBoundary := Finite.of_equiv ℤˣ e.symm
  balancedProductHomeomorphSelf ⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    fun g x ↦ e.symm.injective (by
      change e.symm (e (g • x)) = e.symm (g * e x); rw [Equiv.symm_apply_apply]; ext
      rcases mem_unitIntervalBoundary_iff.mp x.2 with hx | hx <;>
        simp [e, unitIntervalBoundaryEquivIntUnits, hx, show (-1 : ℝ) ≠ 1 by norm_num])

/-- Explicit evaluation formula for `borelUnitIntervalBoundaryHomeomorph E`. -/
lemma borelUnitIntervalBoundaryHomeomorph_def (e : E) (x : unitIntervalBoundary) :
    borelUnitIntervalBoundaryHomeomorph E (TauCeti.BalancedProduct.mk ℤˣ e x) =
      @ite _ ((x.1 : ℝ) = 1) (Classical.propDecidable _) e ((-1 : ℤˣ) • e) := by
  let _ : TopologicalSpace ℤˣ := ⊥; have : DiscreteTopology ℤˣ := ⟨rfl⟩
  have : ContinuousInv ℤˣ := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul ℤˣ E := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  refine (TauCeti.BalancedProduct.homeomorphSelf_mk e _).trans ?_
  dsimp [unitIntervalBoundaryEquivIntUnits]; split_ifs <;> simp

/-- Evaluation of `borelUnitIntervalBoundaryHomeomorph E` at the boundary point $+1$. -/
@[simp, grind =] lemma borelUnitIntervalBoundaryHomeomorph_mk_one (e : E) :
    borelUnitIntervalBoundaryHomeomorph E (TauCeti.BalancedProduct.mk ℤˣ e
      ⟨⟨1, by norm_num⟩, mem_unitIntervalBoundary_iff.mpr (Or.inr rfl)⟩) = e := by
  rw [borelUnitIntervalBoundaryHomeomorph_def]; simp

/-- Evaluation of `borelUnitIntervalBoundaryHomeomorph E` at the boundary point $-1$. -/
@[simp, grind =] lemma borelUnitIntervalBoundaryHomeomorph_mk_neg_one (e : E) :
    borelUnitIntervalBoundaryHomeomorph E (TauCeti.BalancedProduct.mk ℤˣ e
      ⟨⟨-1, by norm_num⟩, mem_unitIntervalBoundary_iff.mpr (Or.inl rfl)⟩) = (-1 : ℤˣ) • e := by
  rw [borelUnitIntervalBoundaryHomeomorph_def]; norm_num

/-- Evaluation of `(borelUnitIntervalBoundaryHomeomorph E).symm` at `e : E`. -/
@[simp, grind =] lemma borelUnitIntervalBoundaryHomeomorph_symm_apply (e : E) :
    (borelUnitIntervalBoundaryHomeomorph E).symm e = TauCeti.BalancedProduct.mk ℤˣ e
      ⟨⟨1, by norm_num⟩, mem_unitIntervalBoundary_iff.mpr (Or.inr rfl)⟩ :=
  (Homeomorph.symm_apply_eq _).mpr (borelUnitIntervalBoundaryHomeomorph_mk_one E e).symm
end RealBoundaryTorsor
/-- Contractibility transfer to $E \times_{\mathbb{Z}^\times} \{-1, 1\}$ for contractible $E$. -/
theorem contractibleSpace_borelUnitIntervalBoundary (E : Type*) [TopologicalSpace E]
    [MulAction ℤˣ E] [ContinuousConstSMul ℤˣ E] [ContractibleSpace E] :
    ContractibleSpace (TauCeti.BalancedProduct ℤˣ E unitIntervalBoundary) :=
  (borelUnitIntervalBoundaryHomeomorph E).contractibleSpace
end DiskRetractionsAndBoundaryTorsors
section OrbitAndCovering
variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
/-- Basepoint orbit $G_i \cdot e_{0, i}$ equals $\pi_i^{-1}(\{*_i\})$. -/
theorem orbit_basepoint_eq_preimage_singleton (i : ι) :
    MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i)) =
      TauCeti.classifyingSpaceProj (G i) ⁻¹' {TauCeti.classifyingSpaceBasepoint (G i)} := by
  rw [← TauCeti.classifyingSpaceProj_universalGSpaceBasepoint (G i),
    TauCeti.preimage_classifyingSpaceProj_singleton]

/-- The action of $\prod_i G_i$ on `milnorMomentAngleCover G F` is free for arbitrary `ι`, `F`. -/
theorem eq_one_of_smul_eq_milnorMomentAngleCover {G : ι → Type*} [∀ i, Group (G i)]
    {F : LowerSet (Set ι)} {g : ∀ i, G i} {x : milnorMomentAngleCover G F} (h : g • x = x) :
    g = 1 := by ext i; exact IsCancelSMul.eq_one_of_smul (congrFun (congrArg Subtype.val h) i)
section CoveringAndFibers
variable (F : LowerSet (Set ι))
/-- `IsCancelSMul` instance witnessing freeness of $\prod_i G_i$ on `milnorMomentAngleCover G F`. -/
instance instIsCancelSMulMilnorMomentAngleCover :
    IsCancelSMul (∀ i, G i) (milnorMomentAngleCover G F) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ _ ↦ eq_one_of_smul_eq_milnorMomentAngleCover

/-- Restricted classifying projection on `milnorMomentAngleCover G F`. -/
noncomputable def milnorToDavisJanuszkiewicz :
    C(milnorMomentAngleCover G F, davisJanuszkiewiczSpace G F) := polyhedralProductMap F
  (fun i ↦ ⟨TauCeti.classifyingSpaceProj (G i), TauCeti.continuous_classifyingSpaceProj (G i)⟩)
  fun i _ hx ↦ by rw [orbit_basepoint_eq_preimage_singleton G i] at hx; exact hx

/-- Coordinate evaluation formula for `milnorToDavisJanuszkiewicz G F`. -/
@[simp, grind =] lemma coe_milnorToDavisJanuszkiewicz_apply (x : milnorMomentAngleCover G F)
    (i : ι) : (milnorToDavisJanuszkiewicz G F x : ∀ i, TauCeti.classifyingSpace (G i)) i =
      TauCeti.classifyingSpaceProj (G i) (x.1 i) := (rfl)

/-- `milnorToDavisJanuszkiewicz G F` is $(\prod_i G_i)$-invariant. -/
@[simp] theorem milnorToDavisJanuszkiewicz_smul (g : ∀ i, G i) (x : milnorMomentAngleCover G F) :
    milnorToDavisJanuszkiewicz G F (g • x) = milnorToDavisJanuszkiewicz G F x := by
  ext i; exact TauCeti.classifyingSpaceProj_smul (g i) (x.1 i)

/-- `milnorToDavisJanuszkiewicz G F` is an open quotient map for arbitrary `ι`. -/
theorem isOpenQuotientMap_milnorToDavisJanuszkiewicz :
    IsOpenQuotientMap (milnorToDavisJanuszkiewicz G F) := isOpenQuotientMap_polyhedralProductFun F
  (fun i ↦ (TauCeti.isQuotientCoveringMap_classifyingSpaceProj (G i)).isOpenQuotientMap)
  (orbit_basepoint_eq_preimage_singleton G)

/-- `milnorToDavisJanuszkiewicz G F` is surjective for arbitrary `ι`. -/
theorem milnorToDavisJanuszkiewicz_surjective :
    Function.Surjective (milnorToDavisJanuszkiewicz G F) :=
  (isOpenQuotientMap_milnorToDavisJanuszkiewicz G F).surjective

/-- Canonical orbit homeomorphism onto `davisJanuszkiewiczSpace G F`. -/
noncomputable def milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz :
    MulAction.orbitRel.Quotient (∀ i, G i) (milnorMomentAngleCover G F) ≃ₜ
      davisJanuszkiewiczSpace G F :=
  polyhedralProductOrbitHomeomorph (G := G) (p := fun i ↦ TauCeti.classifyingSpaceProj (G i)) F
    (fun i ↦ (TauCeti.isQuotientCoveringMap_classifyingSpaceProj (G i)).isOpenQuotientMap)
    (orbit_basepoint_eq_preimage_singleton G) (fun _ _ _ ↦ TauCeti.classifyingSpaceProj_eq_iff)

/-- Evaluation of `milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz G F` on `Quotient.mk'' x`. -/
@[simp, grind =] lemma milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz_mk
    (x : milnorMomentAngleCover G F) :
    milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz G F (Quotient.mk'' x) =
      milnorToDavisJanuszkiewicz G F x := Subtype.ext rfl

/-- Evaluation of `(milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz G F).symm` on
`milnorToDavisJanuszkiewicz G F x`. -/
@[simp, grind =]
theorem milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz_symm_milnorToDavisJanuszkiewicz
    (x : milnorMomentAngleCover G F) :
    (milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz G F).symm
        (milnorToDavisJanuszkiewicz G F x) = Quotient.mk'' x := by
  rw [Homeomorph.symm_apply_eq, milnorMomentAngleOrbitHomeomorphDavisJanuszkiewicz_mk]

private lemma exists_nhds_smul_disjoint_milnorMomentAngleCover [Finite ι]
    (x : milnorMomentAngleCover G F) :
    ∃ U ∈ 𝓝 x, ∀ g : ∀ i, G i, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  choose V hV hdisj using fun i ↦
    (TauCeti.isQuotientCoveringMap_classifyingSpaceProj (G i)).disjoint (x.1 i)
  refine ⟨Subtype.val ⁻¹' (Set.univ : Set ι).pi V,
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (set_pi_mem_nhds Set.finite_univ fun i _ ↦ hV i), fun g ⟨_, ⟨y, hy, rfl⟩, hgy⟩ ↦ ?_⟩
  ext i; exact hdisj i (g i) ⟨g i • y.1 i, ⟨y.1 i, hy i trivial, rfl⟩, hgy i trivial⟩
variable {G F}
/-- Fibers of `milnorToDavisJanuszkiewicz G F` are $(\prod_i G_i)$-orbits. -/
theorem milnorToDavisJanuszkiewicz_eq_iff_mem_orbit {x y : milnorMomentAngleCover G F} :
    milnorToDavisJanuszkiewicz G F x = milnorToDavisJanuszkiewicz G F y ↔
      x ∈ MulAction.orbit (∀ i, G i) y :=
  (subtype_piMap_eq_iff_orbitRel (fun _ _ _ ↦ TauCeti.classifyingSpaceProj_eq_iff)
    (coe_smul_milnorMomentAngleCover F) (fun _ ↦ rfl) x y).trans MulAction.orbitRel_apply

/-- Unique-element fiber characterization of `milnorToDavisJanuszkiewicz G F`. -/
theorem milnorToDavisJanuszkiewicz_eq_iff_existsUnique {x y : milnorMomentAngleCover G F} :
    milnorToDavisJanuszkiewicz G F x = milnorToDavisJanuszkiewicz G F y ↔
      ∃! g : ∀ i, G i, g • y = x := by
  rw [milnorToDavisJanuszkiewicz_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg, fun g' hg' ↦ IsCancelSMul.right_cancel g' g y (hg'.trans hg.symm)⟩,
    ExistsUnique.exists⟩

/-- Every fiber of `milnorToDavisJanuszkiewicz G F` is a free transitive $(\prod_i G_i)$-torsor. -/
theorem existsUnique_smul_eq_of_mem_fiber_milnorToDavisJanuszkiewicz
    {b : davisJanuszkiewiczSpace G F} {x y : milnorMomentAngleCover G F}
    (hx : x ∈ milnorToDavisJanuszkiewicz G F ⁻¹' {b})
    (hy : y ∈ milnorToDavisJanuszkiewicz G F ⁻¹' {b}) : ∃! g : ∀ i, G i, g • x = y :=
  milnorToDavisJanuszkiewicz_eq_iff_existsUnique.mp (hy.trans hx.symm)
variable (G F)
/-- Over finite `ι`, `milnorToDavisJanuszkiewicz G F` is a principal quotient covering map. -/
theorem isQuotientCoveringMap_milnorToDavisJanuszkiewicz [Finite ι] :
    IsQuotientCoveringMap (milnorToDavisJanuszkiewicz G F) (∀ i, G i) where
  toIsQuotientMap := (isOpenQuotientMap_milnorToDavisJanuszkiewicz G F).isQuotientMap
  apply_eq_iff_mem_orbit := milnorToDavisJanuszkiewicz_eq_iff_mem_orbit
  disjoint := exists_nhds_smul_disjoint_milnorMomentAngleCover G F

/-- Over finite `ι`, `milnorToDavisJanuszkiewicz G F` is a covering map. -/
theorem isCoveringMap_milnorToDavisJanuszkiewicz [Finite ι] :
    IsCoveringMap (milnorToDavisJanuszkiewicz G F) :=
  (isQuotientCoveringMap_milnorToDavisJanuszkiewicz G F).isCoveringMap

/-- Every fiber of `milnorToDavisJanuszkiewicz G F` is nonempty. -/
theorem fiber_milnorToDavisJanuszkiewicz_nonempty (b : davisJanuszkiewiczSpace G F) :
    (milnorToDavisJanuszkiewicz G F ⁻¹' {b}).Nonempty :=
  let ⟨x, hx⟩ := milnorToDavisJanuszkiewicz_surjective G F b; ⟨x, hx⟩

/-- The fiber of `milnorToDavisJanuszkiewicz G F` through $x$ is `MulAction.orbit (∀ i, G i) x`. -/
theorem preimage_milnorToDavisJanuszkiewicz_singleton (x : milnorMomentAngleCover G F) :
    milnorToDavisJanuszkiewicz G F ⁻¹' {milnorToDavisJanuszkiewicz G F x} =
      MulAction.orbit (∀ i, G i) x := Set.ext fun _ ↦ milnorToDavisJanuszkiewicz_eq_iff_mem_orbit
end CoveringAndFibers
end OrbitAndCovering
section SumJoin
open scoped PaperLib.Sum
universe u
variable {ι₁ ι₂ : Type*} (G : ι₁ → Type u) (H : ι₂ → Type u) [∀ i, Group (G i)] [∀ j, Group (H j)]
  (F : LowerSet (Set ι₁)) (L : LowerSet (Set ι₂))
/-- Join homeomorphism on `davisJanuszkiewiczSpace`. -/
noncomputable def davisJanuszkiewiczSumJoinHomeomorph :
    davisJanuszkiewiczSpace (Sum.elim G H) (F.sumJoin L) ≃ₜ
      davisJanuszkiewiczSpace G F × davisJanuszkiewiczSpace H L :=
  polyhedralProductSumJoinHomeomorph (X := fun k ↦ TauCeti.classifyingSpace (Sum.elim G H k))
    (fun k ↦ {TauCeti.classifyingSpaceBasepoint (Sum.elim G H k)}) F L

/-- Definitional unfolding of `davisJanuszkiewiczSumJoinHomeomorph`. -/
lemma davisJanuszkiewiczSumJoinHomeomorph_def : davisJanuszkiewiczSumJoinHomeomorph G H F L =
    polyhedralProductSumJoinHomeomorph (X := fun k ↦ TauCeti.classifyingSpace (Sum.elim G H k))
      (fun k ↦ {TauCeti.classifyingSpaceBasepoint (Sum.elim G H k)}) F L := (rfl)

/-- First component coordinate formula for `davisJanuszkiewiczSumJoinHomeomorph`. -/
@[simp, grind =] lemma fst_davisJanuszkiewiczSumJoinHomeomorph_apply
    (b : davisJanuszkiewiczSpace (Sum.elim G H) (F.sumJoin L)) (i : ι₁) :
    ((davisJanuszkiewiczSumJoinHomeomorph G H F L b).1 :
      ∀ i, TauCeti.classifyingSpace (G i)) i = b.1 (.inl i) := (rfl)

/-- Second component coordinate formula for `davisJanuszkiewiczSumJoinHomeomorph`. -/
@[simp, grind =] lemma snd_davisJanuszkiewiczSumJoinHomeomorph_apply
    (b : davisJanuszkiewiczSpace (Sum.elim G H) (F.sumJoin L)) (j : ι₂) :
    ((davisJanuszkiewiczSumJoinHomeomorph G H F L b).2 :
      ∀ j, TauCeti.classifyingSpace (H j)) j = b.1 (.inr j) := (rfl)

/-- Left-summand coordinate formula for `(davisJanuszkiewiczSumJoinHomeomorph G H F L).symm`. -/
@[simp, grind =] lemma coe_davisJanuszkiewiczSumJoinHomeomorph_symm_apply_inl
    (p : davisJanuszkiewiczSpace G F × davisJanuszkiewiczSpace H L) (i : ι₁) :
    ((davisJanuszkiewiczSumJoinHomeomorph G H F L).symm p :
      ∀ k, TauCeti.classifyingSpace (Sum.elim G H k)) (.inl i) = p.1.1 i := (rfl)

/-- Right-summand coordinate formula for `(davisJanuszkiewiczSumJoinHomeomorph G H F L).symm`. -/
@[simp, grind =] lemma coe_davisJanuszkiewiczSumJoinHomeomorph_symm_apply_inr
    (p : davisJanuszkiewiczSpace G F × davisJanuszkiewiczSpace H L) (j : ι₂) :
    ((davisJanuszkiewiczSumJoinHomeomorph G H F L).symm p :
      ∀ k, TauCeti.classifyingSpace (Sum.elim G H k)) (.inr j) = p.2.1 j := (rfl)

/-- Join homeomorphism on `milnorMomentAngleCover`. -/
noncomputable def milnorMomentAngleCoverSumJoinHomeomorph :
    milnorMomentAngleCover (Sum.elim G H) (F.sumJoin L) ≃ₜ
      milnorMomentAngleCover G F × milnorMomentAngleCover H L :=
  polyhedralProductSumJoinHomeomorph (X := fun k ↦ TauCeti.universalGSpace (Sum.elim G H k))
    (fun k ↦ MulAction.orbit _ (TauCeti.universalGSpaceBasepoint (Sum.elim G H k))) F L

/-- Definitional unfolding of `milnorMomentAngleCoverSumJoinHomeomorph`. -/
lemma milnorMomentAngleCoverSumJoinHomeomorph_def :
    milnorMomentAngleCoverSumJoinHomeomorph G H F L =
      polyhedralProductSumJoinHomeomorph (X := fun k ↦ TauCeti.universalGSpace (Sum.elim G H k))
        (fun k ↦ MulAction.orbit _ (TauCeti.universalGSpaceBasepoint (Sum.elim G H k))) F L := (rfl)

/-- First component coordinate formula for `milnorMomentAngleCoverSumJoinHomeomorph`. -/
@[simp, grind =] lemma fst_milnorMomentAngleCoverSumJoinHomeomorph_apply
    (x : milnorMomentAngleCover (Sum.elim G H) (F.sumJoin L)) (i : ι₁) :
    ((milnorMomentAngleCoverSumJoinHomeomorph G H F L x).1 :
      ∀ i, TauCeti.universalGSpace (G i)) i = x.1 (.inl i) := (rfl)

/-- Second component coordinate formula for `milnorMomentAngleCoverSumJoinHomeomorph`. -/
@[simp, grind =] lemma snd_milnorMomentAngleCoverSumJoinHomeomorph_apply
    (x : milnorMomentAngleCover (Sum.elim G H) (F.sumJoin L)) (j : ι₂) :
    ((milnorMomentAngleCoverSumJoinHomeomorph G H F L x).2 :
      ∀ j, TauCeti.universalGSpace (H j)) j = x.1 (.inr j) := (rfl)

/-- Left-summand coordinate formula for `(milnorMomentAngleCoverSumJoinHomeomorph ...).symm`. -/
@[simp, grind =] lemma coe_milnorMomentAngleCoverSumJoinHomeomorph_symm_apply_inl
    (p : milnorMomentAngleCover G F × milnorMomentAngleCover H L) (i : ι₁) :
    ((milnorMomentAngleCoverSumJoinHomeomorph G H F L).symm p :
      ∀ k, TauCeti.universalGSpace (Sum.elim G H k)) (.inl i) = p.1.1 i := (rfl)

/-- Right-summand coordinate formula for `(milnorMomentAngleCoverSumJoinHomeomorph ...).symm`. -/
@[simp, grind =] lemma coe_milnorMomentAngleCoverSumJoinHomeomorph_symm_apply_inr
    (p : milnorMomentAngleCover G F × milnorMomentAngleCover H L) (j : ι₂) :
    ((milnorMomentAngleCoverSumJoinHomeomorph G H F L).symm p :
      ∀ k, TauCeti.universalGSpace (Sum.elim G H k)) (.inr j) = p.2.1 j := (rfl)
end SumJoin
section HomFunctoriality
variable {ι : Type*}
section TwoGroups
variable {G G' : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (G' i)] (F : LowerSet (Set ι))
  (φ : ∀ i, G i →* G' i)
/-- Induced map on `milnorMomentAngleCover` along group homomorphisms $\varphi_i : G_i \to G'_i$. -/
noncomputable def milnorMomentAngleCoverMap :
    C(milnorMomentAngleCover G F, milnorMomentAngleCover G' F) :=
  polyhedralProductMap F (fun i ↦ (φ i).universalGSpaceMap) fun i _ hx ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
    rw [(φ i).universalGSpaceMap_smul, (φ i).universalGSpaceMap_basepoint]
    exact MulAction.mem_orbit _ (φ i g)

/-- Coordinate evaluation formula for `milnorMomentAngleCoverMap F φ`. -/
@[simp, grind =] lemma coe_milnorMomentAngleCoverMap_apply (x : milnorMomentAngleCover G F)
    (i : ι) : (milnorMomentAngleCoverMap F φ x : ∀ i, TauCeti.universalGSpace (G' i)) i =
      (φ i).universalGSpaceMap (x.1 i) := (rfl)

/-- `milnorMomentAngleCoverMap F φ` is equivariant along $g \mapsto (i \mapsto \varphi_i(g_i))$. -/
theorem milnorMomentAngleCoverMap_smul (g : ∀ i, G i) (x : milnorMomentAngleCover G F) :
    milnorMomentAngleCoverMap F φ (g • x) = (fun i ↦ φ i (g i)) • milnorMomentAngleCoverMap F φ x :=
  Subtype.ext <| funext fun i ↦ (φ i).universalGSpaceMap_smul (g i) (x.1 i)

/-- Induced map on `davisJanuszkiewiczSpace` along homomorphisms $\varphi_i : G_i \to G'_i$. -/
noncomputable def davisJanuszkiewiczMap :
    C(davisJanuszkiewiczSpace G F, davisJanuszkiewiczSpace G' F) :=
  polyhedralProductMap F (fun i ↦ (φ i).classifyingSpaceMap) fun i _ hb ↦ by
    rw [Set.mem_singleton_iff] at hb ⊢; rw [hb, (φ i).classifyingSpaceMap_basepoint]

/-- Coordinate evaluation formula for `davisJanuszkiewiczMap F φ`. -/
@[simp, grind =] lemma coe_davisJanuszkiewiczMap_apply (b : davisJanuszkiewiczSpace G F) (i : ι) :
    (davisJanuszkiewiczMap F φ b : ∀ i, TauCeti.classifyingSpace (G' i)) i =
      (φ i).classifyingSpaceMap (b.1 i) := (rfl)

/-- Induced Davis--Januszkiewicz and Milnor cover maps commute with `milnorToDavisJanuszkiewicz`. -/
theorem davisJanuszkiewiczMap_comp_milnorToDavisJanuszkiewicz :
    (davisJanuszkiewiczMap F φ).comp (milnorToDavisJanuszkiewicz G F) =
      (milnorToDavisJanuszkiewicz G' F).comp (milnorMomentAngleCoverMap F φ) :=
  ContinuousMap.ext fun x ↦ Subtype.ext <| funext fun i ↦ (φ i).classifyingSpaceMap_proj (x.1 i)

/-- Pointwise naturality of `milnorToDavisJanuszkiewicz` with respect to `φ`. -/
@[simp, grind =] lemma davisJanuszkiewiczMap_milnorToDavisJanuszkiewicz_apply
    (x : milnorMomentAngleCover G F) :
    davisJanuszkiewiczMap F φ (milnorToDavisJanuszkiewicz G F x) =
      milnorToDavisJanuszkiewicz G' F (milnorMomentAngleCoverMap F φ x) :=
  DFunLike.congr_fun (davisJanuszkiewiczMap_comp_milnorToDavisJanuszkiewicz F φ) x
end TwoGroups
/-- `milnorMomentAngleCoverMap` sends coordinatewise identities to `ContinuousMap.id`. -/
@[simp] theorem milnorMomentAngleCoverMap_id (G : ι → Type*) [∀ i, Group (G i)]
    (F : LowerSet (Set ι)) : milnorMomentAngleCoverMap F (fun i ↦ MonoidHom.id (G i)) =
      ContinuousMap.id (milnorMomentAngleCover G F) := by ext x i; simp

/-- `milnorMomentAngleCoverMap` preserves coordinatewise homomorphism composition. -/
@[simp] theorem milnorMomentAngleCoverMap_comp {G G' G'' : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group (G' i)] [∀ i, Group (G'' i)] (F : LowerSet (Set ι)) (ψ : ∀ i, G' i →* G'' i)
    (φ : ∀ i, G i →* G' i) : milnorMomentAngleCoverMap F (fun i ↦ (ψ i).comp (φ i)) =
      (milnorMomentAngleCoverMap F ψ).comp (milnorMomentAngleCoverMap F φ) := by ext x i; simp

/-- `davisJanuszkiewiczMap` sends coordinatewise identities to `ContinuousMap.id`. -/
@[simp] theorem davisJanuszkiewiczMap_id (G : ι → Type*) [∀ i, Group (G i)] (F : LowerSet (Set ι)) :
    davisJanuszkiewiczMap F (fun i ↦ MonoidHom.id (G i)) =
      ContinuousMap.id (davisJanuszkiewiczSpace G F) := by ext b i; simp

/-- `davisJanuszkiewiczMap` preserves coordinatewise homomorphism composition. -/
@[simp] theorem davisJanuszkiewiczMap_comp {G G' G'' : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group (G' i)] [∀ i, Group (G'' i)] (F : LowerSet (Set ι)) (ψ : ∀ i, G' i →* G'' i)
    (φ : ∀ i, G i →* G' i) : davisJanuszkiewiczMap F (fun i ↦ (ψ i).comp (φ i)) =
      (davisJanuszkiewiczMap F ψ).comp (davisJanuszkiewiczMap F φ) := by ext b i; simp
end HomFunctoriality
section ConcreteWitnesses
/-- The join-index-$1$ unit vertex $v_1 = (1, 1_G) \in EG$. -/
noncomputable def universalGSpaceVertexOne (G : Type*) [Group G] : TauCeti.universalGSpace G :=
  (TauCeti.indexedJoin fun _ : ℕ ↦ G).vertex ⟨1, 1⟩

/-- Definitional unfolding of `PaperLib.TopologicalSpace.universalGSpaceVertexOne`. -/
lemma universalGSpaceVertexOne_def (G : Type*) [Group G] :
    universalGSpaceVertexOne G = (TauCeti.indexedJoin fun _ : ℕ ↦ G).vertex ⟨1, 1⟩ := (rfl)

/-- For every group `G`, `universalGSpaceVertexOne G` lies outside $G \cdot e_0$. -/
theorem universalGSpaceVertexOne_notMem_orbit_basepoint (G : Type*) [Group G] :
    universalGSpaceVertexOne G ∉ MulAction.orbit G (TauCeti.universalGSpaceBasepoint G) := by
  intro h; obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  rw [TauCeti.smul_universalGSpaceBasepoint, universalGSpaceVertexOne_def] at hg
  have hval := congrArg (fun x : TauCeti.universalGSpace G ↦ (x : (Σ _ : ℕ, G) →₀ ℝ) ⟨1, 1⟩) hg
  classical simp only [AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_same] at hval
  rw [Finsupp.single_eq_of_ne] at hval; · exact zero_ne_one hval
  exact fun heq ↦ Nat.zero_ne_one (congrArg Sigma.fst heq).symm

/-- For every group `G`, `classifyingSpaceProj G (universalGSpaceVertexOne G) ≠ *`. -/
theorem classifyingSpaceProj_universalGSpaceVertexOne_ne_basepoint (G : Type*) [Group G] :
    TauCeti.classifyingSpaceProj G (universalGSpaceVertexOne G) ≠
      TauCeti.classifyingSpaceBasepoint G := fun h ↦
  universalGSpaceVertexOne_notMem_orbit_basepoint G <| TauCeti.classifyingSpaceProj_eq_iff.mp
    (h.trans (TauCeti.classifyingSpaceProj_universalGSpaceBasepoint G).symm)

/-- Membership criterion for $\mathcal{DJ}_{\partial \Delta^1}(G, G) \subseteq BG \times BG$. -/
theorem mem_davisJanuszkiewiczSpace_simplexOneBoundary_iff {G : Type*} [Group G]
    {b : Fin 2 → TauCeti.classifyingSpace G} :
    b ∈ davisJanuszkiewiczSpace (fun _ : Fin 2 ↦ G) simplexOneBoundary ↔
      b 0 = TauCeti.classifyingSpaceBasepoint G ∨ b 1 = TauCeti.classifyingSpaceBasepoint G := by
  rw [mem_davisJanuszkiewiczSpace_iff, mem_simplexOneBoundary_iff_notMem]; simp

/-- Negative witness: $(\pi(v_1), \pi(v_1)) \notin \mathcal{DJ}_{\partial \Delta^1}(G, G)$. -/
theorem notMem_davisJanuszkiewiczSpace_simplexOneBoundary_diag_vertexOne (G : Type*) [Group G] :
    (fun _ : Fin 2 ↦ TauCeti.classifyingSpaceProj G (universalGSpaceVertexOne G)) ∉
      davisJanuszkiewiczSpace (fun _ : Fin 2 ↦ G) simplexOneBoundary := by
  rw [mem_davisJanuszkiewiczSpace_simplexOneBoundary_iff]
  rintro (h | h) <;> exact classifyingSpaceProj_universalGSpaceVertexOne_ne_basepoint G h

/-- `davisJanuszkiewiczSpace (fun _ : Fin 2 ↦ G) simplexOneBoundary` is `Nontrivial`. -/
scoped instance instNontrivialDavisJanuszkiewiczSpaceSimplexOneBoundary (G : Type*) [Group G] :
    Nontrivial (davisJanuszkiewiczSpace (fun _ : Fin 2 ↦ G) simplexOneBoundary) := by
  refine ⟨⟨fun _ ↦ TauCeti.classifyingSpaceBasepoint G,
      mem_davisJanuszkiewiczSpace_simplexOneBoundary_iff.mpr (Or.inl rfl)⟩,
    ⟨fun i ↦ if i = 0 then TauCeti.classifyingSpaceBasepoint G
      else TauCeti.classifyingSpaceProj G (universalGSpaceVertexOne G),
      mem_davisJanuszkiewiczSpace_simplexOneBoundary_iff.mpr (Or.inl rfl)⟩, fun h ↦ ?_⟩
  exact classifyingSpaceProj_universalGSpaceVertexOne_ne_basepoint G
    (by simpa using (congrFun (congrArg Subtype.val h) 1).symm)

/-- `milnorMomentAngleCover (fun _ : Fin 2 ↦ G) simplexOneBoundary` is `Nontrivial`. -/
scoped instance instNontrivialMilnorMomentAngleCoverSimplexOneBoundary (G : Type*) [Group G] :
    Nontrivial (milnorMomentAngleCover (fun _ : Fin 2 ↦ G) simplexOneBoundary) :=
  (milnorToDavisJanuszkiewicz_surjective (fun _ : Fin 2 ↦ G) simplexOneBoundary).nontrivial

/-- `Nontrivial` witness on `davisJanuszkiewiczSpace` for `Multiplicative ℤ`. -/
theorem nontrivial_davisJanuszkiewiczSpace_multiplicativeInt : Nontrivial
    (davisJanuszkiewiczSpace (fun _ : Fin 2 ↦ Multiplicative ℤ) simplexOneBoundary) := inferInstance

/-- `Nontrivial` witness on `milnorMomentAngleCover` for `Multiplicative ℤ`. -/
theorem nontrivial_milnorMomentAngleCover_multiplicativeInt : Nontrivial
    (milnorMomentAngleCover (fun _ : Fin 2 ↦ Multiplicative ℤ) simplexOneBoundary) := inferInstance

/-- Active free-action witness on `milnorMomentAngleCover` for `Multiplicative ℤ`. -/
theorem smul_ne_self_milnorMomentAngleCover_multiplicativeInt : ∃ (g : Fin 2 → Multiplicative ℤ)
    (x : milnorMomentAngleCover (fun _ : Fin 2 ↦ Multiplicative ℤ) simplexOneBoundary),
    g ≠ 1 ∧ g • x ≠ x ∧
      milnorToDavisJanuszkiewicz (fun _ : Fin 2 ↦ Multiplicative ℤ) simplexOneBoundary (g • x) =
        milnorToDavisJanuszkiewicz (fun _ : Fin 2 ↦ Multiplicative ℤ) simplexOneBoundary x := by
  let g : Fin 2 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hg : g ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective (congrFun h 0))
  let x : milnorMomentAngleCover (fun _ : Fin 2 ↦ Multiplicative ℤ) simplexOneBoundary :=
    ⟨fun _ ↦ TauCeti.universalGSpaceBasepoint (Multiplicative ℤ), by
      rw [mem_milnorMomentAngleCover_iff, mem_simplexOneBoundary_iff_notMem]; simp⟩
  exact ⟨g, x, hg, fun hgx ↦ hg (eq_one_of_smul_eq_milnorMomentAngleCover hgx),
    milnorToDavisJanuszkiewicz_smul _ simplexOneBoundary g x⟩
end ConcreteWitnesses
end TopologicalSpace

namespace PreAbstractSimplicialComplex
variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (K : PreAbstractSimplicialComplex ι)
/-- Classifying-space Davis--Januszkiewicz space over a precomplex `K`. -/
noncomputable def davisJanuszkiewiczSpace : Set (∀ i, TauCeti.classifyingSpace (G i)) :=
  TopologicalSpace.davisJanuszkiewiczSpace G K.faceIdeal

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.davisJanuszkiewiczSpace`. -/
lemma davisJanuszkiewiczSpace_def : davisJanuszkiewiczSpace G K =
    TopologicalSpace.davisJanuszkiewiczSpace G K.faceIdeal := (rfl)

/-- Milnor moment-angle cover over a precomplex `K`. -/
noncomputable def milnorMomentAngleCover : Set (∀ i, TauCeti.universalGSpace (G i)) :=
  TopologicalSpace.milnorMomentAngleCover G K.faceIdeal

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.milnorMomentAngleCover`. -/
lemma milnorMomentAngleCover_def : milnorMomentAngleCover G K =
    TopologicalSpace.milnorMomentAngleCover G K.faceIdeal := (rfl)
variable {G K}
/-- Membership criterion for `PaperLib.PreAbstractSimplicialComplex.davisJanuszkiewiczSpace`. -/
@[simp, grind =] lemma mem_davisJanuszkiewiczSpace_iff {b : ∀ i, TauCeti.classifyingSpace (G i)} :
    b ∈ davisJanuszkiewiczSpace G K ↔
      {i : ι | b i ≠ TauCeti.classifyingSpaceBasepoint (G i)} ∈ K.faceIdeal :=
  TopologicalSpace.mem_davisJanuszkiewiczSpace_iff

/-- Membership criterion for `PaperLib.PreAbstractSimplicialComplex.milnorMomentAngleCover`. -/
@[simp, grind =] lemma mem_milnorMomentAngleCover_iff {e : ∀ i, TauCeti.universalGSpace (G i)} :
    e ∈ milnorMomentAngleCover G K ↔ {i : ι |
      e i ∉ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))} ∈ K.faceIdeal :=
  TopologicalSpace.mem_milnorMomentAngleCover_iff
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (K : AbstractSimplicialComplex ι)
/-- Classifying-space Davis--Januszkiewicz space over an abstract simplicial complex `K`. -/
noncomputable def davisJanuszkiewiczSpace : Set (∀ i, TauCeti.classifyingSpace (G i)) :=
  TopologicalSpace.davisJanuszkiewiczSpace G K.faceIdeal

/-- Definitional unfolding of `PaperLib.AbstractSimplicialComplex.davisJanuszkiewiczSpace`. -/
lemma davisJanuszkiewiczSpace_def : davisJanuszkiewiczSpace G K =
    TopologicalSpace.davisJanuszkiewiczSpace G K.faceIdeal := (rfl)

/-- Milnor moment-angle cover over an abstract simplicial complex `K`. -/
noncomputable def milnorMomentAngleCover : Set (∀ i, TauCeti.universalGSpace (G i)) :=
  TopologicalSpace.milnorMomentAngleCover G K.faceIdeal

/-- Definitional unfolding of `PaperLib.AbstractSimplicialComplex.milnorMomentAngleCover`. -/
lemma milnorMomentAngleCover_def : milnorMomentAngleCover G K =
    TopologicalSpace.milnorMomentAngleCover G K.faceIdeal := (rfl)
variable {G K}
/-- Membership criterion for `PaperLib.AbstractSimplicialComplex.davisJanuszkiewiczSpace`. -/
@[simp, grind =] lemma mem_davisJanuszkiewiczSpace_iff {b : ∀ i, TauCeti.classifyingSpace (G i)} :
    b ∈ davisJanuszkiewiczSpace G K ↔ {i : ι |
      b i ≠ TauCeti.classifyingSpaceBasepoint (G i)} ∈ K.faceIdeal :=
  TopologicalSpace.mem_davisJanuszkiewiczSpace_iff

/-- Membership criterion for `PaperLib.AbstractSimplicialComplex.milnorMomentAngleCover`. -/
@[simp, grind =] lemma mem_milnorMomentAngleCover_iff {e : ∀ i, TauCeti.universalGSpace (G i)} :
    e ∈ milnorMomentAngleCover G K ↔ {i : ι |
      e i ∉ MulAction.orbit (G i) (TauCeti.universalGSpaceBasepoint (G i))} ∈ K.faceIdeal :=
  TopologicalSpace.mem_milnorMomentAngleCover_iff
end AbstractSimplicialComplex

end PaperLib
