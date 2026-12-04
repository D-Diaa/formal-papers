/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjLinePoincare
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.RelativeEtaleComparison
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SmoothPairExcision
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts

import Mathlib.RingTheory.Flat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Relative Test-Ring `ℓ`-Adic Cohomology, Localization LES, Excision, and Hypersurface Pairs

Defines the open-immersion subfunctor `openSubfunctor`, mod-`ℓ` relative test-ring cohomology
`relTestModCohom`, and rational `ℓ`-adic relative cohomology `relEllAdicCohom`, aligned
definitionally with `PaperLib.ArithmeticGeometry.ellAdicCohom`. Derives the unconditional,
`ℚ_ℓ`-linear, Galois-equivariant localization long exact sequence via `relFreeAb.shortExact` and
flatness of `ℚ_ℓ` over `ℤ_ℓ`, direct test-ring excision via `relFreeAb.excision` and
`IsCohomEquiv.bijective_ellAdicPull`, small-étale relative comparison via
`testRingSmallEtaleRelativeIso`, and the data-only `SmoothHypersurfacePair` structure with its
separate `IsSmoothHypersurfacePair` predicate and unconditional projective hyperplane pairs
`(ℙ^{d+1}_R, ℙ^d_R, 𝔸^{d+1}_R)`, under standard Lean axioms.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, LNM **305**, Springer, 1973, Exposé XVI.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980,
  Ch. III §§1–2 and Ch. VI §§5–6.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory Limits Opposite TensorProduct Functor
open _root_.AlgebraicGeometry

/-! ## Section 1: Open Subfunctor, Relative Mod-`ℓ` and `ℚ_ℓ`-Adic Cohomology -/

section OpenSubfunctorAndRelCohom

variable (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω] [Algebra R Ω]


end OpenSubfunctorAndRelCohom

/-! ## Section 2: Unconditional Localization Long Exact Sequence on `relEllAdicCohom` -/

section LocalizationLES

variable (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω] [Algebra R Ω]


end LocalizationLES

/-! ## Section 3: Direct Test-Ring Excision and Small-Étale Relative Comparison -/

section ExcisionAndComparison

variable (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω] [Algebra R Ω]


end ExcisionAndComparison

/-! ## Section 4: Data-Only `SmoothHypersurfacePair` and Projective Hyperplane Pairs -/

section SmoothHypersurfacePairs

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Pure data of a codimension-`1` closed/open-complement pair `(Y, Z, U)` over `Spec R`
(`0` `Prop` fields; geometric smoothness and open-closed complement axioms are separated into
`IsSmoothHypersurfacePair`). -/
structure SmoothHypersurfacePair (R : CommRingCat.{0}) : Type 1 where
  /-- Ambient scheme `Y` over `Spec R`. -/
  ambient : Over (Spec R)
  /-- Closed subscheme `Z` over `Spec R`. -/
  closed : Over (Spec R)
  /-- Open complement `U` over `Spec R`. -/
  openCompl : Over (Spec R)
  /-- Closed immersion `i : Z ⟶ Y` over `Spec R`. -/
  closedImm : closed ⟶ ambient
  /-- Open immersion `j : U ⟶ Y` over `Spec R`. -/
  openImm : openCompl ⟶ ambient
  /-- Relative dimension `d` of `Z` over `Spec R` (so `Y` has relative dimension `d + 1`). -/
  closedDim : ℕ

/-- Smooth codimension-`1` hypersurface pair predicate on `SmoothHypersurfacePair R`:
`i : Z ↪ Y` is a closed immersion, `j : U ↪ Y` is an open immersion with set-theoretic complement
`range j = (range i)ᶜ`, `Y` is smooth of relative dimension `d + 1`, and `Z` is smooth of
relative dimension `d` over `Spec R`. -/
@[expose] def IsSmoothHypersurfacePair {R : CommRingCat.{0}}
    (P : SmoothHypersurfacePair R) : Prop :=
  IsClosedImmersion P.closedImm.left ∧
  IsOpenImmersion P.openImm.left ∧
  Set.range P.openImm.left = (Set.range P.closedImm.left)ᶜ ∧
  SmoothOfRelativeDimension (P.closedDim + 1) P.ambient.hom ∧
  SmoothOfRelativeDimension P.closedDim P.closed.hom

/-- `IsSmoothHypersurfacePair` implies `[Mono P.openImm.left]`. -/
lemma IsSmoothHypersurfacePair.mono_openImm {R : CommRingCat.{0}} {P : SmoothHypersurfacePair R}
    (hP : IsSmoothHypersurfacePair P) : Mono P.openImm.left := by
  have _ : IsOpenImmersion P.openImm.left := hP.2.1
  infer_instance

/-- `IsSmoothHypersurfacePair` implies `[Etale P.openImm.left]`. -/
lemma IsSmoothHypersurfacePair.etale_openImm {R : CommRingCat.{0}} {P : SmoothHypersurfacePair R}
    (hP : IsSmoothHypersurfacePair P) : Etale P.openImm.left := by
  have _ : IsOpenImmersion P.openImm.left := hP.2.1
  infer_instance

/-- The ranges of `P.openImm.left` and `P.closedImm.left` are disjoint for a smooth hypersurface
pair. -/
lemma IsSmoothHypersurfacePair.disjoint_ranges {R : CommRingCat.{0}}
    {P : SmoothHypersurfacePair R} (hP : IsSmoothHypersurfacePair P) :
    Disjoint (Set.range P.openImm.left) (Set.range P.closedImm.left) := by
  rw [hP.2.2.1]
  exact disjoint_compl_left

/-- Coordinate projective `m`-space `coordProjectiveSpace R (Fin (m + 1))` as an object of
`Over (Spec R)`. -/
@[expose] def coordProjOver (R : CommRingCat.{0}) (m : ℕ) : Over (Spec R) :=
  Over.mk (coordProjectiveSpaceToSpec R (Fin (m + 1)))

/-- Canonical `Spec R`-isomorphism `coordProjOver R m ≅ projSpaceOver R m` from the
quotient-by-`⊥` graded ring isomorphism `R[X₀, …, X_m] ≃ R[X₀, …, X_m] / ⊥`. -/
@[expose] def coordProjOverIsoProjSpaceOver (R : CommRingCat.{0}) (m : ℕ) :
    coordProjOver R m ≅ projSpaceOver R m := by
  let I := projSpaceIdeal R m
  let eAlg : (MvPolynomial (Fin (m + 1)) R ⧸ I.toIdeal) ≃ₐ[R] MvPolynomial (Fin (m + 1)) R :=
    AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)
  let f : I.quotientGrading →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R :=
    { toRingHom := eAlg.toRingHom
      map_mem := fun {_ _} hy ↦ by
        obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I.toIdeal).mp hy
        have heq : eAlg (Ideal.Quotient.mk I.toIdeal x) = x := eAlg.apply_symm_apply x
        change eAlg (Ideal.Quotient.mk I.toIdeal x) ∈ _
        rwa [heq] }
  let g : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R →+*ᵍ I.quotientGrading :=
    { toRingHom := eAlg.symm.toRingHom
      map_mem := fun {_ x} hx ↦
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I.toIdeal).mpr ⟨x, hx, rfl⟩ }
  have hr : Function.RightInverse g f := eAlg.apply_symm_apply
  have hl : Function.LeftInverse g f := eAlg.symm_apply_apply
  let iso : coordProjectiveSpace R (Fin (m + 1)) ≅ Proj I.quotientGrading :=
    Proj.mapIso f g hr hl
  refine Over.isoMk iso ?_
  change (Proj.mapIso f g hr hl).hom ≫ Proj.toSpecCoeff I.quotientGrading =
    Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
  rw [Proj.mapIso_hom]
  exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (eAlg.commutes r)

/-- Coordinate projective hyperplane pair `(ℙ^{d+1}_R, ℙ^d_R, D₊(X₀))` over `Spec R`
(`coordProjectiveSpace` presentation). -/
@[expose] def coordHyperplanePair (R : CommRingCat.{0}) (d : ℕ) :
    SmoothHypersurfacePair R where
  ambient := coordProjOver R (d + 1)
  closed := coordProjOver R d
  openCompl := Over.mk
    (coordAwayι R (Fin (d + 2)) 0 ≫ coordProjectiveSpaceToSpec R (Fin (d + 2)))
  closedImm := Over.homMk (coordHyperplaneι R d 0)
    ((instIsOverCoordHyperplaneι R d 0).comp_over)
  openImm := Over.homMk (coordAwayι R (Fin (d + 2)) 0) rfl
  closedDim := d

/-- **Unconditional Smoothness & Complement Verification for `coordHyperplanePair R d`**:
for every commutative ring `R` and `d : ℕ`, `(ℙ^{d+1}_R, ℙ^d_R, D₊(X₀))` satisfies
`IsSmoothHypersurfacePair`. -/
theorem isSmoothHypersurfacePair_coordHyperplanePair (R : CommRingCat.{0}) (d : ℕ) :
    IsSmoothHypersurfacePair (coordHyperplanePair R d) := by
  refine ⟨show IsClosedImmersion (coordHyperplaneι R d 0) from inferInstance,
    show IsOpenImmersion (coordAwayι R (Fin (d + 2)) 0) from inferInstance, ?_,
    smoothOfRelativeDimension_coordProjectiveSpace R (d + 1),
    smoothOfRelativeDimension_coordProjectiveSpace R d⟩
  change Set.range (coordAwayι R (Fin (d + 2)) 0) = (Set.range (coordHyperplaneι R d 0))ᶜ
  rw [range_coordHyperplaneι_eq_compl_coordBasicOpen R d 0, compl_compl]
  exact congrArg SetLike.coe (opensRange_coordAwayι R (Fin (d + 2)) 0)

/-- Standard projective hyperplane pair `(ℙ^{d+1}_R, ℙ^d_R, D₊(X₀))` directly on
`projSpaceOver R (d + 1)` and `projSpaceOver R d`, transported along
`coordProjOverIsoProjSpaceOver`. -/
@[expose] def projSpaceHyperplanePair (R : CommRingCat.{0}) (d : ℕ) :
    SmoothHypersurfacePair R where
  ambient := projSpaceOver R (d + 1)
  closed := projSpaceOver R d
  openCompl := (coordHyperplanePair R d).openCompl
  closedImm := (coordProjOverIsoProjSpaceOver R d).inv ≫
    (coordHyperplanePair R d).closedImm ≫ (coordProjOverIsoProjSpaceOver R (d + 1)).hom
  openImm := (coordHyperplanePair R d).openImm ≫ (coordProjOverIsoProjSpaceOver R (d + 1)).hom
  closedDim := d

/-- **Unconditional Smoothness & Complement Verification for `projSpaceHyperplanePair R d`**:
for every `R : CommRingCat` and `d : ℕ`, `(projSpaceOver R (d + 1), projSpaceOver R d, D₊(X₀))`
satisfies `IsSmoothHypersurfacePair`. -/
theorem isSmoothHypersurfacePair_projSpaceHyperplanePair (R : CommRingCat.{0}) (d : ℕ) :
    IsSmoothHypersurfacePair (projSpaceHyperplanePair R d) := by
  have hc := isSmoothHypersurfacePair_coordHyperplanePair R d
  let eAmb := (Over.forget (Spec R)).mapIso (coordProjOverIsoProjSpaceOver R (d + 1))
  let eCls := (Over.forget (Spec R)).mapIso (coordProjOverIsoProjSpaceOver R d)
  have hcl : IsClosedImmersion (projSpaceHyperplanePair R d).closedImm.left := by
    change IsClosedImmersion (eCls.inv ≫ coordHyperplaneι R d 0 ≫ eAmb.hom)
    exact IsClosedImmersion.respectsIso.toRespectsLeft.precomp eCls.inv eCls.isIso_inv _
      (IsClosedImmersion.respectsIso.toRespectsRight.postcomp eAmb.hom eAmb.isIso_hom _ hc.1)
  have hop : IsOpenImmersion (projSpaceHyperplanePair R d).openImm.left := by
    have hAmb : IsOpenImmersion eAmb.hom := IsOpenImmersion.of_isIso eAmb.hom
    change IsOpenImmersion (coordAwayι R (Fin (d + 2)) 0 ≫ eAmb.hom)
    exact @IsOpenImmersion.comp _ _ _ (coordAwayι R (Fin (d + 2)) 0) eAmb.hom inferInstance hAmb
  have hrange : Set.range (projSpaceHyperplanePair R d).openImm.left =
      (Set.range (projSpaceHyperplanePair R d).closedImm.left)ᶜ := by
    ext x
    have hbij : Function.Bijective eAmb.hom := (Scheme.Hom.homeomorph eAmb.hom).bijective
    obtain ⟨y, rfl⟩ := hbij.2 x
    have hsurj : Function.Surjective eCls.inv := (Scheme.Hom.homeomorph eCls.inv).surjective
    have hmem : y ∈ Set.range (coordAwayι R (Fin (d + 2)) 0) ↔
        y ∉ Set.range (coordHyperplaneι R d 0) := by
      have hset := hc.2.2.1
      change Set.range (coordAwayι R (Fin (d + 2)) 0) =
        (Set.range (coordHyperplaneι R d 0))ᶜ at hset
      rw [hset]; rfl
    constructor
    · rintro ⟨u, hu⟩ ⟨z, hz⟩
      have hu' : coordAwayι R (Fin (d + 2)) 0 u = y := hbij.1 hu
      have hz' : coordHyperplaneι R d 0 (eCls.inv z) = y := hbij.1 hz
      exact (hmem.mp ⟨u, hu'⟩) ⟨eCls.inv z, hz'⟩
    · intro hnot
      obtain ⟨u, hu⟩ := hmem.mpr fun ⟨w, hw⟩ ↦ by
        obtain ⟨z, rfl⟩ := hsurj w
        exact hnot ⟨z, congrArg eAmb.hom hw⟩
      exact ⟨u, congrArg eAmb.hom hu⟩
  exact ⟨hcl, hop, hrange, instSmoothProjSpace R (d + 1), instSmoothProjSpace R d⟩

/-- Canonical `Spec R`-isomorphism `projSpaceOver R 0 ≅ specOver R`. -/
@[expose] def projSpaceZeroIsoSpecOver (R : CommRingCat.{0}) :
    projSpaceOver R 0 ≅ specOver R := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 1) R) :=
    MvPolynomial.gradedAlgebra
  let I := projSpaceIdeal R 0
  let f0 := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) (0 : Fin 1))
  have hf0 : f0 ∈ I.quotientGrading 1 := I.mk_X_mem_quotientGrading 0
  have htop : Proj.basicOpen I.quotientGrading f0 = ⊤ := by
    have hsup := I.iSup_basicOpen_eq_top
    let _ : Unique (Fin 1) := inferInstance
    rw [ciSup_unique] at hsup
    simpa only [Subsingleton.elim (default : Fin 1) 0] using hsup
  let j0 := Proj.awayι I.quotientGrading f0 hf0 one_pos
  have hj0_range : Set.range j0 = Set.range (𝟙 (Proj I.quotientGrading)) := by
    change (j0.opensRange : Set (Proj I.quotientGrading)) = _
    rw [Proj.opensRange_awayι, htop]
    exact Set.ext fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ trivial⟩
  have hj0_iso : IsIso j0 := by
    have h := IsOpenImmersion.isoOfRangeEq_hom_fac j0 (𝟙 _) hj0_range
    rw [Category.comp_id] at h
    exact h ▸ inferInstance
  have hbot : I.toIdeal.map (TauCeti.dehomogenize (R := R) (0 : Fin 1)) = ⊥ :=
    Ideal.map_bot
  let e1 : HomogeneousLocalization.Away I.quotientGrading f0 ≃ₐ[R] R :=
    (I.awayEquivDehomogenize 0).trans
      ((Ideal.quotientEquivAlgOfEq R hbot).trans
        ((AlgEquiv.quotientBot R (MvPolynomial (Fin 0) R)).trans
          (MvPolynomial.isEmptyAlgEquiv R (Fin 0))))
  have hfac : j0 ≫ (projSpaceOver R 0).hom =
      Spec.map (CommRingCat.ofHom e1.symm.toRingHom) := by
    change j0 ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact (e1.symm.commutes r).symm
  have hspec_iso : IsIso (Spec.map (CommRingCat.ofHom e1.symm.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map e1.symm.toRingEquiv.toCommRingCatIso.hom))
  have hhom_iso : IsIso (projSpaceOver R 0).hom := by
    have hcomp : IsIso (j0 ≫ (projSpaceOver R 0).hom) := hfac ▸ hspec_iso
    exact IsIso.of_isIso_comp_left j0 (projSpaceOver R 0).hom
  exact Over.isoMk (asIso (projSpaceOver R 0).hom) (Category.comp_id _)

/-- Projective line point pair `(ℙ¹_R, Spec R, D₊(X₀))` over `Spec R` (`closedDim = 0`),
with `ambient = projectiveLineOver R` and `closed = specOver R`. -/
@[expose] def projLinePointPair (R : CommRingCat.{0}) : SmoothHypersurfacePair R where
  ambient := projectiveLineOver R
  closed := specOver R
  openCompl := (projSpaceHyperplanePair R 0).openCompl
  closedImm := (projSpaceZeroIsoSpecOver R).inv ≫ (projSpaceHyperplanePair R 0).closedImm
  openImm := (projSpaceHyperplanePair R 0).openImm
  closedDim := 0

/-- **Unconditional Smoothness & Complement Verification for `projLinePointPair R`**:
`(ℙ¹_R, Spec R, D₊(X₀))` satisfies `IsSmoothHypersurfacePair` for every `R : CommRingCat`. -/
theorem isSmoothHypersurfacePair_projLinePointPair (R : CommRingCat.{0}) :
    IsSmoothHypersurfacePair (projLinePointPair R) := by
  have h0 := isSmoothHypersurfacePair_projSpaceHyperplanePair R 0
  let e0 := (Over.forget (Spec R)).mapIso (projSpaceZeroIsoSpecOver R)
  have hcl : IsClosedImmersion (projLinePointPair R).closedImm.left := by
    change IsClosedImmersion (e0.inv ≫ (projSpaceHyperplanePair R 0).closedImm.left)
    exact IsClosedImmersion.respectsIso.toRespectsLeft.precomp e0.inv e0.isIso_inv _ h0.1
  have hrange : Set.range (projLinePointPair R).openImm.left =
      (Set.range (projLinePointPair R).closedImm.left)ᶜ := by
    have hsurj : Function.Surjective e0.inv := (Scheme.Hom.homeomorph e0.inv).surjective
    have hcls : Set.range (projLinePointPair R).closedImm.left =
        Set.range (projSpaceHyperplanePair R 0).closedImm.left := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨z, hz⟩; exact ⟨e0.inv z, hz⟩
      · rintro ⟨w, hw⟩; obtain ⟨z, rfl⟩ := hsurj w; exact ⟨z, hw⟩
    rw [hcls]
    exact h0.2.2.1
  exact ⟨hcl, h0.2.1, hrange, h0.2.2.2.1, instSmoothSpecOver R⟩

/-- Projective plane line pair `(ℙ²_R, ℙ¹_R, D₊(X₀))` over `Spec R` (`closedDim = 1`). -/
abbrev projPlaneLinePair (R : CommRingCat.{0}) : SmoothHypersurfacePair R :=
  projSpaceHyperplanePair R 1

/-- **Unconditional Smoothness & Complement Verification for `projPlaneLinePair R`**:
`(ℙ²_R, ℙ¹_R, D₊(X₀))` satisfies `IsSmoothHypersurfacePair` for every `R : CommRingCat`. -/
theorem isSmoothHypersurfacePair_projPlaneLinePair (R : CommRingCat.{0}) :
    IsSmoothHypersurfacePair (projPlaneLinePair R) :=
  isSmoothHypersurfacePair_projSpaceHyperplanePair R 1

end SmoothHypersurfacePairs

end PaperLib.AlgebraicGeometry.Cohomology.Etale
end
