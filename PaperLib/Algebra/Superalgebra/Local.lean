module

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Algebra.Superalgebra.HomogeneousIdeal
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps

import PaperLib.Algebra.Superalgebra.Hom

/-!
# Structure and Characterizations of Supercommutative Local Superalgebras

This module develops the structure theory of maximal homogeneous ideals and local superalgebras for
supercommutative `ZMod 2`-graded `R`-algebras when `2` is invertible in `R`:

1. **Maximal homogeneous ideal correspondence**: every maximal `ZMod 2`-homogeneous ideal `I` of a
   supercommutative `R`-superalgebra `A` with `2` invertible contains `bodyIdeal 𝒜` and `𝒜 1` and
   satisfies `I = liftEvenIdeal 𝒜 (idealEvenPart 𝒜 I)`. Contraction `idealEvenPart 𝒜` and lifting
   `liftEvenIdeal 𝒜` induce canonical bijections
   `PaperLib.Superalgebra.maximalHomogeneousIdealEquiv` and
   `PaperLib.Superalgebra.maximalHomogeneousIdealBundledEquiv` with the maximal ideals of
   `↥(𝒜 0)`.
2. **Four-way characterization of local superalgebras**: graded-locality
   `PaperLib.GradedRing.IsLocal 𝒜`, locality of the commutative even subring `IsLocalRing ↥(𝒜 0)`,
   locality of the commutative reduced body ring `IsLocalRing (A ⧸ bodyIdeal 𝒜)`, and
   noncommutative ring-theoretic locality `IsLocalRing A` are all equivalent
   (`PaperLib.Superalgebra.isLocal_tfae`).
3. **Maximal homogeneous ideal description, residue field isomorphism, and local morphisms**: in a
   local supercommutative `R`-superalgebra with `2` invertible,
   `PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜` equals
   `liftEvenIdeal 𝒜 (IsLocalRing.maximalIdeal ↥(𝒜 0))` and coincides as a set with `nonunits A`;
   the quotient `A ⧸ (PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal` is canonically
   `R`-algebra isomorphic via `PaperLib.Superalgebra.quotientMaximalIdealGradeZeroAlgEquiv` to the
   residue field `↥(𝒜 0) ⧸ IsLocalRing.maximalIdeal ↥(𝒜 0)`
   (`IsLocalRing.ResidueField ↥(𝒜 0)`); and a graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ`
   between local superalgebras is local (`IsLocalHom`) if and only if it maps
   `PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜` into
   `PaperLib.GradedRing.maximalHomogeneousIdeal ℬ`.
4. **Exterior superalgebras over local rings**: for any commutative local ring `R` with `2`
   invertible and any `R`-module `M`, `ExteriorAlgebra R M` is a supercommutative local
   `R`-superalgebra whose unique maximal homogeneous ideal is the preimage of
   `IsLocalRing.maximalIdeal R` along `exteriorAugmentation R M`, with `ExteriorAlgebra R (R × R)`
   furnishing a `[Nontrivial]` noncommutative local superalgebra with nontrivial soul ideal.

## Main definitions

- `PaperLib.Superalgebra.maximalHomogeneousIdealEquiv`,
  `PaperLib.Superalgebra.maximalHomogeneousIdealBundledEquiv`: bijective correspondence between
  unbundled/bundled maximal homogeneous ideals of `A` and maximal ideals of `↥(𝒜 0)`.
- `PaperLib.Superalgebra.quotientMaximalIdealGradeZeroAlgEquiv`: canonical `R`-algebra isomorphism
  from the residue field `↥(𝒜 0) ⧸ IsLocalRing.maximalIdeal ↥(𝒜 0)` to
  `A ⧸ (PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal`.

## Main results

- `PaperLib.Superalgebra.instIsTwoSidedToIdealHomogeneousIdeal`: automatic two-sidedness of
  `I.toIdeal` for bundled homogeneous ideals `I : HomogeneousIdeal 𝒜` on supercommutative
  superalgebras.
- `PaperLib.Superalgebra.bodyIdeal_le_of_isMaximalHomogeneous`,
  `PaperLib.Superalgebra.odd_le_of_isMaximalHomogeneous`,
  `PaperLib.Superalgebra.liftEvenIdeal_idealEvenPart_of_isMaximalHomogeneous`: inclusion of
  `bodyIdeal 𝒜` and `𝒜 1` in maximal homogeneous ideals and recovery via `liftEvenIdeal`.
- `PaperLib.Superalgebra.isMaximal_idealEvenPart_of_isMaximalHomogeneous`,
  `PaperLib.Superalgebra.isMaximalHomogeneous_liftEvenIdeal_of_isMaximal`: preservation of
  maximality under contraction and lifting.
- `PaperLib.Superalgebra.isLocal_iff_isLocalRing_gradeZero`,
  `PaperLib.Superalgebra.isLocalRing_gradeZero_iff_bodyQuotient`,
  `PaperLib.Superalgebra.isLocal_iff_isLocalRing_bodyQuotient`,
  `PaperLib.Superalgebra.isLocalRing_iff_gradeZero`,
  `PaperLib.Superalgebra.isLocal_iff_isLocalRing`,
  `PaperLib.Superalgebra.isLocal_tfae`: four-way local superalgebra equivalences and `List.TFAE`
  summary.
- `PaperLib.Superalgebra.isLocalRing_gradeZero_of_isLocal`,
  `PaperLib.Superalgebra.isLocalRing_bodyQuotient_of_isLocal`,
  `PaperLib.Superalgebra.isLocalRing_of_isLocal`: promotion helpers from
  `PaperLib.GradedRing.IsLocal 𝒜`.
- `PaperLib.Superalgebra.toIdeal_maximalHomogeneousIdeal_eq_liftEvenIdeal`,
  `PaperLib.Superalgebra.idealEvenPart_maximalHomogeneousIdeal`,
  `PaperLib.Superalgebra.mem_maximalHomogeneousIdeal_iff_evenProj_mem`,
  `PaperLib.Superalgebra.mem_maximalHomogeneousIdeal_iff_not_isUnit`,
  `PaperLib.Superalgebra.coe_maximalHomogeneousIdeal_eq_nonunits`: explicit descriptions of
  `PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜`.
- `PaperLib.Superalgebra.isField_quotient_maximalHomogeneousIdeal`,
  `PaperLib.Superalgebra.isLocalHom_iff_map_maximalHomogeneousIdeal_le`,
  `PaperLib.Superalgebra.isLocalHom_iff_forall_mem_maximalHomogeneousIdeal`: field property of the
  quotient and `IsLocalHom` criteria on maximal homogeneous ideals.
- `PaperLib.Superalgebra.isLocal_exteriorAlgebra`,
  `PaperLib.Superalgebra.toIdeal_maximalHomogeneousIdeal_exteriorAlgebra`,
  `PaperLib.Superalgebra.exists_local_exteriorAlgebra_evenOddIdeal_ne_bot`: locality and maximal
  homogeneous ideal of `ExteriorAlgebra R M` and `[Nontrivial]` rank-two soul witness.

## References

- D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Math. Surveys (1980),
  DOI `10.1070/rm1980v035n01abeh001545`.
- C. Bartocci, U. Bruzzo, and D. Hernández Ruipérez, *The Geometry of Supermanifolds*, Kluwer
  Academic Publishers, Dordrecht, 1991, DOI `10.1007/978-94-011-3504-7`.
- Yu. I. Manin, *Gauge Field Theory and Complex Geometry*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 289, Springer, Berlin, 1997, DOI `10.1007/978-3-662-07386-5`.
- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, AMS, Providence, RI, 2004, DOI `10.1090/cln/011`.
-/

public section

namespace PaperLib

namespace Superalgebra

open _root_.Superalgebra

/-! ### Two-sidedness of bundled homogeneous ideals -/

/-- The underlying ideal `I.toIdeal` of any bundled homogeneous ideal `I : HomogeneousIdeal 𝒜` in a
supercommutative `R`-superalgebra is two-sided. -/
scoped instance instIsTwoSidedToIdealHomogeneousIdeal {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    (I : HomogeneousIdeal 𝒜) : I.toIdeal.IsTwoSided :=
  isTwoSided_of_isHomogeneous I.isHomogeneous

/-! ### Maximal homogeneous ideal correspondence when `2` is invertible -/

private lemma evenOddIdeal_le_of_isMaximal {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring A] [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    (m : Ideal ↥(𝒜 0)) [m.IsMaximal] : evenOddIdeal 𝒜 ≤ m :=
  (evenOddIdeal_le_nilradical 𝒜).trans (nilradical_le_prime m)

section MaximalHomogeneousCorrespondence
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

section ImplicitGrading
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]

/-- When `2` is invertible in `R`, every maximal `ZMod 2`-homogeneous ideal of a supercommutative
`R`-superalgebra contains the canonical body ideal `bodyIdeal 𝒜`. -/
theorem bodyIdeal_le_of_isMaximalHomogeneous {I : Ideal A}
    (hI : Ideal.IsMaximalHomogeneous 𝒜 I) :
    bodyIdeal 𝒜 ≤ I := by
  have hsup_hom : (I ⊔ bodyIdeal 𝒜).IsHomogeneous 𝒜 :=
    hI.isHomogeneous.sup (isHomogeneous_bodyIdeal 𝒜)
  have hsup_ne : I ⊔ bodyIdeal 𝒜 ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I ⊔ bodyIdeal 𝒜 := htop ▸ Submodule.mem_top
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp h1
    have hx_eq : x = 1 - z := eq_sub_of_add_eq hxz
    have hunit : IsUnit x := hx_eq ▸ (isNilpotent_of_mem_bodyIdeal hz).isUnit_one_sub
    exact hI.ne_top (I.eq_top_of_isUnit_mem hx hunit)
  have heq : I = I ⊔ bodyIdeal 𝒜 := hI.eq_of_le hsup_hom hsup_ne le_sup_left
  exact heq ▸ le_sup_right

/-- When `2` is invertible in `R`, every maximal `ZMod 2`-homogeneous ideal of a supercommutative
`R`-superalgebra contains the odd submodule `𝒜 1`. -/
theorem odd_le_of_isMaximalHomogeneous {I : Ideal A} (hI : Ideal.IsMaximalHomogeneous 𝒜 I) :
    𝒜 1 ≤ I.restrictScalars R :=
  bodyIdeal_le_iff.mp (bodyIdeal_le_of_isMaximalHomogeneous hI)

/-- When `2` is invertible in `R`, every maximal `ZMod 2`-homogeneous ideal `I` of a
supercommutative `R`-superalgebra is recovered by lifting its even part `idealEvenPart 𝒜 I`. -/
theorem liftEvenIdeal_idealEvenPart_of_isMaximalHomogeneous {I : Ideal A}
    (hI : Ideal.IsMaximalHomogeneous 𝒜 I) :
    liftEvenIdeal 𝒜 (idealEvenPart 𝒜 I) = I :=
  liftEvenIdeal_idealEvenPart (bodyIdeal_le_of_isMaximalHomogeneous hI)

/-- When `2` is invertible in `R`, the even contraction `idealEvenPart 𝒜 I` of a maximal
`ZMod 2`-homogeneous ideal `I` is a maximal ideal of the commutative ring `↥(𝒜 0)`. -/
theorem isMaximal_idealEvenPart_of_isMaximalHomogeneous {I : Ideal A}
    (hI : Ideal.IsMaximalHomogeneous 𝒜 I) :
    (idealEvenPart 𝒜 I).IsMaximal := by
  have hbody : bodyIdeal 𝒜 ≤ I := bodyIdeal_le_of_isMaximalHomogeneous hI
  have hsoul : evenOddIdeal 𝒜 ≤ idealEvenPart 𝒜 I :=
    idealEvenPart_bodyIdeal 𝒜 ▸ idealEvenPart_mono 𝒜 hbody
  rw [_root_.Ideal.isMaximal_def, IsCoatom]
  refine ⟨fun htop ↦ hI.ne_top ?_, fun J hlt ↦ ?_⟩
  · rw [← liftEvenIdeal_idealEvenPart hbody, htop, liftEvenIdeal_top]
  · have hsoulJ : evenOddIdeal 𝒜 ≤ J := hsoul.trans hlt.le
    have hlt_lift : I < liftEvenIdeal 𝒜 J := by
      refine lt_of_le_of_ne ?_ fun heq ↦ hlt.ne ?_
      · rw [← liftEvenIdeal_idealEvenPart hbody]
        exact liftEvenIdeal_mono 𝒜 hlt.le
      · calc
          idealEvenPart 𝒜 I = idealEvenPart 𝒜 (liftEvenIdeal 𝒜 J) := by rw [← heq]
          _ = J := idealEvenPart_liftEvenIdeal hsoulJ
    have htop : liftEvenIdeal 𝒜 J = ⊤ := hI.eq_top_of_lt (isHomogeneous_liftEvenIdeal 𝒜 J) hlt_lift
    calc
      J = idealEvenPart 𝒜 (liftEvenIdeal 𝒜 J) := (idealEvenPart_liftEvenIdeal hsoulJ).symm
      _ = idealEvenPart 𝒜 ⊤ := by rw [htop]
      _ = ⊤ := idealEvenPart_top 𝒜

/-- When `2` is invertible in `R`, lifting any maximal ideal `m` of the even subring `↥(𝒜 0)`
produces a maximal `ZMod 2`-homogeneous ideal `liftEvenIdeal 𝒜 m` of `A`. -/
theorem isMaximalHomogeneous_liftEvenIdeal_of_isMaximal (m : Ideal ↥(𝒜 0)) [hm : m.IsMaximal] :
    Ideal.IsMaximalHomogeneous 𝒜 (liftEvenIdeal 𝒜 m) := by
  have hsoul : evenOddIdeal 𝒜 ≤ m := evenOddIdeal_le_of_isMaximal m
  rw [Ideal.isMaximalHomogeneous_iff]
  refine ⟨fun htop ↦ hm.ne_top ?_, isHomogeneous_liftEvenIdeal 𝒜 m, fun J _ hlt ↦ ?_⟩
  · calc
      m = idealEvenPart 𝒜 (liftEvenIdeal 𝒜 m) := (idealEvenPart_liftEvenIdeal hsoul).symm
      _ = idealEvenPart 𝒜 ⊤ := by rw [htop]
      _ = ⊤ := idealEvenPart_top 𝒜
  · have hbodyJ : bodyIdeal 𝒜 ≤ J := (bodyIdeal_le_liftEvenIdeal 𝒜 m).trans hlt.le
    have hlt_even : m < idealEvenPart 𝒜 J := by
      refine lt_of_le_of_ne ?_ fun heq ↦ hlt.ne ?_
      · rw [← idealEvenPart_liftEvenIdeal hsoul]
        exact idealEvenPart_mono 𝒜 hlt.le
      · calc
          liftEvenIdeal 𝒜 m = liftEvenIdeal 𝒜 (idealEvenPart 𝒜 J) := by rw [heq]
          _ = J := liftEvenIdeal_idealEvenPart hbodyJ
    have htop_even : idealEvenPart 𝒜 J = ⊤ := hm.out.2 _ hlt_even
    rw [← liftEvenIdeal_idealEvenPart hbodyJ, htop_even, liftEvenIdeal_top]

end ImplicitGrading

/-- Canonical bijection between unbundled maximal `ZMod 2`-homogeneous ideals of a supercommutative
`R`-superalgebra `A` (with `2` invertible in `R`) and maximal ideals of its even subring
`↥(𝒜 0)`. -/
@[expose]
def maximalHomogeneousIdealEquiv (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    {I : Ideal A // Ideal.IsMaximalHomogeneous 𝒜 I} ≃ {m : Ideal ↥(𝒜 0) // m.IsMaximal} where
  toFun I := ⟨idealEvenPart 𝒜 I.1, isMaximal_idealEvenPart_of_isMaximalHomogeneous I.2⟩
  invFun m :=
    ⟨liftEvenIdeal 𝒜 m.1,
      @isMaximalHomogeneous_liftEvenIdeal_of_isMaximal R A _ _ _ _ 𝒜 _ _ m.1 m.2⟩
  left_inv I := Subtype.ext (liftEvenIdeal_idealEvenPart_of_isMaximalHomogeneous I.2)
  right_inv m := Subtype.ext <| by
    have := m.2
    exact idealEvenPart_liftEvenIdeal (evenOddIdeal_le_of_isMaximal m.1)

/-- Definitional unfolding of `maximalHomogeneousIdealEquiv`. -/
theorem maximalHomogeneousIdealEquiv_def (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    maximalHomogeneousIdealEquiv 𝒜 =
      { toFun := fun I ↦ ⟨idealEvenPart 𝒜 I.1, isMaximal_idealEvenPart_of_isMaximalHomogeneous I.2⟩
        invFun := fun m ↦ ⟨liftEvenIdeal 𝒜 m.1,
          @isMaximalHomogeneous_liftEvenIdeal_of_isMaximal R A _ _ _ _ 𝒜 _ _ m.1 m.2⟩
        left_inv := fun I ↦ Subtype.ext (liftEvenIdeal_idealEvenPart_of_isMaximalHomogeneous I.2)
        right_inv := fun m ↦ Subtype.ext <| by
          have := m.2
          exact idealEvenPart_liftEvenIdeal (evenOddIdeal_le_of_isMaximal m.1) } := rfl

section MaximalHomogeneousEquivSimp
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]

/-- Underlying ideal of `maximalHomogeneousIdealEquiv 𝒜 I` is `idealEvenPart 𝒜 I.1`. -/
@[simp, grind =]
theorem coe_maximalHomogeneousIdealEquiv_apply
    (I : {I : Ideal A // Ideal.IsMaximalHomogeneous 𝒜 I}) :
    ((maximalHomogeneousIdealEquiv 𝒜 I : {m : Ideal ↥(𝒜 0) // m.IsMaximal}) : Ideal ↥(𝒜 0)) =
      idealEvenPart 𝒜 I.1 := rfl

/-- Underlying ideal of `(maximalHomogeneousIdealEquiv 𝒜).symm m` is `liftEvenIdeal 𝒜 m.1`. -/
@[simp, grind =]
theorem coe_maximalHomogeneousIdealEquiv_symm_apply
    (m : {m : Ideal ↥(𝒜 0) // m.IsMaximal}) :
    (((maximalHomogeneousIdealEquiv 𝒜).symm m : {I : Ideal A // Ideal.IsMaximalHomogeneous 𝒜 I}) :
        Ideal A) =
      liftEvenIdeal 𝒜 m.1 := rfl

end MaximalHomogeneousEquivSimp

/-- Canonical bijection between bundled maximal homogeneous ideals `I : HomogeneousIdeal 𝒜` of a
supercommutative `R`-superalgebra `A` (with `2` invertible in `R`) and maximal ideals of
`↥(𝒜 0)`. -/
@[expose]
def maximalHomogeneousIdealBundledEquiv (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    {I : HomogeneousIdeal 𝒜 // HomogeneousIdeal.IsMaximal I} ≃
      {m : Ideal ↥(𝒜 0) // m.IsMaximal} :=
  (HomogeneousIdeal.maximalEquiv 𝒜).trans (maximalHomogeneousIdealEquiv 𝒜)

/-- Definitional unfolding of `maximalHomogeneousIdealBundledEquiv`. -/
theorem maximalHomogeneousIdealBundledEquiv_def (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    maximalHomogeneousIdealBundledEquiv 𝒜 =
      (HomogeneousIdeal.maximalEquiv 𝒜).trans (maximalHomogeneousIdealEquiv 𝒜) := rfl

section MaximalHomogeneousBundledEquivSimp
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]

/-- Underlying ideal of `maximalHomogeneousIdealBundledEquiv 𝒜 I` is
`idealEvenPart 𝒜 I.1.toIdeal`. -/
@[simp, grind =]
theorem coe_maximalHomogeneousIdealBundledEquiv_apply
    (I : {I : HomogeneousIdeal 𝒜 // HomogeneousIdeal.IsMaximal I}) :
    ((maximalHomogeneousIdealBundledEquiv 𝒜 I : {m : Ideal ↥(𝒜 0) // m.IsMaximal}) :
        Ideal ↥(𝒜 0)) =
      idealEvenPart 𝒜 I.1.toIdeal := rfl

/-- Underlying ideal of `(maximalHomogeneousIdealBundledEquiv 𝒜).symm m` is
`liftEvenIdeal 𝒜 m.1`. -/
@[simp, grind =]
theorem toIdeal_maximalHomogeneousIdealBundledEquiv_symm_apply
    (m : {m : Ideal ↥(𝒜 0) // m.IsMaximal}) :
    (((maximalHomogeneousIdealBundledEquiv 𝒜).symm m :
        {I : HomogeneousIdeal 𝒜 // HomogeneousIdeal.IsMaximal I}) : HomogeneousIdeal 𝒜).toIdeal =
      liftEvenIdeal 𝒜 m.1 := rfl

end MaximalHomogeneousBundledEquivSimp

end MaximalHomogeneousCorrespondence

/-! ### Four-way characterization of local superalgebras when `2` is invertible -/

section FourWayLocality
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

/-- When `2` is invertible in `R`, a supercommutative `R`-superalgebra `A` is graded-local if and
only if its commutative even subring `↥(𝒜 0)` is a local ring. -/
theorem isLocal_iff_isLocalRing_gradeZero (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    GradedRing.IsLocal 𝒜 ↔ IsLocalRing ↥(𝒜 0) := by
  rw [GradedRing.isLocal_iff_existsUnique_isMaximalHomogeneous]
  refine ⟨fun ⟨I, hI, hI_uniq⟩ ↦ IsLocalRing.of_unique_max_ideal
      ⟨idealEvenPart 𝒜 I, isMaximal_idealEvenPart_of_isMaximalHomogeneous hI, fun m hm ↦ ?_⟩,
    fun _ ↦ ⟨liftEvenIdeal 𝒜 (IsLocalRing.maximalIdeal ↥(𝒜 0)),
      isMaximalHomogeneous_liftEvenIdeal_of_isMaximal (IsLocalRing.maximalIdeal ↥(𝒜 0)),
      fun I hI ↦ ?_⟩⟩
  · have hm_lift : Ideal.IsMaximalHomogeneous 𝒜 (liftEvenIdeal 𝒜 m) :=
      @isMaximalHomogeneous_liftEvenIdeal_of_isMaximal R A _ _ _ _ 𝒜 _ _ m hm
    calc
      m = idealEvenPart 𝒜 (liftEvenIdeal 𝒜 m) := by
        exact (idealEvenPart_liftEvenIdeal
          (@evenOddIdeal_le_of_isMaximal R A _ _ _ _ 𝒜 _ _ m hm)).symm
      _ = idealEvenPart 𝒜 I := congr_arg (idealEvenPart 𝒜) (hI_uniq _ hm_lift)
  · have hI_even : idealEvenPart 𝒜 I = IsLocalRing.maximalIdeal ↥(𝒜 0) :=
      IsLocalRing.eq_maximalIdeal (isMaximal_idealEvenPart_of_isMaximalHomogeneous hI)
    rw [← liftEvenIdeal_idealEvenPart_of_isMaximalHomogeneous hI, hI_even]

/-- When `2` is invertible in `R`, the commutative even subring `↥(𝒜 0)` of a supercommutative
`R`-superalgebra is local if and only if the reduced body ring `A ⧸ bodyIdeal 𝒜` is local. -/
theorem isLocalRing_gradeZero_iff_bodyQuotient (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    IsLocalRing ↥(𝒜 0) ↔ IsLocalRing (A ⧸ bodyIdeal 𝒜) := by
  have hloc : IsLocalHom (evenToBodyQuotient 𝒜 : ↥(𝒜 0) →+* A ⧸ bodyIdeal 𝒜) :=
    IsLocalHom.of_comap_surjective _ (isHomeomorph_comap_evenToBodyQuotient 𝒜).surjective
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Nontrivial A := nontrivial_of_ne (0 : A) 1 fun h01 ↦
      zero_ne_one (Subtype.ext h01 : (0 : ↥(𝒜 0)) = 1)
    have hbody_ne : bodyIdeal 𝒜 ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : A) ∈ bodyIdeal 𝒜 := htop ▸ Submodule.mem_top
      exact not_isNilpotent_one (isNilpotent_of_mem_bodyIdeal h1)
    have : Nontrivial (A ⧸ bodyIdeal 𝒜) := _root_.Ideal.Quotient.nontrivial_iff.mpr hbody_ne
    exact IsLocalRing.of_surjective' (evenToBodyQuotient 𝒜 : ↥(𝒜 0) →+* A ⧸ bodyIdeal 𝒜)
      (evenToBodyQuotient_surjective 𝒜)
  · exact RingHom.domain_isLocalRing (evenToBodyQuotient 𝒜 : ↥(𝒜 0) →+* A ⧸ bodyIdeal 𝒜)

/-- When `2` is invertible in `R`, a supercommutative `R`-superalgebra `A` is graded-local if and
only if its commutative reduced body ring `A ⧸ bodyIdeal 𝒜` is a local ring. -/
theorem isLocal_iff_isLocalRing_bodyQuotient (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    GradedRing.IsLocal 𝒜 ↔ IsLocalRing (A ⧸ bodyIdeal 𝒜) :=
  (isLocal_iff_isLocalRing_gradeZero 𝒜).trans (isLocalRing_gradeZero_iff_bodyQuotient 𝒜)

/-- When `2` is invertible in `R`, a supercommutative `R`-superalgebra `A` is a (not necessarily
commutative) local ring if and only if its commutative even subring `↥(𝒜 0)` is a local ring. -/
theorem isLocalRing_iff_gradeZero (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    IsLocalRing A ↔ IsLocalRing ↥(𝒜 0) := by
  refine ⟨fun _ ↦ ?_, fun h0 ↦ ?_⟩
  · exact (SetLike.GradeZero.subalgebra 𝒜).toSubring.isLocalRing_of_unit fun x hx hu ↦
      (GradedRing.isUnit_coe_gradeZero_iff 𝒜 ⟨x, hx⟩).mp hu
  · have : Nontrivial A := nontrivial_of_ne (0 : A) 1 fun h01 ↦
      zero_ne_one (Subtype.ext h01 : (0 : ↥(𝒜 0)) = 1)
    refine { isUnit_or_isUnit_of_add_one := fun {x y} hxy ↦ ?_ }
    have hsum : evenProj 𝒜 x + evenProj 𝒜 y = 1 := by
      rw [← map_add, hxy, evenProj_one]
    exact (h0.isUnit_or_isUnit_of_add_one hsum).imp
      (isUnit_iff_isUnit_evenProj (𝒜 := 𝒜)).mpr
      (isUnit_iff_isUnit_evenProj (𝒜 := 𝒜)).mpr

/-- When `2` is invertible in `R`, a supercommutative `R`-superalgebra `A` is graded-local if and
only if `A` is a (not necessarily commutative) local ring. -/
theorem isLocal_iff_isLocalRing (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    GradedRing.IsLocal 𝒜 ↔ IsLocalRing A :=
  (isLocal_iff_isLocalRing_gradeZero 𝒜).trans (isLocalRing_iff_gradeZero 𝒜).symm

/-- Four-way equivalence of locality conditions on a supercommutative `R`-superalgebra `A` when `2`
is invertible in `R`: graded-locality of `𝒜`, locality of `↥(𝒜 0)`, locality of `A ⧸ bodyIdeal 𝒜`,
and noncommutative locality of `A`. -/
theorem isLocal_tfae (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] :
    List.TFAE
      [GradedRing.IsLocal 𝒜, IsLocalRing ↥(𝒜 0), IsLocalRing (A ⧸ bodyIdeal 𝒜), IsLocalRing A] := by
  tfae_have 1 ↔ 2 := isLocal_iff_isLocalRing_gradeZero 𝒜
  tfae_have 2 ↔ 3 := isLocalRing_gradeZero_iff_bodyQuotient 𝒜
  tfae_have 2 ↔ 4 := (isLocalRing_iff_gradeZero 𝒜).symm
  tfae_finish

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, the even subring
`↥(𝒜 0)` is a commutative local ring. -/
theorem isLocalRing_gradeZero_of_isLocal (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] [hloc : GradedRing.IsLocal 𝒜] :
    IsLocalRing ↥(𝒜 0) :=
  (isLocal_iff_isLocalRing_gradeZero 𝒜).mp hloc

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, the reduced body ring
`A ⧸ bodyIdeal 𝒜` is a commutative local ring. -/
theorem isLocalRing_bodyQuotient_of_isLocal (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] [hloc : GradedRing.IsLocal 𝒜] :
    IsLocalRing (A ⧸ bodyIdeal 𝒜) :=
  (isLocal_iff_isLocalRing_bodyQuotient 𝒜).mp hloc

/-- Every supercommutative local `R`-superalgebra with `2` invertible in `R` is a local ring in the
ungraded ring-theoretic sense. -/
theorem isLocalRing_of_isLocal (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] [hloc : GradedRing.IsLocal 𝒜] :
    IsLocalRing A :=
  (isLocal_iff_isLocalRing 𝒜).mp hloc

end FourWayLocality

/-! ### Maximal homogeneous ideal description, residue field isomorphism, and local morphisms -/

section MaximalIdealAndResidueField
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

section ExplicitGrading
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, the unique maximal
homogeneous ideal lifts `IsLocalRing.maximalIdeal ↥(𝒜 0)`. -/
theorem toIdeal_maximalHomogeneousIdeal_eq_liftEvenIdeal [IsLocalRing ↥(𝒜 0)]
    [GradedRing.IsLocal 𝒜] :
    (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal =
      liftEvenIdeal 𝒜 (IsLocalRing.maximalIdeal ↥(𝒜 0)) :=
  (GradedRing.eq_toIdeal_maximalHomogeneousIdeal
    (isMaximalHomogeneous_liftEvenIdeal_of_isMaximal (IsLocalRing.maximalIdeal ↥(𝒜 0)))).symm

/-- The even contraction of `GradedRing.maximalHomogeneousIdeal 𝒜` equals
`IsLocalRing.maximalIdeal ↥(𝒜 0)`. -/
@[simp, grind =]
theorem idealEvenPart_maximalHomogeneousIdeal [IsLocalRing ↥(𝒜 0)] [GradedRing.IsLocal 𝒜] :
    idealEvenPart 𝒜 (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal =
      IsLocalRing.maximalIdeal ↥(𝒜 0) := by
  rw [toIdeal_maximalHomogeneousIdeal_eq_liftEvenIdeal 𝒜]
  exact idealEvenPart_liftEvenIdeal
    (evenOddIdeal_le_of_isMaximal (IsLocalRing.maximalIdeal ↥(𝒜 0)))

end ExplicitGrading

section ImplicitGrading
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, an element `x : A`
belongs to `GradedRing.maximalHomogeneousIdeal 𝒜` if and only if `evenProj 𝒜 x` belongs to
`IsLocalRing.maximalIdeal ↥(𝒜 0)`. -/
theorem mem_maximalHomogeneousIdeal_iff_evenProj_mem [IsLocalRing ↥(𝒜 0)] [GradedRing.IsLocal 𝒜]
    {x : A} :
    x ∈ GradedRing.maximalHomogeneousIdeal 𝒜 ↔
      evenProj 𝒜 x ∈ IsLocalRing.maximalIdeal ↥(𝒜 0) := by
  rw [← _root_.HomogeneousIdeal.mem_iff, toIdeal_maximalHomogeneousIdeal_eq_liftEvenIdeal 𝒜]
  exact mem_liftEvenIdeal_iff_of_evenOddIdeal_le
    (evenOddIdeal_le_of_isMaximal (IsLocalRing.maximalIdeal ↥(𝒜 0))) x

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, an element `x : A`
belongs to `GradedRing.maximalHomogeneousIdeal 𝒜` if and only if `x` is not a unit. -/
@[simp, grind =]
theorem mem_maximalHomogeneousIdeal_iff_not_isUnit [GradedRing.IsLocal 𝒜] {x : A} :
    x ∈ GradedRing.maximalHomogeneousIdeal 𝒜 ↔ ¬ IsUnit x := by
  have := isLocalRing_gradeZero_of_isLocal 𝒜
  rw [mem_maximalHomogeneousIdeal_iff_evenProj_mem, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_isUnit_evenProj (𝒜 := 𝒜)]

end ImplicitGrading

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, the underlying set of
`GradedRing.maximalHomogeneousIdeal 𝒜` equals the set `nonunits A` of non-units of `A`. -/
theorem coe_maximalHomogeneousIdeal_eq_nonunits (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] [GradedRing.IsLocal 𝒜] :
    ((GradedRing.maximalHomogeneousIdeal 𝒜 : HomogeneousIdeal 𝒜) : Set A) = nonunits A := by
  ext x
  exact mem_maximalHomogeneousIdeal_iff_not_isUnit

/-- Canonical `R`-algebra isomorphism between the residue field
`↥(𝒜 0) ⧸ IsLocalRing.maximalIdeal ↥(𝒜 0)` (definitionally `IsLocalRing.ResidueField ↥(𝒜 0)`) and
the quotient `A ⧸ (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal` of a supercommutative local
`R`-superalgebra when `2` is invertible in `R`. -/
@[expose]
noncomputable def quotientMaximalIdealGradeZeroAlgEquiv (𝒜 : ZMod 2 → Submodule R A)
    [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] [IsLocalRing ↥(𝒜 0)] [GradedRing.IsLocal 𝒜] :
    (↥(𝒜 0) ⧸ IsLocalRing.maximalIdeal ↥(𝒜 0)) ≃ₐ[R]
      (A ⧸ (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal) :=
  AlgEquiv.ofBijective
    (_root_.Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal ↥(𝒜 0))
      ((_root_.Ideal.Quotient.mkₐ R (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal).comp
        (SetLike.GradeZero.subalgebra 𝒜).val)
      fun a ha ↦ by
        change _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a : A) = 0
        rw [_root_.Ideal.Quotient.eq_zero_iff_mem, ← mem_idealEvenPart_iff (𝒜 := 𝒜),
          idealEvenPart_maximalHomogeneousIdeal 𝒜]
        exact ha)
    ⟨by
      intro q₁ q₂ hq
      obtain ⟨a₁, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q₁
      obtain ⟨a₂, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q₂
      change _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a₁ : A) =
        _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a₂ : A) at hq
      rw [_root_.Ideal.Quotient.eq] at hq ⊢
      rwa [← idealEvenPart_maximalHomogeneousIdeal 𝒜, mem_idealEvenPart_iff],
     fun q ↦ by
      obtain ⟨x, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
      refine ⟨_root_.Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥(𝒜 0)) (evenProj 𝒜 x), ?_⟩
      change _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal
          (evenProj 𝒜 x : A) =
        _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal x
      symm
      rw [_root_.Ideal.Quotient.eq, coe_evenProj_apply]
      exact bodyIdeal_le_of_isMaximalHomogeneous
        (GradedRing.isMaximalHomogeneous_toIdeal_maximalHomogeneousIdeal (𝒜 := 𝒜))
        (sub_proj_zero_mem_bodyIdeal 𝒜 x)⟩

/-- Definitional unfolding of `quotientMaximalIdealGradeZeroAlgEquiv`. -/
theorem quotientMaximalIdealGradeZeroAlgEquiv_def (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] [IsLocalRing ↥(𝒜 0)] [GradedRing.IsLocal 𝒜] :
    quotientMaximalIdealGradeZeroAlgEquiv 𝒜 =
      AlgEquiv.ofBijective
        (_root_.Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal ↥(𝒜 0))
          ((_root_.Ideal.Quotient.mkₐ R (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal).comp
            (SetLike.GradeZero.subalgebra 𝒜).val)
          fun a ha ↦ by
            change
              _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a : A) = 0
            rw [_root_.Ideal.Quotient.eq_zero_iff_mem, ← mem_idealEvenPart_iff (𝒜 := 𝒜),
              idealEvenPart_maximalHomogeneousIdeal 𝒜]
            exact ha)
        ⟨by
          intro q₁ q₂ hq
          obtain ⟨a₁, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q₁
          obtain ⟨a₂, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q₂
          change
            _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a₁ : A) =
              _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a₂ : A)
            at hq
          rw [_root_.Ideal.Quotient.eq] at hq ⊢
          rwa [← idealEvenPart_maximalHomogeneousIdeal 𝒜, mem_idealEvenPart_iff],
         fun q ↦ by
          obtain ⟨x, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
          refine ⟨_root_.Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥(𝒜 0)) (evenProj 𝒜 x), ?_⟩
          change _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal
              (evenProj 𝒜 x : A) =
            _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal x
          symm
          rw [_root_.Ideal.Quotient.eq, coe_evenProj_apply]
          exact bodyIdeal_le_of_isMaximalHomogeneous
            (GradedRing.isMaximalHomogeneous_toIdeal_maximalHomogeneousIdeal (𝒜 := 𝒜))
            (sub_proj_zero_mem_bodyIdeal 𝒜 x)⟩ := rfl

section ResidueFieldSimp
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
variable [IsLocalRing ↥(𝒜 0)] [GradedRing.IsLocal 𝒜]

/-- `quotientMaximalIdealGradeZeroAlgEquiv 𝒜` sends the residue class of `a : ↥(𝒜 0)` to the
quotient class of `(a : A)`. -/
@[simp, grind =]
theorem quotientMaximalIdealGradeZeroAlgEquiv_mk (a : ↥(𝒜 0)) :
    quotientMaximalIdealGradeZeroAlgEquiv 𝒜
        (_root_.Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥(𝒜 0)) a) =
      _root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal (a : A) := rfl

/-- The inverse of `quotientMaximalIdealGradeZeroAlgEquiv 𝒜` sends the quotient class of `x : A` to
the residue class of `evenProj 𝒜 x`. -/
@[simp, grind =]
theorem quotientMaximalIdealGradeZeroAlgEquiv_symm_mk (x : A) :
    (quotientMaximalIdealGradeZeroAlgEquiv 𝒜).symm
        (_root_.Ideal.Quotient.mk (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal x) =
      _root_.Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥(𝒜 0)) (evenProj 𝒜 x) := by
  apply (quotientMaximalIdealGradeZeroAlgEquiv 𝒜).injective
  rw [AlgEquiv.apply_symm_apply, quotientMaximalIdealGradeZeroAlgEquiv_mk, coe_evenProj_apply,
    _root_.Ideal.Quotient.eq]
  exact bodyIdeal_le_of_isMaximalHomogeneous
    (GradedRing.isMaximalHomogeneous_toIdeal_maximalHomogeneousIdeal (𝒜 := 𝒜))
    (sub_proj_zero_mem_bodyIdeal 𝒜 x)

end ResidueFieldSimp

/-- In a supercommutative local `R`-superalgebra with `2` invertible in `R`, the quotient
`A ⧸ (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal` modulo the unique maximal homogeneous ideal is
a commutative field (`IsField`), isomorphic to `IsLocalRing.ResidueField ↥(𝒜 0)`. -/
theorem isField_quotient_maximalHomogeneousIdeal (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] [GradedRing.IsLocal 𝒜] :
    IsField (A ⧸ (GradedRing.maximalHomogeneousIdeal 𝒜).toIdeal) := by
  have := isLocalRing_gradeZero_of_isLocal 𝒜
  exact MulEquiv.isField (Field.toIsField (IsLocalRing.ResidueField ↥(𝒜 0)))
    (quotientMaximalIdealGradeZeroAlgEquiv 𝒜).symm.toRingEquiv.toMulEquiv

end MaximalIdealAndResidueField

section LocalMorphismCriterion
variable {R A B : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Ring B]
variable [Algebra R A] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ]
variable [GradedRing.IsLocal 𝒜] [GradedRing.IsLocal ℬ]

/-- A graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` between supercommutative local
`R`-superalgebras (with `2` invertible in `R`) is a local ring homomorphism if and only if every
element of `GradedRing.maximalHomogeneousIdeal 𝒜` maps into `GradedRing.maximalHomogeneousIdeal ℬ`.
-/
theorem isLocalHom_iff_forall_mem_maximalHomogeneousIdeal (φ : 𝒜 →ₐᵍ[R] ℬ) :
    IsLocalHom φ.toAlgHom.toRingHom ↔
      ∀ x ∈ GradedRing.maximalHomogeneousIdeal 𝒜, φ x ∈ GradedRing.maximalHomogeneousIdeal ℬ := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  · rw [mem_maximalHomogeneousIdeal_iff_not_isUnit] at hx ⊢
    exact fun hunit ↦ hx (h.map_nonunit x hunit)
  · by_contra hnot
    have hmem : φ x ∈ GradedRing.maximalHomogeneousIdeal ℬ :=
      h x (mem_maximalHomogeneousIdeal_iff_not_isUnit.mpr hnot)
    exact mem_maximalHomogeneousIdeal_iff_not_isUnit.mp hmem hx

/-- A graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` between supercommutative local
`R`-superalgebras (with `2` invertible in `R`) is a local ring homomorphism if and only if
`(GradedRing.maximalHomogeneousIdeal 𝒜).map φ.toGradedRingHom` is contained in
`GradedRing.maximalHomogeneousIdeal ℬ`. -/
theorem isLocalHom_iff_map_maximalHomogeneousIdeal_le (φ : 𝒜 →ₐᵍ[R] ℬ) :
    IsLocalHom φ.toAlgHom.toRingHom ↔
      (GradedRing.maximalHomogeneousIdeal 𝒜).map φ.toGradedRingHom ≤
        GradedRing.maximalHomogeneousIdeal ℬ := by
  rw [_root_.HomogeneousIdeal.map_le_iff_le_comap,
    isLocalHom_iff_forall_mem_maximalHomogeneousIdeal]
  rfl

end LocalMorphismCriterion

/-! ### Exterior superalgebras over commutative local rings -/

section ExteriorLocalSuperalgebra

/-- Over any commutative local ring `R` with `2` invertible and any `R`-module `M`, the exterior
superalgebra `ExteriorAlgebra R M` is a local `R`-superalgebra (`PaperLib.GradedRing.IsLocal`). -/
theorem isLocal_exteriorAlgebra (R M : Type*) [CommRing R] [IsLocalRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] :
    GradedRing.IsLocal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) :=
  (isLocal_iff_isLocalRing_bodyQuotient
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))).mpr
    (exteriorBodyQuotientAlgEquiv R M).symm.toRingEquiv.isLocalRing

/-- Over any commutative local ring `R` with `2` invertible and any `R`-module `M`, the unique
maximal homogeneous ideal of `ExteriorAlgebra R M` is the preimage of `IsLocalRing.maximalIdeal R`
along `exteriorAugmentation R M`. -/
theorem toIdeal_maximalHomogeneousIdeal_exteriorAlgebra (R M : Type*) [CommRing R] [IsLocalRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] :
    let _ := isLocal_exteriorAlgebra R M
    (GradedRing.maximalHomogeneousIdeal
        (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))).toIdeal =
      (IsLocalRing.maximalIdeal R).comap (exteriorAugmentation R M).toRingHom := by
  let _ := isLocal_exteriorAlgebra R M
  have hbody : bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) ≤
      (IsLocalRing.maximalIdeal R).comap (exteriorAugmentation R M).toRingHom := by
    rw [bodyIdeal_exteriorAlgebra_eq_ker]
    exact fun x hx ↦ _root_.Ideal.mem_comap.mpr (hx.symm ▸ (IsLocalRing.maximalIdeal R).zero_mem)
  have hhom :
      ((IsLocalRing.maximalIdeal R).comap (exteriorAugmentation R M).toRingHom).IsHomogeneous
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) :=
    isHomogeneous_of_bodyIdeal_le hbody
  have hmax : ((IsLocalRing.maximalIdeal R).comap (exteriorAugmentation R M).toRingHom).IsMaximal :=
    _root_.Ideal.comap_isMaximal_of_surjective (exteriorAugmentation R M).toRingHom
      (exteriorAugmentation_surjective R M)
  exact (GradedRing.eq_toIdeal_maximalHomogeneousIdeal
    (Ideal.IsMaximal.isMaximalHomogeneous hhom)).symm

/-- Over any commutative local ring `R` with `2` invertible, the rank-two Grassmann superalgebra
`ExteriorAlgebra R (R × R)` is a local `R`-superalgebra whose soul ideal `evenOddIdeal` is
nontrivial (`≠ ⊥`). -/
theorem exists_local_exteriorAlgebra_evenOddIdeal_ne_bot (R : Type*) [CommRing R] [IsLocalRing R]
    [Invertible (2 : R)] :
    GradedRing.IsLocal (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))) ∧
      evenOddIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))) ≠ ⊥ :=
  ⟨isLocal_exteriorAlgebra R (R × R), evenOddIdeal_exteriorAlgebra_prod_ne_bot R⟩

end ExteriorLocalSuperalgebra

end Superalgebra

end PaperLib
