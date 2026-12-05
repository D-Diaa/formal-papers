module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import PaperLib.Algebra.Superalgebra.HomogeneousIdeal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Homogeneous Ideal Functoriality and Degree-Zero Algebra Retractions

This module establishes lattice functoriality of homogeneous ideals along bundled graded semiring
equivalences (`GradedRingEquiv`), degree-zero `R`-algebra retractions and irrelevant quotients over
canonically ordered commutative grading monoids, and `[Nontrivial]` graded and ungraded automorphism
witnesses on `ℚ[X]` (reusing `Polynomial.monomialSubmodule` from
`PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare`):

1. **Homogeneous ideal lattice functoriality**: `HomogeneousIdeal.orderIsoOfGradedRingEquiv`
   identifying `HomogeneousIdeal 𝒜 ≃o HomogeneousIdeal ℬ`, preserving `⊥`, `⊤`, binary and
   indexed/set suprema and infima, prime ideals, `PaperLib.HomogeneousIdeal.IsMaximal`, ideal
   products, and radicals.
2. **Degree-zero `R`-algebra retractions and irrelevant quotients**:
   `GradedAlgebra.projZeroEndAlgHom`, `GradedAlgebra.projZeroAlgHom`, two-sidedness
   `HomogeneousIdeal.instIsTwoSidedToIdealIrrelevant`, and
   `GradedAlgebra.quotientIrrelevantAlgEquiv`
   identifying `(A ⧸ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) ≃ₐ[R] ↥(𝒜 0)`.
3. **Explicit `[Nontrivial]` witnesses on `ℚ[X]`**: the non-identity graded reflection automorphism
   `Polynomial.reflectionGradedAlgEquiv` (`X ↦ -X`) and the non-graded translation automorphism
   `Polynomial.translationAlgEquiv` (`X ↦ X + 1`) on `Polynomial.monomialSubmodule ℚ`.

## Main declarations

- `HomogeneousIdeal.orderIsoOfGradedRingEquiv`,
  `HomogeneousIdeal.isPrime_orderIsoOfGradedRingEquiv_iff`,
  `HomogeneousIdeal.isMaximal_orderIsoOfGradedRingEquiv_iff`,
  `HomogeneousIdeal.orderIsoOfGradedRingEquiv_mul`,
  `HomogeneousIdeal.orderIsoOfGradedRingEquiv_radical`: homogeneous ideal lattice isomorphism and
  preservation of prime, maximal homogeneous, product, and radical ideals.
- `HomogeneousIdeal.instIsTwoSidedToIdealIrrelevant`, `GradedAlgebra.projZeroEndAlgHom`,
  `GradedAlgebra.projZeroAlgHom`, `GradedAlgebra.quotientIrrelevantAlgEquiv`: degree-zero
  `R`-algebra retractions and irrelevant quotient isomorphism.
- `Polynomial.reflectionAlgEquiv`, `Polynomial.reflectionGradedAlgEquiv`,
  `Polynomial.reflectionGradedAlgEquiv_rat_ne_refl`, `Polynomial.translationAlgEquiv`,
  `Polynomial.translationAlgEquiv_X_notMem_monomialSubmodule_one`,
  `Polynomial.exists_nontrivial_gradedAlgEquiv_and_nonGraded_algEquiv_rat`: non-vacuity and
  non-tautology witnesses on `ℚ[X]`.
-/

@[expose] public section

open scoped GradedAlgebra

/-! ### Lattice functoriality of homogeneous ideals along `GradedRingEquiv` -/

namespace HomogeneousIdeal

section Semiring
variable {ι A B C σ τ ψ : Type*} [Semiring A] [Semiring B] [Semiring C]
  [SetLike σ A] [SetLike τ B] [SetLike ψ C]
  [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [AddSubmonoidClass ψ C]
  [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} {𝒞 : ι → ψ}
  [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- Along a graded semiring equivalence `e : 𝒜 ≃+*ᵍ ℬ`, ideal extension `I.map e.toGradedRingHom`
coincides with preimage `I.comap e.symmToGradedRingHom`. -/
theorem map_eq_comap_symm (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) :
    I.map e.toGradedRingHom = I.comap e.symmToGradedRingHom := by
  apply le_antisymm
  · rw [map_le_iff_le_comap, comap_comap, e.symm_comp_toGradedRingHom, comap_id]
  · have hle : (I.comap e.symmToGradedRingHom).map e.symmToGradedRingHom ≤ I :=
      (map_le_iff_le_comap e.symmToGradedRingHom).mpr le_rfl
    have hmap := map_mono e.toGradedRingHom hle
    rwa [map_map, e.toGradedRingHom_comp_symm, map_id] at hmap

/-- Contracting the extension of a homogeneous ideal along a graded semiring equivalence recovers
the ideal. -/
@[simp, grind =] theorem comap_map_of_equiv (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) :
    (I.map e.toGradedRingHom).comap e.toGradedRingHom = I := by
  rw [map_eq_comap_symm, comap_comap, e.symm_comp_toGradedRingHom, comap_id]

/-- Extending the contraction of a homogeneous ideal along a graded semiring equivalence recovers
the ideal. -/
@[simp, grind =] theorem map_comap_of_equiv (e : 𝒜 ≃+*ᵍ ℬ) (J : HomogeneousIdeal ℬ) :
    (J.comap e.toGradedRingHom).map e.toGradedRingHom = J := by
  rw [map_eq_comap_symm, comap_comap, e.toGradedRingHom_comp_symm, comap_id]

/-- Along a graded semiring equivalence `e : 𝒜 ≃+*ᵍ ℬ`, ideal extension preserves and reflects
inclusion. -/
theorem map_le_map_iff_of_equiv (e : 𝒜 ≃+*ᵍ ℬ) {I₁ I₂ : HomogeneousIdeal 𝒜} :
    I₁.map e.toGradedRingHom ≤ I₂.map e.toGradedRingHom ↔ I₁ ≤ I₂ :=
  ⟨fun h ↦ by
    have h' := comap_mono e.toGradedRingHom h
    rwa [comap_map_of_equiv, comap_map_of_equiv] at h',
   fun h ↦ map_mono e.toGradedRingHom h⟩

/-- Canonical order isomorphism `HomogeneousIdeal 𝒜 ≃o HomogeneousIdeal ℬ` induced by a graded
semiring equivalence `e : 𝒜 ≃+*ᵍ ℬ`, sending `I ↦ I.map e.toGradedRingHom` with inverse
`J ↦ J.comap e.toGradedRingHom`. -/
def orderIsoOfGradedRingEquiv (e : 𝒜 ≃+*ᵍ ℬ) :
    HomogeneousIdeal 𝒜 ≃o HomogeneousIdeal ℬ where
  toFun I := I.map e.toGradedRingHom
  invFun J := J.comap e.toGradedRingHom
  left_inv := comap_map_of_equiv e
  right_inv := map_comap_of_equiv e
  map_rel_iff' := map_le_map_iff_of_equiv e

/-- Unfolding lemma for `HomogeneousIdeal.orderIsoOfGradedRingEquiv`. -/
theorem orderIsoOfGradedRingEquiv_def (e : 𝒜 ≃+*ᵍ ℬ) :
    orderIsoOfGradedRingEquiv e =
      { toFun := fun I ↦ I.map e.toGradedRingHom
        invFun := fun J ↦ J.comap e.toGradedRingHom
        left_inv := comap_map_of_equiv e
        right_inv := map_comap_of_equiv e
        map_rel_iff' := map_le_map_iff_of_equiv e } := rfl

/-- Applying `orderIsoOfGradedRingEquiv e` to `I` returns `I.map e.toGradedRingHom`. -/
@[simp, grind =] theorem orderIsoOfGradedRingEquiv_apply (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e I = I.map e.toGradedRingHom := rfl

/-- Applying `(orderIsoOfGradedRingEquiv e).symm` to `J` returns `J.comap e.toGradedRingHom`. -/
@[simp, grind =] theorem orderIsoOfGradedRingEquiv_symm_apply
    (e : 𝒜 ≃+*ᵍ ℬ) (J : HomogeneousIdeal ℬ) :
    (orderIsoOfGradedRingEquiv e).symm J = J.comap e.toGradedRingHom := rfl

/-- The inverse of `orderIsoOfGradedRingEquiv e` is `orderIsoOfGradedRingEquiv e.symm`. -/
@[simp] theorem orderIsoOfGradedRingEquiv_symm (e : 𝒜 ≃+*ᵍ ℬ) :
    (orderIsoOfGradedRingEquiv e).symm = orderIsoOfGradedRingEquiv (GradedRingEquiv.symm e) :=
  OrderIso.ext <| funext fun J ↦ (map_eq_comap_symm (GradedRingEquiv.symm e) J).symm

/-- The identity equivalence induces the identity `OrderIso` on `HomogeneousIdeal 𝒜`. -/
@[simp] theorem orderIsoOfGradedRingEquiv_refl :
    orderIsoOfGradedRingEquiv (GradedRingEquiv.refl 𝒜) = OrderIso.refl (HomogeneousIdeal 𝒜) :=
  OrderIso.ext <| funext fun I ↦ map_id (I := I)

/-- `orderIsoOfGradedRingEquiv` preserves composition of graded semiring equivalences. -/
@[simp] theorem orderIsoOfGradedRingEquiv_trans (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    orderIsoOfGradedRingEquiv (GradedRingEquiv.trans e₁ e₂) =
      (orderIsoOfGradedRingEquiv e₁).trans (orderIsoOfGradedRingEquiv e₂) :=
  OrderIso.ext <| funext fun I ↦ map_comp e₁.toGradedRingHom e₂.toGradedRingHom (I := I)

/-- Membership in `I.map e.toGradedRingHom` is equivalent to preimage membership under `e.symm`. -/
@[simp, grind =]
theorem mem_map_toGradedRingHom_iff (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) (y : B) :
    y ∈ I.map e.toGradedRingHom ↔ GradedRingEquiv.symm e y ∈ I := by
  rw [map_eq_comap_symm]
  rfl

/-- Membership in `orderIsoOfGradedRingEquiv e I` is equivalent to `e.symm y ∈ I`. -/
@[grind =]
theorem mem_orderIsoOfGradedRingEquiv_iff (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) (y : B) :
    y ∈ orderIsoOfGradedRingEquiv e I ↔ GradedRingEquiv.symm e y ∈ I :=
  mem_map_toGradedRingHom_iff e I y

/-- `orderIsoOfGradedRingEquiv e` preserves `⊥`. -/
theorem orderIsoOfGradedRingEquiv_bot (e : 𝒜 ≃+*ᵍ ℬ) :
    orderIsoOfGradedRingEquiv e ⊥ = ⊥ := (orderIsoOfGradedRingEquiv e).map_bot

/-- `orderIsoOfGradedRingEquiv e` preserves `⊤`. -/
theorem orderIsoOfGradedRingEquiv_top (e : 𝒜 ≃+*ᵍ ℬ) :
    orderIsoOfGradedRingEquiv e ⊤ = ⊤ := (orderIsoOfGradedRingEquiv e).map_top

/-- `orderIsoOfGradedRingEquiv e` preserves binary suprema `⊔`. -/
theorem orderIsoOfGradedRingEquiv_sup (e : 𝒜 ≃+*ᵍ ℬ) (I J : HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e (I ⊔ J) =
      orderIsoOfGradedRingEquiv e I ⊔ orderIsoOfGradedRingEquiv e J :=
  (orderIsoOfGradedRingEquiv e).map_sup I J

/-- `orderIsoOfGradedRingEquiv e` preserves binary infima `⊓`. -/
theorem orderIsoOfGradedRingEquiv_inf (e : 𝒜 ≃+*ᵍ ℬ) (I J : HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e (I ⊓ J) =
      orderIsoOfGradedRingEquiv e I ⊓ orderIsoOfGradedRingEquiv e J :=
  (orderIsoOfGradedRingEquiv e).map_inf I J

/-- `orderIsoOfGradedRingEquiv e` preserves arbitrary set suprema. -/
theorem orderIsoOfGradedRingEquiv_sSup (e : 𝒜 ≃+*ᵍ ℬ) (𝒮 : Set (HomogeneousIdeal 𝒜)) :
    orderIsoOfGradedRingEquiv e (sSup 𝒮) = ⨆ I ∈ 𝒮, orderIsoOfGradedRingEquiv e I :=
  (orderIsoOfGradedRingEquiv e).map_sSup 𝒮

/-- `orderIsoOfGradedRingEquiv e` preserves arbitrary set infima. -/
theorem orderIsoOfGradedRingEquiv_sInf (e : 𝒜 ≃+*ᵍ ℬ) (𝒮 : Set (HomogeneousIdeal 𝒜)) :
    orderIsoOfGradedRingEquiv e (sInf 𝒮) = ⨅ I ∈ 𝒮, orderIsoOfGradedRingEquiv e I :=
  (orderIsoOfGradedRingEquiv e).map_sInf 𝒮

/-- `orderIsoOfGradedRingEquiv e` preserves indexed suprema. -/
theorem orderIsoOfGradedRingEquiv_iSup {κ : Sort*} (e : 𝒜 ≃+*ᵍ ℬ) (f : κ → HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e (⨆ k, f k) = ⨆ k, orderIsoOfGradedRingEquiv e (f k) :=
  (orderIsoOfGradedRingEquiv e).map_iSup f

/-- `orderIsoOfGradedRingEquiv e` preserves indexed infima. -/
theorem orderIsoOfGradedRingEquiv_iInf {κ : Sort*} (e : 𝒜 ≃+*ᵍ ℬ) (f : κ → HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e (⨅ k, f k) = ⨅ k, orderIsoOfGradedRingEquiv e (f k) :=
  (orderIsoOfGradedRingEquiv e).map_iInf f

/-- `orderIsoOfGradedRingEquiv e` preserves and reflects prime homogeneous ideals. -/
@[grind =]
theorem isPrime_orderIsoOfGradedRingEquiv_iff (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) :
    (orderIsoOfGradedRingEquiv e I).toIdeal.IsPrime ↔ I.toIdeal.IsPrime := by
  rw [orderIsoOfGradedRingEquiv_apply, map_eq_comap_symm, toIdeal_comap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap e.symmToGradedRingHom.toRingHom⟩
  have h' : ((I.toIdeal.comap e.symmToGradedRingHom.toRingHom).comap
      e.toGradedRingHom.toRingHom).IsPrime :=
    h.comap e.toGradedRingHom.toRingHom
  have heq :
      (I.toIdeal.comap e.symmToGradedRingHom.toRingHom).comap e.toGradedRingHom.toRingHom =
        I.toIdeal := by
    ext x
    change GradedRingEquiv.symm e (e x) ∈ I.toIdeal ↔ x ∈ I.toIdeal
    rw [GradedRingEquiv.symm_apply_apply]
  exact heq ▸ h'

/-- `orderIsoOfGradedRingEquiv e` preserves and reflects maximal homogeneous ideals
(`PaperLib.HomogeneousIdeal.IsMaximal`). -/
@[grind =]
theorem isMaximal_orderIsoOfGradedRingEquiv_iff (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) :
    PaperLib.HomogeneousIdeal.IsMaximal (orderIsoOfGradedRingEquiv e I) ↔
      PaperLib.HomogeneousIdeal.IsMaximal I := by
  rw [PaperLib.HomogeneousIdeal.isMaximal_def, PaperLib.HomogeneousIdeal.isMaximal_def]
  exact (orderIsoOfGradedRingEquiv e).isCoatom_iff I

end Semiring

section CommSemiring
variable {ι A B σ τ : Type*} [CommSemiring A] [CommSemiring B]
  [SetLike σ A] [SetLike τ B] [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
  [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Over commutative graded semirings, `orderIsoOfGradedRingEquiv e` preserves products of
homogeneous ideals. -/
@[grind =]
theorem orderIsoOfGradedRingEquiv_mul (e : 𝒜 ≃+*ᵍ ℬ) (I J : HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e (I * J) =
      orderIsoOfGradedRingEquiv e I * orderIsoOfGradedRingEquiv e J :=
  ext <| Ideal.map_mul e.toGradedRingHom.toRingHom I.toIdeal J.toIdeal

end CommSemiring

section Radical
variable {ι A B σ τ : Type*} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
  [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Over commutative graded rings indexed by a linearly ordered cancellative commutative monoid,
`orderIsoOfGradedRingEquiv e` commutes with `HomogeneousIdeal.radical`. -/
@[grind =]
theorem orderIsoOfGradedRingEquiv_radical (e : 𝒜 ≃+*ᵍ ℬ) (I : HomogeneousIdeal 𝒜) :
    orderIsoOfGradedRingEquiv e I.radical = (orderIsoOfGradedRingEquiv e I).radical := by
  ext y
  rw [orderIsoOfGradedRingEquiv_apply, map_eq_comap_symm, toIdeal_comap, coe_radical,
    coe_radical, orderIsoOfGradedRingEquiv_apply, map_eq_comap_symm, toIdeal_comap,
    Ideal.comap_radical]

end Radical

/-! ### Two-sidedness of the irrelevant ideal -/

section IrrelevantTwoSided
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι]
  [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- Over any canonically ordered commutative grading monoid,
`(HomogeneousIdeal.irrelevant 𝒜).toIdeal` is a two-sided ideal because it is the kernel of
`GradedRing.projZeroRingHom 𝒜`. -/
instance instIsTwoSidedToIdealIrrelevant : (irrelevant 𝒜).toIdeal.IsTwoSided :=
  inferInstanceAs (RingHom.ker (GradedRing.projZeroRingHom 𝒜)).IsTwoSided

end IrrelevantTwoSided

end HomogeneousIdeal

/-! ### Degree-zero `R`-algebra retractions and irrelevant quotient isomorphism -/

namespace GradedAlgebra

section CanonicalOrderSemiring
variable {ι R A : Type*} [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι] [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- The degree-zero `R`-algebra endomorphism `π₀^end : A →ₐ[R] A` sending `x ↦ proj 𝒜 0 x` over a
canonically ordered commutative grading monoid. -/
def projZeroEndAlgHom : A →ₐ[R] A where
  __ := GradedRing.projZeroRingHom 𝒜
  commutes' r := DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r)

/-- Unfolding lemma for `GradedAlgebra.projZeroEndAlgHom`. -/
theorem projZeroEndAlgHom_def :
    projZeroEndAlgHom 𝒜 =
      { GradedRing.projZeroRingHom 𝒜 with
        commutes' := fun r ↦
          DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) } := rfl

/-- Applying `projZeroEndAlgHom 𝒜` returns the degree-`0` direct-sum component in `A`. -/
@[simp, grind =] theorem projZeroEndAlgHom_apply (x : A) :
    projZeroEndAlgHom 𝒜 x = DirectSum.decompose 𝒜 x 0 := rfl

/-- The underlying `RingHom` of `projZeroEndAlgHom 𝒜` is `GradedRing.projZeroRingHom 𝒜`. -/
@[simp] theorem toRingHom_projZeroEndAlgHom :
    (projZeroEndAlgHom 𝒜 : A →+* A) = GradedRing.projZeroRingHom 𝒜 := rfl

/-- The degree-zero `R`-algebra retraction `π₀ : A →ₐ[R] ↥(𝒜 0)` sending each `x : A` to its
degree-`0` component in `↥(𝒜 0)`. -/
def projZeroAlgHom : A →ₐ[R] ↥(𝒜 0) where
  __ := GradedRing.projZeroRingHom' 𝒜
  commutes' r := Subtype.ext <|
    DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r)

/-- Unfolding lemma for `GradedAlgebra.projZeroAlgHom`. -/
theorem projZeroAlgHom_def :
    projZeroAlgHom 𝒜 =
      { GradedRing.projZeroRingHom' 𝒜 with
        commutes' := fun r ↦ Subtype.ext <|
          DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) } := rfl

/-- Applying `projZeroAlgHom 𝒜` returns the degree-`0` direct-sum component in `↥(𝒜 0)`. -/
@[simp, grind =] theorem projZeroAlgHom_apply (x : A) :
    projZeroAlgHom 𝒜 x = DirectSum.decompose 𝒜 x 0 := rfl

/-- Coercing `projZeroAlgHom 𝒜 x` to `A` gives `projZeroEndAlgHom 𝒜 x`. -/
@[simp, grind =] theorem coe_projZeroAlgHom_apply (x : A) :
    (projZeroAlgHom 𝒜 x : A) = projZeroEndAlgHom 𝒜 x := rfl

/-- The underlying `RingHom` of `projZeroAlgHom 𝒜` is `GradedRing.projZeroRingHom' 𝒜`. -/
@[simp] theorem toRingHom_projZeroAlgHom :
    (projZeroAlgHom 𝒜 : A →+* ↥(𝒜 0)) = GradedRing.projZeroRingHom' 𝒜 := rfl

/-- Evaluating `projZeroAlgHom 𝒜` on an element of `↥(𝒜 0)` recovers that element. -/
@[grind =] theorem projZeroAlgHom_apply_coe (a : ↥(𝒜 0)) :
    projZeroAlgHom 𝒜 (a : A) = a := GradedRing.projZeroRingHom'_apply_coe 𝒜 a

/-- `projZeroAlgHom 𝒜` is a retraction of `(SetLike.GradeZero.subalgebra 𝒜).val`. -/
@[simp] theorem projZeroAlgHom_comp_val :
    (projZeroAlgHom 𝒜).comp (SetLike.GradeZero.subalgebra 𝒜).val = AlgHom.id R ↥(𝒜 0) :=
  AlgHom.ext (projZeroAlgHom_apply_coe 𝒜)

/-- Factoring `projZeroEndAlgHom 𝒜` through `projZeroAlgHom 𝒜` and the inclusion of `↥(𝒜 0)`. -/
theorem val_comp_projZeroAlgHom :
    (SetLike.GradeZero.subalgebra 𝒜).val.comp (projZeroAlgHom 𝒜) = projZeroEndAlgHom 𝒜 :=
  AlgHom.ext fun _ ↦ rfl

/-- The degree-zero `R`-algebra retraction `projZeroAlgHom 𝒜` is surjective. -/
theorem projZeroAlgHom_surjective : Function.Surjective (projZeroAlgHom 𝒜) :=
  GradedRing.projZeroRingHom'_surjective 𝒜

/-- Idempotence `π₀^end (π₀^end x) = π₀^end x` on elements. -/
@[grind =] theorem projZeroEndAlgHom_idem (x : A) :
    projZeroEndAlgHom 𝒜 (projZeroEndAlgHom 𝒜 x) = projZeroEndAlgHom 𝒜 x :=
  DirectSum.decompose_of_mem_same 𝒜 (SetLike.coe_mem (DirectSum.decompose 𝒜 x 0))

/-- Idempotence `π₀^end ∘ π₀^end = π₀^end` as `R`-algebra endomorphisms. -/
@[simp] theorem projZeroEndAlgHom_comp_self :
    (projZeroEndAlgHom 𝒜).comp (projZeroEndAlgHom 𝒜) = projZeroEndAlgHom 𝒜 :=
  AlgHom.ext (projZeroEndAlgHom_idem 𝒜)

/-- The ring-homomorphism kernel of `projZeroEndAlgHom 𝒜` equals `(irrelevant 𝒜).toIdeal`. -/
@[simp] theorem ker_projZeroEndAlgHom_eq_irrelevant :
    RingHom.ker (projZeroEndAlgHom 𝒜) = (HomogeneousIdeal.irrelevant 𝒜).toIdeal := rfl

/-- The ring-homomorphism kernel of `projZeroAlgHom 𝒜` equals `(irrelevant 𝒜).toIdeal`. -/
@[simp] theorem ker_projZeroAlgHom_eq_irrelevant :
    RingHom.ker (projZeroAlgHom 𝒜) = (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  ext x
  rw [RingHom.mem_ker, HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff,
    GradedRing.proj_apply, projZeroAlgHom_apply, Submodule.coe_eq_zero]

end CanonicalOrderSemiring

section CanonicalOrderRing
variable {ι R A : Type*} [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι] [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- Canonical `R`-algebra isomorphism `(A ⧸ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) ≃ₐ[R] ↥(𝒜 0)`
induced by `projZeroAlgHom 𝒜`, whose inverse sends `a₀ ∈ ↥(𝒜 0)` to its residue class modulo the
two-sided irrelevant ideal. -/
def quotientIrrelevantAlgEquiv :
    (A ⧸ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) ≃ₐ[R] ↥(𝒜 0) :=
  (Ideal.quotientEquivAlgOfEq R (ker_projZeroAlgHom_eq_irrelevant 𝒜).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := projZeroAlgHom 𝒜)
      (g := Subtype.val) (projZeroAlgHom_apply_coe 𝒜))

/-- Unfolding lemma for `GradedAlgebra.quotientIrrelevantAlgEquiv`. -/
theorem quotientIrrelevantAlgEquiv_def :
    quotientIrrelevantAlgEquiv 𝒜 =
      (Ideal.quotientEquivAlgOfEq R (ker_projZeroAlgHom_eq_irrelevant 𝒜).symm).trans
        (Ideal.quotientKerAlgEquivOfRightInverse (f := projZeroAlgHom 𝒜)
          (g := Subtype.val) (projZeroAlgHom_apply_coe 𝒜)) := rfl

/-- Evaluation of `quotientIrrelevantAlgEquiv 𝒜` on `Ideal.Quotient.mk (irrelevant 𝒜).toIdeal x`. -/
@[grind =] theorem quotientIrrelevantAlgEquiv_mk (x : A) :
    quotientIrrelevantAlgEquiv 𝒜 (Ideal.Quotient.mk (HomogeneousIdeal.irrelevant 𝒜).toIdeal x) =
      projZeroAlgHom 𝒜 x := rfl

/-- Evaluation of `quotientIrrelevantAlgEquiv 𝒜` on `Ideal.Quotient.mkₐ`. -/
@[grind =] theorem quotientIrrelevantAlgEquiv_mkₐ (x : A) :
    quotientIrrelevantAlgEquiv 𝒜
        (Ideal.Quotient.mkₐ R (HomogeneousIdeal.irrelevant 𝒜).toIdeal x) =
      projZeroAlgHom 𝒜 x := rfl

/-- Evaluation of `(quotientIrrelevantAlgEquiv 𝒜).symm` on an element `a : ↥(𝒜 0)`. -/
@[grind =] theorem quotientIrrelevantAlgEquiv_symm_apply (a : ↥(𝒜 0)) :
    (quotientIrrelevantAlgEquiv 𝒜).symm a =
      Ideal.Quotient.mk (HomogeneousIdeal.irrelevant 𝒜).toIdeal (a : A) := rfl

end CanonicalOrderRing

end GradedAlgebra

/-! ### Explicit `[Nontrivial]` graded and non-graded automorphism witnesses on `R[X]` and `ℚ[X]` -/

namespace Polynomial

section AutomorphismWitnesses
variable (R : Type*) [CommRing R]

/-- The reflection `R`-algebra automorphism `X ↦ -X` of `R[X]`. -/
noncomputable def reflectionAlgEquiv : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (aeval (-X)) (aeval (-X)) (by ext; simp) (by ext; simp)

/-- Unfolding lemma for `Polynomial.reflectionAlgEquiv`. -/
theorem reflectionAlgEquiv_def :
    reflectionAlgEquiv R =
      AlgEquiv.ofAlgHom (aeval (-X)) (aeval (-X)) (by ext; simp) (by ext; simp) := rfl

/-- Applying `reflectionAlgEquiv R` evaluates a polynomial at `-X`. -/
@[simp, grind =] theorem reflectionAlgEquiv_apply (p : R[X]) :
    reflectionAlgEquiv R p = aeval (-X : R[X]) p := rfl

/-- The reflection automorphism `reflectionAlgEquiv R` is its own inverse. -/
@[simp] theorem reflectionAlgEquiv_symm :
    (reflectionAlgEquiv R).symm = reflectionAlgEquiv R := rfl

/-- `reflectionAlgEquiv R` sends `X` to `-X`. -/
@[grind =] theorem reflectionAlgEquiv_X :
    reflectionAlgEquiv R X = -X := aeval_X (-X : R[X])

/-- Reflection `X ↦ -X` maps `monomialSubmodule R n` into itself. -/
theorem reflectionAlgEquiv_map_mem {n : ℕ} {p : R[X]}
    (hp : p ∈ monomialSubmodule R n) :
    reflectionAlgEquiv R p ∈ monomialSubmodule R n := by
  obtain ⟨r, rfl⟩ := hp
  refine ⟨r * (-1 : R) ^ n, ?_⟩
  have hval : aeval (-X : R[X]) (monomial n r) = monomial n (r * (-1 : R) ^ n) := by
    rw [aeval_monomial, algebraMap_eq, neg_eq_neg_one_mul, mul_pow, ← mul_assoc,
      show (-1 : R[X]) = C (-1) by simp, ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial]
  exact hval.symm

/-- The reflection `X ↦ -X` bundled as a graded `R`-algebra automorphism of
`monomialSubmodule R`. -/
noncomputable def reflectionGradedAlgEquiv :
    monomialSubmodule R ≃ₐᵍ[R] monomialSubmodule R :=
  { reflectionAlgEquiv R, (reflectionAlgEquiv R).toAlgHom with
    map_mem := fun h ↦ reflectionAlgEquiv_map_mem R h }

/-- Unfolding lemma for `Polynomial.reflectionGradedAlgEquiv`. -/
theorem reflectionGradedAlgEquiv_def :
    reflectionGradedAlgEquiv R =
      { reflectionAlgEquiv R, (reflectionAlgEquiv R).toAlgHom with
        map_mem := fun h ↦ reflectionAlgEquiv_map_mem R h } := rfl

/-- Applying `reflectionGradedAlgEquiv R` evaluates a polynomial at `-X`. -/
@[simp, grind =] theorem reflectionGradedAlgEquiv_apply (p : R[X]) :
    reflectionGradedAlgEquiv R p = aeval (-X : R[X]) p := rfl

/-- `reflectionGradedAlgEquiv R` sends `X` to `-X`. -/
@[grind =] theorem reflectionGradedAlgEquiv_X :
    reflectionGradedAlgEquiv R X = -X := aeval_X (-X : R[X])

/-- The translation `R`-algebra automorphism `X ↦ X + 1` of `R[X]`, with inverse `X ↦ X - 1`. -/
noncomputable def translationAlgEquiv : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (aeval (X + 1)) (aeval (X - 1)) (by ext; simp) (by ext; simp)

/-- Unfolding lemma for `Polynomial.translationAlgEquiv`. -/
theorem translationAlgEquiv_def :
    translationAlgEquiv R =
      AlgEquiv.ofAlgHom (aeval (X + 1)) (aeval (X - 1)) (by ext; simp) (by ext; simp) := rfl

/-- Applying `translationAlgEquiv R` evaluates a polynomial at `X + 1`. -/
@[simp, grind =] theorem translationAlgEquiv_apply (p : R[X]) :
    translationAlgEquiv R p = aeval (X + 1 : R[X]) p := rfl

/-- Applying `(translationAlgEquiv R).symm` evaluates a polynomial at `X - 1`. -/
@[simp, grind =] theorem translationAlgEquiv_symm_apply (p : R[X]) :
    (translationAlgEquiv R).symm p = aeval (X - 1 : R[X]) p := rfl

/-- `translationAlgEquiv R` sends `X` to `X + 1`. -/
@[grind =] theorem translationAlgEquiv_X :
    translationAlgEquiv R X = X + 1 := aeval_X (X + 1 : R[X])

end AutomorphismWitnesses

/-- Over `ℚ`, the reflection `X ↦ -X` is a non-identity graded `ℚ`-algebra automorphism of
`ℚ[X]`. -/
theorem reflectionGradedAlgEquiv_rat_ne_refl :
    reflectionGradedAlgEquiv ℚ ≠ GradedAlgEquiv.refl ℚ (monomialSubmodule ℚ) := by
  intro h
  have hX : reflectionGradedAlgEquiv ℚ X = GradedAlgEquiv.refl ℚ (monomialSubmodule ℚ) X :=
    congr($h X)
  rw [reflectionGradedAlgEquiv_X, GradedAlgEquiv.refl_apply] at hX
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) hX
  norm_num at hcoeff

/-- Over `ℚ`, the translation `ℚ`-algebra automorphism `X ↦ X + 1` of `ℚ[X]` does not map the
degree-`1` generator `X ∈ monomialSubmodule ℚ 1` into `monomialSubmodule ℚ 1`. -/
theorem translationAlgEquiv_X_notMem_monomialSubmodule_one :
    translationAlgEquiv ℚ X ∉ monomialSubmodule ℚ 1 := by
  rintro ⟨r, hr⟩
  have h0 := congr_arg (fun p : ℚ[X] ↦ p.coeff 0) hr
  rw [translationAlgEquiv_X] at h0
  simp [coeff_monomial] at h0

/-- Combined `[Nontrivial]` witness over `ℚ[X]`: there exists a non-identity graded `ℚ`-algebra
automorphism (`X ↦ -X`), and there exists an ungraded `ℚ`-algebra automorphism (`X ↦ X + 1`) that
fails forward homogeneity in degree `1`. -/
theorem exists_nontrivial_gradedAlgEquiv_and_nonGraded_algEquiv_rat :
    (∃ e : monomialSubmodule ℚ ≃ₐᵍ[ℚ] monomialSubmodule ℚ,
      e ≠ GradedAlgEquiv.refl ℚ (monomialSubmodule ℚ)) ∧
    (∃ e : ℚ[X] ≃ₐ[ℚ] ℚ[X],
      ∃ x ∈ monomialSubmodule ℚ 1, e x ∉ monomialSubmodule ℚ 1) :=
  ⟨⟨reflectionGradedAlgEquiv ℚ, reflectionGradedAlgEquiv_rat_ne_refl⟩,
    ⟨translationAlgEquiv ℚ, X, X_mem_monomialSubmodule ℚ,
      translationAlgEquiv_X_notMem_monomialSubmodule_one⟩⟩

end Polynomial
