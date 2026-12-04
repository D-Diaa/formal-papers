module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character

import PaperLib.AlgebraicGeometry.ParahoricFlag.BigCellFlat
import PaperLib.AlgebraicGeometry.ParahoricFlag.BigCellSubgroup

/-!
# Dynamic Open Big Cell for Smooth Affine Group Schemes

For a commutative Hopf algebra `H` over a commutative ring `R` and a cocharacter
`l : H →ₐc[R] LaurentPolynomial R`, this module constructs the dynamic big cell morphism
`U(l⁻¹) × P(l) ⟶ G` (`dynamicBigCellMorphism`) and triangular multiplication morphism
`U(l⁻¹) × U(l) × Z(l) ⟶ G` (`dynamicTriangularMorphism`), establishes their (Lean with standard
axioms) functorial
properties over arbitrary commutative rings, proves the Conrad–Gabber–Prasad dynamic open big cell
theorem (`dynamicBigCell_isOpenImmersion`) for smooth finite-type affine group schemes over a
field, derives standard consequences, and proves base cases under standard Lean axioms (trivial
cocharacters and the
`GL_n` block big cell) and sign-sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.Parahoric.dynamicBigCellAlgHom`,
  `AlgebraicGeometry.Parahoric.dynamicBigCellMorphism`,
  `AlgebraicGeometry.Parahoric.dynamicTriangularAlgHom`,
  `AlgebraicGeometry.Parahoric.dynamicTriangularMorphism`,
  `AlgebraicGeometry.Parahoric.dynamicTriangularMorphism_eq_comp`: coordinate homomorphisms and
  scheme morphisms for `U(l⁻¹) × P(l) ⟶ G` and `U(l⁻¹) × U(l) × Z(l) ⟶ G`.
* `AlgebraicGeometry.Parahoric.dynamicBigCellPoints`,
  `AlgebraicGeometry.Parahoric.unipotent_oppositeCocharacter_inf_parabolic`,
  `AlgebraicGeometry.Parahoric.dynamicBigCellPoints_mul_injective`,
  `AlgebraicGeometry.Parahoric.dynamicBigCellPoints_subset_of_closedSubgroup`: proved in Lean with
  standard axioms, functorial
  properties of dynamic big cell points.
* `AlgebraicGeometry.Parahoric.dynamicBigCell_isOpenImmersion`: Conrad–Gabber–Prasad dynamic open
  big cell theorem.
* `AlgebraicGeometry.Parahoric.dynamicBigCellMorphism_isOpenImmersion`,
  `AlgebraicGeometry.Parahoric.dynamicTriangularMorphism_isOpenImmersion`,
  `AlgebraicGeometry.Parahoric.dynamicBigCellMorphism_opposite_isOpenImmersion`,
  `AlgebraicGeometry.Parahoric.dynamicBigCellMorphism_isOpenEmbedding`,
  `AlgebraicGeometry.Parahoric.dynamicBigCell_closedSubgroup_pullback_iff`,
  `AlgebraicGeometry.Parahoric.dynamicBigCell_closedSubgroup_pullback_laurentSeries`,
  `AlgebraicGeometry.Parahoric.dynamicBigCell_range_dense_of_irreducible`,
  `AlgebraicGeometry.Parahoric.dynamicBigCell_exteriorLineStabilizer_exists`: standard consequences.
* `AlgebraicGeometry.Parahoric.trivialCocharacter`,
  `AlgebraicGeometry.Parahoric.dynamicBigCellMorphism_trivialCocharacter_isOpenImmersion`,
  `AlgebraicGeometry.Parahoric.gl_blockBigCell_ldu_factorization`,
  `AlgebraicGeometry.Parahoric.gl_blockBigCell_isOpenImmersion`,
  `AlgebraicGeometry.Parahoric.sameSign_mul_not_injective_of_exists_ne_one`,
  `AlgebraicGeometry.Parahoric.sameSignDynamicCellMorphism_not_isOpenImmersion_of_exists_ne_one`,
  `AlgebraicGeometry.Parahoric.additiveGroup_mul_not_isOpenImmersion`: proved in Lean with standard
  axioms, base-case
  witnesses and sharpness counterexamples.
-/

public section

open CategoryTheory WithConv TauCeti
open scoped TensorProduct Pointwise

namespace AlgebraicGeometry.Parahoric

universe u v w

/-! ### 1. standard Lean axioms Coordinate Algebra and Scheme Morphisms for Dynamic Big Cells
-/

section StandardAxioms

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The `R`-algebra homomorphism corepresenting multiplication `U(l⁻¹) × P(l) ⟶ G` on the dynamic
big cell attached to a cocharacter `l` of `G = Spec H`. -/
noncomputable def dynamicBigCellAlgHom (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R]
      (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) :=
  (Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
    (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)).comp
    (Bialgebra.comulAlgHom R H)

/-- Explicit tensor-product formula for `dynamicBigCellAlgHom l`. -/
theorem dynamicBigCellAlgHom_def (l : H →ₐc[R] LaurentPolynomial R) :
    dynamicBigCellAlgHom l =
      (Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
        (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)).comp
        (Bialgebra.comulAlgHom R H) := by rfl

/-- Evaluation of `dynamicBigCellAlgHom l` on an element `h : H`. -/
@[simp]
theorem dynamicBigCellAlgHom_apply (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    dynamicBigCellAlgHom l h =
      Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
        (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
        (Coalgebra.comul (R := R) h) := by rfl

/-- The affine scheme morphism `U(l⁻¹) × P(l) ⟶ G` induced by multiplication on the dynamic big
cell attached to a cocharacter `l`. -/
noncomputable def dynamicBigCellMorphism (l : H →ₐc[R] LaurentPolynomial R) :
    Spec (.of ((H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))) ⟶ Spec (.of H) :=
  Spec.map (CommRingCat.ofHom (dynamicBigCellAlgHom l).toRingHom)

/-- Explicit `Spec.map` formula for `dynamicBigCellMorphism l`. -/
theorem dynamicBigCellMorphism_def (l : H →ₐc[R] LaurentPolynomial R) :
    dynamicBigCellMorphism l =
      Spec.map (CommRingCat.ofHom (dynamicBigCellAlgHom l).toRingHom) := by rfl

/-- The `R`-algebra equivalence identifying the coordinate algebra of `U(l⁻¹) × P(l)` with that
of `U(l⁻¹) × U(l) × Z(l)` via the dynamic Levi coordinate equivalence. -/
noncomputable def dynamicTriangularCoordinateAlgEquiv (l : H →ₐc[R] LaurentPolynomial R) :
    ((H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) ≃ₐ[R]
      ((H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
          (H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).toIdeal))) :=
  Algebra.TensorProduct.congr AlgEquiv.refl l.parabolicCoordinateAlgEquiv

/-- Underlying `R`-algebra homomorphism of `dynamicTriangularCoordinateAlgEquiv l`. -/
@[simp]
theorem dynamicTriangularCoordinateAlgEquiv_toAlgHom (l : H →ₐc[R] LaurentPolynomial R) :
    (dynamicTriangularCoordinateAlgEquiv l).toAlgHom =
      Algebra.TensorProduct.map
        (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
        l.parabolicCoordinateAlgEquiv.toAlgHom := by
  ext x <;> simp [dynamicTriangularCoordinateAlgEquiv]

/-- The `R`-algebra homomorphism corepresenting triangular multiplication
`U(l⁻¹) × U(l) × Z(l) ⟶ G`. -/
noncomputable def dynamicTriangularAlgHom (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R]
      (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
          (H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).toIdeal)) :=
  (Algebra.TensorProduct.map
    (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
    l.parabolicCoordinateAlgEquiv.toAlgHom).comp (dynamicBigCellAlgHom l)

/-- Explicit composite formula for `dynamicTriangularAlgHom l`. -/
theorem dynamicTriangularAlgHom_def (l : H →ₐc[R] LaurentPolynomial R) :
    dynamicTriangularAlgHom l =
      (Algebra.TensorProduct.map
        (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
        l.parabolicCoordinateAlgEquiv.toAlgHom).comp (dynamicBigCellAlgHom l) := by rfl

/-- Evaluation of `dynamicTriangularAlgHom l` on an element `h : H`. -/
@[simp]
theorem dynamicTriangularAlgHom_apply (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    dynamicTriangularAlgHom l h =
      Algebra.TensorProduct.map
        (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
        l.parabolicCoordinateAlgEquiv.toAlgHom (dynamicBigCellAlgHom l h) := by rfl

/-- The affine scheme morphism `U(l⁻¹) × U(l) × Z(l) ⟶ G` induced by triangular multiplication. -/
noncomputable def dynamicTriangularMorphism (l : H →ₐc[R] LaurentPolynomial R) :
    Spec (.of ((H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).toIdeal)))) ⟶ Spec (.of H) :=
  Spec.map (CommRingCat.ofHom (dynamicTriangularAlgHom l).toRingHom)

/-- Explicit `Spec.map` formula for `dynamicTriangularMorphism l`. -/
theorem dynamicTriangularMorphism_def (l : H →ₐc[R] LaurentPolynomial R) :
    dynamicTriangularMorphism l =
      Spec.map (CommRingCat.ofHom (dynamicTriangularAlgHom l).toRingHom) := by rfl

/-- The scheme morphism induced by `id ⊗ parabolicCoordinateAlgEquiv` is an isomorphism. -/
theorem isIso_specMap_dynamicTriangularCoordinate (l : H →ₐc[R] LaurentPolynomial R) :
    IsIso (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map
        (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
        l.parabolicCoordinateAlgEquiv.toAlgHom).toRingHom)) := by
  have heq :
      (Algebra.TensorProduct.map
        (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
        l.parabolicCoordinateAlgEquiv.toAlgHom).toRingHom =
      (dynamicTriangularCoordinateAlgEquiv l).toRingEquiv.toRingHom := by
    rw [← dynamicTriangularCoordinateAlgEquiv_toAlgHom]
    rfl
  rw [heq]
  have : IsIso (CommRingCat.ofHom
      (dynamicTriangularCoordinateAlgEquiv l).toRingEquiv.toRingHom) :=
    inferInstanceAs (IsIso (dynamicTriangularCoordinateAlgEquiv l).toRingEquiv.toCommRingCatIso.hom)
  infer_instance

/-- Factorization of `dynamicTriangularMorphism l` through `dynamicBigCellMorphism l` via the
isomorphism `Spec.map (id ⊗ parabolicCoordinateAlgEquiv)`. -/
theorem dynamicTriangularMorphism_eq_comp (l : H →ₐc[R] LaurentPolynomial R) :
    dynamicTriangularMorphism l =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map
          (AlgHom.id R (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
          l.parabolicCoordinateAlgEquiv.toAlgHom).toRingHom) ≫
        dynamicBigCellMorphism l := by
  rw [dynamicTriangularMorphism_def, dynamicBigCellMorphism_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

/-- The set of `A`-valued points in the dynamic big cell `U(l⁻¹)(A) · P(l)(A) ⊆ G(A)`. -/
noncomputable def dynamicBigCellPoints (A : Type w) [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) : Set (WithConv (H →ₐ[R] A)) :=
  (TauCeti.Cocharacter.unipotent A l.oppositeCocharacter : Set (WithConv (H →ₐ[R] A))) *
    (TauCeti.Cocharacter.parabolic A l : Set (WithConv (H →ₐ[R] A)))

/-- Explicit pointwise-product formula for `dynamicBigCellPoints A l`. -/
theorem dynamicBigCellPoints_def (A : Type w) [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    dynamicBigCellPoints A l =
      (TauCeti.Cocharacter.unipotent A l.oppositeCocharacter : Set (WithConv (H →ₐ[R] A))) *
        (TauCeti.Cocharacter.parabolic A l : Set (WithConv (H →ₐ[R] A))) := by rfl

/-- Membership characterization for `dynamicBigCellPoints A l` as products `u * p` with
`u ∈ U(l⁻¹)(A)` and `p ∈ P(l)(A)`. -/
@[grind =]
theorem mem_dynamicBigCellPoints_iff {A : Type w} [CommRing A] [Algebra R A]
    {l : H →ₐc[R] LaurentPolynomial R} {g : WithConv (H →ₐ[R] A)} :
    g ∈ dynamicBigCellPoints A l ↔
      ∃ u ∈ TauCeti.Cocharacter.unipotent A l.oppositeCocharacter,
        ∃ p ∈ TauCeti.Cocharacter.parabolic A l, u * p = g :=
  Set.mem_mul

/-- The identity point lies in the dynamic big cell over every commutative `R`-algebra. -/
theorem one_mem_dynamicBigCellPoints (A : Type w) [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    (1 : WithConv (H →ₐ[R] A)) ∈ dynamicBigCellPoints A l :=
  mem_dynamicBigCellPoints_iff.mpr ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩

/-- **Trivial intersection of opposite unipotent and parabolic subgroups**: over every commutative
`R`-algebra `A`, `U(l⁻¹)(A) ∩ P(l)(A) = 1`. -/
theorem unipotent_oppositeCocharacter_inf_parabolic (A : Type w) [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    TauCeti.Cocharacter.unipotent A l.oppositeCocharacter ⊓
      TauCeti.Cocharacter.parabolic A l = ⊥ := by
  refine le_antisymm (fun g hg ↦ ?_) bot_le
  have hgP : g ∈ TauCeti.Cocharacter.parabolic A l ⊓
      TauCeti.Cocharacter.parabolic A l.oppositeCocharacter :=
    ⟨hg.2, TauCeti.Cocharacter.unipotent_le_parabolic hg.1⟩
  rw [TauCeti.Cocharacter.parabolic_inf_oppositeCocharacter,
    ← TauCeti.Cocharacter.levi_oppositeCocharacter l] at hgP
  exact Subgroup.mem_bot.mpr
    (TauCeti.Cocharacter.eq_one_of_mem_unipotent_of_mem_levi hg.1 hgP)

/-- **Injectivity of dynamic big cell multiplication on points**: over every commutative
`R`-algebra `A`, multiplication `(u, p) ↦ u * p` on `U(l⁻¹)(A) × P(l)(A)` is injective. -/
theorem dynamicBigCellPoints_mul_injective (A : Type w) [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    Function.Injective (fun x :
      TauCeti.Cocharacter.unipotent A l.oppositeCocharacter ×
        TauCeti.Cocharacter.parabolic A l ↦
      (x.1 : WithConv (H →ₐ[R] A)) * (x.2 : WithConv (H →ₐ[R] A))) := by
  rintro ⟨⟨u₁, hu₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨p₂, hp₂⟩⟩ h
  dsimp only at h
  have hcross : u₂⁻¹ * u₁ = p₂ * p₁⁻¹ := by
    have h' := congrArg (fun t ↦ u₂⁻¹ * t * p₁⁻¹) h
    simpa [mul_assoc] using h'
  have hmem : u₂⁻¹ * u₁ ∈ TauCeti.Cocharacter.unipotent A l.oppositeCocharacter ⊓
      TauCeti.Cocharacter.parabolic A l :=
    ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₂) hu₁,
      hcross ▸ Subgroup.mul_mem _ hp₂ (Subgroup.inv_mem _ hp₁)⟩
  rw [unipotent_oppositeCocharacter_inf_parabolic, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact Prod.ext (Subtype.ext hmem.symm) (Subtype.ext (mul_left_cancel (hmem ▸ h)))

private theorem mem_unipotent_iff_ideal_le_ker {A : Type w} [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) :
    g ∈ TauCeti.Cocharacter.unipotent A l ↔
      ∀ x ∈ l.unipotentDefiningHopfIdeal.toIdeal, g.ofConv x = 0 := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := A) l,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  simp only [HopfIdeal.mem_toIdeal]

private theorem mem_parabolic_iff_ideal_le_ker {A : Type w} [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) :
    g ∈ TauCeti.Cocharacter.parabolic A l ↔
      ∀ x ∈ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal, g.ofConv x = 0 := by
  rw [← TauCeti.Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := A) l,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  simp only [HopfIdeal.mem_toIdeal]

private lemma productMap_comp_comul {A : Type w} [CommRing A] [Algebra R A]
    (f g : H →ₐ[R] A) :
    (Algebra.TensorProduct.productMap f g).comp (Bialgebra.comulAlgHom R H) =
      (toConv f * toConv g).ofConv := by
  apply AlgHom.ext
  intro h
  rw [AlgHom.convMul_apply]
  have hlin : (Algebra.TensorProduct.productMap f g).toLinearMap =
      (Algebra.TensorProduct.lift f g fun _ _ ↦ .all ..).toLinearMap := by
    ext a b
    simp
  exact DFunLike.congr_fun hlin (Coalgebra.comul (R := R) h)

private lemma productMap_comp_tensorMap_comul {A : Type w} [CommRing A] [Algebra R A]
    {I J : Ideal H} (f : (H ⧸ I) →ₐ[R] A) (g : (H ⧸ J) →ₐ[R] A) :
    (Algebra.TensorProduct.productMap f g).comp
      ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)).comp
        (Bialgebra.comulAlgHom R H)) =
      (toConv (f.comp (Ideal.Quotient.mkₐ R I)) *
        toConv (g.comp (Ideal.Quotient.mkₐ R J))).ofConv := by
  rw [← AlgHom.comp_assoc, ← productMap_comp_comul]
  congr 1
  ext a <;> simp

/-- **Forward compatibility of dynamic big cell points with closed subgroups**: if a cocharacter
`l` factors through a closed subgroup `Z = Spec (H ⧸ I)`, then the ambient image of every point in
the dynamic big cell of `Z` lies in the ambient dynamic big cell of `G`. -/
theorem dynamicBigCellPoints_subset_of_closedSubgroup (I : HopfIdeal R H)
    (l : H →ₐc[R] LaurentPolynomial R) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    (A : Type w) [CommRing A] [Algebra R A] (z : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A))
    (hz : z ∈ dynamicBigCellPoints A (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI)) :
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z ∈
      dynamicBigCellPoints A l := by
  let φ : H →ₐc[R] H ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom I.toIdeal
  let lZ : (H ⧸ I.toIdeal) →ₐc[R] LaurentPolynomial R :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal l hI
  have hlZ : lZ.comp φ = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal l hI
  have hlZopp : lZ.oppositeCocharacter.comp φ = l.oppositeCocharacter := by
    apply BialgHom.ext
    intro h
    rw [BialgHom.comp_apply, BialgHom.oppositeCocharacter_apply,
      BialgHom.oppositeCocharacter_apply, ← BialgHom.comp_apply, hlZ]
  obtain ⟨u, hu, p, hp, rfl⟩ := mem_dynamicBigCellPoints_iff.mp hz
  refine mem_dynamicBigCellPoints_iff.mpr
    ⟨BialgHom.mapDomain φ u, ?_, BialgHom.mapDomain φ p, ?_, (map_mul _ u p).symm⟩
  · rw [← hlZopp]
    exact BialgHom.mapDomain_mem_unipotent φ lZ.oppositeCocharacter hu
  · rw [← hlZ]
    exact BialgHom.mapDomain_mem_parabolic φ lZ hp

end StandardAxioms

/-! ### 2. Conrad–Gabber–Prasad Dynamic Open Big Cell Theorem -/

section DynamicBigCellTheorem

/-- **Conrad–Gabber–Prasad Dynamic Open Big Cell Theorem**
(Conrad–Gabber–Prasad, *Pseudo-reductive Groups*, 2nd ed., Cambridge Univ. Press, 2015):
for a smooth finite-type affine group scheme `G = Spec H` over a field `k` and a cocharacter
`l : H →ₐc[k] LaurentPolynomial k`, multiplication `U(l⁻¹) × P(l) ⟶ G` is an open immersion, and
for every smooth closed subgroup `Z = Spec (H ⧸ I)` through which `l` factors, the dynamic big cell
of `Z` is the pullback of the ambient dynamic big cell of `G` over every commutative `k`-algebra. -/
theorem dynamicBigCell_isOpenImmersion (k : Type u) [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) :
    AlgebraicGeometry.IsOpenImmersion (dynamicBigCellMorphism l) ∧
      ∀ (I : HopfIdeal k H) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
        [Algebra.Smooth k (H ⧸ I.toIdeal)]
        (A : Type u) [CommRing A] [Algebra k A]
        (z : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A)),
        BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z ∈
            dynamicBigCellPoints A l ↔
          z ∈ dynamicBigCellPoints A (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI) := by
  refine ⟨dynamicBigCellMorphism_isOpenImmersion_aux k H l, fun I hI _ A _ _ z ↦ ⟨?_, ?_⟩⟩
  · exact dynamicBigCell_closedSubgroup_pullback k H l I hI A z
  · exact fun hz ↦ dynamicBigCellPoints_subset_of_closedSubgroup I l hI A z hz

end DynamicBigCellTheorem

/-! ### 3. Standard Corollaries of the Dynamic Open Big Cell Theorem -/

section Corollaries

attribute [local instance] TauCeti.Comodule.exteriorPower

variable (k : Type u) [Field k] (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
  [Algebra.Smooth k H]

/-- Multiplication `U(l⁻¹) × P(l) ⟶ G` is an open immersion for any cocharacter `l` of a smooth
finite-type affine group scheme `G = Spec H` over a field `k`. -/
theorem dynamicBigCellMorphism_isOpenImmersion (l : H →ₐc[k] LaurentPolynomial k) :
    AlgebraicGeometry.IsOpenImmersion (dynamicBigCellMorphism l) :=
  (dynamicBigCell_isOpenImmersion k H l).1

/-- Triangular multiplication `U(l⁻¹) × U(l) × Z(l) ⟶ G` is an open immersion. -/
theorem dynamicTriangularMorphism_isOpenImmersion (l : H →ₐc[k] LaurentPolynomial k) :
    AlgebraicGeometry.IsOpenImmersion (dynamicTriangularMorphism l) := by
  rw [dynamicTriangularMorphism_eq_comp]
  have := isIso_specMap_dynamicTriangularCoordinate l
  have := dynamicBigCellMorphism_isOpenImmersion k H l
  infer_instance

/-- The opposite big cell multiplication `U(l) × P(l⁻¹) ⟶ G` is an open immersion. -/
theorem dynamicBigCellMorphism_opposite_isOpenImmersion (l : H →ₐc[k] LaurentPolynomial k) :
    AlgebraicGeometry.IsOpenImmersion (dynamicBigCellMorphism l.oppositeCocharacter) :=
  dynamicBigCellMorphism_isOpenImmersion k H l.oppositeCocharacter

/-- The dynamic big cell morphism `U(l⁻¹) × P(l) ⟶ G` is a topological open embedding. -/
theorem dynamicBigCellMorphism_isOpenEmbedding (l : H →ₐc[k] LaurentPolynomial k) :
    Topology.IsOpenEmbedding (dynamicBigCellMorphism l) := by
  have := dynamicBigCellMorphism_isOpenImmersion k H l
  exact (dynamicBigCellMorphism l).isOpenEmbedding

/-- **Closed-subgroup pullback of the dynamic big cell**: for a smooth closed subgroup
`Z = Spec (H ⧸ I)` through which `l` factors, an `A`-point of `Z` lands in the ambient dynamic big
cell of `G` if and only if it already lies in the dynamic big cell of `Z`. -/
theorem dynamicBigCell_closedSubgroup_pullback_iff (l : H →ₐc[k] LaurentPolynomial k)
    (I : HopfIdeal k H) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (A : Type u) [CommRing A] [Algebra k A]
    (z : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A)) :
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z ∈
        dynamicBigCellPoints A l ↔
      z ∈ dynamicBigCellPoints A (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI) :=
  (dynamicBigCell_isOpenImmersion k H l).2 I hI A z

/-- **Formal Laurent series pullback of the dynamic big cell**: specialization to
`A = LaurentSeries k`. -/
theorem dynamicBigCell_closedSubgroup_pullback_laurentSeries (l : H →ₐc[k] LaurentPolynomial k)
    (I : HopfIdeal k H) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (z : WithConv ((H ⧸ I.toIdeal) →ₐ[k] LaurentSeries k)) :
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z ∈
        dynamicBigCellPoints (LaurentSeries k) l ↔
      z ∈ dynamicBigCellPoints (LaurentSeries k)
        (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI) :=
  dynamicBigCell_closedSubgroup_pullback_iff k H l I hI (LaurentSeries k) z

/-- When `Spec H` is irreducible, the image of `dynamicBigCellMorphism l` is dense in `Spec H`. -/
theorem dynamicBigCell_range_dense_of_irreducible (l : H →ₐc[k] LaurentPolynomial k)
    [IrreducibleSpace (Spec (.of H))] :
    Dense (Set.range (dynamicBigCellMorphism l)) := by
  have hopen : IsOpen (Set.range (dynamicBigCellMorphism l)) :=
    (dynamicBigCellMorphism_isOpenEmbedding k H l).isOpen_range
  let εU := Bialgebra.counitAlgHom k
    (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
  let εP := Bialgebra.counitAlgHom k
    (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
  let pt : Spec (.of ((H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))) :=
    PrimeSpectrum.comap (Algebra.TensorProduct.productMap εU εP).toRingHom ⟨⊥, inferInstance⟩
  exact hopen.dense ⟨dynamicBigCellMorphism l pt, ⟨pt, rfl⟩⟩

/-- **Chevalley exterior-line stabilizer presentation compatible with loop dynamic big-cell
pullback**: for a smooth closed subgroup `Z = Spec (H ⧸ I)` through which `l` factors, `Z` is cut
out over every commutative `k`-algebra as the stabilizer of a line `L ⊆ ⋀^d M` in an exterior power
of a finite-dimensional regular subcomodule `M ⊆ H` on which `Z` acts by a unique character, and on
formal Laurent series points `A = LaurentSeries k`, an ambient loop point `g` stabilizes `L` and
lies in the ambient dynamic big cell of `G` if and only if `g` is the image of a loop point in the
dynamic big cell of `Z`. -/
theorem dynamicBigCell_exteriorLineStabilizer_exists (l : H →ₐc[k] LaurentPolynomial k)
    (I : HopfIdeal k H) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] :
    ∃ (M : Subcomodule k H.obj H.obj) (d : ℕ), Module.Finite k M.toSubmodule ∧
      let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
      ∃ L : Submodule k (⋀[k]^d M), Module.finrank k L = 1 ∧
        (∃! χ : GroupLike k (H.obj ⧸ I.toIdeal), L ≤ I.weightSpace (⋀[k]^d M) χ) ∧
        (∀ (A : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := H.obj) A),
          g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I A ↔
            (L.baseChange A).map
              (TauCeti.Comodule.endOfPoint (⋀[k]^d M) g.ofConv) = L.baseChange A) ∧
        (∀ z : WithConv ((H ⧸ I.toIdeal) →ₐ[k] LaurentSeries k),
          BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z ∈
              dynamicBigCellPoints (LaurentSeries k) l ↔
            z ∈ dynamicBigCellPoints (LaurentSeries k)
              (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI)) ∧
        ∀ g : WithConv (H →ₐ[k] LaurentSeries k),
          ((L.baseChange (LaurentSeries k)).map
              (TauCeti.Comodule.endOfPoint (⋀[k]^d M) g.ofConv) = L.baseChange (LaurentSeries k) ∧
            g ∈ dynamicBigCellPoints (LaurentSeries k) l) ↔
          ∃ z ∈ dynamicBigCellPoints (LaurentSeries k)
              (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI),
            BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z = g := by
  have : IsNoetherianRing H.obj := Algebra.FiniteType.isNoetherianRing k H.obj
  have hchev :=
    TauCeti.HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer.{u, u, u}
      (H := H.obj) I (IsNoetherian.noetherian _)
  rcases hchev with ⟨M, d, hM, hrest⟩
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  rcases hrest with ⟨L, hLdim, hLchar, hLstab⟩
  have hpull := dynamicBigCell_closedSubgroup_pullback_laurentSeries k H l I hI
  refine ⟨M, d, hM, L, hLdim, hLchar, hLstab, hpull, fun g ↦ ?_⟩
  have hgSubIff :
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k (LaurentSeries k)) ↔
        (L.baseChange (LaurentSeries k)).map
          (TauCeti.Comodule.endOfPoint (⋀[k]^d M) g.ofConv) = L.baseChange (LaurentSeries k) :=
    hLstab (CommAlgCat.of k (LaurentSeries k)) g
  constructor
  · rintro ⟨hgL, hgCell⟩
    have hgKer : ∀ h ∈ I.toIdeal, g.ofConv h = 0 := fun h hh ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I
        (CommAlgCat.of k (LaurentSeries k)) g).mp (hgSubIff.mpr hgL) h
        (HopfIdeal.mem_toIdeal.mp hh)
    let z : WithConv ((H ⧸ I.toIdeal) →ₐ[k] LaurentSeries k) :=
      toConv (Ideal.Quotient.liftₐ I.toIdeal g.ofConv hgKer)
    have hz : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) z = g := by
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro h
      rw [BialgHom.mapDomain_apply_apply, Bialgebra.Quotient.mkBialgHom_apply]
      exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I.toIdeal g.ofConv hgKer) h
    exact ⟨z, (hpull z).mp (hz.symm ▸ hgCell), hz⟩
  · rintro ⟨z, hzCell, rfl⟩
    refine ⟨hgSubIff.mp ?_, (hpull z).mpr hzCell⟩
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro h hh
    rw [BialgHom.mapDomain_apply_apply, Bialgebra.Quotient.mkBialgHom_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hh), map_zero]

end Corollaries

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section TrivialCocharacterBaseCase

variable (R : Type u) (H : Type v) [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The trivial cocharacter `𝔾ₘ → Spec H`, factoring through the counit `ε : H → R`. -/
noncomputable def trivialCocharacter : H →ₐc[R] LaurentPolynomial R :=
  (Bialgebra.unitBialgHom R (LaurentPolynomial R)).comp (Bialgebra.counitBialgHom R H)

/-- Evaluation of `trivialCocharacter R H` on an element `h : H`. -/
@[simp]
theorem trivialCocharacter_apply (h : H) :
    trivialCocharacter R H h = algebraMap R (LaurentPolynomial R) (Coalgebra.counit h) := by rfl

/-- The trivial cocharacter is its own opposite cocharacter. -/
@[simp]
theorem oppositeCocharacter_trivialCocharacter :
    (trivialCocharacter R H).oppositeCocharacter = trivialCocharacter R H := by
  apply BialgHom.ext
  intro h
  rw [BialgHom.oppositeCocharacter_apply, trivialCocharacter_apply,
    ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.invert_C]

private theorem genericPoint_trivialCocharacter {A : Type w} [CommRing A] [Algebra R A] :
    TauCeti.Cocharacter.genericPoint A (trivialCocharacter R H) = 1 := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [TauCeti.Cocharacter.genericPoint_ofConv, AlgHom.convOne_apply]
  simp [trivialCocharacter_apply]

private theorem conjugationAlgHom_trivialCocharacter (h : H) :
    TauCeti.Cocharacter.conjugationAlgHom (trivialCocharacter R H) h = LaurentPolynomial.C h := by
  have hconj :
      TauCeti.Cocharacter.conjugate H (trivialCocharacter R H) (toConv (AlgHom.id R H)) =
        TauCeti.Cocharacter.constPoint H (toConv (AlgHom.id R H)) := by
    rw [TauCeti.Cocharacter.conjugate_apply, genericPoint_trivialCocharacter]
    simp
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n ↦ ?_)
  have hc := TauCeti.Cocharacter.coeff_conjugate (trivialCocharacter R H)
    (toConv (AlgHom.id R H)) h n
  rw [hconj, TauCeti.Cocharacter.constPoint_apply] at hc
  simpa only [ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply, IsScalarTower.toAlgHom_apply,
    ← LaurentPolynomial.C_eq_algebraMap] using hc.symm

/-- The dynamic parabolic defining Hopf ideal of the trivial cocharacter is `⊥`. -/
@[simp]
theorem parabolicDefiningHopfIdeal_trivialCocharacter :
    TauCeti.Cocharacter.parabolicDefiningHopfIdeal (trivialCocharacter R H) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [← HopfIdeal.toIdeal_le_toIdeal, TauCeti.Cocharacter.parabolicDefiningHopfIdeal_toIdeal,
    HopfIdeal.bot_toIdeal, Ideal.span_le]
  rintro x ⟨h, n, hn, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot, conjugationAlgHom_trivialCocharacter,
    LaurentPolynomial.C_apply]
  simp [ne_of_lt hn]

/-- The dynamic unipotent defining ideal of the trivial cocharacter is the counit kernel. -/
theorem unipotentDefiningHopfIdeal_trivialCocharacter_toIdeal :
    (trivialCocharacter R H).unipotentDefiningHopfIdeal.toIdeal =
      RingHom.ker (Bialgebra.counitAlgHom R H).toRingHom := by
  rw [BialgHom.unipotentDefiningHopfIdeal_toIdeal, parabolicDefiningHopfIdeal_trivialCocharacter,
    HopfIdeal.bot_toIdeal, bot_sup_eq]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨h, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, conjugationAlgHom_trivialCocharacter]
    simp [Bialgebra.counitAlgHom_apply]
  · intro x hx
    have hx0 : Coalgebra.counit (R := R) x = 0 := by
      simpa [Bialgebra.counitAlgHom_apply] using RingHom.mem_ker.mp hx
    have hsub : x = (TauCeti.Cocharacter.conjugationAlgHom (trivialCocharacter R H) x).coeff 0 -
        algebraMap R H (Coalgebra.counit x) := by
      rw [conjugationAlgHom_trivialCocharacter, hx0, LaurentPolynomial.C_apply]
      simp
    rw [hsub]
    exact Ideal.subset_span ⟨x, rfl⟩

/-- **Base case 1 (Trivial cocharacter, under standard Lean axioms)**: for any commutative Hopf
algebra `H` over any
commutative ring `R`, `dynamicBigCellAlgHom (trivialCocharacter R H)` is an `R`-algebra
equivalence. -/
noncomputable def dynamicBigCellAlgEquivTrivial :
    H ≃ₐ[R]
      (H ⧸ (trivialCocharacter R H).oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
          (trivialCocharacter R H)).toIdeal) := by
  let Iu := (trivialCocharacter R H).oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
  let Ip := (TauCeti.Cocharacter.parabolicDefiningHopfIdeal (trivialCocharacter R H)).toIdeal
  have hIu : Iu = RingHom.ker (Bialgebra.counitAlgHom R H).toRingHom := by
    dsimp only [Iu]; rw [oppositeCocharacter_trivialCocharacter]
    exact unipotentDefiningHopfIdeal_trivialCocharacter_toIdeal R H
  have hIp : Ip = ⊥ := by
    dsimp only [Ip]; rw [parabolicDefiningHopfIdeal_trivialCocharacter, HopfIdeal.bot_toIdeal]
  have hsurj : Function.Surjective (Bialgebra.counitAlgHom R H) := fun r ↦
    ⟨algebraMap R H r, by simp⟩
  let eU : (H ⧸ Iu) ≃ₐ[R] R :=
    (Ideal.quotientEquivAlgOfEq R hIu).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  let eP : (H ⧸ Ip) ≃ₐ[R] H :=
    (Ideal.quotientEquivAlgOfEq R hIp).trans (AlgEquiv.quotientBot R H)
  let eTotal : ((H ⧸ Iu) ⊗[R] (H ⧸ Ip)) ≃ₐ[R] H :=
    (Algebra.TensorProduct.congr eU eP).trans (Algebra.TensorProduct.lid R H)
  have heU (a : H) : eU (Ideal.Quotient.mk Iu a) = Coalgebra.counit a :=
    Ideal.quotientKerAlgEquivOfSurjective_mk hsurj a
  have hcomp : eTotal.toAlgHom.comp (dynamicBigCellAlgHom (trivialCocharacter R H)) =
      AlgHom.id R H := by
    ext h
    have hlin :
        (eTotal.toAlgHom.toLinearMap.comp
          (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R Iu)
            (Ideal.Quotient.mkₐ R Ip)).toLinearMap).comp (Coalgebra.comul (R := R) (A := H)) =
        LinearMap.id := by
      have hfactor :
          eTotal.toAlgHom.toLinearMap.comp
            (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R Iu)
              (Ideal.Quotient.mkₐ R Ip)).toLinearMap =
          (TensorProduct.lid R H).toLinearMap.comp
            (LinearMap.rTensor H (Coalgebra.counit (R := R) (A := H))) := by
        ext a b
        simp [eTotal, eP, heU]
      rw [hfactor, LinearMap.comp_assoc, Coalgebra.rTensor_counit_comp_comul]
      ext x
      simp
    exact DFunLike.congr_fun hlin h
  exact AlgEquiv.ofBijective (dynamicBigCellAlgHom (trivialCocharacter R H))
    ⟨Function.HasLeftInverse.injective ⟨eTotal, fun x ↦ DFunLike.congr_fun hcomp x⟩,
      fun y ↦ ⟨eTotal y, eTotal.injective (DFunLike.congr_fun hcomp (eTotal y))⟩⟩

/-- **Base case 1 (Under standard Lean axioms, isomorphism)**: `dynamicBigCellMorphism
(trivialCocharacter R H)` is
an isomorphism of schemes for any commutative `R`-Hopf algebra `H`. -/
theorem isIso_dynamicBigCellMorphism_trivialCocharacter :
    IsIso (dynamicBigCellMorphism (trivialCocharacter R H)) := by
  have heq : (dynamicBigCellAlgHom (trivialCocharacter R H)).toRingHom =
      (dynamicBigCellAlgEquivTrivial R H).toRingEquiv.toRingHom := rfl
  rw [dynamicBigCellMorphism_def, heq]
  have : IsIso (CommRingCat.ofHom
      (dynamicBigCellAlgEquivTrivial R H).toRingEquiv.toRingHom) :=
    inferInstanceAs
      (IsIso (dynamicBigCellAlgEquivTrivial R H).toRingEquiv.toCommRingCatIso.hom)
  infer_instance

/-- **Base case 1 (Under standard Lean axioms, open immersion)**: `dynamicBigCellMorphism
(trivialCocharacter R H)`
is an open immersion under standard Lean axioms without field, smoothness, or finite-type
hypotheses. -/
theorem dynamicBigCellMorphism_trivialCocharacter_isOpenImmersion :
    AlgebraicGeometry.IsOpenImmersion (dynamicBigCellMorphism (trivialCocharacter R H)) := by
  have := isIso_dynamicBigCellMorphism_trivialCocharacter R H
  infer_instance

end TrivialCocharacterBaseCase

section GLBlockBigCellBaseCase

open Matrix OrderDual TauCeti.GeneralLinear

/-- **Base case 2 (`GL_n` block big cell LDU factorization, under standard Lean axioms)**: over
any commutative ring
`R` and commutative `R`-algebra `S`, every matrix `M : Matrix n n S` with unit leading block minors
is invertible and admits a unique block LDU factorization `M = U⁻ * Z * U⁺`, obtained by evaluating
the universal big-cell factors `blockBigCellLower`, `blockBigCellDiag`, and `blockBigCellUpper`. -/
theorem gl_blockBigCell_ldu_factorization {n α : Type*} [Fintype n] [DecidableEq n]
    [LinearOrder α] (R : Type u) [CommRing R] (b : n → α)
    {S : Type*} [CommRing S] [Algebra R S] (M : Matrix n n S)
    (hM : ∀ i, IsUnit (M.toSquareBlockProp fun j ↦ b j ≤ b i).det) :
    let f := blockBigCellEval (R := R) (b := b) M hM
    let L := (blockBigCellLower R b).map f
    let D := (blockBigCellDiag R b).map f
    let U := (blockBigCellUpper R b).map f
    IsUnit M.det ∧
      L.BlockUnitriangular (toDual ∘ b) ∧
      D.BlockTriangular b ∧ D.BlockTriangular (toDual ∘ b) ∧ IsUnit D.det ∧
      U.BlockUnitriangular b ∧ M = L * D * U ∧
      ∀ {L' D' U' : Matrix n n S},
        L'.BlockUnitriangular (toDual ∘ b) →
        D'.BlockTriangular b → D'.BlockTriangular (toDual ∘ b) →
        U'.BlockUnitriangular b → M = L' * D' * U' →
        L' = L ∧ D' = D ∧ U' = U := by
  intro f L D U
  have hL : L.BlockUnitriangular (toDual ∘ b) := (blockUnitriangular_blockBigCellLower R b).map f
  have hDb : D.BlockTriangular b := (blockTriangular_blockBigCellDiag R b).map f
  have hDd : D.BlockTriangular (toDual ∘ b) := (blockTriangular_blockBigCellDiag_toDual R b).map f
  have hDdet : IsUnit D.det := by
    simpa only [D, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det] using
      (isUnit_det_blockBigCellDiag R b).map f
  have hU : U.BlockUnitriangular b := (blockUnitriangular_blockBigCellUpper R b).map f
  have hfac : M = L * D * U := by
    dsimp only [L, D, U, f]
    rw [← Matrix.map_mul, ← Matrix.map_mul,
      ← blockBigCellMatrix_eq_blockBigCellLower_mul_blockBigCellDiag_mul_blockBigCellUpper]
    exact (map_blockBigCellMatrix (R := R) (b := b) M hM).symm
  have hMdet : IsUnit M.det := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, hL.det_eq_one, hU.det_eq_one, one_mul, mul_one]
    exact hDdet
  refine ⟨hMdet, hL, hDb, hDd, hDdet, hU, hfac, fun hL' hDb' hDd' hU' hfac' ↦
    ⟨(map_blockBigCellLower M hM hL' hDb' hDd' hU' hfac').symm,
      (map_blockBigCellDiag M hM hL' hDb' hDd' hU' hfac').symm,
      (map_blockBigCellUpper M hM hL' hDb' hDd' hU' hfac').symm⟩⟩

/-- **Base case 2 (`GL_n` block big cell open immersion, under standard Lean axioms)**: the
localization map from
matrix space `Spec R[X_{ij}]` to `Spec (BlockBigCellCoordinateAlgebra R b)` is a principal open
immersion over any commutative ring `R`. -/
theorem gl_blockBigCell_isOpenImmersion {n α : Type u} [Fintype n] [DecidableEq n]
    [LinearOrder α] (R : Type u) [CommRing R] (b : n → α) :
    AlgebraicGeometry.IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (n × n) R) (BlockBigCellCoordinateAlgebra R b)))) :=
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization (blockBigCellDenominator R b)

end GLBlockBigCellBaseCase

section SharpnessCounterexamples

/-- Same-sign coordinate algebra homomorphism corepresenting `U(l) × P(l) ⟶ G`. -/
noncomputable def sameSignDynamicCellAlgHom {R : Type u} {H : Type v}
    [CommRing R] [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) :=
  (Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ R l.unipotentDefiningHopfIdeal.toIdeal)
    (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)).comp
    (Bialgebra.comulAlgHom R H)

/-- Same-sign multiplication scheme morphism `U(l) × P(l) ⟶ G`. -/
noncomputable def sameSignDynamicCellMorphism {R : Type u} {H : Type v}
    [CommRing R] [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    Spec (.of ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))) ⟶ Spec (.of H) :=
  Spec.map (CommRingCat.ofHom (sameSignDynamicCellAlgHom l).toRingHom)

/-- **Sharpness (same-sign multiplication fails injectivity, under standard Lean axioms)**:
whenever `U(l)(A)` has
a nontrivial element `u ≠ 1`, same-sign multiplication `U(l)(A) × P(l)(A) → G(A)` is not injective
because `(u, u⁻¹)` and `(1, 1)` have the same product `1`. -/
theorem sameSign_mul_not_injective_of_exists_ne_one {R : Type u} {H : Type v} {A : Type w}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R)
    (hu : ∃ u ∈ TauCeti.Cocharacter.unipotent A l, u ≠ 1) :
    ¬ Function.Injective (fun x :
      TauCeti.Cocharacter.unipotent A l × TauCeti.Cocharacter.parabolic A l ↦
      (x.1 : WithConv (H →ₐ[R] A)) * (x.2 : WithConv (H →ₐ[R] A))) := by
  obtain ⟨u, huU, hne⟩ := hu
  intro hinj
  have huinvP : u⁻¹ ∈ TauCeti.Cocharacter.parabolic A l :=
    inv_mem (TauCeti.Cocharacter.unipotent_le_parabolic huU)
  have heq :
      ((⟨u, huU⟩ : TauCeti.Cocharacter.unipotent A l),
        (⟨u⁻¹, huinvP⟩ : TauCeti.Cocharacter.parabolic A l)) =
      ((1 : TauCeti.Cocharacter.unipotent A l), (1 : TauCeti.Cocharacter.parabolic A l)) :=
    hinj (by simp)
  exact hne (congrArg (fun p ↦ (p.1 : WithConv (H →ₐ[R] A))) heq)

private lemma not_isOpenImmersion_specMap_of_distinct_points {k : Type u} [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (ψ : A →ₐ[k] B) (φ₁ φ₂ : B →ₐ[k] k) (hcomp : φ₁.comp ψ = φ₂.comp ψ)
    (t : B) (ht₁ : φ₁ t ≠ 0) (ht₂ : φ₂ t = 0) :
    ¬ Function.Injective (Spec.map (CommRingCat.ofHom ψ.toRingHom)) ∧
      ¬ AlgebraicGeometry.IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
  let x₁ : Spec (.of B) := PrimeSpectrum.comap φ₁.toRingHom ⟨⊥, inferInstance⟩
  let x₂ : Spec (.of B) := PrimeSpectrum.comap φ₂.toRingHom ⟨⊥, inferInstance⟩
  have hmap_eq : Spec.map (CommRingCat.ofHom ψ.toRingHom) x₁ =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) x₂ := by
    apply PrimeSpectrum.ext
    ext a
    change φ₁ (ψ a) = 0 ↔ φ₂ (ψ a) = 0
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
  have hx_ne : x₁ ≠ x₂ := fun hxeq ↦ by
    have hmem₂ : t ∈ x₂.asIdeal := ht₂
    have hmem₁ : t ∈ x₁.asIdeal := hxeq ▸ hmem₂
    exact ht₁ hmem₁
  have hnotinj : ¬ Function.Injective (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
    fun hinj ↦ hx_ne (hinj hmap_eq)
  exact ⟨hnotinj, fun hopen ↦
    hnotinj (Spec.map (CommRingCat.ofHom ψ.toRingHom)).isOpenEmbedding.injective⟩

private lemma counit_comp_mkₐ_eq_one {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] (I : HopfIdeal k H) :
    toConv ((Bialgebra.counitAlgHom k (H ⧸ I.toIdeal)).comp (Ideal.Quotient.mkₐ k I.toIdeal)) =
      (1 : WithConv (H →ₐ[k] k)) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [AlgHom.convOne_apply]
  simp [Bialgebra.counitAlgHom_apply]

/-- **Sharpness (same-sign morphism fails `IsOpenImmersion`, under standard Lean axioms)**: over
any field `k`, if a
cocharacter `l` has a nontrivial `k`-point in `U(l)(k)`, then the same-sign multiplication morphism
`U(l) × P(l) ⟶ G` is neither injective on `Spec` nor an open immersion. -/
theorem sameSignDynamicCellMorphism_not_isOpenImmersion_of_exists_ne_one {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (l : H →ₐc[k] LaurentPolynomial k)
    (hu : ∃ u ∈ TauCeti.Cocharacter.unipotent k l, u ≠ 1) :
    ¬ Function.Injective (sameSignDynamicCellMorphism l) ∧
      ¬ AlgebraicGeometry.IsOpenImmersion (sameSignDynamicCellMorphism l) := by
  obtain ⟨u, huU, hne⟩ := hu
  have huinvP : u⁻¹ ∈ TauCeti.Cocharacter.parabolic k l :=
    inv_mem (TauCeti.Cocharacter.unipotent_le_parabolic huU)
  let fu := Ideal.Quotient.liftₐ l.unipotentDefiningHopfIdeal.toIdeal u.ofConv
    ((mem_unipotent_iff_ideal_le_ker l u).mp huU)
  let fp := Ideal.Quotient.liftₐ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal
    u⁻¹.ofConv ((mem_parabolic_iff_ideal_le_ker l u⁻¹).mp huinvP)
  let εU := Bialgebra.counitAlgHom k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)
  let εP := Bialgebra.counitAlgHom k
    (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
  let φ₁ := Algebra.TensorProduct.productMap fu fp
  let φ₂ := Algebra.TensorProduct.productMap εU εP
  have hcomp : φ₁.comp (sameSignDynamicCellAlgHom l) = φ₂.comp (sameSignDynamicCellAlgHom l) := by
    dsimp only [φ₁, φ₂, sameSignDynamicCellAlgHom]
    rw [productMap_comp_tensorMap_comul, productMap_comp_tensorMap_comul,
      counit_comp_mkₐ_eq_one, counit_comp_mkₐ_eq_one, one_mul,
      Ideal.Quotient.liftₐ_comp, Ideal.Quotient.liftₐ_comp, toConv_ofConv, toConv_ofConv,
      mul_inv_cancel]
  have ⟨h, hh⟩ : ∃ h : H, u.ofConv h ≠ algebraMap k k (Coalgebra.counit h) := by
    by_contra hall
    push Not at hall
    exact hne (WithConv.ext (AlgHom.ext fun x ↦ (hall x).trans (AlgHom.convOne_apply x).symm))
  let t : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) :=
    (Ideal.Quotient.mkₐ k l.unipotentDefiningHopfIdeal.toIdeal
      (h - algebraMap k H (Coalgebra.counit h))) ⊗ₜ[k] 1
  refine not_isOpenImmersion_specMap_of_distinct_points (sameSignDynamicCellAlgHom l) φ₁ φ₂
    hcomp t ?_ ?_
  · intro h0
    simp only [t, φ₁, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, fu,
      Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk, map_sub, AlgHom.commutes] at h0
    exact hh (sub_eq_zero.mp h0)
  · simp [t, φ₂, εU, εP, Bialgebra.counitAlgHom_apply]

/-- **Sharpness (additive group multiplication `𝔾ₐ × 𝔾ₐ ⟶ 𝔾ₐ`, under standard Lean axioms)**: over
any field `k`,
the 1-dimensional additive group `𝔾ₐ = Spec (SymmetricAlgebra k k)` is smooth over `k`, yet its
multiplication morphism `Spec (H ⊗[k] H) ⟶ Spec H` (`(x, y) ↦ x + y`) fails injectivity on
`k`-points, fails injectivity on `Spec`, and is not an open immersion. -/
theorem additiveGroup_mul_not_isOpenImmersion (k : Type u) [Field k] :
    Algebra.Smooth k (SymmetricAlgebra k k) ∧
      ¬ Function.Injective (fun p :
        WithConv (SymmetricAlgebra k k →ₐ[k] k) × WithConv (SymmetricAlgebra k k →ₐ[k] k) ↦
          p.1 * p.2) ∧
      ¬ Function.Injective
        (Spec.map (CommRingCat.ofHom
          (Bialgebra.comulAlgHom k (SymmetricAlgebra k k)).toRingHom)) ∧
      ¬ AlgebraicGeometry.IsOpenImmersion
        (Spec.map (CommRingCat.ofHom
          (Bialgebra.comulAlgHom k (SymmetricAlgebra k k)).toRingHom)) := by
  let H := SymmetricAlgebra k k
  let e := TauCeti.AdditiveGroup.gaPointsMulEquiv (R := k) (A := k)
  let p₁ : WithConv (H →ₐ[k] k) := e.symm (Multiplicative.ofAdd (1 : k))
  let p_neg : WithConv (H →ₐ[k] k) := e.symm (Multiplicative.ofAdd (-1 : k))
  have hp₁_val : p₁.ofConv (SymmetricAlgebra.ι k k 1) = (1 : k) :=
    TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι (R := k) (A := k) _
  have hp₁_ne : p₁ ≠ 1 := fun h ↦ by
    have hval := congrArg (fun g : WithConv (H →ₐ[k] k) ↦ g.ofConv (SymmetricAlgebra.ι k k 1)) h
    have h0 : (1 : WithConv (H →ₐ[k] k)).ofConv (SymmetricAlgebra.ι k k 1) = (0 : k) := by
      rw [AlgHom.convOne_apply, SymmetricAlgebra.counit_ι, map_zero]
    exact one_ne_zero (hp₁_val.symm.trans (hval.trans h0))
  have hp_mul : p₁ * p_neg = 1 := e.injective (by simp [p₁, p_neg, e])
  have hnotinj_pts : ¬ Function.Injective (fun p :
      WithConv (H →ₐ[k] k) × WithConv (H →ₐ[k] k) ↦ p.1 * p.2) := fun hinj ↦
    hp₁_ne (congrArg Prod.fst (hinj (by dsimp only; rw [hp_mul, one_mul] :
      (fun p : WithConv (H →ₐ[k] k) × WithConv (H →ₐ[k] k) ↦ p.1 * p.2) (p₁, p_neg) =
        (fun p : WithConv (H →ₐ[k] k) × WithConv (H →ₐ[k] k) ↦ p.1 * p.2) (1, 1))))
  let φ₁ := Algebra.TensorProduct.productMap p₁.ofConv p_neg.ofConv
  let φ₂ :=
    Algebra.TensorProduct.productMap (Bialgebra.counitAlgHom k H) (Bialgebra.counitAlgHom k H)
  have h1 : toConv (Bialgebra.counitAlgHom k H) = (1 : WithConv (H →ₐ[k] k)) :=
    WithConv.ext (AlgHom.ext fun h ↦ by
      rw [AlgHom.convOne_apply]; simp [Bialgebra.counitAlgHom_apply])
  have hcomp : φ₁.comp (Bialgebra.comulAlgHom k H) = φ₂.comp (Bialgebra.comulAlgHom k H) := by
    dsimp only [φ₁, φ₂]
    rw [productMap_comp_comul, productMap_comp_comul, toConv_ofConv, toConv_ofConv,
      hp_mul, h1, one_mul]
  obtain ⟨hnotinj_spec, hnotopen⟩ :=
    not_isOpenImmersion_specMap_of_distinct_points (Bialgebra.comulAlgHom k H) φ₁ φ₂ hcomp
      (SymmetricAlgebra.ι k k 1 ⊗ₜ[k] 1) (by simp [φ₁, hp₁_val]) (by
        simp only [φ₂, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one,
          Bialgebra.counitAlgHom_apply]
        exact SymmetricAlgebra.counit_ι (R := k) (M := k) 1)
  exact ⟨inferInstance, hnotinj_pts, hnotinj_spec, hnotopen⟩

end SharpnessCounterexamples

end AlgebraicGeometry.Parahoric
