module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.CentralLocalization
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSpectrum.TwistZero
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.DirectSum.Internal

import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Order.Zorn

/-!
# Balmer Comparison Maps, Prime Ideal Separation, and Local Open Immersions

Multigraded Balmer comparison maps from `BalmerSpectrum C` to `HomogeneousSpectrum` of braided
twisted section rings, functoriality and twist-zero localization lifts, Balmer's prime ideal
separation theorem, concrete `[Nontrivial]` witnesses and sharpness counterexamples, and
topological homeomorphism promotion / local-to-global open immersion criteria.

## Main declarations

- `CategoryTheory.twistedSectionGrading`, `CategoryTheory.instGradedRingTwistedSectionGrading`,
  `CategoryTheory.TwistedSectionRing.mapNatTrans`, `CategoryTheory.TwistedSectionRing.mapIso`,
  `CategoryTheory.TwistedSectionRing.reindex`, `CategoryTheory.constUnitFunctor`.
- `CategoryTheory.BalmerSpectrum.comparisonIdeal`, `CategoryTheory.BalmerSpectrum.comparisonMap`,
  `CategoryTheory.BalmerSpectrum.comparisonMapOfHom`,
  `CategoryTheory.BalmerSpectrum.comap_twistedSectionRingMap_comp_comparisonMap`,
  `CategoryTheory.BalmerSpectrum.comap_twistedSectionRingMapIso_comp_comparisonMap`,
  `CategoryTheory.BalmerSpectrum.comap_twistedSectionRingReindex_comp_comparisonMap`,
  `CategoryTheory.BalmerSpectrum.comparisonMapProd`,
  `CategoryTheory.BalmerSpectrum.twistZeroComparisonMap`.
- `CategoryTheory.BalmerSpectrum.exists_le_disjoint_of_tensorClosed`,
  `CategoryTheory.BalmerSpectrum.exists_le_of_ne_top`,
  `CategoryTheory.ObjectProperty.isRadicalTensorIdeal_eq_iInf_primes`.
- `CategoryTheory.PeriodicVectorCat.comparisonMap_fstZeroPrime_ne_sndZeroPrime_ratProd`,
  `CategoryTheory.PeriodicVectorCat.comparisonMap_bijective_int_rat`,
  `CategoryTheory.PeriodicVectorCat.not_surjective_comparisonMap_nat_rat`,
  `CategoryTheory.PeriodicVectorCat.not_isPrime_comparisonIdeal_zmod2_rat`.
- `Topology.homeomorphOfComp`, `Topology.homeomorphOfCompRight`,
  `Topology.isOpenEmbedding_of_openCover`.
-/

@[expose] public section

open scoped DirectSum BigOperators

namespace CategoryTheory
open Category Limits MonoidalCategory BraidedCategory Pretriangulated Triangulated ZeroObject
universe v v₂ u u₂ w w'

/-! ### 1. Internal Grading and Functorial Operations on Twisted Section Rings -/

private lemma discrete_map_comp_eqToHom {M' : Type w'} {C : Type u} [Category.{v} C]
    (τ : Discrete (Multiplicative M') ⥤ C)
    {a b c : Discrete (Multiplicative M')} (φ : a ⟶ b) (hbc : b = c) (hac : a = c) :
    τ.map φ ≫ eqToHom (congrArg τ.obj hbc) = eqToHom (congrArg τ.obj hac) := by
  have hφ : φ = eqToHom (hac.trans hbc.symm) := Subsingleton.elim _ _
  rw [hφ, eqToHom_map, eqToHom_trans]

section InternalGrading
variable {M : Type w} [DecidableEq M] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C]

/-- Internal `ℤ`-submodule grading on `TwistedSectionRing τ` whose degree-`m` summand is
`DirectSum.summand ℤ (TwistedSectionPiece τ) m`. -/
def twistedSectionGrading (τ : Discrete (Multiplicative M) ⥤ C) (m : M) :
    Submodule ℤ (TwistedSectionRing τ) :=
  DirectSum.summand ℤ (TwistedSectionPiece τ) m

/-- Definitional unfolding of `twistedSectionGrading τ m`. -/
lemma twistedSectionGrading_def (τ : Discrete (Multiplicative M) ⥤ C) (m : M) :
    twistedSectionGrading τ m = DirectSum.summand ℤ (TwistedSectionPiece τ) m := rfl

@[simp, grind =] lemma mem_twistedSectionGrading_iff (τ : Discrete (Multiplicative M) ⥤ C)
    (m : M) (x : TwistedSectionRing τ) :
    x ∈ twistedSectionGrading τ m ↔
      ∃ f : TwistedSectionPiece τ m, DirectSum.of (TwistedSectionPiece τ) m f = x :=
  DirectSum.mem_summand

/-- Every homogeneous generator `DirectSum.of (TwistedSectionPiece τ) m f` lies in
`twistedSectionGrading τ m`. -/
lemma of_mem_twistedSectionGrading (τ : Discrete (Multiplicative M) ⥤ C)
    (m : M) (f : TwistedSectionPiece τ m) :
    DirectSum.of (TwistedSectionPiece τ) m f ∈ twistedSectionGrading τ m :=
  DirectSum.of_mem_summand m f

/-- Internal direct-sum decomposition of `TwistedSectionRing τ` by `twistedSectionGrading τ`. -/
noncomputable instance instDecompositionTwistedSectionGrading
    (τ : Discrete (Multiplicative M) ⥤ C) :
    DirectSum.Decomposition (twistedSectionGrading τ) :=
  DirectSum.instDecompositionSummand

@[simp, grind =] lemma coe_decompose_twistedSectionGrading (τ : Discrete (Multiplicative M) ⥤ C)
    (x : TwistedSectionRing τ) (m : M) :
    (DirectSum.decompose (twistedSectionGrading τ) x m : TwistedSectionRing τ) =
      DirectSum.of (TwistedSectionPiece τ) m (x m) :=
  DirectSum.coe_decompose_summand x m

section GradedRingStructure
variable [AddCommMonoid M] [MonoidalPreadditive C]

/-- Multiplicative `M`-grading structure on `twistedSectionGrading τ`. -/
instance instGradedMonoidTwistedSectionGrading (τ : Discrete (Multiplicative M) ⥤ C)
    [τ.LaxMonoidal] : SetLike.GradedMonoid (twistedSectionGrading τ) where
  one_mem := of_mem_twistedSectionGrading τ 0 _
  mul_mem := by
    rintro m₁ m₂ _ _ hx hy
    obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ m₁ _).mp hx
    obtain ⟨g, rfl⟩ := (mem_twistedSectionGrading_iff τ m₂ _).mp hy
    rw [DirectSum.of_mul_of]; exact of_mem_twistedSectionGrading τ (m₁ + m₂) _

/-- `TwistedSectionRing τ` is internally graded by `twistedSectionGrading τ`. -/
noncomputable instance instGradedRingTwistedSectionGrading (τ : Discrete (Multiplicative M) ⥤ C)
    [τ.LaxMonoidal] : GradedRing (twistedSectionGrading τ) where

@[grind =] lemma proj_twistedSectionGrading (τ : Discrete (Multiplicative M) ⥤ C)
    [τ.LaxMonoidal] (m : M) (x : TwistedSectionRing τ) :
    GradedRing.proj (twistedSectionGrading τ) m x =
      DirectSum.of (TwistedSectionPiece τ) m (x m) :=
  coe_decompose_twistedSectionGrading τ x m

/-- `TwistedSectionRing.map τ F` preserves degrees for `twistedSectionGrading`. -/
lemma TwistedSectionRing.map_mem_grading {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D] (τ : Discrete (Multiplicative M) ⥤ C)
    [τ.LaxMonoidal] (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] (m : M)
    {x : TwistedSectionRing τ} (hx : x ∈ twistedSectionGrading τ m) :
    TwistedSectionRing.map τ F x ∈ twistedSectionGrading (τ ⋙ F) m := by
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ m x).mp hx
  rw [TwistedSectionRing.map_of]; exact of_mem_twistedSectionGrading (τ ⋙ F) m _

/-- Graded ring homomorphism `TwistedSectionRing τ₁ →+* TwistedSectionRing τ₂` induced by a
monoidal natural transformation `α : τ₁ ⟶ τ₂`. -/
noncomputable def TwistedSectionRing.mapNatTrans {τ₁ τ₂ : Discrete (Multiplicative M) ⥤ C}
    [τ₁.LaxMonoidal] [τ₂.LaxMonoidal] (α : τ₁ ⟶ τ₂) [NatTrans.IsMonoidal α] :
    TwistedSectionRing τ₁ →+* TwistedSectionRing τ₂ :=
  DirectSum.toSemiring
    (fun m ↦
      { toFun := fun f ↦
          DirectSum.of (TwistedSectionPiece τ₂) m (f ≫ α.app ⟨Multiplicative.ofAdd m⟩)
        map_zero' := by rw [Limits.zero_comp, map_zero]
        map_add' := fun f g ↦ by rw [Preadditive.add_comp, map_add] })
    (by
      change DirectSum.of (TwistedSectionPiece τ₂) 0 (Functor.LaxMonoidal.ε τ₁ ≫ α.app (𝟙_ _)) = 1
      rw [DirectSum.one_def, twistedSectionPiece_one]
      congr 1; exact NatTrans.IsMonoidal.unit (τ := α))
    (fun {m₁ m₂} f g ↦ by
      let a₁ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₁⟩
      let a₂ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₂⟩
      change DirectSum.of (TwistedSectionPiece τ₂) (m₁ + m₂)
          (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ₁) f g ≫ α.app (a₁ ⊗ a₂)) =
        DirectSum.of (TwistedSectionPiece τ₂) m₁ (f ≫ α.app a₁) *
          DirectSum.of (TwistedSectionPiece τ₂) m₂ (g ≫ α.app a₂)
      rw [DirectSum.of_mul_of]; congr 1
      rw [twistedSectionPiece_mul, twistedSectionPiece_mul, Category.assoc, Category.assoc,
        NatTrans.IsMonoidal.tensor (τ := α) a₁ a₂, ← tensorHom_comp_tensorHom_assoc])

@[simp, grind =] lemma TwistedSectionRing.mapNatTrans_of {τ₁ τ₂ : Discrete (Multiplicative M) ⥤ C}
    [τ₁.LaxMonoidal] [τ₂.LaxMonoidal] (α : τ₁ ⟶ τ₂) [NatTrans.IsMonoidal α] (m : M)
    (f : TwistedSectionPiece τ₁ m) :
    TwistedSectionRing.mapNatTrans α (DirectSum.of (TwistedSectionPiece τ₁) m f) =
      DirectSum.of (TwistedSectionPiece τ₂) m (f ≫ α.app ⟨Multiplicative.ofAdd m⟩) := by
  simp [TwistedSectionRing.mapNatTrans]

/-- Graded ring isomorphism `TwistedSectionRing τ₁ ≃+* TwistedSectionRing τ₂` induced by a
monoidal natural isomorphism `e : τ₁ ≅ τ₂`. -/
noncomputable def TwistedSectionRing.mapIso {τ₁ τ₂ : Discrete (Multiplicative M) ⥤ C}
    [τ₁.LaxMonoidal] [τ₂.LaxMonoidal] (e : τ₁ ≅ τ₂) [NatTrans.IsMonoidal e.hom] :
    TwistedSectionRing τ₁ ≃+* TwistedSectionRing τ₂ :=
  RingEquiv.ofRingHom (TwistedSectionRing.mapNatTrans e.hom) (TwistedSectionRing.mapNatTrans e.inv)
    (by apply DirectSum.ringHom_ext; intro m f; simp [Category.assoc])
    (by apply DirectSum.ringHom_ext; intro m f; simp [Category.assoc])

@[simp, grind =] lemma TwistedSectionRing.mapIso_of {τ₁ τ₂ : Discrete (Multiplicative M) ⥤ C}
    [τ₁.LaxMonoidal] [τ₂.LaxMonoidal] (e : τ₁ ≅ τ₂) [NatTrans.IsMonoidal e.hom] (m : M)
    (f : TwistedSectionPiece τ₁ m) :
    TwistedSectionRing.mapIso e (DirectSum.of (TwistedSectionPiece τ₁) m f) =
      DirectSum.of (TwistedSectionPiece τ₂) m (f ≫ e.hom.app ⟨Multiplicative.ofAdd m⟩) := by
  simp [TwistedSectionRing.mapIso]

/-- `TwistedSectionRing.mapIso e` preserves `twistedSectionGrading` degrees. -/
lemma TwistedSectionRing.mapIso_mem_grading {τ₁ τ₂ : Discrete (Multiplicative M) ⥤ C}
    [τ₁.LaxMonoidal] [τ₂.LaxMonoidal] (e : τ₁ ≅ τ₂) [NatTrans.IsMonoidal e.hom] (m : M)
    {x : TwistedSectionRing τ₁} (hx : x ∈ twistedSectionGrading τ₁ m) :
    TwistedSectionRing.mapIso e x ∈ twistedSectionGrading τ₂ m := by
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ₁ m x).mp hx
  rw [TwistedSectionRing.mapIso_of]; exact of_mem_twistedSectionGrading τ₂ m _

/-- Degree-reindexing ring homomorphism along `δ : M →+ M'` sending degree-`m` sections of
`Discrete.monoidalFunctor δ.toMultiplicative ⋙ τ` to degree-`δ m` sections of `τ`. -/
noncomputable def TwistedSectionRing.reindex {M' : Type w'} [DecidableEq M'] [AddCommMonoid M']
    (δ : M →+ M') (τ : Discrete (Multiplicative M') ⥤ C) [τ.LaxMonoidal] :
    TwistedSectionRing (Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ) ⋙ τ) →+*
      TwistedSectionRing τ :=
  let F := Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ)
  DirectSum.toSemiring
    (fun m ↦
      { toFun := fun f ↦
          DirectSum.of (TwistedSectionPiece τ) (δ m) (f : TwistedSectionPiece τ (δ m))
        map_zero' := map_zero _
        map_add' := fun f g ↦ map_add _ f g })
    (by
      change DirectSum.of (TwistedSectionPiece τ) (δ 0)
        (Functor.LaxMonoidal.ε (F ⋙ τ) : TwistedSectionPiece τ (δ 0)) = 1
      rw [DirectSum.one_def, twistedSectionPiece_one]
      refine DirectSum.of_eq_of_gradedMonoid_eq
        (gradedMonoid_hom_ext (𝟙_ C) (fun k : M' ↦ τ.obj ⟨Multiplicative.ofAdd k⟩)
          (map_zero δ) ?_)
      have hε : (Functor.LaxMonoidal.ε (F ⋙ τ) : 𝟙_ C ⟶ _) =
          Functor.LaxMonoidal.ε τ ≫ τ.map (Functor.LaxMonoidal.ε F) :=
        Functor.LaxMonoidal.comp_ε F τ
      have hφ := discrete_map_comp_eqToHom τ (Functor.LaxMonoidal.ε F)
        (Discrete.ext (by
          change Multiplicative.ofAdd (δ 0) = Multiplicative.ofAdd 0; rw [map_zero]))
        (rfl : (𝟙_ (Discrete (Multiplicative M'))) = ⟨Multiplicative.ofAdd 0⟩)
      exact (congrArg (· ≫ _) hε).trans ((Category.assoc _ _ _).trans
        ((congrArg (Functor.LaxMonoidal.ε τ ≫ ·) (hφ.trans (eqToHom_refl _ _))).trans
          (Category.comp_id _))))
    (fun {m₁ m₂} f g ↦ by
      let f' : TwistedSectionPiece τ (δ m₁) := f
      let g' : TwistedSectionPiece τ (δ m₂) := g
      change DirectSum.of (TwistedSectionPiece τ) (δ (m₁ + m₂))
          (GradedMonoid.GMul.mul (A := TwistedSectionPiece (F ⋙ τ)) f g :
            TwistedSectionPiece τ (δ (m₁ + m₂))) =
        DirectSum.of (TwistedSectionPiece τ) (δ m₁) f' *
          DirectSum.of (TwistedSectionPiece τ) (δ m₂) g'
      rw [DirectSum.of_mul_of]
      refine DirectSum.of_eq_of_gradedMonoid_eq
        (gradedMonoid_hom_ext (𝟙_ C) (fun k : M' ↦ τ.obj ⟨Multiplicative.ofAdd k⟩)
          (map_add δ m₁ m₂) ?_)
      have hμ := Functor.LaxMonoidal.comp_μ F τ ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩
      have hφ := discrete_map_comp_eqToHom τ
        (Functor.LaxMonoidal.μ F ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩)
        (Discrete.ext (by
          change Multiplicative.ofAdd (δ (m₁ + m₂)) = Multiplicative.ofAdd (δ m₁ + δ m₂)
          rw [map_add]))
        (rfl : (F.obj ⟨Multiplicative.ofAdd m₁⟩ ⊗ F.obj ⟨Multiplicative.ofAdd m₂⟩ :
          Discrete (Multiplicative M')) = ⟨Multiplicative.ofAdd (δ m₁ + δ m₂)⟩)
      rw [twistedSectionPiece_mul, twistedSectionPiece_mul]
      have hstep : Functor.LaxMonoidal.μ (F ⋙ τ)
            ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩ ≫
            eqToHom (congrArg (fun k : M' ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (map_add δ m₁ m₂)) =
          Functor.LaxMonoidal.μ τ (F.obj ⟨Multiplicative.ofAdd m₁⟩)
            (F.obj ⟨Multiplicative.ofAdd m₂⟩) := by
        rw [hμ, Category.assoc]
        exact (congrArg (Functor.LaxMonoidal.μ τ _ _ ≫ ·) (hφ.trans (eqToHom_refl _ _))).trans
          (Category.comp_id _)
      exact (Category.assoc _ _ _).trans
        ((congrArg ((λ_ (𝟙_ C)).inv ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg ((f' ⊗ₘ g') ≫ ·) hstep)))))

@[simp, grind =] lemma TwistedSectionRing.reindex_of {M' : Type w'} [DecidableEq M']
    [AddCommMonoid M'] (δ : M →+ M') (τ : Discrete (Multiplicative M') ⥤ C) [τ.LaxMonoidal]
    (m : M)
    (f : TwistedSectionPiece (Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ) ⋙ τ) m) :
    TwistedSectionRing.reindex δ τ (DirectSum.of _ m f) =
      DirectSum.of (TwistedSectionPiece τ) (δ m) (f : TwistedSectionPiece τ (δ m)) := by
  simp only [TwistedSectionRing.reindex, DirectSum.toSemiring_of]; rfl

/-- `TwistedSectionRing.reindex δ τ` maps degree `m` into degree `δ m`. -/
lemma TwistedSectionRing.reindex_mem_grading {M' : Type w'} [DecidableEq M'] [AddCommMonoid M']
    (δ : M →+ M') (τ : Discrete (Multiplicative M') ⥤ C) [τ.LaxMonoidal] (m : M)
    {x : TwistedSectionRing (Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ) ⋙ τ)}
    (hx : x ∈ twistedSectionGrading _ m) :
    TwistedSectionRing.reindex δ τ x ∈ twistedSectionGrading τ (δ m) := by
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff _ m x).mp hx
  rw [TwistedSectionRing.reindex_of]; exact of_mem_twistedSectionGrading τ (δ m) _

end GradedRingStructure
end InternalGrading

section InvertibleTwists
variable {M : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every strong monoidal functor out of a discrete commutative group `Discrete (Multiplicative M)`
takes values in monoidally invertible objects. -/
theorem exists_tensor_inv_of_addCommGroup [AddCommGroup M]
    (τ : Discrete (Multiplicative M) ⥤ C) [τ.Monoidal] (m : M) :
    ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C) :=
  ⟨τ.obj ⟨Multiplicative.ofAdd (-m)⟩,
    ⟨Functor.Monoidal.μIso τ ⟨Multiplicative.ofAdd m⟩ ⟨Multiplicative.ofAdd (-m)⟩ ≪≫
      τ.mapIso (Discrete.eqToIso (by change Multiplicative.ofAdd (m + -m) = Multiplicative.ofAdd 0
                                     rw [add_neg_cancel])) ≪≫
      (Functor.Monoidal.εIso τ).symm⟩⟩

/-- Strong monoidal functors preserve monoidally invertible objects. -/
theorem exists_tensor_inv_map {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {L : C} (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    ∃ L' : D, Nonempty (F.obj L ⊗ L' ≅ 𝟙_ D) := by
  obtain ⟨L', ⟨e⟩⟩ := hL
  exact ⟨F.obj L', ⟨Functor.Monoidal.μIso F L L' ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩⟩

end InvertibleTwists

/-! ### 2. Homogeneous Primality Transfer and Balmer's Comparison Map -/

/-- Transporting homogeneous primality across an additive equivalence `e : ι ≃+ κ` to a linearly
ordered cancellative commutative grading monoid `κ`: any proper `𝒜`-homogeneous ideal that is prime
on homogeneous elements is prime. -/
theorem isPrime_of_homogeneous_mem_or_mem_of_addEquiv
    {ι κ σ A : Type*} [CommRing A] [DecidableEq ι] [AddCommMonoid ι]
    [AddCommMonoid κ] [LinearOrder κ] [IsOrderedCancelAddMonoid κ]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]
    (e : ι ≃+ κ) {I : Ideal A} (hI : I.IsHomogeneous 𝒜) (hI_top : I ≠ ⊤)
    (hprime : ∀ {x y : A}, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ I → x ∈ I ∨ y ∈ I) : I.IsPrime := by
  let ℬ : κ → σ := fun k ↦ 𝒜 (e.symm k)
  let _ : SetLike.GradedMonoid ℬ :=
    { one_mem := by change (1 : A) ∈ 𝒜 (e.symm 0); rw [map_zero]; exact SetLike.one_mem_graded 𝒜
      mul_mem := fun i j x y hx hy ↦ by
        change x * y ∈ 𝒜 (e.symm (i + j)); rw [map_add]; exact SetLike.mul_mem_graded hx hy }
  let reindex : (⨁ i : ι, 𝒜 i) →+ (⨁ k : κ, ℬ k) :=
    DirectSum.toAddMonoid fun i ↦
      { toFun := fun x ↦ DirectSum.of (fun k ↦ ℬ k) (e i)
          ⟨x.1, by change x.1 ∈ 𝒜 (e.symm (e i)); rw [e.symm_apply_apply]; exact x.2⟩
        map_zero' := map_zero _
        map_add' := fun x y ↦ map_add (DirectSum.of (fun k ↦ ℬ k) (e i))
          ⟨x.1, by change x.1 ∈ 𝒜 (e.symm (e i)); rw [e.symm_apply_apply]; exact x.2⟩
          ⟨y.1, by change y.1 ∈ 𝒜 (e.symm (e i)); rw [e.symm_apply_apply]; exact y.2⟩ }
  have hsigma : ∀ {k₁ k₂ : κ} (hk : k₁ = k₂) {x₁ : ℬ k₁} {x₂ : ℬ k₂},
      (x₁ : A) = (x₂ : A) → (⟨k₁, x₁⟩ : Σ k, ℬ k) = ⟨k₂, x₂⟩ := by
    rintro _ _ rfl _ _ h; exact congrArg (Sigma.mk _) (Subtype.ext h)
  let _ : DirectSum.Decomposition ℬ :=
    { decompose' := fun a ↦ reindex (DirectSum.decompose 𝒜 a)
      left_inv := fun a ↦ by
        have hcoe : ∀ y : ⨁ i : ι, 𝒜 i,
            DirectSum.coeAddMonoidHom ℬ (reindex y) = DirectSum.coeAddMonoidHom 𝒜 y := fun y ↦ by
          induction y using DirectSum.induction_on with
          | zero => simp
          | of i x => simp [reindex]
          | add y z hy hz => simp [hy, hz]
        rw [hcoe]; exact DirectSum.Decomposition.left_inv a
      right_inv := fun y ↦ by
        induction y using DirectSum.induction_on with
        | zero => simp
        | of k x =>
          rw [DirectSum.coeAddMonoidHom_of]
          change reindex (DirectSum.decompose 𝒜 (x : A)) = DirectSum.of (fun i ↦ ℬ i) k x
          rw [DirectSum.decompose_of_mem 𝒜 (show (x : A) ∈ 𝒜 (e.symm k) from x.2)]
          simp only [reindex, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          exact DirectSum.of_eq_of_gradedMonoid_eq (hsigma (e.apply_symm_apply k) rfl)
        | add y z hy hz => simp [hy, hz] }
  let _ : GradedRing ℬ := {}
  have hIℬ : I.IsHomogeneous ℬ := fun k a ha ↦ by
    have hrep : ∀ y : ⨁ i : ι, 𝒜 i, (reindex y k : A) = (y (e.symm k) : A) := fun y ↦ by
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        simp only [reindex, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        by_cases h : e i = k
        · subst h
          have hcoe_eq : ∀ {j : ι}, j = i →
              ((DirectSum.of (fun i ↦ 𝒜 i) i x j : 𝒜 j) : A) = (x : A) := by
            rintro _ rfl; rw [DirectSum.of_eq_same]
          rw [DirectSum.of_eq_same]
          exact (hcoe_eq (e.symm_apply_apply i)).symm
        · have hne : i ≠ e.symm k := fun hi ↦ h (by rw [hi, e.apply_symm_apply])
          rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
      | add y z hy hz => simp [hy, hz]
    change (reindex (DirectSum.decompose 𝒜 a) k : A) ∈ I
    rw [hrep]; exact hI (e.symm k) ha
  exact hIℬ.isPrime_of_homogeneous_mem_or_mem hI_top fun {x y} ⟨kx, hkx⟩ ⟨ky, hky⟩ hxy ↦
    hprime ⟨e.symm kx, hkx⟩ ⟨e.symm ky, hky⟩ hxy

namespace BalmerSpectrum

section ComparisonIdeal
variable {M : Type w} [AddCommMonoid M]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C] [IsBifunctorialTensorShift C]

private lemma balmerOpenCone_twistedMul (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    {m₁ m₂ : M} (f : TwistedSectionPiece τ m₁) (g : TwistedSectionPiece τ m₂) :
    balmerOpenCone (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) f g) =
      balmerOpenCone f ∩ balmerOpenCone g := by
  have harrow : balmerOpenCone (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) f g) =
      balmerOpenCone (sectionTensor f g) :=
    balmerOpenCone_of_arrow_iso (Iso.refl (𝟙_ C))
      (Functor.Monoidal.μIso τ ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩).symm
      (by
        rw [twistedSectionPiece_mul, sectionTensor_def, Iso.symm_hom, Category.assoc,
          Category.assoc, ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id, Category.comp_id,
          Iso.refl_hom, Category.id_comp])
  rw [harrow, sectionTensor_def]; exact balmerOpenCone_tensor (hτ m₁) (hτ m₂) f g

variable [DecidableEq M]

/-- The homogeneous **Balmer comparison ideal** attached to a prime `P : BalmerSpectrum C` and a
braided invertible twist functor `τ : Discrete (Multiplicative M) ⥤ C`: an element `x` belongs to
`comparisonIdeal τ hτ P` iff `coneObj (x m) ∉ P` for every degree `m : M`. -/
noncomputable def comparisonIdeal (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (P : BalmerSpectrum C) : HomogeneousIdeal (twistedSectionGrading τ) where
  carrier := {x : TwistedSectionRing τ | ∀ m : M, ¬ P.carrier (coneObj (x m))}
  zero_mem' m := (balmerPrimeSectionSubgroup P (hτ m)).zero_mem
  add_mem' {x y} hx hy m := (balmerPrimeSectionSubgroup P (hτ m)).add_mem (hx m) (hy m)
  smul_mem' r x hx := by
    change ∀ m : M, ¬ P.carrier (coneObj ((r * x) m))
    have hof : ∀ (m₁ m₂ : M) (f : TwistedSectionPiece τ m₁) (g : TwistedSectionPiece τ m₂),
        ¬ P.carrier (coneObj g) →
        ∀ k : M, ¬ P.carrier (coneObj
          ((DirectSum.of (TwistedSectionPiece τ) m₁ f *
            DirectSum.of (TwistedSectionPiece τ) m₂ g) k)) := fun m₁ m₂ f g hg k ↦ by
      rw [DirectSum.of_mul_of]
      by_cases hk : m₁ + m₂ = k
      · subst hk; rw [DirectSum.of_eq_same]; intro hmem
        have hP : P ∈ balmerOpenCone (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) f g) :=
          hmem
        rw [balmerOpenCone_twistedMul τ hτ f g] at hP; exact hg hP.2
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
        exact (balmerPrimeSectionSubgroup P (hτ k)).zero_mem
    induction r using DirectSum.induction_on with
    | zero => intro m; rw [zero_mul]; exact (balmerPrimeSectionSubgroup P (hτ m)).zero_mem
    | of m₁ f =>
      classical
      rw [← DirectSum.sum_support_of x, Finset.mul_sum]
      refine Finset.induction_on x.support
        (fun m ↦ by rw [Finset.sum_empty]; exact (balmerPrimeSectionSubgroup P (hτ m)).zero_mem)
        (fun m₂ s hm₂ ih m ↦ by
          rw [Finset.sum_insert hm₂, DirectSum.add_apply]
          exact (balmerPrimeSectionSubgroup P (hτ m)).add_mem (hof m₁ m₂ f (x m₂) (hx m₂) m) (ih m))
    | add r₁ r₂ ih₁ ih₂ =>
      intro m; rw [add_mul, DirectSum.add_apply]
      exact (balmerPrimeSectionSubgroup P (hτ m)).add_mem (ih₁ m) (ih₂ m)
  is_homogeneous' m x hx k := by
    rw [coe_decompose_twistedSectionGrading]
    by_cases hk : m = k
    · subst hk; rw [DirectSum.of_eq_same]; exact hx m
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
      exact (balmerPrimeSectionSubgroup P (hτ k)).zero_mem

@[grind =] lemma mem_comparisonIdeal_iff (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (P : BalmerSpectrum C) (x : TwistedSectionRing τ) :
    x ∈ comparisonIdeal τ hτ P ↔ ∀ m : M, ¬ P.carrier (coneObj (x m)) := Iff.rfl

@[simp, grind =] lemma of_mem_comparisonIdeal_iff (τ : Discrete (Multiplicative M) ⥤ C)
    [τ.Braided] (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (P : BalmerSpectrum C) (m : M) (f : TwistedSectionPiece τ m) :
    DirectSum.of (TwistedSectionPiece τ) m f ∈ comparisonIdeal τ hτ P ↔
      ¬ P.carrier (coneObj f) := by
  rw [mem_comparisonIdeal_iff]
  refine ⟨fun h ↦ by simpa using h m, fun hf k ↦ ?_⟩
  by_cases hk : m = k
  · subst hk; simpa using hf
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
    exact (balmerPrimeSectionSubgroup P (hτ k)).zero_mem

/-- Primality of `comparisonIdeal τ hτ P` whenever `M` admits an additive equivalence to a linearly
ordered cancellative commutative monoid `N`. -/
theorem isPrime_comparisonIdeal_of_addEquiv {N : Type*} [AddCommMonoid N] [LinearOrder N]
    [IsOrderedCancelAddMonoid N] (e : M ≃+ N) (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (P : BalmerSpectrum C) : (comparisonIdeal τ hτ P).toIdeal.IsPrime := by
  refine isPrime_of_homogeneous_mem_or_mem_of_addEquiv e (comparisonIdeal τ hτ P).isHomogeneous
    (fun htop ↦ ?_) ?_
  · have h1 : (1 : TwistedSectionRing τ) ∈ comparisonIdeal τ hτ P := by
      rw [← HomogeneousIdeal.mem_iff, htop]; exact Submodule.mem_top
    rw [DirectSum.one_def, of_mem_comparisonIdeal_iff, twistedSectionPiece_one] at h1
    exact h1 (by
      rw [← mem_balmerOpenCone_iff, balmerOpenCone_of_isIso (Functor.LaxMonoidal.ε τ)]; trivial)
  · rintro x y ⟨m₁, hx⟩ ⟨m₂, hy⟩ hxy
    obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ m₁ x).mp hx
    obtain ⟨g, rfl⟩ := (mem_twistedSectionGrading_iff τ m₂ y).mp hy
    rw [DirectSum.of_mul_of, HomogeneousIdeal.mem_iff, of_mem_comparisonIdeal_iff] at hxy
    rw [HomogeneousIdeal.mem_iff, of_mem_comparisonIdeal_iff,
      HomogeneousIdeal.mem_iff, of_mem_comparisonIdeal_iff]
    have hP : P ∉ balmerOpenCone (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) f g) := hxy
    rwa [balmerOpenCone_twistedMul τ hτ f g, Set.mem_inter_iff, not_and_or] at hP

/-- Continuity of `P ↦ ⟨comparisonIdeal τ hτ P, hprime P⟩` into `HomogeneousSpectrum`. -/
theorem continuous_comparisonIdeal (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (hprime : ∀ P : BalmerSpectrum C, (comparisonIdeal τ hτ P).toIdeal.IsPrime) :
    Continuous (fun P : BalmerSpectrum C ↦
      (⟨comparisonIdeal τ hτ P, hprime P⟩ : HomogeneousSpectrum (twistedSectionGrading τ))) := by
  rw [(HomogeneousSpectrum.isTopologicalBasis_basicOpen_homogeneous
    (twistedSectionGrading τ)).continuous_iff]
  rintro _ ⟨x, ⟨m, hx⟩, rfl⟩
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ m x).mp hx
  have hpre : (fun P : BalmerSpectrum C ↦
      (⟨comparisonIdeal τ hτ P, hprime P⟩ : HomogeneousSpectrum (twistedSectionGrading τ))) ⁻¹'
      HomogeneousSpectrum.basicOpen (twistedSectionGrading τ)
        (DirectSum.of (TwistedSectionPiece τ) m f) = balmerOpenCone f := by
    ext P
    rw [Set.mem_preimage, HomogeneousSpectrum.mem_basicOpen, of_mem_comparisonIdeal_iff,
      not_not, mem_balmerOpenCone_iff]
  rw [hpre]; exact isOpen_balmerOpenCone f

end ComparisonIdeal

section ComparisonMapOrdered
variable {M : Type w} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C] [IsBifunctorialTensorShift C]
  (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
  (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))

/-- `comparisonIdeal τ hτ P` is prime over any linearly ordered cancellative commutative grading
monoid `M`. -/
theorem isPrime_comparisonIdeal (P : BalmerSpectrum C) :
    (comparisonIdeal τ hτ P).toIdeal.IsPrime :=
  isPrime_comparisonIdeal_of_addEquiv (AddEquiv.refl M) τ hτ P

/-- **Balmer's multigraded comparison map**
$\rho_{\tau} : \mathrm{Spc}(C) \to \mathrm{Spec}^h(\mathcal{R}(\tau))$ sending a prime thick
tensor-ideal `P` to `comparisonIdeal τ hτ P`. -/
noncomputable def comparisonMap :
    C(BalmerSpectrum C, HomogeneousSpectrum (twistedSectionGrading τ)) where
  toFun P := ⟨comparisonIdeal τ hτ P, isPrime_comparisonIdeal τ hτ P⟩
  continuous_toFun := continuous_comparisonIdeal τ hτ (isPrime_comparisonIdeal τ hτ)

/-- Definitional unfolding of `BalmerSpectrum.comparisonMap`. -/
lemma comparisonMap_def (P : BalmerSpectrum C) :
    comparisonMap τ hτ P = ⟨comparisonIdeal τ hτ P, isPrime_comparisonIdeal τ hτ P⟩ := rfl

@[grind =] lemma asHomogeneousIdeal_comparisonMap (P : BalmerSpectrum C) :
    (comparisonMap τ hτ P).asHomogeneousIdeal = comparisonIdeal τ hτ P := rfl

@[grind =] lemma mem_comparisonMap_iff (P : BalmerSpectrum C) (x : TwistedSectionRing τ) :
    x ∈ (comparisonMap τ hτ P).asHomogeneousIdeal ↔ ∀ m : M, ¬ P.carrier (coneObj (x m)) := Iff.rfl

@[simp, grind =] lemma of_mem_comparisonMap_iff (P : BalmerSpectrum C) (m : M)
    (f : TwistedSectionPiece τ m) :
    DirectSum.of (TwistedSectionPiece τ) m f ∈ (comparisonMap τ hτ P).asHomogeneousIdeal ↔
      ¬ P.carrier (coneObj f) :=
  of_mem_comparisonIdeal_iff τ hτ P m f

@[simp, grind =] theorem comparisonMap_preimage_basicOpen_of (m : M)
    (f : TwistedSectionPiece τ m) :
    comparisonMap τ hτ ⁻¹' HomogeneousSpectrum.basicOpen (twistedSectionGrading τ)
        (DirectSum.of (TwistedSectionPiece τ) m f) = balmerOpenCone f := by
  ext P
  rw [Set.mem_preimage, HomogeneousSpectrum.mem_basicOpen, of_mem_comparisonMap_iff, not_not,
    mem_balmerOpenCone_iff]

@[simp, grind =] theorem comparisonMap_preimage_zeroLocus_of (m : M)
    (f : TwistedSectionPiece τ m) :
    comparisonMap τ hτ ⁻¹' HomogeneousSpectrum.zeroLocus (twistedSectionGrading τ)
        {DirectSum.of (TwistedSectionPiece τ) m f} = balmerSupportCone f := by
  ext P
  rw [Set.mem_preimage, HomogeneousSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    SetLike.mem_coe, of_mem_comparisonMap_iff, mem_balmerSupportCone_iff]

/-- Preimage of an arbitrary basic open `basicOpen _ x` under `comparisonMap` is the union of the
cone opens of its homogeneous components `x m`. -/
theorem comparisonMap_preimage_basicOpen (x : TwistedSectionRing τ) :
    comparisonMap τ hτ ⁻¹' HomogeneousSpectrum.basicOpen (twistedSectionGrading τ) x =
      ⋃ m : M, balmerOpenCone (x m) := by
  ext P
  simp only [Set.mem_preimage, HomogeneousSpectrum.mem_basicOpen, mem_comparisonMap_iff,
    not_forall, not_not, Set.mem_iUnion, mem_balmerOpenCone_iff]

section SubalgebraComparisonMap
variable {ι σ R : Type*} [CommSemiring R] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ R] [AddSubmonoidClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
  (φ : R →+* TwistedSectionRing τ) {α : ι → M} (hα : Function.Injective α)
  (hφ : ∀ i, ∀ r ∈ ℛ i, φ r ∈ twistedSectionGrading τ (α i))

/-- **Subalgebra / graded-homomorphism comparison map**: given a ring homomorphism
`φ : R →+* TwistedSectionRing τ` mapping `ℛ i` into `twistedSectionGrading τ (α i)` along an
injective degree map `α : ι → M`, the induced continuous map
`BalmerSpectrum C → HomogeneousSpectrum ℛ`. -/
noncomputable def comparisonMapOfHom : C(BalmerSpectrum C, HomogeneousSpectrum ℛ) :=
  (HomogeneousSpectrum.comapOfDegree ℛ (twistedSectionGrading τ) φ hα hφ).comp
    (comparisonMap τ hτ)

/-- Definitional unfolding of `BalmerSpectrum.comparisonMapOfHom`. -/
lemma comparisonMapOfHom_def :
    comparisonMapOfHom τ hτ ℛ φ hα hφ =
      (HomogeneousSpectrum.comapOfDegree ℛ (twistedSectionGrading τ) φ hα hφ).comp
        (comparisonMap τ hτ) := rfl

@[simp, grind =] lemma mem_comparisonMapOfHom_iff (P : BalmerSpectrum C) (r : R) :
    r ∈ (comparisonMapOfHom τ hτ ℛ φ hα hφ P).asHomogeneousIdeal ↔
      ∀ m : M, ¬ P.carrier (coneObj ((φ r) m)) := Iff.rfl

@[simp, grind =] theorem comparisonMapOfHom_preimage_basicOpen (r : R) :
    comparisonMapOfHom τ hτ ℛ φ hα hφ ⁻¹' HomogeneousSpectrum.basicOpen ℛ r =
      ⋃ m : M, balmerOpenCone ((φ r) m) := by
  rw [comparisonMapOfHom_def, ContinuousMap.coe_comp, Set.preimage_comp,
    HomogeneousSpectrum.comapOfDegree_preimage_basicOpen, comparisonMap_preimage_basicOpen]

end SubalgebraComparisonMap

/-- **Functoriality of the Balmer comparison map**: for any braided triangulated functor
`F : C ⥤ D`, `comap (TwistedSectionRing.map τ F) ∘ comparisonMap (τ ⋙ F) = comparisonMap τ ∘
BalmerSpectrum.comap F`. -/
theorem comap_twistedSectionRingMap_comp_comparisonMap
    {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    [MonoidalCategory D] [SymmetricCategory D] [∀ X : D, (tensorLeft X).CommShift ℤ]
    [∀ X : D, (tensorRight X).CommShift ℤ] [IsTensorTriangulated D] [IsBifunctorialTensorShift D]
    (F : C ⥤ D) [F.Additive] [F.Braided] [F.CommShift ℤ] [F.IsTriangulated] :
    (HomogeneousSpectrum.comapOfDegree (twistedSectionGrading τ) (twistedSectionGrading (τ ⋙ F))
        (TwistedSectionRing.map τ F) Function.injective_id
        (fun m _ hx ↦ TwistedSectionRing.map_mem_grading τ F m hx)).comp
      (comparisonMap (τ ⋙ F) (fun m ↦ exists_tensor_inv_map F (hτ m))) =
    (comparisonMap τ hτ).comp (BalmerSpectrum.comap F) := by
  ext Q x
  refine HomogeneousIdeal.ext' (fun m y hy ↦ ?_) |> fun h ↦
    SetLike.ext_iff.mp (congrArg HomogeneousIdeal.toIdeal h) x
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ m y).mp hy
  change TwistedSectionRing.map τ F (DirectSum.of (TwistedSectionPiece τ) m f) ∈
      (comparisonMap (τ ⋙ F) (fun m ↦ exists_tensor_inv_map F (hτ m)) Q).asHomogeneousIdeal ↔
    DirectSum.of (TwistedSectionPiece τ) m f ∈
      (comparisonMap τ hτ (BalmerSpectrum.comap F Q)).asHomogeneousIdeal
  rw [TwistedSectionRing.map_of, of_mem_comparisonMap_iff, of_mem_comparisonMap_iff]
  have harrow : balmerOpenCone (Functor.LaxMonoidal.ε F ≫ F.map f) = balmerOpenCone (F.map f) :=
    balmerOpenCone_of_arrow_iso (Functor.Monoidal.εIso F) (Iso.refl _) (by simp)
  exact not_congr (by rw [← mem_balmerOpenCone_iff, harrow, ← balmerOpenCone_map F f]; rfl)

/-- **Monoidal isomorphism invariance of the Balmer comparison map**: a monoidal natural
isomorphism `e : τ ≅ τ₂` identifies `comparisonMap τ` and `comparisonMap τ₂` via
`TwistedSectionRing.mapIso e`. -/
theorem comap_twistedSectionRingMapIso_comp_comparisonMap
    {τ₂ : Discrete (Multiplicative M) ⥤ C} [τ₂.Braided]
    (hτ₂ : ∀ m : M, ∃ L' : C, Nonempty (τ₂.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (e : τ ≅ τ₂) [NatTrans.IsMonoidal e.hom] :
    (HomogeneousSpectrum.comapOfDegree (twistedSectionGrading τ) (twistedSectionGrading τ₂)
        (TwistedSectionRing.mapIso e).toRingHom Function.injective_id
        (fun m _ hx ↦ TwistedSectionRing.mapIso_mem_grading e m hx)).comp
      (comparisonMap τ₂ hτ₂) = comparisonMap τ hτ := by
  ext P x
  refine HomogeneousIdeal.ext' (fun m y hy ↦ ?_) |> fun h ↦
    SetLike.ext_iff.mp (congrArg HomogeneousIdeal.toIdeal h) x
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ m y).mp hy
  change TwistedSectionRing.mapIso e (DirectSum.of (TwistedSectionPiece τ) m f) ∈
      (comparisonMap τ₂ hτ₂ P).asHomogeneousIdeal ↔
    DirectSum.of (TwistedSectionPiece τ) m f ∈ (comparisonMap τ hτ P).asHomogeneousIdeal
  rw [TwistedSectionRing.mapIso_of, of_mem_comparisonMap_iff, of_mem_comparisonMap_iff]
  have harrow : balmerOpenCone (f ≫ e.hom.app ⟨Multiplicative.ofAdd m⟩) = balmerOpenCone f :=
    balmerOpenCone_of_arrow_iso (Iso.refl _) (e.app ⟨Multiplicative.ofAdd m⟩).symm (by simp)
  exact not_congr (by rw [← mem_balmerOpenCone_iff, ← mem_balmerOpenCone_iff, harrow])

/-- **Degree-reindexing compatibility of the Balmer comparison map**: for any injective additive
monoid homomorphism `δ : M' →+ M`, `comapOfDegree (TwistedSectionRing.reindex δ τ) ∘ comparisonMap
τ = comparisonMap (Discrete.monoidalFunctor δ.toMultiplicative ⋙ τ)`. -/
theorem comap_twistedSectionRingReindex_comp_comparisonMap
    {M' : Type w} [AddCommMonoid M'] [LinearOrder M'] [IsOrderedCancelAddMonoid M']
    (δ : M' →+ M) (hδ : Function.Injective δ) :
    (HomogeneousSpectrum.comapOfDegree
        (twistedSectionGrading (Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ) ⋙ τ))
        (twistedSectionGrading τ) (TwistedSectionRing.reindex δ τ) hδ
        (fun m _ hx ↦ TwistedSectionRing.reindex_mem_grading δ τ m hx)).comp
      (comparisonMap τ hτ) =
    comparisonMap (Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ) ⋙ τ)
      (fun m ↦ hτ (δ m)) := by
  ext P x
  refine HomogeneousIdeal.ext' (fun m y hy ↦ ?_) |> fun h ↦
    SetLike.ext_iff.mp (congrArg HomogeneousIdeal.toIdeal h) x
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff _ m y).mp hy
  let f' : TwistedSectionPiece τ (δ m) := f
  change TwistedSectionRing.reindex δ τ (DirectSum.of _ m f) ∈
      (comparisonMap τ hτ P).asHomogeneousIdeal ↔
    DirectSum.of _ m f ∈
      (comparisonMap (Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative δ) ⋙ τ)
        (fun m ↦ hτ (δ m)) P).asHomogeneousIdeal
  rw [TwistedSectionRing.reindex_of]
  change DirectSum.of (TwistedSectionPiece τ) (δ m) f' ∈
      (comparisonMap τ hτ P).asHomogeneousIdeal ↔ _
  rw [of_mem_comparisonMap_iff]
  exact (of_mem_comparisonMap_iff _ _ P m f).symm

end ComparisonMapOrdered

section ComparisonMapProdAndTwistZero
variable {M : Type w} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  {G : Type w'} [AddCommGroup G] [LinearOrder G] [IsOrderedCancelAddMonoid G]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C] [IsBifunctorialTensorShift C]
  (τ : Discrete (Multiplicative (M × G)) ⥤ C) [τ.Braided]
  (hτ : ∀ k : M × G, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd k⟩ ⊗ L' ≅ 𝟙_ C))

/-- `comparisonIdeal τ hτ P` is prime for any product-graded twisted section ring indexed by
`M × G` (via the lexicographic order on `M ×ₗ G`). -/
theorem isPrime_comparisonIdeal_prod (P : BalmerSpectrum C) :
    (comparisonIdeal τ hτ P).toIdeal.IsPrime := by
  let _ : IsOrderedCancelAddMonoid (M ×ₗ G) :=
    { add_le_add_left := fun a b hab c ↦ by
        rcases Prod.Lex.le_iff.mp hab with h1 | ⟨h1, h2⟩
        · exact Prod.Lex.le_iff.mpr (Or.inl (add_lt_add_left h1 (ofLex c).1))
        · exact Prod.Lex.le_iff.mpr (Or.inr ⟨by simp [h1], add_le_add_left h2 (ofLex c).2⟩)
      le_of_add_le_add_left := fun c a b hcab ↦ by
        rcases Prod.Lex.le_iff.mp hcab with h1 | ⟨h1, h2⟩
        · exact Prod.Lex.le_iff.mpr (Or.inl (lt_of_add_lt_add_left h1))
        · exact Prod.Lex.le_iff.mpr (Or.inr ⟨add_left_cancel h1, le_of_add_le_add_left h2⟩) }
  exact isPrime_comparisonIdeal_of_addEquiv (N := M ×ₗ G)
    { toEquiv := toLex, map_add' := fun _ _ ↦ rfl } τ hτ P

/-- **Product-graded Balmer comparison map** for `(M × G)`-graded twisted section rings (such as
twist-shift bigraded cohomology rings `M × ℤ`). -/
noncomputable def comparisonMapProd :
    C(BalmerSpectrum C, HomogeneousSpectrum (twistedSectionGrading τ)) where
  toFun P := ⟨comparisonIdeal τ hτ P, isPrime_comparisonIdeal_prod τ hτ P⟩
  continuous_toFun := continuous_comparisonIdeal τ hτ (isPrime_comparisonIdeal_prod τ hτ)

/-- Definitional unfolding of `BalmerSpectrum.comparisonMapProd`. -/
lemma comparisonMapProd_def (P : BalmerSpectrum C) :
    comparisonMapProd τ hτ P = ⟨comparisonIdeal τ hτ P, isPrime_comparisonIdeal_prod τ hτ P⟩ := rfl

@[simp, grind =] lemma of_mem_comparisonMapProd_iff (P : BalmerSpectrum C) (k : M × G)
    (f : TwistedSectionPiece τ k) :
    DirectSum.of (TwistedSectionPiece τ) k f ∈ (comparisonMapProd τ hτ P).asHomogeneousIdeal ↔
      ¬ P.carrier (coneObj f) :=
  of_mem_comparisonIdeal_iff τ hτ P k f

@[simp, grind =] theorem comparisonMapProd_preimage_basicOpen_of (k : M × G)
    (f : TwistedSectionPiece τ k) :
    comparisonMapProd τ hτ ⁻¹' HomogeneousSpectrum.basicOpen (twistedSectionGrading τ)
        (DirectSum.of (TwistedSectionPiece τ) k f) = balmerOpenCone f := by
  ext P
  rw [Set.mem_preimage, HomogeneousSpectrum.mem_basicOpen, of_mem_comparisonMapProd_iff, not_not,
    mem_balmerOpenCone_iff]

section TwistZeroLift
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  (S : Submonoid (TwistedSectionRing τ)) [hS : S.IsHomogeneous (twistedSectionGrading τ)]
  (Q : C ⥤ D) [Q.Monoidal] [Q.CommShift ℤ] [Q.IsTriangulated]
  (hQ : ∀ (k : M × G) (f : TwistedSectionPiece τ k),
    DirectSum.of (TwistedSectionPiece τ) k f ∈ S →
      ∀ P : BalmerSpectrum D, P ∈ balmerOpenCone (Q.map f))

include hQ in
/-- If `Q` maps every homogeneous section in `S` to one whose cone open covers `BalmerSpectrum D`,
then `comparisonMapProd τ hτ (comap Q P)` is disjoint from `S`. -/
theorem comparisonMapProd_comap_disjoint (P : BalmerSpectrum D) :
    Disjoint (S : Set (TwistedSectionRing τ))
      ((comparisonMapProd τ hτ (BalmerSpectrum.comap Q P)).asHomogeneousIdeal :
        Set (TwistedSectionRing τ)) := by
  refine Set.disjoint_left.mpr fun s hs hsP ↦ ?_
  obtain ⟨k, hsk⟩ := hS.isHomogeneousElem hs
  obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ k s).mp hsk
  have hP : P ∈ balmerOpenCone (Q.map f) := hQ k f hs P
  rw [← balmerOpenCone_map Q f, Set.mem_preimage, mem_balmerOpenCone_iff] at hP
  exact (of_mem_comparisonMapProd_iff τ hτ (BalmerSpectrum.comap Q P) k f).mp hsP hP

variable (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G),
  (s : TwistedSectionRing τ) ∈ twistedSectionGrading τ (m, d))

/-- **Twist-zero localization comparison map**: canonical continuous lift
`BalmerSpectrum D → HomogeneousSpectrum (Localization.twistZeroGrading _ S)` for a strong monoidal
triangulated functor `Q : C ⥤ D` inverting a twist-cofinal homogeneous submonoid `S`. -/
noncomputable def twistZeroComparisonMap :
    C(BalmerSpectrum D,
      HomogeneousSpectrum (Localization.twistZeroGrading (twistedSectionGrading τ) S)) :=
  let e := HomogeneousSpectrum.twistZeroHomeomorph (twistedSectionGrading τ) S hS_cofinal
  (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
    ⟨fun P ↦ ⟨comparisonMapProd τ hτ (BalmerSpectrum.comap Q P),
        comparisonMapProd_comap_disjoint τ hτ S Q hQ P⟩,
      Continuous.subtype_mk
        ((comparisonMapProd τ hτ).continuous.comp (BalmerSpectrum.comap Q).continuous) _⟩

/-- **Twist-zero localization commutative square**: `twistZeroComap ∘ twistZeroComparisonMap =
comparisonMapProd ∘ BalmerSpectrum.comap Q`. -/
theorem twistZeroComap_comp_twistZeroComparisonMap :
    (HomogeneousSpectrum.twistZeroComap (twistedSectionGrading τ) S hS_cofinal).comp
      (twistZeroComparisonMap τ hτ S Q hQ hS_cofinal) =
    (comparisonMapProd τ hτ).comp (BalmerSpectrum.comap Q) := by
  ext P x
  let e := HomogeneousSpectrum.twistZeroHomeomorph (twistedSectionGrading τ) S hS_cofinal
  let y : {p : HomogeneousSpectrum (twistedSectionGrading τ) |
      Disjoint (S : Set (TwistedSectionRing τ)) (p.asHomogeneousIdeal : Set _)} :=
    ⟨comparisonMapProd τ hτ (BalmerSpectrum.comap Q P),
      comparisonMapProd_comap_disjoint τ hτ S Q hQ P⟩
  have heq : HomogeneousSpectrum.twistZeroComap (twistedSectionGrading τ) S hS_cofinal
      (twistZeroComparisonMap τ hτ S Q hQ hS_cofinal P) =
      comparisonMapProd τ hτ (BalmerSpectrum.comap Q P) := by
    change ((e (e.symm y) : {p | _}) : HomogeneousSpectrum (twistedSectionGrading τ)) = y.1
    rw [e.apply_symm_apply]
  change x ∈ (HomogeneousSpectrum.twistZeroComap (twistedSectionGrading τ) S hS_cofinal
      (twistZeroComparisonMap τ hτ S Q hQ hS_cofinal P)).asHomogeneousIdeal ↔
    x ∈ (comparisonMapProd τ hτ (BalmerSpectrum.comap Q P)).asHomogeneousIdeal
  rw [heq]

/-- Membership of a twist-zero fraction `f / s` in `twistZeroComparisonMap` is detected directly
by `coneObj (Q.map f) ∉ P`. -/
@[simp, grind =] theorem mkTwistZero_mem_twistZeroComparisonMap_iff
    (P : BalmerSpectrum D) {m : M} {d₁ d₂ : G} (f : TwistedSectionPiece τ (m, d₁))
    {s : S} (hs : (s : TwistedSectionRing τ) ∈ twistedSectionGrading τ (m, d₂)) :
    Localization.mkTwistZero (twistedSectionGrading τ) S
        (DirectSum.of (TwistedSectionPiece τ) (m, d₁) f)
        (of_mem_twistedSectionGrading τ (m, d₁) f) s hs ∈
      (twistZeroComparisonMap τ hτ S Q hQ hS_cofinal P).asHomogeneousIdeal ↔
      ¬ P.carrier (coneObj (Q.map f)) := by
  rw [← HomogeneousSpectrum.mem_twistZeroComap_iff_of_mem (twistedSectionGrading τ) S hS_cofinal]
  have heq : HomogeneousSpectrum.twistZeroComap (twistedSectionGrading τ) S hS_cofinal
      (twistZeroComparisonMap τ hτ S Q hQ hS_cofinal P) =
      comparisonMapProd τ hτ (BalmerSpectrum.comap Q P) :=
    DFunLike.congr_fun (twistZeroComap_comp_twistZeroComparisonMap τ hτ S Q hQ hS_cofinal) P
  rw [heq, of_mem_comparisonMapProd_iff]
  exact not_congr (by
    rw [← mem_balmerOpenCone_iff, ← Set.mem_preimage, balmerOpenCone_map Q f,
      mem_balmerOpenCone_iff])

end TwistZeroLift
end ComparisonMapProdAndTwistZero
end BalmerSpectrum

/-! ### 3. Balmer's Prime Ideal Lemma and Radical Ideal Intersection -/

section BalmerPrimeSeparation
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorPretriangulated C]

private lemma isThickTensorIdeal_tensorLeft_preimage (P : ObjectProperty C)
    [P.IsThickTensorIdeal] (A : C) :
    ObjectProperty.IsThickTensorIdeal (fun X : C ↦ P (A ⊗ X)) :=
  have _ : P.IsThick :=
    { toIsTriangulated := inferInstance, toIsStableUnderRetracts := inferInstance }
  have hT : ObjectProperty.IsThick (fun X : C ↦ P (A ⊗ X)) :=
    ObjectProperty.isThick_tensorLeft_preimage P A
  { toIsTriangulated := hT.toIsTriangulated
    toIsStableUnderRetracts := hT.toIsStableUnderRetracts
    prop_tensor := fun X Y _ hY ↦
      P.prop_of_iso ((α_ A X Y).symm ≪≫ whiskerRightIso (β_ A X) Y ≪≫ α_ X A Y).symm
        (P.prop_tensor_left X hY)
    toIsRightTensorIdeal :=
      { prop_tensor := fun X Y hX _ ↦ P.prop_of_iso (α_ A X Y) (P.prop_tensor_right hX Y) } }

private lemma isThickTensorIdeal_tensorRight_preimage (P : ObjectProperty C)
    [P.IsThickTensorIdeal] (B : C) :
    ObjectProperty.IsThickTensorIdeal (fun X : C ↦ P (X ⊗ B)) :=
  have _ : P.IsThick :=
    { toIsTriangulated := inferInstance, toIsStableUnderRetracts := inferInstance }
  have hT : ObjectProperty.IsThick (fun X : C ↦ P (X ⊗ B)) :=
    ObjectProperty.isThick_tensorRight_preimage P B
  { toIsTriangulated := hT.toIsTriangulated
    toIsStableUnderRetracts := hT.toIsStableUnderRetracts
    prop_tensor := fun X Y _ hY ↦ P.prop_of_iso (α_ X Y B).symm (P.prop_tensor_left X hY)
    toIsRightTensorIdeal :=
      { prop_tensor := fun X Y hX _ ↦
          P.prop_of_iso (α_ X Y B ≪≫ whiskerLeftIso X (β_ Y B) ≪≫ (α_ X B Y).symm).symm
            (P.prop_tensor_right hX Y) } }

/-- **Balmer's Prime Ideal Lemma**: if `I` is a thick tensor-ideal of a symmetric
tensor-pretriangulated category `C` and `S` is a nonempty tensor-closed family of objects disjoint
from `I`, then there exists `P : BalmerSpectrum C` with `I ≤ P.carrier` and `S` disjoint from
`P.carrier`. -/
theorem BalmerSpectrum.exists_le_disjoint_of_tensorClosed (I : ObjectProperty C)
    [I.IsThickTensorIdeal] (S : ObjectProperty C) (hS_ne : ∃ W : C, S W)
    (hS_mul : ∀ X Y : C, S X → S Y → S (X ⊗ Y)) (hdisj : ∀ X : C, S X → ¬ I X) :
    ∃ P : BalmerSpectrum C, I ≤ P.carrier ∧ ∀ X : C, S X → ¬ P.carrier X := by
  let ℱ : Set (ObjectProperty C) := {Q | Q.IsThickTensorIdeal ∧ I ≤ Q ∧ ∀ X : C, S X → ¬ Q X}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ ℱ, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    let U : ObjectProperty C := fun X ↦ ∃ Q ∈ c, Q X
    have hU_iso : U.IsClosedUnderIsomorphisms :=
      { of_iso := fun e ⟨Q, hQc, hQX⟩ ↦
          let _ : Q.IsThickTensorIdeal := (hc hQc).1; ⟨Q, hQc, Q.prop_of_iso e hQX⟩ }
    have hU_thick : U.IsThickTensorIdeal :=
      { exists_zero :=
          let _ : y.IsThickTensorIdeal := (hc hy).1; ⟨0, isZero_zero C, y, hy, y.prop_zero⟩
        isStableUnderShiftBy := fun n ↦
          { le_shift := fun X ⟨Q, hQc, hQX⟩ ↦
              let _ : Q.IsThickTensorIdeal := (hc hQc).1; ⟨Q, hQc, Q.le_shift n X hQX⟩ }
        toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
          obtain ⟨Q₁, hQ₁c, hQ₁⟩ := h₁; obtain ⟨Q₃, hQ₃c, hQ₃⟩ := h₃
          rcases hch.total hQ₁c hQ₃c with hle | hle
          · let _ : Q₃.IsThickTensorIdeal := (hc hQ₃c).1
            exact ⟨Q₃, hQ₃c, Q₃.ext_of_isTriangulatedClosed₂ T hT (hle _ hQ₁) hQ₃⟩
          · let _ : Q₁.IsThickTensorIdeal := (hc hQ₁c).1
            exact ⟨Q₁, hQ₁c, Q₁.ext_of_isTriangulatedClosed₂ T hT hQ₁ (hle _ hQ₃)⟩
        of_retract := fun r ⟨Q, hQc, hQ⟩ ↦
          let _ : Q.IsThickTensorIdeal := (hc hQc).1; ⟨Q, hQc, Q.prop_of_retract r hQ⟩
        prop_tensor := fun X Y _ ⟨Q, hQc, hQY⟩ ↦
          let _ : Q.IsThickTensorIdeal := (hc hQc).1; ⟨Q, hQc, Q.prop_tensor_left X hQY⟩
        toIsRightTensorIdeal :=
          { prop_tensor := fun X Y ⟨Q, hQc, hQX⟩ _ ↦
              let _ : Q.IsThickTensorIdeal := (hc hQc).1; ⟨Q, hQc, Q.prop_tensor_right hQX Y⟩ } }
    refine ⟨U, ⟨hU_thick, fun X hIX ↦ ⟨y, hy, (hc hy).2.1 X hIX⟩,
      fun X hSX ⟨Q, hQc, hQX⟩ ↦ (hc hQc).2.2 X hSX hQX⟩, fun z hzc X hzX ↦ ⟨z, hzc, hzX⟩⟩
  obtain ⟨P, hIP, hP_max⟩ := zorn_le_nonempty₀ ℱ hchain I ⟨inferInstance, le_rfl, hdisj⟩
  have hP_thick : P.IsThickTensorIdeal := hP_max.prop.1
  have hP_disj : ∀ X : C, S X → ¬ P X := hP_max.prop.2.2
  have hP_prime : P.IsPrimeThickIdeal :=
    { toIsThickTensorIdeal := hP_thick
      exists_not_mem := by obtain ⟨W, hSW⟩ := hS_ne; exact ⟨W, hP_disj W hSW⟩
      mem_or_mem_of_tensor := fun {A B} hAB ↦ by
        by_contra! hnot; obtain ⟨hA, hB⟩ := hnot
        let Q₁ : ObjectProperty C := fun X ↦ P (A ⊗ X)
        have hPQ₁ : P ≤ Q₁ := fun X hPX ↦ P.prop_tensor_left A hPX
        have hQ₁_meet : ∃ s₁ : C, S s₁ ∧ Q₁ s₁ := by
          by_contra! hno
          exact hB (hP_max.le_of_ge
            ⟨isThickTensorIdeal_tensorLeft_preimage P A, hIP.trans hPQ₁, hno⟩ hPQ₁ B hAB)
        obtain ⟨s₁, hs₁, hAs₁⟩ := hQ₁_meet
        let Q₂ : ObjectProperty C := fun X ↦ P (X ⊗ s₁)
        have hPQ₂ : P ≤ Q₂ := fun X hPX ↦ P.prop_tensor_right hPX s₁
        have hQ₂_meet : ∃ s₂ : C, S s₂ ∧ Q₂ s₂ := by
          by_contra! hno
          exact hA (hP_max.le_of_ge
            ⟨isThickTensorIdeal_tensorRight_preimage P s₁, hIP.trans hPQ₂, hno⟩ hPQ₂ A hAs₁)
        obtain ⟨s₂, hs₂, hs₂s₁⟩ := hQ₂_meet
        exact hP_disj (s₂ ⊗ s₁) (hS_mul s₂ s₁ hs₂ hs₁) hs₂s₁ }
  exact ⟨⟨P, hP_prime⟩, hIP, hP_disj⟩

/-- Every proper thick tensor-ideal `I ≠ ⊤` of a symmetric tensor-pretriangulated category is
contained in a prime thick tensor-ideal. -/
theorem BalmerSpectrum.exists_le_of_ne_top (I : ObjectProperty C) [I.IsThickTensorIdeal]
    (hI : I ≠ ⊤) : ∃ P : BalmerSpectrum C, I ≤ P.carrier := by
  let S : ObjectProperty C := fun X ↦ Nonempty (X ≅ 𝟙_ C)
  obtain ⟨P, hIP, _⟩ := BalmerSpectrum.exists_le_disjoint_of_tensorClosed I S
    ⟨𝟙_ C, ⟨Iso.refl _⟩⟩
    (fun _ _ ⟨eX⟩ ⟨eY⟩ ↦ ⟨tensorIso eX eY ≪≫ λ_ (𝟙_ C)⟩)
    (fun _ ⟨eX⟩ hIX ↦ (ObjectProperty.ne_top_iff_not_mem_unit I).mp hI (I.prop_of_iso eX hIX))
  exact ⟨P, hIP⟩

/-- **Balmer's Radical Ideal Theorem**: every radical thick tensor-ideal `I` of a symmetric
tensor-pretriangulated category equals the intersection of all prime thick tensor-ideals containing
`I`. -/
theorem ObjectProperty.isRadicalTensorIdeal_eq_iInf_primes (I : ObjectProperty C)
    [I.IsRadicalTensorIdeal] :
    I = ⨅ (P : BalmerSpectrum C) (_ : I ≤ P.carrier), P.carrier := by
  refine le_antisymm (le_iInf fun _ ↦ le_iInf fun hle ↦ hle) (fun X hX ↦ ?_)
  by_contra hIX
  let S : ObjectProperty C := fun Y ↦ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (Y ≅ TauCeti.tensorPow X m)
  obtain ⟨P, hIP, hP_disj⟩ := BalmerSpectrum.exists_le_disjoint_of_tensorClosed I S
    ⟨X, 1, le_rfl, ⟨(ρ_ X).symm⟩⟩
    (fun _ _ ⟨m₁, hm₁, ⟨e₁⟩⟩ ⟨m₂, _, ⟨e₂⟩⟩ ↦
      ⟨m₂ + m₁, Nat.le_add_left_of_le hm₁, ⟨tensorIso e₁ e₂ ≪≫ TauCeti.tensorPowAddIso X m₁ m₂⟩⟩)
    (fun _ ⟨_, hm, ⟨e⟩⟩ hIY ↦ hIX (I.prop_of_tensorPow hm (I.prop_of_iso e hIY)))
  rw [iInf_apply, iInf_Prop_eq] at hX
  have hP := hX P; rw [iInf_apply, iInf_Prop_eq] at hP
  exact hP_disj X ⟨1, le_rfl, ⟨(ρ_ X).symm⟩⟩ (hP hIP)

end BalmerPrimeSeparation

/-! ### 4. Constant Unit Twist Functor and Concrete `[Nontrivial]` Witnesses -/

section ConstUnitFunctor
variable (M : Type w) (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The constant monoidal-unit functor `Discrete (Multiplicative M) ⥤ C` sending every degree
`m : M` to `𝟙_ C`. -/
def constUnitFunctor : Discrete (Multiplicative M) ⥤ C where
  obj _ := 𝟙_ C
  map _ := 𝟙 (𝟙_ C)

/-- Every value `(constUnitFunctor M C).obj ⟨ofAdd m⟩ = 𝟙_ C` is monoidally invertible. -/
theorem exists_tensor_inv_constUnitFunctor (m : M) :
    ∃ L' : C, Nonempty ((constUnitFunctor M C).obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C) :=
  ⟨𝟙_ C, ⟨λ_ (𝟙_ C)⟩⟩

variable [AddCommMonoid M]

/-- Strong monoidal structure on `constUnitFunctor M C`. -/
instance instMonoidalConstUnitFunctor : (constUnitFunctor M C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun _ _ ↦ λ_ (𝟙_ C)
      μIso_hom_natural_left := fun _ _ ↦ by simp [constUnitFunctor]
      μIso_hom_natural_right := fun _ _ ↦ by simp [constUnitFunctor]
      associativity := fun _ _ _ ↦ by simp [constUnitFunctor, leftUnitor_tensor_hom]
      left_unitality := fun _ ↦ by simp [constUnitFunctor]
      right_unitality := fun _ ↦ by simp [constUnitFunctor, unitors_equal] }

/-- Braided structure on `constUnitFunctor M C` whenever `C` is braided. -/
instance instBraidedConstUnitFunctor [BraidedCategory C] : (constUnitFunctor M C).Braided where
  braided _ _ := by
    change (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom
    rw [Category.comp_id, braiding_tensorUnit_left, Category.assoc, unitors_equal,
      Iso.inv_hom_id, Category.comp_id]

end ConstUnitFunctor

private lemma constUnit_mul_eq {M : Type w} [AddCommMonoid M] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {m₁ m₂ : M}
    (f : TwistedSectionPiece (constUnitFunctor M C) m₁)
    (g : TwistedSectionPiece (constUnitFunctor M C) m₂) :
    (GradedMonoid.GMul.mul (A := TwistedSectionPiece (constUnitFunctor M C)) f g :
        𝟙_ C ⟶ 𝟙_ C) = (f : 𝟙_ C ⟶ 𝟙_ C) ≫ g := by
  let f' : 𝟙_ C ⟶ 𝟙_ C := f
  let g' : 𝟙_ C ⟶ 𝟙_ C := g
  change (λ_ (𝟙_ C)).inv ≫ (f' ⊗ₘ g') ≫ (λ_ (𝟙_ C)).hom = f' ≫ g'
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

namespace PeriodicVectorCat

private lemma isIso_of_ne_zero_unitEnd {K : Type} [Field K]
    {f : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)} (hf : f ≠ 0) : IsIso f := by
  have hval : unitEndEquiv K (End.of f) ≠ 0 := fun h0 ↦
    hf (congrArg End.asHom ((unitEndEquiv K).injective (h0.trans (map_zero (unitEndEquiv K)).symm)))
  let g : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K) :=
    ((unitEndEquiv K).symm (unitEndEquiv K (End.of f))⁻¹).asHom
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply congrArg End.asHom ((unitEndEquiv K).injective ?_)
    change unitEndEquiv K (End.of g * End.of f) = _
    rw [map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel₀ hval, unitEndEquiv_of_id]
  · apply congrArg End.asHom ((unitEndEquiv K).injective ?_)
    change unitEndEquiv K (End.of f * End.of g) = _
    rw [map_mul, RingEquiv.apply_symm_apply, mul_inv_cancel₀ hval, unitEndEquiv_of_id]

/-- **Concrete `[Nontrivial]` separation witness**: on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`
with the `ℤ`-graded constant-unit twist functor, `BalmerSpectrum.comparisonMap` maps the two
coordinate primes `fstZeroPrime ℚ` and `sndZeroPrime ℚ` to distinct homogeneous prime ideals
(separated by the degree-`0` idempotent `prodUnitFstIdMor`). -/
theorem comparisonMap_fstZeroPrime_ne_sndZeroPrime_ratProd :
    BalmerSpectrum.comparisonMap
        (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
        (fstZeroPrime ℚ) ≠
      BalmerSpectrum.comparisonMap
        (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
        (sndZeroPrime ℚ) := by
  intro heq
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let hτ := exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let e : TwistedSectionPiece τ 0 := prodUnitFstIdMor
  have hmem₁ : DirectSum.of (TwistedSectionPiece τ) 0 e ∉
      (BalmerSpectrum.comparisonMap τ hτ (fstZeroPrime ℚ)).asHomogeneousIdeal := by
    rw [BalmerSpectrum.of_mem_comparisonMap_iff, not_not]
    exact fstZeroPrime_mem_balmerOpenCone_id_zero_ratProd
  have hmem₂ : DirectSum.of (TwistedSectionPiece τ) 0 e ∈
      (BalmerSpectrum.comparisonMap τ hτ (sndZeroPrime ℚ)).asHomogeneousIdeal := by
    rw [BalmerSpectrum.of_mem_comparisonMap_iff]
    exact sndZeroPrime_notMem_balmerOpenCone_id_zero_ratProd
  exact hmem₁ (heq ▸ hmem₂)

/-- **Concrete bijection witness (`ℤ`-grading)**: on `PeriodicVectorCat ℚ` with the `ℤ`-graded
constant-unit twist functor (whose twisted section ring is isomorphic to `ℚ[T, T⁻¹]`),
`BalmerSpectrum.comparisonMap` is bijective (every homogeneous prime equals `⊥`). -/
theorem comparisonMap_bijective_int_rat :
    Function.Bijective
      (BalmerSpectrum.comparisonMap (constUnitFunctor ℤ (PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ))) := by
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ)
  have huniq : ∀ p : HomogeneousSpectrum (twistedSectionGrading τ),
      p.asHomogeneousIdeal.toIdeal = ⊥ := fun p ↦ by
    refine le_antisymm ?_ bot_le
    intro x hx; classical
    rw [Ideal.mem_bot, ← DirectSum.sum_support_of x]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hcomp : DirectSum.of (TwistedSectionPiece τ) d (x d) ∈ p.asHomogeneousIdeal.toIdeal := by
      have h := p.asHomogeneousIdeal.isHomogeneous d hx
      rwa [coe_decompose_twistedSectionGrading] at h
    by_cases hd : x d = 0
    · rw [hd, map_zero]
    · exfalso
      let xd : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := x d
      obtain ⟨⟨g, hfg, _⟩⟩ := isIso_of_ne_zero_unitEnd (f := xd) hd
      let g' : TwistedSectionPiece τ (-d) := g
      have hmul : DirectSum.of (TwistedSectionPiece τ) d (x d) *
          DirectSum.of (TwistedSectionPiece τ) (-d) g' = 1 := by
        rw [DirectSum.of_mul_of, DirectSum.one_def, twistedSectionPiece_one]
        refine DirectSum.of_eq_of_gradedMonoid_eq
          (Sigma.ext (add_neg_cancel d) (heq_of_eq ?_))
        exact (constUnit_mul_eq (x d) g').trans hfg
      exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr
        (hmul ▸ p.asHomogeneousIdeal.toIdeal.mul_mem_right _ hcomp))
  refine ⟨fun P Q _ ↦
      ((uniqueBalmerSpectrum ℚ).uniq P).trans ((uniqueBalmerSpectrum ℚ).uniq Q).symm,
    fun q ↦ ⟨(uniqueBalmerSpectrum ℚ).default,
      HomogeneousSpectrum.ext_toIdeal ((huniq _).trans (huniq q).symm)⟩⟩

/-- **Non-surjectivity witness (`ℕ`-grading)**: on `PeriodicVectorCat ℚ` with the `ℕ`-graded
constant-unit twist functor (whose twisted section ring is isomorphic to `ℚ[X]`),
`BalmerSpectrum.comparisonMap` is not surjective: its unique image point is `⊥`, missing the
homogeneous prime ideal generated by the degree-`1` identity section. -/
theorem not_surjective_comparisonMap_nat_rat :
    ¬ Function.Surjective
      (BalmerSpectrum.comparisonMap (constUnitFunctor ℕ (PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℕ (PeriodicVectorCat ℚ))) := by
  intro hsurj
  let τ := constUnitFunctor ℕ (PeriodicVectorCat ℚ)
  let ev0 : TwistedSectionRing τ →+* ℚ :=
    DirectSum.toSemiring
      (fun n ↦
        if _ : n = 0 then
          { toFun := fun f ↦ unitEndEquiv ℚ (End.of (f : 𝟙_ _ ⟶ 𝟙_ _))
            map_zero' := map_zero (unitEndEquiv ℚ)
            map_add' := fun f g ↦ map_add (unitEndEquiv ℚ)
              (End.of (f : 𝟙_ _ ⟶ 𝟙_ _)) (End.of (g : 𝟙_ _ ⟶ 𝟙_ _)) }
        else 0)
      (by
        simp only [↓reduceDIte, twistedSectionPiece_one]
        exact unitEndEquiv_of_id ℚ)
      (fun {m n} f g ↦ by
        by_cases hm : m = 0 <;> by_cases hn : n = 0
        · subst hm; subst hn
          simp only [↓reduceDIte]
          have hmul : (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) f g :
              𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) =
              (f : 𝟙_ _ ⟶ 𝟙_ _) ≫ (g : 𝟙_ _ ⟶ 𝟙_ _) := constUnit_mul_eq f g
          rw [hmul]
          have h := (unitEndEquiv ℚ).map_mul
            (End.of (g : 𝟙_ _ ⟶ 𝟙_ _)) (End.of (f : 𝟙_ _ ⟶ 𝟙_ _))
          rwa [mul_comm] at h
        · simp [hm, hn]
        · simp [hm, hn]
        · simp [hm, hn])
  have hev0_of_ne : ∀ {m : ℕ} (hm : m ≠ 0) (f : TwistedSectionPiece τ m),
      ev0 (DirectSum.of (TwistedSectionPiece τ) m f) = 0 := fun hm f ↦ by
    simp only [ev0, DirectSum.toSemiring_of, dite_eq_right, hm, not_false_eq_true]
    rfl
  have hker_hom : (RingHom.ker ev0).IsHomogeneous (twistedSectionGrading τ) := fun n x hx ↦ by
    rw [coe_decompose_twistedSectionGrading, RingHom.mem_ker]
    by_cases hn : n = 0
    · subst hn; classical
      have h0 : ev0 x = ev0 (DirectSum.of (TwistedSectionPiece τ) 0 (x 0)) := by
        conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
        by_cases hmem : 0 ∈ x.support
        · exact Finset.sum_eq_single 0 (fun m _ hm ↦ hev0_of_ne hm (x m)) (fun h ↦ absurd hmem h)
        · rw [DFinsupp.notMem_support_iff.mp hmem, map_zero, map_zero]
          exact Finset.sum_eq_zero fun m hm ↦ hev0_of_ne (fun h ↦ hmem (h ▸ hm)) (x m)
      rwa [RingHom.mem_ker, h0] at hx
    · exact hev0_of_ne hn (x n)
  let q : HomogeneousSpectrum (twistedSectionGrading τ) :=
    ⟨⟨RingHom.ker ev0, hker_hom⟩, RingHom.ker_isPrime ev0⟩
  obtain ⟨P, hP⟩ := hsurj q
  let id1 : TwistedSectionPiece τ 1 := 𝟙 (𝟙_ (PeriodicVectorCat ℚ))
  have hmem : DirectSum.of (TwistedSectionPiece τ) 1 id1 ∈ q.asHomogeneousIdeal :=
    hev0_of_ne one_ne_zero id1
  rw [← hP, BalmerSpectrum.of_mem_comparisonMap_iff] at hmem
  exact hmem (P.carrier.prop_of_isZero (isZero_coneObj_of_isIso (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))))

/-- **Sharpness witness for ordered/torsion-free grading monoids**: over the torsion grading group
`M = ZMod 2` on `PeriodicVectorCat ℚ`, `BalmerSpectrum.comparisonIdeal` at the unique prime is
`(0)`, which is not a prime ideal because `(1 + t)(1 - t) = 0` for the degree-`1` generator `t`. -/
theorem not_isPrime_comparisonIdeal_zmod2_rat :
    ¬ (BalmerSpectrum.comparisonIdeal (constUnitFunctor (ZMod 2) (PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor (ZMod 2) (PeriodicVectorCat ℚ))
        (uniqueBalmerSpectrum ℚ).default).toIdeal.IsPrime := by
  intro hprime
  let τ := constUnitFunctor (ZMod 2) (PeriodicVectorCat ℚ)
  let hτ := exists_tensor_inv_constUnitFunctor (ZMod 2) (PeriodicVectorCat ℚ)
  let id1 : TwistedSectionPiece τ (1 : ZMod 2) := 𝟙 (𝟙_ (PeriodicVectorCat ℚ))
  let t : TwistedSectionRing τ := DirectSum.of (TwistedSectionPiece τ) (1 : ZMod 2) id1
  have ht2 : t * t = 1 := by
    change DirectSum.of (TwistedSectionPiece τ) (1 : ZMod 2) id1 *
      DirectSum.of (TwistedSectionPiece τ) (1 : ZMod 2) id1 = 1
    rw [DirectSum.of_mul_of, DirectSum.one_def, twistedSectionPiece_one]
    refine DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.ext (by decide : (1 : ZMod 2) + 1 = 0) (heq_of_eq ?_))
    exact (constUnit_mul_eq id1 id1).trans (Category.comp_id _)
  have hmem0 : (1 + t) * (1 - t) ∈
      (BalmerSpectrum.comparisonIdeal τ hτ (uniqueBalmerSpectrum ℚ).default).toIdeal := by
    rw [show (1 + t) * (1 - t) = 0 by calc (1 + t) * (1 - t) = 1 - t * t := by ring
      _ = 0 := by rw [ht2, sub_self]]
    exact Ideal.zero_mem _
  have ht0 : t (0 : ZMod 2) = 0 := by
    dsimp only [t]
    exact DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) id1 (by decide : (0 : ZMod 2) ≠ 1)
  have h1_not : ¬ ¬ (uniqueBalmerSpectrum ℚ).default.carrier
      (coneObj (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))) :=
    fun h ↦ h ((uniqueBalmerSpectrum ℚ).default.carrier.prop_of_isZero
      (isZero_coneObj_of_isIso (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))))
  rcases hprime.mem_or_mem hmem0 with h1 | h2
  · have hdeg0 : ((1 + t) (0 : ZMod 2) : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ _) = 𝟙 _ := by
      rw [DirectSum.add_apply, DirectSum.one_def, DirectSum.of_eq_same, ht0, add_zero]; rfl
    exact h1_not (hdeg0 ▸ h1 (0 : ZMod 2))
  · have hdeg0 : ((1 - t) (0 : ZMod 2) : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ _) = 𝟙 _ := by
      rw [DirectSum.sub_apply, DirectSum.one_def, DirectSum.of_eq_same, ht0, sub_zero]; rfl
    exact h1_not (hdeg0 ▸ h2 (0 : ZMod 2))

end PeriodicVectorCat
end CategoryTheory

/-! ### 5. Topological Homeomorphism Promotion and Local-to-Global Open Immersions -/

namespace Topology
section PromotionAndOpenCover
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Homeomorphism promotion (left factor)**: if `f : X → Y` and `g : Y → Z` are continuous maps
whose composite `g ∘ f` agrees with a homeomorphism `h : X ≃ₜ Z` and `f` is bijective, then `f` is
a homeomorphism `X ≃ₜ Y`. -/
noncomputable def homeomorphOfComp {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g)
    (h : X ≃ₜ Z) (hcomp : ∀ x : X, g (f x) = h x) (hbij : Function.Bijective f) : X ≃ₜ Y where
  toEquiv := Equiv.ofBijective f hbij
  continuous_toFun := hf
  continuous_invFun := by
    have hinv : (Equiv.ofBijective f hbij).symm = fun y ↦ h.symm (g y) := by
      funext y; obtain ⟨x, rfl⟩ := hbij.2 y
      change (Equiv.ofBijective f hbij).symm (Equiv.ofBijective f hbij x) = h.symm (g (f x))
      rw [Equiv.symm_apply_apply, hcomp, Homeomorph.symm_apply_apply]
    change Continuous (Equiv.ofBijective f hbij).symm
    rw [hinv]; exact h.symm.continuous.comp hg

@[simp, grind =] lemma homeomorphOfComp_apply {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : X ≃ₜ Z) (hcomp : ∀ x : X, g (f x) = h x)
    (hbij : Function.Bijective f) (x : X) :
    homeomorphOfComp hf hg h hcomp hbij x = f x := rfl

@[simp, grind =] lemma homeomorphOfComp_symm_apply {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : X ≃ₜ Z) (hcomp : ∀ x : X, g (f x) = h x)
    (hbij : Function.Bijective f) (y : Y) :
    (homeomorphOfComp hf hg h hcomp hbij).symm y = h.symm (g y) := by
  obtain ⟨x, rfl⟩ := hbij.2 y
  change (homeomorphOfComp hf hg h hcomp hbij).symm (homeomorphOfComp hf hg h hcomp hbij x) = _
  rw [Homeomorph.symm_apply_apply, hcomp, Homeomorph.symm_apply_apply]

/-- **Homeomorphism promotion (right factor)**: under the hypotheses of `homeomorphOfComp`, `g` is
also a homeomorphism `Y ≃ₜ Z`. -/
noncomputable def homeomorphOfCompRight {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : X ≃ₜ Z) (hcomp : ∀ x : X, g (f x) = h x)
    (hbij : Function.Bijective f) : Y ≃ₜ Z :=
  (homeomorphOfComp hf hg h hcomp hbij).symm.trans h

@[simp, grind =] lemma homeomorphOfCompRight_apply {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : X ≃ₜ Z) (hcomp : ∀ x : X, g (f x) = h x)
    (hbij : Function.Bijective f) (y : Y) :
    homeomorphOfCompRight hf hg h hcomp hbij y = g y := by
  change h ((homeomorphOfComp hf hg h hcomp hbij).symm y) = g y
  rw [homeomorphOfComp_symm_apply, Homeomorph.apply_symm_apply]

/-- **Local-to-global open immersion criterion**: an injective continuous map `f : X → Y` that
restricts on every member `U i` of an open cover of `X` to a homeomorphism onto an open subset
`V i ⊆ Y` is an open embedding with range `⋃ i, V i`. -/
theorem isOpenEmbedding_of_openCover {ι : Type*} {f : X → Y} (hf_cont : Continuous f)
    (hf_inj : Function.Injective f) (U : ι → Set X) (hU_cover : (⋃ i, U i) = Set.univ)
    (V : ι → Set Y) (hV_open : ∀ i, IsOpen (V i))
    (e : ∀ i, U i ≃ₜ V i) (he : ∀ (i : ι) (x : U i), ((e i x : V i) : Y) = f x) :
    IsOpenEmbedding f ∧ Set.range f = ⋃ i, V i := by
  have himg_eq : ∀ (i : ι) (W : Set X),
      f '' (W ∩ U i) = Subtype.val '' (e i '' ((Subtype.val : U i → X) ⁻¹' W)) := fun i W ↦ by
    ext y
    exact ⟨fun ⟨x, ⟨hxW, hxU⟩, hxy⟩ ↦ ⟨e i ⟨x, hxU⟩, ⟨⟨x, hxU⟩, hxW, rfl⟩,
        (he i ⟨x, hxU⟩).trans hxy⟩,
      fun ⟨_, ⟨⟨x, hxU⟩, hxW, rfl⟩, hy⟩ ↦ ⟨x, ⟨hxW, hxU⟩, (he i ⟨x, hxU⟩).symm.trans hy⟩⟩
  have hopen : IsOpenMap f := fun W hW ↦ by
    have hW_union : W = ⋃ i, W ∩ U i := by rw [← Set.inter_iUnion, hU_cover, Set.inter_univ]
    rw [hW_union, Set.image_iUnion]
    refine isOpen_iUnion fun i ↦ ?_
    rw [himg_eq i W]
    exact (hV_open i).isOpenMap_subtype_val _
      ((e i).isOpenMap _ (hW.preimage continuous_subtype_val))
  have hrange : Set.range f = ⋃ i, V i := by
    rw [← Set.image_univ, ← hU_cover, Set.image_iUnion]
    refine Set.iUnion_congr fun i ↦ ?_
    rw [show f '' U i = f '' (Set.univ ∩ U i) by rw [Set.univ_inter], himg_eq i Set.univ,
      Set.preimage_univ, Set.image_univ, (e i).surjective.range_eq, Set.image_univ,
      Subtype.range_coe]
  exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hopen, hrange⟩

end PromotionAndOpenCover
end Topology
