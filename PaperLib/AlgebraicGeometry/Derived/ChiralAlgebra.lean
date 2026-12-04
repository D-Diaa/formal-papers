module

public import PaperLib.Algebra.Vertex.Borcherds.Basic
public import PaperLib.Algebra.Vertex.Borcherds.LieQuotient
public import PaperLib.AlgebraicGeometry.Scheme.ConfigSpace.SurjectionStratum
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import TauCeti.Algebra.Vertex.Commutative
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Beilinson–Drinfeld Ran Prestack, Cousin Residue Sequence, and Chiral Algebras on Smooth Curves

For a base field `k` of characteristic zero and a smooth separated algebraic curve `X` over `k`
(`AlgebraicGeometry.SmoothCurve k`), this module develops:

1. **Smooth curves and étale coordinate charts**: `SmoothCurve`, classical models `affineLine` and
   `projectiveLine`, `EtaleCoordChart` with dual derivation `∂_t` and basis differential `dt`,
   coordinate-preserving Zariski refinements `CoordChartRefinement`, and local existence of étale
   coordinates (`exists_etaleCoordChart`).
2. **Ran diagram of diagonal strata and Ran prestack**: closed diagonal immersions
   `diagonalEmbedding` (`Δ^(π) : X^J ↪ X^I`), complementary fiberwise-disjoint Zariski opens
   `disjointComplement` (`U^(π) ⊆ X^I`), the colimit prestack `RanPrestack`, and the functor-of-
   points equivalence `ranPrestackObjEquivRanSpace` with `RanSpace (X(R))`.
3. **Quasi-coherent left and right `D_X`-modules**: `LeftDModule`, `RightDModule`, `unitLeftDModule`
   (`O_X`), `canonicalRightDModule` (`ω_X`), and canonical bundle side-changing `sideChangeEquiv`.
4. **Cousin residue short exact sequence and Borcherds–Cauchy identity**: `cousinResidue_shortExact`
   (`0 → ω_X ⊠ M → j_* j^*(ω_X ⊠ M) → Δ_! M → 0`), non-splitting (`not_splits_cousinResidue`), and
   the three-point algebraic partial-fraction Jacobi identity `affineLine_residueJacobi` on
   `(𝔸¹_k)^3`.
5. **Chiral pseudo-tensor operations and chiral algebras**: `chiralOperations`,
   `ChiralAlgebraStruct`, `IsChiralUnitMorphism`, `IsUnitalChiralAlgebra`,
   `IsCommutativeChiralAlgebra`, `UnitalChiralAlgebra`, `UnitalCommutativeChiralAlgebra`, and the
   non-unital zero-bracket sharpness witness `not_isUnitalChiralAlgebra_zeroBracket`.

All declarations in this module are proved unconditionally under standard Lean axioms (`0`
`PaperLib.Meta` imports).

## Main declarations

- `AlgebraicGeometry.SmoothCurve`, `AlgebraicGeometry.SmoothCurve.affineLine`,
  `AlgebraicGeometry.SmoothCurve.projectiveLine`, `AlgebraicGeometry.SmoothCurve.EtaleCoordChart`,
  `AlgebraicGeometry.SmoothCurve.exists_etaleCoordChart`
- `AlgebraicGeometry.ChiralAlgebra.diagonalEmbedding`,
  `AlgebraicGeometry.ChiralAlgebra.disjointComplement`,
  `AlgebraicGeometry.ChiralAlgebra.RanPrestack`,
  `AlgebraicGeometry.ChiralAlgebra.ranPrestackObjEquivRanSpace`
- `AlgebraicGeometry.ChiralAlgebra.LeftDModule`, `AlgebraicGeometry.ChiralAlgebra.RightDModule`,
  `AlgebraicGeometry.ChiralAlgebra.sideChangeEquiv`,
  `AlgebraicGeometry.ChiralAlgebra.canonicalRightDModule`
- `AlgebraicGeometry.ChiralAlgebra.cousinResidue_shortExact`,
  `AlgebraicGeometry.ChiralAlgebra.not_splits_cousinResidue`,
  `AlgebraicGeometry.ChiralAlgebra.affineLine_residueJacobi`
- `AlgebraicGeometry.ChiralAlgebra.chiralOperations`,
  `AlgebraicGeometry.ChiralAlgebra.ChiralAlgebraStruct`,
  `AlgebraicGeometry.ChiralAlgebra.IsUnitalChiralAlgebra`,
  `AlgebraicGeometry.ChiralAlgebra.IsCommutativeChiralAlgebra`,
  `AlgebraicGeometry.ChiralAlgebra.UnitalChiralAlgebra`,
  `AlgebraicGeometry.UnitalCommutativeChiralAlgebra`,
  `AlgebraicGeometry.ChiralAlgebra.not_isUnitalChiralAlgebra_zeroBracket`
-/

@[expose] public section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open scoped VertexOperator
open PaperLib.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. Smooth Separated Algebraic Curves and Étale Coordinate Charts -/

/-- A smooth separated nonempty algebraic curve over a base field `k`. -/
structure SmoothCurve (k : Type u) [Field k] where
  /-- Underlying one-dimensional scheme over `k`. -/
  carrier : Scheme.{u}
  /-- Structure morphism equipping `carrier` as a scheme over `Spec k`. -/
  [overBase : carrier.Over (Spec (.of k))]
  /-- Smoothness of relative dimension `1` over `Spec k`. -/
  [smoothOne : SmoothOfRelativeDimension 1 (carrier ↘ Spec (.of k))]
  /-- Separatedness of the structure morphism over `Spec k`. -/
  [isSeparated : IsSeparated (carrier ↘ Spec (.of k))]
  /-- Nonemptiness of the underlying topological space of the curve. -/
  [nonempty : Nonempty carrier]

namespace SmoothCurve

attribute [instance] overBase smoothOne isSeparated nonempty

/-- Coercion from a `SmoothCurve k` to its underlying `Scheme.{u}`. -/
instance instCoeOutScheme {k : Type u} [Field k] : CoeOut (SmoothCurve k) Scheme.{u} :=
  ⟨SmoothCurve.carrier⟩

/-- Canonical structure morphism `X ⟶ Spec k` of a smooth curve `X` over `k`. -/
noncomputable abbrev hom {k : Type u} [Field k] (X : SmoothCurve k) :
    X.carrier ⟶ Spec (.of k) := X.carrier ↘ Spec (.of k)

/-- Canonical `k`-algebra structure on sections `Γ(X, U)` over any open `U ⊆ X`. -/
@[instance_reducible]
noncomputable def sectionsAlgebra {k : Type u} [Field k]
    (X : SmoothCurve k) (U : X.carrier.Opens) : Algebra k Γ(X.carrier, U) :=
  ((X.carrier.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra

/-- The canonical invertible sheaf `ω_X = Ω¹_{X/k}` of relative differentials on `X`. -/
noncomputable def canonicalInvertibleSheaf {k : Type u} [Field k] (X : SmoothCurve k) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X.carrier :=
  TauCeti.AlgebraicGeometry.InvertibleSheaf.relativeDifferentials k X.carrier

/-- Underlying `𝒪_X`-module `Ω¹_{X/k}` of `canonicalInvertibleSheaf`. -/
@[simp, grind =] lemma canonicalInvertibleSheaf_obj {k : Type u} [Field k] (X : SmoothCurve k) :
    (X.canonicalInvertibleSheaf).obj = X.carrier.relativeDifferentials k :=
  TauCeti.AlgebraicGeometry.InvertibleSheaf.relativeDifferentials_obj k X.carrier

/-- The affine line `𝔸¹_k = 𝔸(ULift (Fin 1); Spec k)` as a smooth separated curve over `k`. -/
noncomputable def affineLine (k : Type u) [Field k] : SmoothCurve k where
  carrier := 𝔸(ULift.{u} (Fin 1); Spec (.of k))
  nonempty := ⟨(affineLinePoint k 0).base (IsLocalRing.closedPoint k)⟩

/-- Underlying scheme of `SmoothCurve.affineLine k`. -/
@[simp, grind =] lemma affineLine_carrier (k : Type u) [Field k] :
    (affineLine k).carrier = 𝔸(ULift.{u} (Fin 1); Spec (.of k)) := rfl

/-- The projective line `ℙ¹_k` as a smooth separated proper curve over `k`. -/
noncomputable def projectiveLine (k : Type u) [Field k] : SmoothCurve k where
  carrier := TauCeti.AlgebraicGeometry.projectiveLine k
  nonempty := ⟨(projectiveLineChartPoint k 0).base (IsLocalRing.closedPoint k)⟩

/-- Underlying scheme of `SmoothCurve.projectiveLine k`. -/
@[simp, grind =] lemma projectiveLine_carrier (k : Type u) [Field k] :
    (projectiveLine k).carrier = TauCeti.AlgebraicGeometry.projectiveLine k := rfl

/-- An étale coordinate chart `(V, t)` on a smooth curve `X` over `k`. -/
structure EtaleCoordChart {k : Type u} [Field k] (X : SmoothCurve k) where
  /-- Underlying affine open subset `V ⊆ X`. -/
  openSet : X.carrier.affineOpens
  /-- Nonemptiness of `V`. -/
  nonempty_openSet : Nonempty openSet.1
  /-- Local étale coordinate `t ∈ Γ(X, V)`. -/
  coord : Γ(X.carrier, openSet.1)
  /-- Rank-`1` basis of Kähler differentials `Ω¹_{Γ(X, V)/k}` generated by `dt`. -/
  kaehlerBasis :
    let _instAlg : Algebra k Γ(X.carrier, openSet.1) := X.sectionsAlgebra openSet.1
    Module.Basis Unit Γ(X.carrier, openSet.1) Ω[Γ(X.carrier, openSet.1)⁄k]
  /-- The unique basis generator of `kaehlerBasis` is `d(coord)`. -/
  kaehlerBasis_unit :
    let _instAlg : Algebra k Γ(X.carrier, openSet.1) := X.sectionsAlgebra openSet.1
    kaehlerBasis () = KaehlerDifferential.D k Γ(X.carrier, openSet.1) coord

namespace EtaleCoordChart

/-- Coordinate ring `A_C = Γ(X, V)` of an étale coordinate chart `C`. -/
noncomputable abbrev Ring {k : Type u} [Field k] {X : SmoothCurve k} (C : EtaleCoordChart X) :
    Type u := Γ(X.carrier, C.openSet.1)

noncomputable instance instAlgebraRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : EtaleCoordChart X) : Algebra k C.Ring := X.sectionsAlgebra C.openSet.1

noncomputable instance instAlgebraRatRing {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (C : EtaleCoordChart X) : Algebra ℚ C.Ring :=
  RingHom.toAlgebra ((algebraMap k C.Ring).comp (algebraMap ℚ k))

instance instIsScalarTowerRatRing {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (C : EtaleCoordChart X) : IsScalarTower ℚ k C.Ring :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instNontrivialRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : EtaleCoordChart X) : Nontrivial C.Ring := by
  have : Nonempty C.openSet.1 := C.nonempty_openSet
  exact Scheme.component_nontrivial X.carrier C.openSet.1

/-- Unique `k`-derivation `∂_t : A_C → A_C` dual to the basis differential `dt`. -/
noncomputable def derivation {k : Type u} [Field k] {X : SmoothCurve k}
    (C : EtaleCoordChart X) : Derivation k C.Ring C.Ring :=
  (KaehlerDifferential.linearMapEquivDerivation k C.Ring) (C.kaehlerBasis.coord ())

/-- `C.derivation` evaluates to `1` on `C.coord`. -/
@[simp, grind =] theorem derivation_coord {k : Type u} [Field k] {X : SmoothCurve k}
    (C : EtaleCoordChart X) : C.derivation C.coord = 1 := by
  change (C.kaehlerBasis.coord ()) (KaehlerDifferential.D k C.Ring C.coord) = 1
  rw [← C.kaehlerBasis_unit, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Basis `1`-form `dt = d(C.coord) ∈ Ω¹_{A_C/k}` of `C`. -/
noncomputable def dt {k : Type u} [Field k] {X : SmoothCurve k}
    (C : EtaleCoordChart X) : Ω[C.Ring⁄k] := C.kaehlerBasis ()

/-- For every `a ∈ A_C`, `d a = (∂_t a) • dt` in `Ω¹_{A_C/k}`. -/
theorem kaehlerD_eq_derivation_smul_dt {k : Type u} [Field k] {X : SmoothCurve k}
    (C : EtaleCoordChart X) (a : C.Ring) :
    KaehlerDifferential.D k C.Ring a = C.derivation a • C.dt := by
  have h := (C.kaehlerBasis.sum_repr (KaehlerDifferential.D k C.Ring a)).symm
  simpa [dt, derivation] using h

end EtaleCoordChart

/-- Coordinate-preserving Zariski open refinement `C₁ ≤ C₂` of étale coordinate charts on `X`. -/
structure CoordChartRefinement {k : Type u} [Field k] {X : SmoothCurve k}
    (C₁ C₂ : EtaleCoordChart X) : Prop where
  /-- Inclusion of underlying open subsets `V₁ ⊆ V₂`. -/
  le : C₁.openSet.1 ≤ C₂.openSet.1
  /-- Compatibility of the étale coordinate under Zariski restriction. -/
  coord_eq : C₁.coord = X.carrier.presheaf.map (homOfLE le).op C₂.coord

/-- Restriction `k`-algebra homomorphism `C₂.Ring →ₐ[k] C₁.Ring` along a `CoordChartRefinement`. -/
noncomputable def CoordChartRefinement.resAlgHom {k : Type u} [Field k]
    {X : SmoothCurve k} {C₁ C₂ : EtaleCoordChart X} (h : CoordChartRefinement C₁ C₂) :
    C₂.Ring →ₐ[k] C₁.Ring where
  toRingHom := (X.carrier.presheaf.map (homOfLE h.le).op).hom
  commutes' a :=
    (ConcreteCategory.congr_hom
      ((X.carrier.baseRingToStructurePresheaf k).naturality (homOfLE h.le).op) a).symm

/-- `CoordChartRefinement.resAlgHom` intertwines the chart coordinate derivations. -/
theorem CoordChartRefinement.resAlgHom_derivation {k : Type u} [Field k] {X : SmoothCurve k}
    {C₁ C₂ : EtaleCoordChart X} (h : CoordChartRefinement C₁ C₂) (a : C₂.Ring) :
    h.resAlgHom (C₂.derivation a) = C₁.derivation (h.resAlgHom a) := by
  let instAlg : Algebra C₂.Ring C₁.Ring := h.resAlgHom.toRingHom.toAlgebra
  have instTow : IsScalarTower k C₂.Ring C₁.Ring :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (h.resAlgHom.commutes c).symm
  have hD : ∀ x : C₂.Ring,
      KaehlerDifferential.map k k C₂.Ring C₁.Ring (KaehlerDifferential.D k C₂.Ring x) =
        KaehlerDifferential.D k C₁.Ring (h.resAlgHom x) :=
    KaehlerDifferential.map_D k k C₂.Ring C₁.Ring
  have hdt : KaehlerDifferential.map k k C₂.Ring C₁.Ring C₂.dt = C₁.dt := by
    rw [EtaleCoordChart.dt, C₂.kaehlerBasis_unit, hD, EtaleCoordChart.dt, C₁.kaehlerBasis_unit]
    exact congrArg (KaehlerDifferential.D k C₁.Ring) h.coord_eq.symm
  have hmap_smul :
      KaehlerDifferential.map k k C₂.Ring C₁.Ring (C₂.derivation a • C₂.dt) =
        h.resAlgHom (C₂.derivation a) • KaehlerDifferential.map k k C₂.Ring C₁.Ring C₂.dt :=
    (KaehlerDifferential.map k k C₂.Ring C₁.Ring).map_smul (C₂.derivation a) C₂.dt
  have h1 := hD a
  rw [C₂.kaehlerD_eq_derivation_smul_dt a, C₁.kaehlerD_eq_derivation_smul_dt (h.resAlgHom a),
    hmap_smul, hdt] at h1
  simpa [EtaleCoordChart.dt] using congrArg (C₁.kaehlerBasis.coord ()) h1

/-- Every point `x` of `X` admits an étale coordinate chart containing `x`. -/
theorem exists_etaleCoordChart {k : Type u} [Field k] (X : SmoothCurve k) (x : X.carrier) :
    ∃ C : EtaleCoordChart X, x ∈ (C.openSet.1 : Set X.carrier) := by
  obtain ⟨W, hxW, hStd⟩ :=
    TauCeti.AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension (R := k) (X := X.carrier)
      1 x
  let instAlgW : Algebra k Γ(X.carrier, W.1) := X.sectionsAlgebra W.1
  have hNonempty : Nonempty W.1 := ⟨⟨x, hxW⟩⟩
  have instNontrivW : Nontrivial Γ(X.carrier, W.1) := Scheme.component_nontrivial X.carrier W.1
  have hIsStd : Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(X.carrier, W.1) := hStd
  obtain ⟨ι, σ, hFinσ, hFinι, P, hDim⟩ := hIsStd.out
  let instFinι : Fintype ι := Fintype.ofFinite ι
  let instFinσ : Fintype σ := Fintype.ofFinite σ
  let instDec : DecidablePred (fun i : ι ↦ i ∈ Set.range P.map) :=
    Classical.decPred (fun i : ι ↦ i ∈ Set.range P.map)
  have hcard : Fintype.card ((Set.range P.map)ᶜ : Set ι) = 1 := by
    have hrank := P.rank_kaehlerDifferential
    rw [hDim, Nat.cast_one, rank_eq_card_basis P.basisKaehler] at hrank
    exact Nat.cast_injective (R := Cardinal) (hrank.trans Nat.cast_one.symm)
  obtain ⟨idx₀, hidx₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let eIdx : ((Set.range P.map)ᶜ : Set ι) ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ idx₀,
      left_inv := fun y ↦ (hidx₀ y).symm, right_inv := fun _ ↦ rfl }
  refine ⟨{ openSet := W, nonempty_openSet := hNonempty, coord := P.val idx₀,
            kaehlerBasis := P.basisKaehler.reindex eIdx,
            kaehlerBasis_unit := by
              change (P.basisKaehler.reindex eIdx) () = _
              rw [Module.Basis.reindex_apply]; exact P.basisKaehler_apply idx₀ }, hxW⟩

end SmoothCurve

/-! ### 2. Beilinson–Drinfeld Ran Diagram of Diagonal Strata and Colimit Prestack -/

namespace ChiralAlgebra

/-- Relative `I`-fold fiber power `X^I = X ×_k ⋯ ×_k X` of a smooth curve `X` over `k`. -/
noncomputable abbrev curvePower {k : Type u} [Field k] (X : SmoothCurve k)
    (I : Type*) [Finite I] : Scheme.{u} := relConfigSpace X.hom I

/-- Closed diagonal immersion `Δ^(π) : X^J ↪ X^I` contravariantly associated to `π : I ⟶ J`. -/
noncomputable def diagonalEmbedding {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) :
    curvePower X J ⟶ curvePower X I := relConfigDiag X.hom π

/-- Definitional unfolding of `diagonalEmbedding`. -/
lemma diagonalEmbedding_def {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) :
    diagonalEmbedding X π = relConfigDiag X.hom π := rfl

/-- Coordinate projection of `diagonalEmbedding X π`. -/
@[simp, grind =, reassoc] lemma diagonalEmbedding_proj {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) (i : I) :
    diagonalEmbedding X π ≫ relConfigProj X.hom I i = relConfigProj X.hom J (π i) :=
  relConfigDiag_proj X.hom π i

/-- `diagonalEmbedding X` preserves identities: `Δ^(id_I) = id_{X^I}`. -/
@[simp, grind =] lemma diagonalEmbedding_id {k : Type u} [Field k] (X : SmoothCurve k)
    (I : CategoryTheory.FinSetSurj.{v}) :
    diagonalEmbedding X (𝟙 I) = 𝟙 (curvePower X I) := relConfigDiag_id X.hom I

/-- Contravariant functoriality: `Δ^(π₁ ≫ π₂) = Δ^(π₂) ≫ Δ^(π₁)`. -/
@[simp, grind =, reassoc] lemma diagonalEmbedding_comp {k : Type u} [Field k] (X : SmoothCurve k)
    {I J K : CategoryTheory.FinSetSurj.{v}} (π₁ : I ⟶ J) (π₂ : J ⟶ K) :
    diagonalEmbedding X (π₁ ≫ π₂) = diagonalEmbedding X π₂ ≫ diagonalEmbedding X π₁ :=
  (relConfigDiag_comp X.hom π₁ π₂).symm

instance instIsClosedImmersionDiagonalEmbedding {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) :
    IsClosedImmersion (diagonalEmbedding X π) :=
  isClosedImmersion_relConfigDiag X.hom (CategoryTheory.FinSetSurj.surjective π)

instance instMonoDiagonalEmbedding {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) : Mono (diagonalEmbedding X π) :=
  mono_relConfigDiag X.hom (CategoryTheory.FinSetSurj.surjective π)

/-- Equivalence relation identifying a single pair `(i₁, i₂)` of indices in `I`. -/
def pairCollisionSetoid {I : Type*} (i₁ i₂ : I) : Setoid I where
  r a b := a = b ∨ (a = i₁ ∧ b = i₂) ∨ (a = i₂ ∧ b = i₁)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> aesop
      trans := by rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ <;> aesop }

/-- Pairwise non-collision Zariski open `U_{i₁ ≠ i₂}` inside `relConfigSpace f I`. -/
noncomputable def pairDisjointOpenOfHom {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsSeparated f] {I : Type*} [Finite I] (i₁ i₂ : I) :
    (relConfigSpace f I).Opens :=
  let q : SurjectionQuotient I := SurjectionQuotient.ofSetoid (pairCollisionSetoid i₁ i₂)
  have hci : IsClosedImmersion (relConfigDiag f q.proj) :=
    isClosedImmersion_relConfigDiag f Quot.exists_rep
  ⟨(Set.range (relConfigDiag f q.proj).base)ᶜ, hci.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- Fiberwise-disjoint Zariski open locus `U^(π)` for any separated `k`-scheme morphism `f`. -/
noncomputable def disjointComplementOfHom {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsSeparated f] {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) :
    (relConfigSpace f I).Opens :=
  let _instFin : Fintype I := Fintype.ofFinite I
  let _instDec : DecidableEq J := Classical.decEq J
  Finset.univ.inf fun p : I × I ↦ if π p.1 = π p.2 then ⊤ else pairDisjointOpenOfHom f p.1 p.2

/-- Fiberwise-disjoint Zariski open locus `U^(π) ⊆ X^I` complementary to off-fiber diagonals. -/
noncomputable def disjointComplement {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) : (curvePower X I).Opens :=
  disjointComplementOfHom X.hom π

/-- Canonical open immersion `j^(π) : U^(π) ↪ X^I` of `disjointComplement X π`. -/
noncomputable abbrev disjointInclusion {k : Type u} [Field k] (X : SmoothCurve k)
    {I J : CategoryTheory.FinSetSurj.{v}} (π : I ⟶ J) :
    (disjointComplement X π).toScheme ⟶ curvePower X I := (disjointComplement X π).ι

/-- For the unique surjection `I ↠ {*}` to a singleton, `U^(I ↠ {*}) = X^I` (`⊤`). -/
@[simp, grind =] theorem disjointComplement_toPt {k : Type u} [Field k] (X : SmoothCurve k)
    (I : CategoryTheory.FinSetSurj.{v}) :
    disjointComplement X (CategoryTheory.FinSetSurj.toPt I) = ⊤ := by
  classical simp [disjointComplement, disjointComplementOfHom]

/-- Type of `Spec R`-valued `k`-points of a scheme morphism `f : Y ⟶ Spec k`. -/
@[ext] structure AlgSchemePoint {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (R : CommAlgCat.{u} k) where
  /-- Underlying scheme morphism `Spec R ⟶ Y`. -/
  mor : Spec (.of R) ⟶ Y
  /-- Compatibility with `Spec R ⟶ Spec k`. -/
  over_eq : mor ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))

/-- Functorial base-change of an `AlgSchemePoint` along `φ : R ⟶ S` in `CommAlgCat k`. -/
noncomputable def AlgSchemePoint.map {k : Type u} [Field k] {Y : Scheme.{u}}
    {f : Y ⟶ Spec (.of k)} {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (pt : AlgSchemePoint f R) : AlgSchemePoint f S where
  mor := Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ pt.mor
  over_eq := by
    rw [Category.assoc, pt.over_eq, ← Spec.map_comp]
    congr 1; ext a; exact φ.hom.commutes a

/-- Canonical bijection identifying `Spec R`-points of `X^I` over `Spec k` with `I`-tuples. -/
noncomputable def curvePowerPointEquiv {k : Type u} [Field k] (X : SmoothCurve k)
    (I : Type*) [Finite I] [Nonempty I] (R : CommAlgCat.{u} k) :
    AlgSchemePoint (relConfigHom X.hom I) R ≃ (I → AlgSchemePoint X.hom R) where
  toFun pt i := { mor := pt.mor ≫ relConfigProj X.hom I i,
                  over_eq := by rw [Category.assoc, relConfigProj_comp, pt.over_eq] }
  invFun tup :=
    { mor := relConfigLift X.hom (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        (fun i ↦ (tup i).mor) (fun i ↦ (tup i).over_eq)
      over_eq := relConfigLift_hom X.hom _ _ _ }
  left_inv pt := by
    ext1; exact relConfigSpace_hom_ext_of_nonempty fun i ↦ relConfigLift_proj X.hom _ _ _ i
  right_inv tup := by funext i; ext1; exact relConfigLift_proj X.hom _ _ _ i

/-- Functorial diagram `(FinSetSurj.Skeleton.{0})ᵒᵖ ⥤ CommAlgCat k ⥤ Type u` of strata `X^I`. -/
noncomputable def ranPrestackDiagram {k : Type u} [Field k] (X : SmoothCurve k) :
    (CategoryTheory.FinSetSurj.Skeleton.{0})ᵒᵖ ⥤ (CommAlgCat.{u} k ⥤ Type u) where
  obj I :=
    { obj R := AlgSchemePoint
        (relConfigHom X.hom (CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}.obj I.unop : Type u)) R
      map φ := ↾AlgSchemePoint.map φ
      map_id _ := ConcreteCategory.hom_ext (C := Type u) _ _ fun pt ↦ AlgSchemePoint.ext <| by
        change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ pt.mor = pt.mor
        rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      map_comp φ ψ := ConcreteCategory.hom_ext (C := Type u) _ _ fun pt ↦ AlgSchemePoint.ext <| by
        change Spec.map (CommRingCat.ofHom (ψ.hom.toRingHom.comp φ.hom.toRingHom)) ≫ pt.mor =
          Spec.map (CommRingCat.ofHom ψ.hom.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ pt.mor)
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] }
  map π :=
    { app _ := ↾fun pt ↦
        { mor := pt.mor ≫
            diagonalEmbedding X (CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}.map π.unop)
          over_eq := by rw [Category.assoc, diagonalEmbedding_def, relConfigDiag_hom, pt.over_eq] }
      naturality _ _ _ := ConcreteCategory.hom_ext (C := Type u) _ _ fun _ ↦
        AlgSchemePoint.ext (Category.assoc _ _ _) }
  map_id I := NatTrans.ext <| funext fun _ ↦
    ConcreteCategory.hom_ext (C := Type u) _ _ fun pt ↦ AlgSchemePoint.ext <| by
      change pt.mor ≫
        diagonalEmbedding X (CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}.map (𝟙 I.unop)) = pt.mor
      rw [CategoryTheory.Functor.map_id, diagonalEmbedding_id, Category.comp_id]
  map_comp f g := NatTrans.ext <| funext fun _ ↦
    ConcreteCategory.hom_ext (C := Type u) _ _ fun pt ↦ AlgSchemePoint.ext <| by
      change pt.mor ≫ diagonalEmbedding X
        (CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}.map (g.unop ≫ f.unop)) =
        (pt.mor ≫ diagonalEmbedding X (CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}.map f.unop)) ≫
          diagonalEmbedding X (CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}.map g.unop)
      rw [CategoryTheory.Functor.map_comp, diagonalEmbedding_comp, Category.assoc]

/-- The Beilinson–Drinfeld Ran prestack `Ran(X) = colim_{I ∈ (FinSet_≠∅^surj)^op} X^I`. -/
noncomputable def RanPrestack {k : Type u} [Field k] (X : SmoothCurve k) :
    CommAlgCat.{u} k ⥤ Type u := Limits.colimit (ranPrestackDiagram X)

/-- Definitional unfolding of `RanPrestack`. -/
lemma ranPrestack_def {k : Type u} [Field k] (X : SmoothCurve k) :
    RanPrestack X = Limits.colimit (ranPrestackDiagram X) := rfl

/-- Universal functor-of-points identification `(RanPrestack X).obj R ≃ RanSpace (X(R))`. -/
noncomputable def ranPrestackObjEquivRanSpace {k : Type u} [Field k] (X : SmoothCurve k)
    (R : CommAlgCat.{u} k) :
    (RanPrestack X).obj R ≃ RanSpace (AlgSchemePoint X.hom R) := by
  let D : (CategoryTheory.FinSetSurj.Skeleton.{0})ᵒᵖ ⥤ Type u :=
    ranPrestackDiagram X ⋙ (evaluation (CommAlgCat.{u} k) (Type u)).obj R
  let eColim : (RanPrestack X).obj R ≅ Limits.colimit D :=
    Limits.colimitObjIsoColimitCompEvaluation (ranPrestackDiagram X) R
  let skelEq := CategoryTheory.FinSetSurj.Skeleton.equivalence.{0, u}
  let F₀ := CategoryTheory.FinSetSurj.Skeleton.incl.{0, u}
  let coconeToRan : Cocone D :=
    { pt := RanSpace (AlgSchemePoint X.hom R)
      ι :=
        { app := fun I ↦ ↾fun pt ↦
            configToRan (curvePowerPointEquiv X (F₀.obj I.unop : Type u) R pt)
          naturality := fun {I J} π ↦ ConcreteCategory.hom_ext (C := Type u) _ _ fun pt ↦ by
            change configToRan (curvePowerPointEquiv X (F₀.obj J.unop : Type u) R
                ⟨pt.mor ≫ diagonalEmbedding X (F₀.map π.unop), _⟩) =
              configToRan (curvePowerPointEquiv X (F₀.obj I.unop : Type u) R pt)
            have hdiag : curvePowerPointEquiv X (F₀.obj J.unop : Type u) R
                ⟨pt.mor ≫ diagonalEmbedding X (F₀.map π.unop),
                  by rw [Category.assoc, diagonalEmbedding_def, relConfigDiag_hom, pt.over_eq]⟩ =
                configDiag (F₀.map π.unop)
                  (curvePowerPointEquiv X (F₀.obj I.unop : Type u) R pt) := by
              funext j; ext1
              change (pt.mor ≫ diagonalEmbedding X (F₀.map π.unop)) ≫
                  relConfigProj X.hom (F₀.obj J.unop : Type u) j =
                pt.mor ≫ relConfigProj X.hom (F₀.obj I.unop : Type u) (F₀.map π.unop j)
              rw [Category.assoc, diagonalEmbedding_proj]
            rw [hdiag]
            exact configToRan_configDiag (CategoryTheory.FinSetSurj.surjective _) _ } }
  let toRan : Limits.colimit D → RanSpace (AlgSchemePoint X.hom R) :=
    Limits.colimit.desc D coconeToRan
  let β : ∀ (I : CategoryTheory.FinSetSurj.{u}),
      (I → AlgSchemePoint X.hom R) → Limits.colimit D := fun I tup ↦
    let I₀ := skelEq.inverse.obj I
    Limits.colimit.ι D (op I₀)
      ((curvePowerPointEquiv X (F₀.obj I₀ : Type u) R).symm (tup ∘ (skelEq.counitIso.app I).hom))
  have hβ : ∀ {I J : CategoryTheory.FinSetSurj.{u}} (ϕ : I ⟶ J)
      (tup : J → AlgSchemePoint X.hom R), β I (configDiag ϕ tup) = β J tup := by
    intro I J ϕ tup
    let I₀ := skelEq.inverse.obj I
    let J₀ := skelEq.inverse.obj J
    let fI : F₀.obj I₀ ⟶ I := (skelEq.counitIso.app I).hom
    let fJ : F₀.obj J₀ ⟶ J := (skelEq.counitIso.app J).hom
    let ψ : I₀ ⟶ J₀ := skelEq.inverse.map ϕ
    have hnat : D.map ψ.op ≫ Limits.colimit.ι D (op I₀) = Limits.colimit.ι D (op J₀) :=
      Limits.colimit.w D ψ.op
    let qJ : D.obj (op J₀) := (curvePowerPointEquiv X (F₀.obj J₀ : Type u) R).symm (tup ∘ fJ)
    have hpt : D.map ψ.op qJ =
        (curvePowerPointEquiv X (F₀.obj I₀ : Type u) R).symm (configDiag ϕ tup ∘ fI) := by
      apply (curvePowerPointEquiv X (F₀.obj I₀ : Type u) R).injective
      rw [Equiv.apply_symm_apply]; funext i; ext1
      change (qJ.mor ≫ diagonalEmbedding X (F₀.map ψ)) ≫
          relConfigProj X.hom (F₀.obj I₀ : Type u) i = (tup (ϕ (fI i))).mor
      rw [Category.assoc, diagonalEmbedding_proj]
      change (relConfigLift X.hom (Spec.map (CommRingCat.ofHom (algebraMap k R)))
          (fun j : (F₀.obj J₀ : Type u) ↦ (tup (fJ j)).mor) _) ≫
          relConfigProj X.hom (F₀.obj J₀ : Type u) (F₀.map ψ i) = (tup (ϕ (fI i))).mor
      rw [relConfigLift_proj X.hom _ _ _ (F₀.map ψ i)]
      exact congrArg (fun j ↦ (tup j).mor)
        (congrFun (congrArg Subtype.val (skelEq.counitIso.hom.naturality ϕ)) i)
    have hw : Limits.colimit.ι D (op I₀) (D.map ψ.op qJ) = Limits.colimit.ι D (op J₀) qJ := by
      have hc := ConcreteCategory.congr_hom hnat qJ
      simpa only [ConcreteCategory.comp_apply] using hc
    exact (congrArg (Limits.colimit.ι D (op I₀)) hpt.symm).trans hw
  refine eColim.toEquiv.trans
    { toFun := toRan
      invFun := RanSpace.desc β
      left_inv := fun z ↦ by
        obtain ⟨Iop, pt, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
          (Limits.colimit.isColimit D) z
        change RanSpace.desc β ((Limits.colimit.ι D Iop ≫ Limits.colimit.desc D coconeToRan) pt) =
          Limits.colimit.ι D Iop pt
        rw [Limits.colimit.ι_desc]
        change RanSpace.desc β
          (configToRan (curvePowerPointEquiv X (F₀.obj Iop.unop : Type u) R pt)) = _
        rw [RanSpace.desc_configToRan hβ]
        let I := F₀.obj Iop.unop
        let I₀ := skelEq.inverse.obj I
        let fCounit : F₀.obj I₀ ⟶ I := (skelEq.counitIso.app I).hom
        let eUnit : Iop.unop ≅ I₀ := skelEq.unitIso.app Iop.unop
        have hnat : D.map eUnit.hom.op ≫ Limits.colimit.ι D Iop = Limits.colimit.ι D (op I₀) :=
          Limits.colimit.w D eUnit.hom.op
        let q : D.obj (op I₀) := (curvePowerPointEquiv X (F₀.obj I₀ : Type u) R).symm
          (curvePowerPointEquiv X (I : Type u) R pt ∘ fCounit)
        have hpt : D.map eUnit.hom.op q = pt := by
          apply (curvePowerPointEquiv X (I : Type u) R).injective; funext i; ext1
          exact (Category.assoc _ _ _).trans
            ((congrArg (q.mor ≫ ·) (diagonalEmbedding_proj X (F₀.map eUnit.hom) i)).trans
              ((relConfigLift_proj X.hom _ _ _ (F₀.map eUnit.hom i)).trans
                (congrArg (fun j ↦ pt.mor ≫ relConfigProj X.hom (I : Type u) j)
                  (congrFun (congrArg Subtype.val (skelEq.functor_unitIso_comp Iop.unop)) i))))
        have hw : Limits.colimit.ι D (op I₀) q = Limits.colimit.ι D Iop (D.map eUnit.hom.op q) := by
          have hc := (ConcreteCategory.congr_hom hnat q).symm
          simpa only [ConcreteCategory.comp_apply] using hc
        exact hw.trans (congrArg (Limits.colimit.ι D Iop) hpt)
      right_inv := fun S ↦ by
        obtain ⟨I, tup, rfl⟩ := exists_configToRan_eq S
        rw [RanSpace.desc_configToRan hβ]
        change (Limits.colimit.ι D (op (skelEq.inverse.obj I)) ≫
          Limits.colimit.desc D coconeToRan) _ = _
        rw [Limits.colimit.ι_desc]
        change configToRan (curvePowerPointEquiv X (F₀.obj (skelEq.inverse.obj I) : Type u) R
          ((curvePowerPointEquiv X (F₀.obj (skelEq.inverse.obj I) : Type u) R).symm
            (tup ∘ (skelEq.counitIso.app I).hom))) = configToRan tup
        rw [Equiv.apply_symm_apply]
        exact configToRan_configDiag
          (CategoryTheory.FinSetSurj.surjective (skelEq.counitIso.app I).hom) tup }

/-! ### 3. Quasi-Coherent Left & Right `D_X`-Modules and Canonical Bundle Side-Changing -/

section CurveDModules

/-- A quasi-coherent left `D_X`-module on a smooth curve `X` over `k`. -/
structure LeftDModule {k : Type u} [Field k] (X : SmoothCurve k) where
  /-- Chart module `F(C)` of sections over `C`. -/
  sections : X.EtaleCoordChart → Type u
  /-- Additive group structure on `F(C)`. -/
  [addCommGroup : ∀ C, AddCommGroup (sections C)]
  /-- `C.Ring`-module structure on `F(C)`. -/
  [moduleRing : ∀ C, Module C.Ring (sections C)]
  /-- Base `k`-vector space structure on `F(C)`. -/
  [moduleBase : ∀ C, Module k (sections C)]
  /-- Scalar tower compatibility `k → C.Ring → F(C)`. -/
  [scalarTower : ∀ C, IsScalarTower k C.Ring (sections C)]
  /-- Left connection action `∇_C` of `C.derivation` on `F(C)`. -/
  coordAction : ∀ C : X.EtaleCoordChart, Module.End k (sections C)
  /-- Left Leibniz rule `∇_{∂_t}(a • m) = (∂_t a) • m + a • ∇_{∂_t}(m)`. -/
  coordAction_leibniz : ∀ (C : X.EtaleCoordChart) (a : C.Ring) (m : sections C),
    coordAction C (a • m) = (C.derivation a) • m + a • coordAction C m
  /-- Restriction maps along coordinate-preserving chart refinements `C₁ ≤ C₂`. -/
  res : ∀ {C₁ C₂ : X.EtaleCoordChart}, SmoothCurve.CoordChartRefinement C₁ C₂ →
    sections C₂ →ₗ[k] sections C₁
  /-- `O_X`-semilinearity of chart restrictions. -/
  res_smul : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (a : C₂.Ring) (m : sections C₂), res h (a • m) = h.resAlgHom a • res h m
  /-- Compatibility of chart restrictions with `coordAction`. -/
  res_coordAction : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (m : sections C₂), res h (coordAction C₂ m) = coordAction C₁ (res h m)
  /-- Identity chart restriction law. -/
  res_id : ∀ (C : X.EtaleCoordChart) (h : SmoothCurve.CoordChartRefinement C C),
    res h = LinearMap.id
  /-- Composition chart restriction law. -/
  res_comp : ∀ {C₁ C₂ C₃ : X.EtaleCoordChart} (h₁₂ : SmoothCurve.CoordChartRefinement C₁ C₂)
    (h₂₃ : SmoothCurve.CoordChartRefinement C₂ C₃) (h₁₃ : SmoothCurve.CoordChartRefinement C₁ C₃),
    res h₁₃ = (res h₁₂).comp (res h₂₃)
  /-- Quasi-coherence along coordinate chart refinements (Stacks Project Tag 01BH). -/
  isQuasicoherent : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂),
    let _instAlg : Algebra C₂.Ring C₁.Ring := h.resAlgHom.toRingHom.toAlgebra
    let _instMod : Module C₂.Ring (sections C₁) :=
      Module.compHom (sections C₁) h.resAlgHom.toRingHom
    have _instTower : IsScalarTower C₂.Ring C₁.Ring (sections C₁) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    Function.Bijective (LinearMap.liftBaseChange C₁.Ring
      { toFun := res h, map_add' := (res h).map_add', map_smul' := res_smul h })

attribute [instance] LeftDModule.addCommGroup LeftDModule.moduleRing LeftDModule.moduleBase
  LeftDModule.scalarTower

/-- Morphism of quasi-coherent left `D_X`-modules on `X`. -/
@[ext] structure LeftDModule.Hom {k : Type u} [Field k] {X : SmoothCurve k}
    (F G : LeftDModule X) where
  /-- Underlying `C.Ring`-linear map on each étale chart `C`. -/
  app : ∀ C : X.EtaleCoordChart, F.sections C →ₗ[C.Ring] G.sections C
  /-- Horizontality with respect to `coordAction`. -/
  comm_coordAction : ∀ (C : X.EtaleCoordChart) (m : F.sections C),
    app C (F.coordAction C m) = G.coordAction C (app C m)
  /-- Naturality with respect to chart refinements. -/
  naturality : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (m : F.sections C₂), app C₁ (F.res h m) = G.res h (app C₂ m)

instance instCategoryLeftDModule {k : Type u} [Field k] (X : SmoothCurve k) :
    Category (LeftDModule X) where
  Hom F G := LeftDModule.Hom F G
  id _ := { app := fun _ ↦ LinearMap.id, comm_coordAction := fun _ _ ↦ rfl,
            naturality := fun _ _ ↦ rfl }
  comp φ ψ :=
    { app := fun C ↦ (ψ.app C).comp (φ.app C)
      comm_coordAction := fun C m ↦ by
        simp only [LinearMap.comp_apply, φ.comm_coordAction, ψ.comm_coordAction]
      naturality := fun h m ↦ by simp only [LinearMap.comp_apply, φ.naturality, ψ.naturality] }

@[simp] lemma LeftDModule.id_app {k : Type u} [Field k] {X : SmoothCurve k}
    (F : LeftDModule X) (C : X.EtaleCoordChart) : (𝟙 F : F ⟶ F).app C = LinearMap.id := rfl

@[simp] lemma LeftDModule.comp_app {k : Type u} [Field k] {X : SmoothCurve k}
    {F G H : LeftDModule X} (φ : F ⟶ G) (ψ : G ⟶ H) (C : X.EtaleCoordChart) :
    (φ ≫ ψ).app C = (ψ.app C).comp (φ.app C) := rfl

@[ext] lemma LeftDModule.hom_ext {k : Type u} [Field k] {X : SmoothCurve k}
    {F G : LeftDModule X} {φ ψ : F ⟶ G} (h : ∀ C, φ.app C = ψ.app C) : φ = ψ :=
  LeftDModule.Hom.ext (funext h)

/-- Canonical unit left `D_X`-module `O_X` on a smooth curve `X`. -/
noncomputable def unitLeftDModule {k : Type u} [Field k] (X : SmoothCurve k) :
    LeftDModule X where
  sections C := C.Ring
  coordAction C := C.derivation.toLinearMap
  coordAction_leibniz C a b := by
    change C.derivation (a * b) = C.derivation a * b + a * C.derivation b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]
  res h := h.resAlgHom.toLinearMap
  res_smul h a b := map_mul h.resAlgHom a b
  res_coordAction h a := h.resAlgHom_derivation a
  res_id C h := by
    ext a; change (X.carrier.presheaf.map (homOfLE h.le).op).hom a = a
    rw [Subsingleton.elim (homOfLE h.le) (𝟙 C.openSet.1), op_id, CategoryTheory.Functor.map_id]; rfl
  res_comp h₁₂ h₂₃ h₁₃ := by
    ext a
    change (X.carrier.presheaf.map (homOfLE h₁₃.le).op).hom a =
      (X.carrier.presheaf.map (homOfLE h₁₂.le).op).hom
        ((X.carrier.presheaf.map (homOfLE h₂₃.le).op).hom a)
    rw [Subsingleton.elim (homOfLE h₁₃.le) (homOfLE h₁₂.le ≫ homOfLE h₂₃.le), op_comp,
      CategoryTheory.Functor.map_comp]; rfl
  isQuasicoherent {C₁ C₂} h := by
    let instAlg : Algebra C₂.Ring C₁.Ring := h.resAlgHom.toRingHom.toAlgebra
    let instMod : Module C₂.Ring C₁.Ring := Algebra.toModule
    have instTow : IsScalarTower C₂.Ring C₁.Ring C₁.Ring :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine Function.bijective_iff_has_inverse.mpr ⟨fun a ↦ a ⊗ₜ[C₂.Ring] (1 : C₂.Ring), ?_, ?_⟩
    · intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        change (a * h.resAlgHom b) ⊗ₜ[C₂.Ring] (1 : C₂.Ring) = a ⊗ₜ[C₂.Ring] b
        have hb : a * h.resAlgHom b = b • a := by change a * h.resAlgHom b = h.resAlgHom b * a; ring
        rw [hb, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
    · intro a; change a * h.resAlgHom 1 = a; rw [map_one, mul_one]

/-- A quasi-coherent right `D_X`-module on a smooth curve `X` over `k` (`M(X) = Mod_r(D_X)`). -/
structure RightDModule {k : Type u} [Field k] (X : SmoothCurve k) where
  /-- Chart module `M(C)` of sections over `C`. -/
  sections : X.EtaleCoordChart → Type u
  /-- Additive group structure on `M(C)`. -/
  [addCommGroup : ∀ C, AddCommGroup (sections C)]
  /-- `C.Ring`-module structure on `M(C)`. -/
  [moduleRing : ∀ C, Module C.Ring (sections C)]
  /-- Base `k`-vector space structure on `M(C)`. -/
  [moduleBase : ∀ C, Module k (sections C)]
  /-- Scalar tower compatibility `k → C.Ring → M(C)`. -/
  [scalarTower : ∀ C, IsScalarTower k C.Ring (sections C)]
  /-- Right action `(· ∂_t)` of `C.derivation` on `M(C)`. -/
  rightCoordAction : ∀ C : X.EtaleCoordChart, Module.End k (sections C)
  /-- Right Leibniz rule `(a • m) · ∂_t = a • (m · ∂_t) - (∂_t a) • m`. -/
  rightCoordAction_leibniz : ∀ (C : X.EtaleCoordChart) (a : C.Ring) (m : sections C),
    rightCoordAction C (a • m) = a • rightCoordAction C m - (C.derivation a) • m
  /-- Restriction maps along coordinate-preserving chart refinements `C₁ ≤ C₂`. -/
  res : ∀ {C₁ C₂ : X.EtaleCoordChart}, SmoothCurve.CoordChartRefinement C₁ C₂ →
    sections C₂ →ₗ[k] sections C₁
  /-- `O_X`-semilinearity of chart restrictions. -/
  res_smul : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (a : C₂.Ring) (m : sections C₂), res h (a • m) = h.resAlgHom a • res h m
  /-- Compatibility of chart restrictions with `rightCoordAction`. -/
  res_rightCoordAction : ∀ {C₁ C₂ : X.EtaleCoordChart}
    (h : SmoothCurve.CoordChartRefinement C₁ C₂) (m : sections C₂),
    res h (rightCoordAction C₂ m) = rightCoordAction C₁ (res h m)
  /-- Identity chart restriction law. -/
  res_id : ∀ (C : X.EtaleCoordChart) (h : SmoothCurve.CoordChartRefinement C C),
    res h = LinearMap.id
  /-- Composition chart restriction law. -/
  res_comp : ∀ {C₁ C₂ C₃ : X.EtaleCoordChart} (h₁₂ : SmoothCurve.CoordChartRefinement C₁ C₂)
    (h₂₃ : SmoothCurve.CoordChartRefinement C₂ C₃) (h₁₃ : SmoothCurve.CoordChartRefinement C₁ C₃),
    res h₁₃ = (res h₁₂).comp (res h₂₃)
  /-- Quasi-coherence along coordinate chart refinements (Stacks Project Tag 01BH). -/
  isQuasicoherent : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂),
    let _instAlg : Algebra C₂.Ring C₁.Ring := h.resAlgHom.toRingHom.toAlgebra
    let _instMod : Module C₂.Ring (sections C₁) :=
      Module.compHom (sections C₁) h.resAlgHom.toRingHom
    have _instTower : IsScalarTower C₂.Ring C₁.Ring (sections C₁) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    Function.Bijective (LinearMap.liftBaseChange C₁.Ring
      { toFun := res h, map_add' := (res h).map_add', map_smul' := res_smul h })

attribute [instance] RightDModule.addCommGroup RightDModule.moduleRing RightDModule.moduleBase
  RightDModule.scalarTower

/-- Morphism of quasi-coherent right `D_X`-modules on `X`. -/
@[ext] structure RightDModule.Hom {k : Type u} [Field k] {X : SmoothCurve k}
    (M N : RightDModule X) where
  /-- Underlying `C.Ring`-linear map on each étale chart `C`. -/
  app : ∀ C : X.EtaleCoordChart, M.sections C →ₗ[C.Ring] N.sections C
  /-- Compatibility with `rightCoordAction`. -/
  comm_rightCoordAction : ∀ (C : X.EtaleCoordChart) (m : M.sections C),
    app C (M.rightCoordAction C m) = N.rightCoordAction C (app C m)
  /-- Naturality with respect to chart refinements. -/
  naturality : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (m : M.sections C₂), app C₁ (M.res h m) = N.res h (app C₂ m)

instance instCategoryRightDModule {k : Type u} [Field k] (X : SmoothCurve k) :
    Category (RightDModule X) where
  Hom M N := RightDModule.Hom M N
  id _ := { app := fun _ ↦ LinearMap.id, comm_rightCoordAction := fun _ _ ↦ rfl,
            naturality := fun _ _ ↦ rfl }
  comp φ ψ :=
    { app := fun C ↦ (ψ.app C).comp (φ.app C)
      comm_rightCoordAction := fun C m ↦ by
        simp only [LinearMap.comp_apply, φ.comm_rightCoordAction, ψ.comm_rightCoordAction]
      naturality := fun h m ↦ by simp only [LinearMap.comp_apply, φ.naturality, ψ.naturality] }

@[simp] lemma RightDModule.id_app {k : Type u} [Field k] {X : SmoothCurve k}
    (M : RightDModule X) (C : X.EtaleCoordChart) : (𝟙 M : M ⟶ M).app C = LinearMap.id := rfl

@[simp] lemma RightDModule.comp_app {k : Type u} [Field k] {X : SmoothCurve k}
    {M N P : RightDModule X} (φ : M ⟶ N) (ψ : N ⟶ P) (C : X.EtaleCoordChart) :
    (φ ≫ ψ).app C = (ψ.app C).comp (φ.app C) := rfl

@[ext] lemma RightDModule.hom_ext {k : Type u} [Field k] {X : SmoothCurve k}
    {M N : RightDModule X} {φ ψ : M ⟶ N} (h : ∀ C, φ.app C = ψ.app C) : φ = ψ :=
  RightDModule.Hom.ext (funext h)

/-- Side-changing functor `F^l ↦ F^r = F^l ⊗_{O_X} ω_X` from left to right `D_X`-modules. -/
noncomputable def sideChangeToRight {k : Type u} [Field k] (X : SmoothCurve k) :
    LeftDModule X ⥤ RightDModule X where
  obj F :=
    { sections := F.sections
      rightCoordAction := fun C ↦ -F.coordAction C
      rightCoordAction_leibniz := fun C a m ↦ by
        change -(F.coordAction C (a • m)) = a • (-F.coordAction C m) - (C.derivation a) • m
        rw [F.coordAction_leibniz, neg_add, smul_neg, sub_eq_add_neg, add_comm]
      res := F.res, res_smul := F.res_smul
      res_rightCoordAction := fun h m ↦ by
        change F.res h (-F.coordAction _ m) = -F.coordAction _ (F.res h m)
        rw [map_neg, F.res_coordAction]
      res_id := F.res_id, res_comp := F.res_comp, isQuasicoherent := F.isQuasicoherent }
  map φ :=
    { app := φ.app
      comm_rightCoordAction := fun C m ↦ by dsimp; rw [map_neg, φ.comm_coordAction]
      naturality := φ.naturality }

/-- Inverse side-changing functor `M ↦ M^l = M ⊗_{O_X} ω_X⁻¹` from right to left `D_X`-modules. -/
noncomputable def sideChangeToLeft {k : Type u} [Field k] (X : SmoothCurve k) :
    RightDModule X ⥤ LeftDModule X where
  obj M :=
    { sections := M.sections
      coordAction := fun C ↦ -M.rightCoordAction C
      coordAction_leibniz := fun C a m ↦ by
        change -(M.rightCoordAction C (a • m)) =
          (C.derivation a) • m + a • (-M.rightCoordAction C m)
        rw [M.rightCoordAction_leibniz, neg_sub, smul_neg, sub_eq_add_neg]
      res := M.res, res_smul := M.res_smul
      res_coordAction := fun h m ↦ by
        change M.res h (-M.rightCoordAction _ m) = -M.rightCoordAction _ (M.res h m)
        rw [map_neg, M.res_rightCoordAction]
      res_id := M.res_id, res_comp := M.res_comp, isQuasicoherent := M.isQuasicoherent }
  map ψ :=
    { app := ψ.app
      comm_coordAction := fun C m ↦ by dsimp; rw [map_neg, ψ.comm_rightCoordAction]
      naturality := ψ.naturality }

/-- Canonical side-changing equivalence `Mod_l(D_X) ≌ Mod_r(D_X)` via twisting by `ω_X`. -/
noncomputable def sideChangeEquiv {k : Type u} [Field k] (X : SmoothCurve k) :
    LeftDModule X ≌ RightDModule X where
  functor := sideChangeToRight X
  inverse := sideChangeToLeft X
  unitIso := NatIso.ofComponents
    (fun F ↦
      { hom := { app := fun C ↦ LinearMap.id (R := C.Ring) (M := F.sections C),
                 comm_coordAction := fun C m ↦ by
                   change F.coordAction C m = - -F.coordAction C m
                   exact (neg_neg _).symm,
                 naturality := fun _ _ ↦ rfl }
        inv := { app := fun C ↦ LinearMap.id (R := C.Ring) (M := F.sections C),
                 comm_coordAction := fun C m ↦ by
                   change - -F.coordAction C m = F.coordAction C m
                   exact neg_neg _,
                 naturality := fun _ _ ↦ rfl } })
  counitIso := NatIso.ofComponents
    (fun M ↦
      { hom := { app := fun C ↦ LinearMap.id (R := C.Ring) (M := M.sections C),
                 comm_rightCoordAction := fun C m ↦ by
                   change - -M.rightCoordAction C m = M.rightCoordAction C m
                   exact neg_neg _,
                 naturality := fun _ _ ↦ rfl }
        inv := { app := fun C ↦ LinearMap.id (R := C.Ring) (M := M.sections C),
                 comm_rightCoordAction := fun C m ↦ by
                   change M.rightCoordAction C m = - -M.rightCoordAction C m
                   exact (neg_neg _).symm,
                 naturality := fun _ _ ↦ rfl } })

/-- Canonical right `D_X`-module `ω_X = Ω¹_{X/k}` on a smooth curve `X`. -/
noncomputable def canonicalRightDModule {k : Type u} [Field k] (X : SmoothCurve k) :
    RightDModule X := (sideChangeToRight X).obj (unitLeftDModule X)

end CurveDModules

/-! ### 4. Cousin Residue Exact Sequence and Borcherds–Cauchy Three-Point Identity -/

section CousinExactSequence

/-- Submodule `k[z] ⊆ k[z, z⁻¹]` of regular Laurent polynomials along the diagonal `z = 0`. -/
noncomputable def regularLaurentSubmodule (k : Type u) [CommRing k] :
    Submodule (Polynomial k) (LaurentPolynomial k) where
  carrier := Set.range (Polynomial.toLaurent (R := k))
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ p q⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' p _ := by
    rintro ⟨q, rfl⟩
    exact ⟨p * q, by rw [map_mul, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent]⟩

/-- Scalar tower `k → k[z] → k[z, z⁻¹]`. -/
lemma isScalarTower_poly_laurent (k : Type u) [CommRing k] :
    IsScalarTower k (Polynomial k) (LaurentPolynomial k) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq, Polynomial.toLaurent_C]
    rfl

/-- Quotient `k[z]`-module `k[z, z⁻¹] / k[z]` of principal parts along the diagonal. -/
def LaurentPrincipalParts (k : Type u) [CommRing k] : Type u :=
  LaurentPolynomial k ⧸ regularLaurentSubmodule k

noncomputable instance instAddCommGroupLaurentPrincipalParts (k : Type u) [CommRing k] :
    AddCommGroup (LaurentPrincipalParts k) :=
  Submodule.Quotient.addCommGroup (regularLaurentSubmodule k)

noncomputable instance instModulePolyLaurentPrincipalParts (k : Type u) [CommRing k] :
    Module (Polynomial k) (LaurentPrincipalParts k) :=
  Submodule.Quotient.module (regularLaurentSubmodule k)

noncomputable instance instModuleBaseLaurentPrincipalParts (k : Type u) [CommRing k] :
    Module k (LaurentPrincipalParts k) :=
  have _instTower := isScalarTower_poly_laurent k
  Submodule.Quotient.module' (regularLaurentSubmodule k)

instance instIsScalarTowerLaurentPrincipalParts (k : Type u) [CommRing k] :
    IsScalarTower k (Polynomial k) (LaurentPrincipalParts k) :=
  have _instTower := isScalarTower_poly_laurent k
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (regularLaurentSubmodule k) x
    exact (Submodule.Quotient.mk_smul (regularLaurentSubmodule k) _ f).symm.trans
      ((congrArg (Submodule.Quotient.mk (p := regularLaurentSubmodule k))
        (algebraMap_smul (Polynomial k) c f)).trans
        (Submodule.Quotient.mk_smul (regularLaurentSubmodule k) c f))

private noncomputable def laurentPosRetract (k : Type u) [CommRing k] :
    LaurentPolynomial k →ₗ[k] Polynomial k where
  toFun := LaurentPolynomial.trunc
  map_add' := map_add LaurentPolynomial.trunc
  map_smul' r f := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [LaurentPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, LaurentPolynomial.trunc_C_mul_T,
        LaurentPolynomial.trunc_C_mul_T, RingHom.id_apply]
      split_ifs <;> simp [Polynomial.smul_monomial]

private noncomputable def laurentNegProj (k : Type u) [CommRing k] :
    LaurentPolynomial k →ₗ[k] LaurentPolynomial k :=
  LinearMap.id - (Polynomial.toLaurentAlg (R := k)).toLinearMap.comp (laurentPosRetract k)

private noncomputable def liftLaurentPrincipal {k W : Type u} [CommRing k] [AddCommGroup W]
    [Module k W] (g : LaurentPolynomial k →ₗ[k] W)
    (hg : ∀ p : Polynomial k, g (Polynomial.toLaurent p) = 0) :
    LaurentPrincipalParts k →ₗ[k] W where
  toFun := QuotientAddGroup.lift (regularLaurentSubmodule k).toAddSubgroup g.toAddMonoidHom <| by
    rintro _ ⟨p, rfl⟩; exact hg p
  map_add' x y := map_add (QuotientAddGroup.lift (regularLaurentSubmodule k).toAddSubgroup
    g.toAddMonoidHom _) x y
  map_smul' c x := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (regularLaurentSubmodule k) x
    exact g.map_smul c f

private noncomputable def laurentPrincipalSection (k : Type u) [CommRing k] :
    LaurentPrincipalParts k →ₗ[k] LaurentPolynomial k :=
  liftLaurentPrincipal (laurentNegProj k) fun p ↦ by
    change Polynomial.toLaurent p -
      Polynomial.toLaurent (LaurentPolynomial.trunc (Polynomial.toLaurent p)) = 0
    rw [Polynomial.trunc_toLaurent, sub_self]

/-- Base `k`-linear quotient map `k[z, z⁻¹] →ₗ[k] k[z, z⁻¹] / k[z]`. -/
noncomputable def laurentMkQBase (k : Type u) [CommRing k] :
    LaurentPolynomial k →ₗ[k] LaurentPrincipalParts k :=
  have _instTower := isScalarTower_poly_laurent k
  (regularLaurentSubmodule k).mkQ.restrictScalars k

private lemma mkQ_comp_laurentPrincipalSection (k : Type u) [CommRing k] :
    (laurentMkQBase k).comp (laurentPrincipalSection k) = LinearMap.id := by
  apply LinearMap.ext; intro x
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (regularLaurentSubmodule k) x
  change Submodule.Quotient.mk (p := regularLaurentSubmodule k)
    (f - Polynomial.toLaurent (laurentPosRetract k f)) =
    Submodule.Quotient.mk (p := regularLaurentSubmodule k) f
  rw [Submodule.Quotient.eq]
  exact ⟨-laurentPosRetract k f, by simp⟩

private lemma toLaurent_retract_add_section_mkQ (k : Type u) [CommRing k] :
    ((Polynomial.toLaurentAlg (R := k)).toLinearMap.comp (laurentPosRetract k)) +
      (laurentPrincipalSection k).comp (laurentMkQBase k) = LinearMap.id := by
  apply LinearMap.ext; intro f
  change Polynomial.toLaurent (laurentPosRetract k f) +
    (f - Polynomial.toLaurent (laurentPosRetract k f)) = f
  abel

/-- Canonical `k[z]`-linear inclusion `k[z] ⊗_k V → k[z, z⁻¹] ⊗_k V` along the diagonal. -/
noncomputable def cousinInclusionLinearMap (k : Type u) [CommRing k] (V : Type u)
    [AddCommGroup V] [Module k V] :
    have _instTower := isScalarTower_poly_laurent k
    (Polynomial k ⊗[k] V) →ₗ[Polynomial k] (LaurentPolynomial k ⊗[k] V) :=
  let _instTower := isScalarTower_poly_laurent k
  { toFun := LinearMap.rTensor V (Polynomial.toLaurentAlg (R := k)).toLinearMap
    map_add' := map_add _
    map_smul' := fun p x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul q v =>
        change Polynomial.toLaurent (p * q) ⊗ₜ[k] v = (p • Polynomial.toLaurent q) ⊗ₜ[k] v
        rw [map_mul, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent]
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

/-- Canonical `k[z]`-linear Cousin residue projection `k[z, z⁻¹] ⊗_k V → (k[z, z⁻¹] / k[z]) ⊗_k V`
onto Kashiwara normal jets. -/
noncomputable def cousinResidueLinearMap (k : Type u) [CommRing k] (V : Type u)
    [AddCommGroup V] [Module k V] :
    have _instTower := isScalarTower_poly_laurent k
    (LaurentPolynomial k ⊗[k] V) →ₗ[Polynomial k] (LaurentPrincipalParts k ⊗[k] V) :=
  let _instTower := isScalarTower_poly_laurent k
  { toFun := LinearMap.rTensor V (laurentMkQBase k)
    map_add' := map_add _
    map_smul' := fun p x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

/-- Short complex `0 → k[z] ⊗_k V → k[z, z⁻¹] ⊗_k V → (k[z, z⁻¹] / k[z]) ⊗_k V → 0` in
`ModuleCat k[z]`. -/
noncomputable def cousinChartShortComplex (k : Type u) [CommRing k] (V : Type u)
    [AddCommGroup V] [Module k V] : ShortComplex (ModuleCat.{u} (Polynomial k)) :=
  let _instTower := isScalarTower_poly_laurent k
  ShortComplex.mk
    (ModuleCat.ofHom (cousinInclusionLinearMap k V))
    (ModuleCat.ofHom (cousinResidueLinearMap k V))
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change LinearMap.rTensor V (laurentMkQBase k)
        (LinearMap.rTensor V (Polynomial.toLaurentAlg (R := k)).toLinearMap x) = 0
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have hcomp : (laurentMkQBase k).comp (Polynomial.toLaurentAlg (R := k)).toLinearMap = 0 :=
        LinearMap.ext fun p ↦
          (Submodule.Quotient.mk_eq_zero (regularLaurentSubmodule k)).mpr ⟨p, rfl⟩
      rw [hcomp, LinearMap.rTensor_zero, LinearMap.zero_apply])

/-- Short complex `0 → ω_X ⊠ M → j_* j*(ω_X ⊠ M) → Δ_! M → 0` over an étale chart `C`. -/
noncomputable def cousinResidueShortComplex {k : Type u} [Field k] (X : SmoothCurve k)
    (M : RightDModule X) (C : X.EtaleCoordChart) : ShortComplex (ModuleCat.{u} (Polynomial k)) :=
  cousinChartShortComplex k (M.sections C)

/-- **Cousin Residue Short Exact Sequence**: for every smooth separated curve `X` over `k`, every
right `D_X`-module `M`, and every étale coordinate chart `C`, the Cousin sequence
`0 → ω_X ⊠ M → j_* j^*(ω_X ⊠ M) → Δ_! M → 0` is short exact in `ModuleCat k[z]`. -/
theorem cousinResidue_shortExact {k : Type u} [Field k] (X : SmoothCurve k)
    (M : RightDModule X) (C : X.EtaleCoordChart) :
    (cousinResidueShortComplex X M C).ShortExact := by
  have instTow := isScalarTower_poly_laurent k
  let V := M.sections C
  have hinj : Function.Injective (cousinInclusionLinearMap k V) := fun x y hxy ↦ by
    have hret : LinearMap.rTensor V (laurentPosRetract k) (cousinInclusionLinearMap k V x) =
        LinearMap.rTensor V (laurentPosRetract k) (cousinInclusionLinearMap k V y) :=
      congrArg _ hxy
    have hid : (LinearMap.rTensor V (laurentPosRetract k)).comp
        (LinearMap.rTensor V (Polynomial.toLaurentAlg (R := k)).toLinearMap) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp]
      have : (laurentPosRetract k).comp (Polynomial.toLaurentAlg (R := k)).toLinearMap =
          LinearMap.id := LinearMap.ext Polynomial.trunc_toLaurent
      rw [this, LinearMap.rTensor_id]
    simpa using (LinearMap.congr_fun hid x).symm.trans (hret.trans (LinearMap.congr_fun hid y))
  have hsurj : Function.Surjective (cousinResidueLinearMap k V) := fun z ↦ by
    refine ⟨LinearMap.rTensor V (laurentPrincipalSection k) z, ?_⟩
    have hid : (LinearMap.rTensor V (laurentMkQBase k)).comp
        (LinearMap.rTensor V (laurentPrincipalSection k)) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, mkQ_comp_laurentPrincipalSection, LinearMap.rTensor_id]
    exact LinearMap.congr_fun hid z
  have hexact : (cousinResidueShortComplex X M C).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    let x' : LaurentPolynomial k ⊗[k] V := x
    have hx' : cousinResidueLinearMap k V x' = 0 := hx
    refine ⟨LinearMap.rTensor V (laurentPosRetract k) x', ?_⟩
    have hdecomp := LinearMap.congr_fun
      (congrArg (LinearMap.rTensor V) (toLaurent_retract_add_section_mkQ k)) x'
    rw [LinearMap.rTensor_add, LinearMap.rTensor_comp, LinearMap.rTensor_comp,
      LinearMap.rTensor_id] at hdecomp
    change cousinInclusionLinearMap k V (LinearMap.rTensor V (laurentPosRetract k) x') +
      LinearMap.rTensor V (laurentPrincipalSection k) (cousinResidueLinearMap k V x') = x'
      at hdecomp
    rw [hx', map_zero, add_zero] at hdecomp
    exact hdecomp
  exact { exact := hexact
          mono_f := (ModuleCat.mono_iff_injective
            (ModuleCat.ofHom (cousinInclusionLinearMap k V))).mpr hinj
          epi_g := (ModuleCat.epi_iff_surjective
            (ModuleCat.ofHom (cousinResidueLinearMap k V))).mpr hsurj }

/-- **Non-Splitting of the Cousin Residue Sequence**: for `M = ω_X`, the Cousin short exact sequence
does not split in `ModuleCat k[z]` on any étale coordinate chart `C`. -/
theorem not_splits_cousinResidue {k : Type u} [Field k] (X : SmoothCurve k)
    (C : X.EtaleCoordChart) :
    ¬ ∃ s : (cousinResidueShortComplex X (canonicalRightDModule X) C).X₃ ⟶
          (cousinResidueShortComplex X (canonicalRightDModule X) C).X₂,
        s ≫ (cousinResidueShortComplex X (canonicalRightDModule X) C).g =
          𝟙 (cousinResidueShortComplex X (canonicalRightDModule X) C).X₃ := by
  have instTow := isScalarTower_poly_laurent k
  rintro ⟨s, hs⟩
  let V : Type u := C.Ring
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let q₀ : LaurentPrincipalParts k := Submodule.Quotient.mk (LaurentPolynomial.T (-1))
  let δv : LaurentPrincipalParts k ⊗[k] V := q₀ ⊗ₜ[k] v
  have hδv_ne : δv ≠ 0 := by
    intro hzero
    let coeffNegOne : LaurentPolynomial k →ₗ[k] k :=
      { toFun := fun f ↦ f.coeff (-1)
        map_add' := fun f g ↦ by simp [AddMonoidAlgebra.coeff_add]
        map_smul' := fun c f ↦ by simp [AddMonoidAlgebra.coeff_smul] }
    let evalNegOne : LaurentPrincipalParts k →ₗ[k] k :=
      liftLaurentPrincipal coeffNegOne fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add f g hf hg => simp [map_add, hf, hg]
        | monomial n a =>
          change (Polynomial.toLaurent (Polynomial.monomial n a)).coeff (-1) = 0
          rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
            show (AddMonoidAlgebra.single (n : ℤ) a : LaurentPolynomial k).coeff (-1) =
              if (n : ℤ) = -1 then a else 0 from Finsupp.single_apply]
          exact ite_eq_right (by omega)
    let projV : LaurentPrincipalParts k ⊗[k] V →ₗ[k] V :=
      TensorProduct.lift
        { toFun := fun q ↦ LinearMap.lsmul k V (evalNegOne q)
          map_add' := fun a b ↦ by rw [map_add, map_add]
          map_smul' := fun c a ↦ by rw [map_smul, map_smul]; rfl }
    have hlin : projV δv = 0 := by rw [hzero, map_zero]
    change evalNegOne q₀ • v = 0 at hlin
    have hev : evalNegOne q₀ = 1 := by
      change (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial k).coeff (-1) = 1
      simp
    rw [hev, one_smul] at hlin
    exact hv hlin
  have hXz_zero : (Polynomial.X : Polynomial k) • δv = 0 := by
    change (Polynomial.X • q₀) ⊗ₜ[k] v = 0
    have hXq : (Polynomial.X : Polynomial k) • q₀ = 0 := by
      rw [show (Polynomial.X : Polynomial k) • q₀ =
        Submodule.Quotient.mk (p := regularLaurentSubmodule k)
          (Polynomial.toLaurent Polynomial.X * LaurentPolynomial.T (-1)) from rfl,
        Polynomial.toLaurent_X, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨1, map_one _⟩
    rw [hXq, zero_tmul]
  let sLin : LaurentPrincipalParts k ⊗[k] V →ₗ[Polynomial k] LaurentPolynomial k ⊗[k] V := s.hom
  let w : LaurentPolynomial k ⊗[k] V := sLin δv
  have hs_zero : (Polynomial.X : Polynomial k) • w = 0 := by
    change (Polynomial.X : Polynomial k) • sLin δv = 0
    rw [← sLin.map_smul, hXz_zero, map_zero]
  have hs_inj : w = 0 := by
    have hinv : LinearMap.rTensor V
        (DistribSMul.toLinearMap k (LaurentPolynomial k)
          (LaurentPolynomial.T (-1) : LaurentPolynomial k))
        ((Polynomial.X : Polynomial k) • w) = w := by
      induction w using TensorProduct.inductionOn with
      | tmul f u =>
        change (LaurentPolynomial.T (-1) * ((Polynomial.X : Polynomial k) • f)) ⊗ₜ[k] u = f ⊗ₜ[k] u
        rw [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X,
          ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
      | add a b ha hb => rw [smul_add, map_add, ha, hb]
    rw [hs_zero, map_zero] at hinv
    exact hinv.symm
  have hcomp : cousinResidueLinearMap k V w = δv := ConcreteCategory.congr_hom hs δv
  rw [hs_inj, map_zero] at hcomp
  exact hδv_ne hcomp.symm

end CousinExactSequence

/-- Pairwise coordinate difference `t_i - t_j` in `k[t_0, t_1, t_2]`. -/
noncomputable def tripleCoordDiff (k : Type u) [CommRing k] (i j : Fin 3) :
    MvPolynomial (Fin 3) k := MvPolynomial.X i - MvPolynomial.X j

/-- Discriminant product `(t_0 - t_1)(t_1 - t_2)(t_2 - t_0)` on `(𝔸¹_k)^3`. -/
noncomputable def tripleDiscriminant (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k :=
  tripleCoordDiff k 0 1 * tripleCoordDiff k 1 2 * tripleCoordDiff k 2 0

/-- Each pairwise difference `t_i - t_j` (`i ≠ j`) is a unit in `Localization.Away`. -/
theorem isUnit_tripleCoordDiff_away (k : Type u) [CommRing k] :
    IsUnit (algebraMap (MvPolynomial (Fin 3) k)
      (Localization.Away (tripleDiscriminant k)) (tripleCoordDiff k 0 1)) ∧
    IsUnit (algebraMap (MvPolynomial (Fin 3) k)
      (Localization.Away (tripleDiscriminant k)) (tripleCoordDiff k 1 2)) ∧
    IsUnit (algebraMap (MvPolynomial (Fin 3) k)
      (Localization.Away (tripleDiscriminant k)) (tripleCoordDiff k 2 0)) := by
  let R := MvPolynomial (Fin 3) k
  let L := Localization.Away (tripleDiscriminant k)
  have hu : IsUnit (algebraMap R L (tripleDiscriminant k)) :=
    IsLocalization.Away.algebraMap_isUnit (tripleDiscriminant k)
  have hmul : algebraMap R L (tripleDiscriminant k) =
      algebraMap R L (tripleCoordDiff k 0 1) * algebraMap R L (tripleCoordDiff k 1 2) *
        algebraMap R L (tripleCoordDiff k 2 0) := by
    change algebraMap R L (tripleCoordDiff k 0 1 * tripleCoordDiff k 1 2 * tripleCoordDiff k 2 0) =
      _
    rw [map_mul, map_mul]
  rw [hmul] at hu
  have h01_12 := isUnit_of_mul_isUnit_left hu
  exact ⟨isUnit_of_mul_isUnit_left h01_12, isUnit_of_mul_isUnit_right h01_12,
    isUnit_of_mul_isUnit_right hu⟩

/-- **Borcherds–Cauchy Algebraic Residue Jacobi Identity on `(𝔸¹_k)^3`**. -/
theorem affineLine_residueJacobi (k : Type u) [CommRing k] :
    let L := Localization.Away (tripleDiscriminant k)
    let d01 : L := algebraMap _ L (tripleCoordDiff k 0 1)
    let d12 : L := algebraMap _ L (tripleCoordDiff k 1 2)
    let d20 : L := algebraMap _ L (tripleCoordDiff k 2 0)
    Ring.inverse d01 * Ring.inverse d12 +
      Ring.inverse d12 * Ring.inverse d20 +
      Ring.inverse d20 * Ring.inverse d01 = 0 := by
  intro L d01 d12 d20
  obtain ⟨⟨u01, hu01⟩, ⟨u12, hu12⟩, ⟨u20, hu20⟩⟩ := isUnit_tripleCoordDiff_away k
  have hd01 : d01 = ↑u01 := hu01.symm
  have hd12 : d12 = ↑u12 := hu12.symm
  have hd20 : d20 = ↑u20 := hu20.symm
  rw [hd01, hd12, hd20, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit]
  let uProd : Lˣ := u01 * u12 * u20
  suffices hmul :
      (↑uProd : L) * ((↑u01⁻¹ : L) * ↑u12⁻¹ + ↑u12⁻¹ * ↑u20⁻¹ + ↑u20⁻¹ * ↑u01⁻¹) = 0 from
    (Units.mul_right_eq_zero uProd).mp hmul
  have hc1 : (↑uProd : L) * (↑u01⁻¹ * ↑u12⁻¹) = ↑u20 := by
    simp only [uProd, Units.val_mul]
    rw [show (↑u01 : L) * ↑u12 * ↑u20 * (↑u01⁻¹ * ↑u12⁻¹) =
      (↑u01 * ↑u01⁻¹) * (↑u12 * ↑u12⁻¹) * ↑u20 by ring,
      Units.mul_inv, Units.mul_inv, one_mul, one_mul]
  have hc2 : (↑uProd : L) * (↑u12⁻¹ * ↑u20⁻¹) = ↑u01 := by
    simp only [uProd, Units.val_mul]
    rw [show (↑u01 : L) * ↑u12 * ↑u20 * (↑u12⁻¹ * ↑u20⁻¹) =
      ↑u01 * (↑u12 * ↑u12⁻¹) * (↑u20 * ↑u20⁻¹) by ring,
      Units.mul_inv, Units.mul_inv, mul_one, mul_one]
  have hc3 : (↑uProd : L) * (↑u20⁻¹ * ↑u01⁻¹) = ↑u12 := by
    simp only [uProd, Units.val_mul]
    rw [show (↑u01 : L) * ↑u12 * ↑u20 * (↑u20⁻¹ * ↑u01⁻¹) =
      (↑u01 * ↑u01⁻¹) * ↑u12 * (↑u20 * ↑u20⁻¹) by ring,
      Units.mul_inv, Units.mul_inv, one_mul, mul_one]
  rw [mul_add, mul_add, hc1, hc2, hc3, ← hd20, ← hd01, ← hd12]
  change algebraMap _ L (tripleCoordDiff k 2 0) + algebraMap _ L (tripleCoordDiff k 0 1) +
    algebraMap _ L (tripleCoordDiff k 1 2) = 0
  rw [← map_add, ← map_add, show tripleCoordDiff k 2 0 + tripleCoordDiff k 0 1 +
    tripleCoordDiff k 1 2 = 0 by unfold tripleCoordDiff; ring, map_zero]

/-! ### 5. Chiral Pseudo-Tensor Operations and Chiral Algebras -/

/-- Discriminant product of pairwise coordinate differences `t_{i₁} - t_{i₂}` (`i₁ ≠ i₂`) on `I`. -/
noncomputable def configDiscriminant (k : Type u) [CommRing k] (I : Type*) [Finite I] :
    MvPolynomial I k :=
  let _instFin : Fintype I := Fintype.ofFinite I
  let _instDec : DecidableEq I := Classical.decEq I
  ∏ p ∈ Finset.univ.filter (fun p : I × I ↦ p.1 ≠ p.2), (MvPolynomial.X p.1 - MvPolynomial.X p.2)

/-- Vector space `P^{ch}_I({A_i}_{i ∈ I}, B)` of `I`-ary chiral operations on a smooth curve `X`. -/
@[ext] structure chiralOperations {k : Type u} [Field k] [CharZero k] (X : SmoothCurve k)
    (I : CategoryTheory.FinSetSurj.{0}) (A : I → RightDModule X) (B : RightDModule X) where
  /-- Chartwise residue morphism from localized external box products into normal jets. -/
  opMap : ∀ C : X.EtaleCoordChart,
    (Localization.Away (configDiscriminant k I) ⊗[k]
      PiTensorProduct k (fun i : I ↦ (A i).sections C)) →ₗ[k]
      (LaurentPrincipalParts k ⊗[k] B.sections C)
  /-- Compatibility with coordinate chart refinements. -/
  naturality : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (f : Localization.Away (configDiscriminant k I)) (m : ∀ i : I, (A i).sections C₂),
    opMap C₁ (f ⊗ₜ[k] PiTensorProduct.tprod k (fun i ↦ (A i).res h (m i))) =
      LinearMap.lTensor (LaurentPrincipalParts k) (B.res h)
        (opMap C₂ (f ⊗ₜ[k] PiTensorProduct.tprod k m))

noncomputable instance instAddCommGroupChiralOperations {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) (I : CategoryTheory.FinSetSurj.{0}) (A : I → RightDModule X)
    (B : RightDModule X) : AddCommGroup (chiralOperations X I A B) :=
  let zeroOp : chiralOperations X I A B := { opMap := fun _ ↦ 0, naturality := fun _ _ _ ↦ by simp }
  let addOp (P Q : chiralOperations X I A B) : chiralOperations X I A B :=
    { opMap := fun C ↦ P.opMap C + Q.opMap C
      naturality := fun h f m ↦ by simp [P.naturality h f m, Q.naturality h f m] }
  let negOp (P : chiralOperations X I A B) : chiralOperations X I A B :=
    { opMap := fun C ↦ -P.opMap C, naturality := fun h f m ↦ by simp [P.naturality h f m] }
  let subOp (P Q : chiralOperations X I A B) : chiralOperations X I A B :=
    { opMap := fun C ↦ P.opMap C - Q.opMap C
      naturality := fun h f m ↦ by simp [P.naturality h f m, Q.naturality h f m] }
  let nsmulOp (n : ℕ) (P : chiralOperations X I A B) : chiralOperations X I A B :=
    { opMap := fun C ↦ n • P.opMap C, naturality := fun h f m ↦ by simp [P.naturality h f m] }
  let zsmulOp (n : ℤ) (P : chiralOperations X I A B) : chiralOperations X I A B :=
    { opMap := fun C ↦ n • P.opMap C, naturality := fun h f m ↦ by simp [P.naturality h f m] }
  have hinj : Function.Injective (chiralOperations.opMap (X := X) (I := I) (A := A) (B := B)) :=
    fun _ _ ↦ chiralOperations.ext
  let instZero : Zero (chiralOperations X I A B) := ⟨zeroOp⟩
  let instAdd : Add (chiralOperations X I A B) := ⟨addOp⟩
  let instNeg : Neg (chiralOperations X I A B) := ⟨negOp⟩
  let instSub : Sub (chiralOperations X I A B) := ⟨subOp⟩
  let instNSMul : SMul ℕ (chiralOperations X I A B) := ⟨nsmulOp⟩
  let instZSMul : SMul ℤ (chiralOperations X I A B) := ⟨zsmulOp⟩
  hinj.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleChiralOperations {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) (I : CategoryTheory.FinSetSurj.{0}) (A : I → RightDModule X)
    (B : RightDModule X) : Module k (chiralOperations X I A B) :=
  let smulOp (c : k) (P : chiralOperations X I A B) : chiralOperations X I A B :=
    { opMap := fun C ↦ c • P.opMap C, naturality := fun h f m ↦ by simp [P.naturality h f m] }
  let instSMul : SMul k (chiralOperations X I A B) := ⟨smulOp⟩
  Function.Injective.module k
    { toFun := chiralOperations.opMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ chiralOperations.ext) (fun _ _ ↦ rfl)

/-- Divided-power Taylor coefficient `(m! : ℚ)⁻¹ • (∂_t^m a)` on an étale coordinate chart `C`. -/
noncomputable def chartDividedDeriv {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (C : X.EtaleCoordChart) (a : C.Ring) (m : ℕ) : C.Ring :=
  (m.factorial : ℚ)⁻¹ • ((C.derivation.toLinearMap : Module.End k C.Ring) ^ m) a

/-- Definitional unfolding of `chartDividedDeriv`. -/
lemma chartDividedDeriv_def {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (C : X.EtaleCoordChart) (a : C.Ring) (m : ℕ) :
    chartDividedDeriv C a m =
      (m.factorial : ℚ)⁻¹ • ((C.derivation.toLinearMap : Module.End k C.Ring) ^ m) a := rfl

/-- Beilinson–Drinfeld chiral algebra structure `(A, μ)` on a smooth curve `X` over `k`. -/
structure ChiralAlgebraStruct {k : Type u} [Field k] [CharZero k] (X : SmoothCurve k) where
  /-- Underlying quasi-coherent right `D_X`-module `A ∈ M(X)`. -/
  carrier : RightDModule X
  /-- Chartwise chiral bracket residue modes `v ↦ ∑_{n ∈ ℤ} v_{(n)} z^{-n-1}` on `A^l(C)`. -/
  bracketField : ∀ C : X.EtaleCoordChart,
    ((sideChangeToLeft X).obj carrier).sections C →ₗ[k]
      VertexOperator k (((sideChangeToLeft X).obj carrier).sections C)
  /-- Right-factor `O_X`-linearity `v_{(n)}(a • w) = a • (v_{(n)} w)`. -/
  ncoeff_smul_right : ∀ (C : X.EtaleCoordChart) (a : C.Ring)
    (v w : ((sideChangeToLeft X).obj carrier).sections C) (n : ℤ),
    (((bracketField C v)[[n]]) (a • w)) = a • (((bracketField C v)[[n]]) w)
  /-- Left-factor Taylor sesquilinearity `(a • v)_{(n)} w = ∑ᶠ j, (∂^j a / j!) • (v_{(n+j)} w)`. -/
  ncoeff_smul_left : ∀ (C : X.EtaleCoordChart) (a : C.Ring)
    (v w : ((sideChangeToLeft X).obj carrier).sections C) (n : ℤ),
    (((bracketField C (a • v))[[n]]) w) =
      ∑ᶠ j : ℕ, chartDividedDeriv C a j • (((bracketField C v)[[n + j]]) w)
  /-- State-derivative identity `(∇_{∂_t} v)_{(n)} = -n v_{(n-1)}`. -/
  field_coordAction : ∀ (C : X.EtaleCoordChart)
    (v : ((sideChangeToLeft X).obj carrier).sections C),
    bracketField C (((sideChangeToLeft X).obj carrier).coordAction C v) =
      VertexOperator.derivative (bracketField C v)
  /-- Translation covariance `[∇_{∂_t}, v_{(n)}] = -n v_{(n-1)}`. -/
  lie_coordAction_ncoeff : ∀ (C : X.EtaleCoordChart)
    (v : ((sideChangeToLeft X).obj carrier).sections C) (n : ℤ),
    ⁅((sideChangeToLeft X).obj carrier).coordAction C, (bracketField C v)[[n]]⁆ =
      (VertexOperator.derivative (bracketField C v))[[n]]
  /-- Chiral antisymmetry `σ_{12} ∘ μ ∘ σ_{12}^* = -μ` in residue modes. -/
  chiral_antisymm : ∀ (C : X.EtaleCoordChart)
    (v w : ((sideChangeToLeft X).obj carrier).sections C) (n : ℤ),
    (((bracketField C v)[[n]]) w) =
      ∑ᶠ j : ℕ, ((n + j + 1).negOnePow : ℤ) • algebraMap ℚ k (j.factorial : ℚ)⁻¹ •
        ((((sideChangeToLeft X).obj carrier).coordAction C ^ j)
          (((bracketField C w)[[n + j]]) v))
  /-- Chiral Jacobi identity `μ_{1,{2,3}} + σ_{123}(μ_{1,{2,3}}) + σ_{123}^2(μ_{1,{2,3}}) = 0`. -/
  chiral_jacobi : ∀ (C : X.EtaleCoordChart)
    (u v w : ((sideChangeToLeft X).obj carrier).sections C) (m n q : ℤ),
    ∑ᶠ i : ℕ, Ring.choose m i •
        (((bracketField C (((bracketField C u)[[q + i]]) v))[[m + n - i]]) w) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((bracketField C u)[[m + q - i]]) (((bracketField C v)[[n + i]]) w)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((bracketField C v)[[n + q - i]]) (((bracketField C u)[[m + i]]) w)
  /-- Compatibility of `bracketField` with coordinate chart refinements. -/
  res_ncoeff : ∀ {C₁ C₂ : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C₁ C₂)
    (v w : ((sideChangeToLeft X).obj carrier).sections C₂) (n : ℤ),
    ((sideChangeToLeft X).obj carrier).res h (((bracketField C₂ v)[[n]]) w) =
      ((bracketField C₁ (((sideChangeToLeft X).obj carrier).res h v))[[n]])
        (((sideChangeToLeft X).obj carrier).res h w)

/-- Predicate that `unit : ω_X ⟶ A.carrier` is a chiral unit morphism for `A`. -/
def IsChiralUnitMorphism {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : ChiralAlgebraStruct X) (unit : canonicalRightDModule X ⟶ A.carrier) : Prop :=
  ∀ (C : X.EtaleCoordChart) (n : ℤ),
    (A.bracketField C (unit.app C (1 : C.Ring)))[[n]] = if n = -1 then 1 else 0

/-- Definitional unfolding of `IsChiralUnitMorphism`. -/
lemma isChiralUnitMorphism_def {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : ChiralAlgebraStruct X) (unit : canonicalRightDModule X ⟶ A.carrier) :
    IsChiralUnitMorphism A unit =
      ∀ (C : X.EtaleCoordChart) (n : ℤ),
        (A.bracketField C (unit.app C (1 : C.Ring)))[[n]] = if n = -1 then 1 else 0 := rfl

/-- Equivalence characterization of `IsChiralUnitMorphism`. -/
@[simp, grind =] lemma isChiralUnitMorphism_iff {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : ChiralAlgebraStruct X)
    (unit : canonicalRightDModule X ⟶ A.carrier) :
    IsChiralUnitMorphism A unit ↔
      ∀ (C : X.EtaleCoordChart) (n : ℤ),
        (A.bracketField C (unit.app C (1 : C.Ring)))[[n]] = if n = -1 then 1 else 0 := Iff.rfl

/-- Predicate that a chiral algebra `A` on `X` admits a chiral unit morphism `ω_X ⟶ A`. -/
def IsUnitalChiralAlgebra {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : ChiralAlgebraStruct X) : Prop :=
  ∃ unit : canonicalRightDModule X ⟶ A.carrier, IsChiralUnitMorphism A unit

/-- Definitional unfolding of `IsUnitalChiralAlgebra`. -/
lemma isUnitalChiralAlgebra_def {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : ChiralAlgebraStruct X) :
    IsUnitalChiralAlgebra A =
      ∃ unit : canonicalRightDModule X ⟶ A.carrier, IsChiralUnitMorphism A unit := rfl

/-- Equivalence characterization of `IsUnitalChiralAlgebra`. -/
@[simp, grind =] lemma isUnitalChiralAlgebra_iff {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : ChiralAlgebraStruct X) :
    IsUnitalChiralAlgebra A ↔
      ∃ unit : canonicalRightDModule X ⟶ A.carrier, IsChiralUnitMorphism A unit := Iff.rfl

/-- Predicate that a chiral algebra `A` on `X` is commutative (`μ|_{A ⊠ A} = 0`). -/
def IsCommutativeChiralAlgebra {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : ChiralAlgebraStruct X) : Prop :=
  ∀ (C : X.EtaleCoordChart) (v w : ((sideChangeToLeft X).obj A.carrier).sections C) (n : ℤ),
    0 ≤ n → ((A.bracketField C v)[[n]]) w = 0

/-- Definitional unfolding of `IsCommutativeChiralAlgebra`. -/
lemma isCommutativeChiralAlgebra_def {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : ChiralAlgebraStruct X) :
    IsCommutativeChiralAlgebra A =
      ∀ (C : X.EtaleCoordChart) (v w : ((sideChangeToLeft X).obj A.carrier).sections C) (n : ℤ),
        0 ≤ n → ((A.bracketField C v)[[n]]) w = 0 := rfl

/-- Equivalence characterization of `IsCommutativeChiralAlgebra`. -/
@[simp, grind =] lemma isCommutativeChiralAlgebra_iff {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : ChiralAlgebraStruct X) :
    IsCommutativeChiralAlgebra A ↔
      ∀ (C : X.EtaleCoordChart) (v w : ((sideChangeToLeft X).obj A.carrier).sections C) (n : ℤ),
        0 ≤ n → ((A.bracketField C v)[[n]]) w = 0 := Iff.rfl

/-- Bundled category of unital chiral algebras `(A, μ, unit)` on a smooth curve `X`. -/
structure UnitalChiralAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) extends ChiralAlgebraStruct X where
  /-- Canonical unit morphism `ω_X ⟶ A`. -/
  unit : canonicalRightDModule X ⟶ carrier
  /-- Proof that `unit` satisfies the Cousin chiral unit identity. -/
  isUnit : IsChiralUnitMorphism toChiralAlgebraStruct unit

/-- Morphism of unital chiral algebras on `X`. -/
@[ext] structure UnitalChiralAlgebra.Hom {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A B : UnitalChiralAlgebra X) where
  /-- Underlying morphism of right `D_X`-modules. -/
  hom : A.carrier ⟶ B.carrier
  /-- Compatibility with chiral brackets. -/
  map_bracket : ∀ (C : X.EtaleCoordChart)
    (v w : ((sideChangeToLeft X).obj A.carrier).sections C) (n : ℤ),
    ((sideChangeToLeft X).map hom).app C (((A.bracketField C v)[[n]]) w) =
      ((B.bracketField C (((sideChangeToLeft X).map hom).app C v))[[n]])
        (((sideChangeToLeft X).map hom).app C w)
  /-- Preservation of the chiral unit `ω_X ⟶ A`. -/
  unit_comp : A.unit ≫ hom = B.unit

instance instCategoryUnitalChiralAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : Category (UnitalChiralAlgebra X) where
  Hom A B := UnitalChiralAlgebra.Hom A B
  id A := { hom := 𝟙 A.carrier, map_bracket := fun _ _ _ _ ↦ rfl,
            unit_comp := Category.comp_id A.unit }
  comp φ ψ :=
    { hom := φ.hom ≫ ψ.hom
      map_bracket := fun C v w n ↦ by
        rw [(sideChangeToLeft X).map_comp, LeftDModule.comp_app, LinearMap.comp_apply,
          φ.map_bracket C v w n,
          ψ.map_bracket C (((sideChangeToLeft X).map φ.hom).app C v)
            (((sideChangeToLeft X).map φ.hom).app C w) n]; rfl
      unit_comp := by rw [← Category.assoc, φ.unit_comp, ψ.unit_comp] }

@[ext] lemma UnitalChiralAlgebra.hom_ext {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} {A B : UnitalChiralAlgebra X} {φ ψ : A ⟶ B}
    (h : UnitalChiralAlgebra.Hom.hom (A := A) (B := B) φ =
      UnitalChiralAlgebra.Hom.hom (A := A) (B := B) ψ) : φ = ψ :=
  UnitalChiralAlgebra.Hom.ext h

/-- Forgetful functor sending a unital chiral algebra `A` to `A^l = A ⊗_{O_X} ω_X⁻¹`. -/
noncomputable def UnitalChiralAlgebra.untwistModuleFunctor {k : Type u} [Field k]
    [CharZero k] (X : SmoothCurve k) : UnitalChiralAlgebra X ⥤ LeftDModule X where
  obj A := (sideChangeToLeft X).obj A.carrier
  map {A B} φ := (sideChangeToLeft X).map (UnitalChiralAlgebra.Hom.hom (A := A) (B := B) φ)

/-- Non-unital sharpness witness: `μ = 0` on `ω_X` is commutative and admits no chiral unit. -/
theorem not_isUnitalChiralAlgebra_zeroBracket {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) :
    let zeroChiral : ChiralAlgebraStruct X :=
      { carrier := canonicalRightDModule X
        bracketField := fun _ ↦ 0
        ncoeff_smul_right := fun _ _ _ _ _ ↦ by simp [map_zero]
        ncoeff_smul_left := fun _ _ _ _ _ ↦ by simp [map_zero]
        field_coordAction := fun _ _ ↦ by simp
        lie_coordAction_ncoeff := fun _ _ _ ↦ by
          simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply, Ring.lie_def, mul_zero,
            zero_mul, sub_self]
        chiral_antisymm := fun _ _ _ _ ↦ by simp [map_zero]
        chiral_jacobi := fun _ _ _ _ _ _ ↦ by simp [map_zero]
        res_ncoeff := fun _ _ _ _ ↦ by simp [map_zero] }
    IsCommutativeChiralAlgebra zeroChiral ∧ ¬ IsUnitalChiralAlgebra zeroChiral := by
  intro zeroChiral
  refine ⟨fun _ _ _ _ _ ↦ rfl, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨x⟩ := X.nonempty
  obtain ⟨C, _⟩ := X.exists_etaleCoordChart x
  let oneSec : ((sideChangeToLeft X).obj (canonicalRightDModule X)).sections C := (1 : C.Ring)
  have h1 := LinearMap.congr_fun (hu C (-1)) oneSec
  change (0 : C.Ring) = (1 : C.Ring) at h1
  exact zero_ne_one h1

end ChiralAlgebra

/-- Bundled category of unital commutative chiral algebras on a smooth separated curve `X`. -/
structure UnitalCommutativeChiralAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) extends ChiralAlgebra.UnitalChiralAlgebra X where
  /-- Commutativity `μ|_{A ⊠ A} = 0` (`n ≥ 0` modes vanish). -/
  isCommutative : ChiralAlgebra.IsCommutativeChiralAlgebra toChiralAlgebraStruct

instance instCategoryUnitalCommutativeChiralAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : Category (UnitalCommutativeChiralAlgebra X) where
  Hom A B := A.toUnitalChiralAlgebra ⟶ B.toUnitalChiralAlgebra
  id A := 𝟙 A.toUnitalChiralAlgebra
  comp φ ψ := φ ≫ ψ
  id_comp φ := Category.id_comp φ
  comp_id φ := Category.comp_id φ
  assoc φ ψ χ := Category.assoc φ ψ χ

@[ext] lemma UnitalCommutativeChiralAlgebra.hom_ext {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} {A B : UnitalCommutativeChiralAlgebra X} {φ ψ : A ⟶ B}
    (h : ChiralAlgebra.UnitalChiralAlgebra.Hom.hom (A := A.toUnitalChiralAlgebra)
      (B := B.toUnitalChiralAlgebra) φ =
      ChiralAlgebra.UnitalChiralAlgebra.Hom.hom (A := A.toUnitalChiralAlgebra)
        (B := B.toUnitalChiralAlgebra) ψ) : φ = ψ :=
  ChiralAlgebra.UnitalChiralAlgebra.Hom.ext h

end AlgebraicGeometry
