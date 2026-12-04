module

public import PaperLib.NumberTheory.FaltingsMordell.FermatCurve
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Normalization of Singular Curves and Faltings Finiteness

Develops the normalization geometry of potentially singular integral curves over a field `K`,
proves `Finite (X(K)) ↔ Finite (X^ν(K))` under standard Lean axioms, and deduces Faltings's
finiteness theorem
for singular proper geometrically irreducible curves over number fields whose normalization has
genus `≥ 2`:

1. **Canonical normalization**: `normalizationCurve X`, `normalizationCurveHom X`, and the
   inherited `Over S` structure (`instOverNormalizationCurve`).
2. **Under standard Lean axioms, normalization geometry**: finiteness
   (`isFinite_normalizationCurveHom` via
   `TauCeti.Ring.IsUniversallyJapanese.of_field`), modification & surjectivity, integrality,
   properness, dimension `1`, regularity, smoothness of relative dimension `1`, geometric
   integrality over perfect fields, and normal/smooth isomorphism + genus preservation.
3. **Under standard Lean axioms, rational-point transfer**:
   `finite_rationalPoint_of_finite_normalization`,
   `finite_rationalPoint_normalization_of_finite`, `finite_rationalPoint_iff_finite_normalization`,
   and conditional `HasFaltingsMordell` finiteness.
4. **Singular-curve Faltings finiteness (`@[megatheorem_corollary]`)**: number-field corollaries
   via `hasFaltingsMordell_of_numberField`.
5. **Witnesses (under standard Lean axioms)**: positive witness on `fermatCurve ℚ 4` (genus `3 ≥ 2`,
   `IsIso ν`),
   and genus-`0` sharpness witnesses with infinitely many `ℚ`-points (`fermatCurve ℚ 1`, `ℙ¹_ℚ`).

## Main declarations

- **Geometry**: `normalizationCurve`, `normalizationCurveHom`, `isFinite_normalizationCurveHom`,
  `isIntegral_normalizationCurve`, `isProper_normalizationCurve`,
  `topologicalKrullDim_normalizationCurve`, `isCurveOver_normalizationCurve`,
  `isRegular_normalizationCurve`, `smoothOfRelativeDimension_one_normalizationCurve`,
  `geometricallyIrreducible_normalizationCurve`, `geometricallyIntegral_normalizationCurve`,
  `isIso_normalizationCurveHom_of_smooth`, `genus_normalizationCurve_eq_of_smooth`.
- **Transfer & Faltings**: `finite_rationalPoint_of_finite_normalization`,
  `finite_rationalPoint_normalization_of_finite`, `finite_rationalPoint_iff_finite_normalization`,
  `finite_rationalPoint_of_hasFaltingsMordell_of_two_le_genus_normalization`,
  `finite_rationalPoint_of_hasFaltingsMordell_of_isIntegral_normalization`,
  `finite_rationalPoint_of_hasFaltingsMordell_of_isReduced_normalization`,
  `finite_rationalPoint_of_two_le_genus_normalization_of_numberField`.
- **Witnesses**: `genus_normalizationCurve_fermatCurve_four_rat`,
  `genus_normalizationCurve_fermatCurve_one_rat`, `infinite_rationalPoint_fermatCurve_one_rat`,
  `genus_normalizationCurve_projectiveLine_rat`,
  `infinite_rationalPoint_normalizationCurve_projectiveLine_rat`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Canonical normalization of an integral scheme in its function field -/

/-- The canonical normalization `X^ν` of an integral scheme `X` in its function field
`Spec k(X)`, constructed as the relative normalization along `X.fromSpecStalk (genericPoint X)`. -/
abbrev normalizationCurve (X : Scheme.{u}) [IsIntegral X] : Scheme.{u} :=
  (X.fromSpecStalk (genericPoint X)).normalization

/-- Unfolding formula for `normalizationCurve`. -/
theorem normalizationCurve_def (X : Scheme.{u}) [IsIntegral X] :
    normalizationCurve X = (X.fromSpecStalk (genericPoint X)).normalization :=
  (rfl)

/-- The canonical normalization morphism `ν : normalizationCurve X ⟶ X`. -/
abbrev normalizationCurveHom (X : Scheme.{u}) [IsIntegral X] : normalizationCurve X ⟶ X :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

/-- Unfolding formula for `normalizationCurveHom`. -/
theorem normalizationCurveHom_def (X : Scheme.{u}) [IsIntegral X] :
    normalizationCurveHom X = (X.fromSpecStalk (genericPoint X)).fromNormalization :=
  (rfl)

/-- Any `S`-scheme structure on an integral scheme `X` induces a canonical `S`-scheme structure on
its normalization `normalizationCurve X` via `normalizationCurveHom X ≫ (X ↘ S)`. -/
instance instOverNormalizationCurve {S : Scheme.{u}} (X : Scheme.{u}) [IsIntegral X] [X.Over S] :
    (normalizationCurve X).Over S :=
  ⟨normalizationCurveHom X ≫ (X ↘ S)⟩

/-- Structure morphism of `normalizationCurve X` over a base scheme `S`. -/
theorem normalizationCurve_over {S : Scheme.{u}} (X : Scheme.{u}) [IsIntegral X] [X.Over S] :
    (normalizationCurve X ↘ S) = normalizationCurveHom X ≫ (X ↘ S) :=
  (rfl)

/-- The normalization morphism `normalizationCurveHom X` is a morphism over `S`. -/
instance isOver_normalizationCurveHom {S : Scheme.{u}} (X : Scheme.{u}) [IsIntegral X]
    [X.Over S] : (normalizationCurveHom X).IsOver S :=
  ⟨rfl⟩

/-- The normalization `normalizationCurve X` of an integral scheme `X` is integral. -/
theorem isIntegral_normalizationCurve (X : Scheme.{u}) [IsIntegral X] :
    IsIntegral (normalizationCurve X) :=
  inferInstance

/-! ### 2. Under standard Lean axioms, normalization geometry for potentially singular curves -/

section NormalizationGeometry

/-- For any integral scheme `X` locally of finite type over a field `K`, its normalization morphism
`normalizationCurveHom X : normalizationCurve X ⟶ X` is finite (since `K` is universally Japanese
and every nonempty affine open of `X` has a finite-type domain of sections over `K`). -/
theorem isFinite_normalizationCurveHom (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    IsFinite (normalizationCurveHom X) := by
  rw [TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_iff]
  intro U hU hU0
  let φK : CommRingCat.of K ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top
  let _ : Algebra K Γ(X, U) := φK.hom.toAlgebra
  have : Algebra.FiniteType K Γ(X, U) := by
    rw [← RingHom.finiteType_algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp,
      RingHom.finiteType_respectsIso.cancel_left_isIso]
    exact (X ↘ Spec (.of K)).finiteType_appLE (isAffineOpen_top (Spec (.of K))) hU le_top
  have : TauCeti.Ring.IsJapanese Γ(X, U) :=
    TauCeti.Ring.IsUniversallyJapanese.isJapanese K Γ(X, U)
  infer_instance

/-- For any integral scheme `X` locally of finite type over a field `K`, the normalization morphism
`normalizationCurveHom X` is a modification of `X`. -/
theorem isModification_normalizationCurveHom (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    TauCeti.AlgebraicGeometry.IsModification (normalizationCurveHom X) := by
  have : IsFinite (normalizationCurveHom X) := isFinite_normalizationCurveHom K X
  exact TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint

/-- For any integral scheme `X` locally of finite type over a field `K`, the normalization morphism
`normalizationCurveHom X` is surjective. -/
theorem surjective_normalizationCurveHom (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    Surjective (normalizationCurveHom X) := by
  have : IsFinite (normalizationCurveHom X) := isFinite_normalizationCurveHom K X
  have hclosed : IsClosed (Set.range (normalizationCurveHom X)) := by
    rw [← Set.image_univ]
    exact (normalizationCurveHom X).isClosedMap Set.univ isClosed_univ
  have hη : genericPoint X ∈ Set.range (normalizationCurveHom X) := by
    let p : Spec (X.presheaf.stalk (genericPoint X)) :=
      IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X))
    refine ⟨(X.fromSpecStalk (genericPoint X)).toNormalization p, ?_⟩
    exact (Scheme.Hom.comp_apply (X.fromSpecStalk (genericPoint X)).toNormalization
      (normalizationCurveHom X) p).symm.trans <| by
        rw [Scheme.Hom.toNormalization_fromNormalization]
        exact Scheme.fromSpecStalk_closedPoint
  exact ⟨fun x ↦ (genericPoint_specializes x).mem_closed hclosed hη⟩

/-- If `X` is an integral proper scheme over a field `K`, then `normalizationCurve X` is proper
over `Spec K`. -/
theorem isProper_normalizationCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))] :
    IsProper (normalizationCurve X ↘ Spec (.of K)) := by
  have : IsFinite (normalizationCurveHom X) := isFinite_normalizationCurveHom K X
  rw [normalizationCurve_over]
  infer_instance

/-- If `X` is a one-dimensional integral scheme locally of finite type over a field `K`, then its
normalization `normalizationCurve X` also has topological Krull dimension `1`. -/
theorem topologicalKrullDim_normalizationCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X = 1) :
    topologicalKrullDim (normalizationCurve X) = 1 := by
  have : IsFinite (normalizationCurveHom X) := isFinite_normalizationCurveHom K X
  have : Surjective (normalizationCurveHom X) := surjective_normalizationCurveHom K X
  have hle : topologicalKrullDim (normalizationCurve X) ≤ 1 :=
    (normalizationCurveHom X).topologicalKrullDim_le.trans hdim.le
  have hne_bot : topologicalKrullDim (normalizationCurve X) ≠ ⊥ := fun hbot ↦
    (Order.bot_lt_krullDim_iff.mpr
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩).ne' hbot
  have hne_zero : topologicalKrullDim (normalizationCurve X) ≠ 0 := by
    intro h0
    have : Subsingleton (normalizationCurve X) :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp h0
    have : Subsingleton X := (normalizationCurveHom X).surjective.subsingleton
    have hX0 : topologicalKrullDim X = 0 :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr this
    rw [hdim] at hX0
    exact absurd hX0 (by decide)
  cases h : topologicalKrullDim (normalizationCurve X) with
  | bot => exact (hne_bot h).elim
  | coe n =>
    cases n with
    | top => rw [h] at hle; exact absurd hle (by decide)
    | coe m =>
      rw [h] at hle hne_zero
      have hm_le : m ≤ 1 := by exact_mod_cast hle
      have hm_ne : m ≠ 0 := fun hm0 ↦ hne_zero (by rw [hm0]; rfl)
      have hm1 : m = 1 := by omega
      subst hm1; rfl

/-- The normalization of a curve `X` over a field `K` (`X.IsCurveOver K`) is again a curve over
`K`. -/
theorem isCurveOver_normalizationCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsCurveOver K] : (normalizationCurve X).IsCurveOver K := by
  have : IsProper (normalizationCurve X ↘ Spec (.of K)) := isProper_normalizationCurve K X
  exact ⟨topologicalKrullDim_normalizationCurve K X
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one K)⟩

/-- For any integral scheme `X` locally of finite type over a field `K` of topological Krull
dimension at most `1`, its normalization `normalizationCurve X` is a regular scheme. -/
theorem isRegular_normalizationCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X ≤ 1) :
    TauCeti.AlgebraicGeometry.IsRegular (normalizationCurve X) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have : IsFinite (normalizationCurveHom X) := isFinite_normalizationCurveHom K X
  exact TauCeti.AlgebraicGeometry.isRegular_normalization_fromSpecStalk_genericPoint hdim

/-- Automatic finite-dimensionality of `H¹(X^ν, 𝒪_{X^ν})` for the normalization of any curve
`X` over a field `K`, enabling `(normalizationCurve X).genus K` to elaborate without manual
finiteness hypotheses. -/
instance instFiniteDimensionalCohomologyOneTrivialNormalizationCurve (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K] :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (normalizationCurve X)).obj 1) := by
  have : (normalizationCurve X).IsCurveOver K := isCurveOver_normalizationCurve K X
  have : TauCeti.AlgebraicGeometry.IsRegular (normalizationCurve X) :=
    isRegular_normalizationCurve K X (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
  have : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint (normalizationCurve X),
      IsDiscreteValuationRing ((normalizationCurve X).presheaf.stalk (y : normalizationCurve X)) :=
    fun _ ↦ inferInstance
  exact instFiniteDimensionalCohomologyOneTrivialOfIsCurveOver K (normalizationCurve X)

/-- Over a perfect field `K`, the normalization of any curve `X` over `K` (`X.IsCurveOver K`) is
smooth of relative dimension `1` over `Spec K`. -/
theorem smoothOfRelativeDimension_one_normalizationCurve (K : Type u) [Field K] [PerfectField K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K] :
    SmoothOfRelativeDimension 1 (normalizationCurve X ↘ Spec (.of K)) := by
  have : (normalizationCurve X).IsCurveOver K := isCurveOver_normalizationCurve K X
  have : TauCeti.AlgebraicGeometry.IsRegular (normalizationCurve X) :=
    isRegular_normalizationCurve K X (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
  have : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint (normalizationCurve X),
      IsDiscreteValuationRing ((normalizationCurve X).presheaf.stalk (y : normalizationCurve X)) :=
    fun _ ↦ inferInstance
  exact Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField K (normalizationCurve X)

/-- If `X` is an integral scheme locally of finite type and geometrically irreducible over a field
`K`, then its normalization `normalizationCurve X` is geometrically irreducible over `Spec K`. -/
theorem geometricallyIrreducible_normalizationCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [GeometricallyIrreducible (X ↘ Spec (.of K))] :
    GeometricallyIrreducible (normalizationCurve X ↘ Spec (.of K)) := by
  have hmod := isModification_normalizationCurveHom K X
  obtain ⟨U, hU_dense, hV_dense, hIso⟩ :=
    TauCeti.AlgebraicGeometry.IsModification.exists_isIso_morphismRestrict
      (f := normalizationCurveHom X)
  let ν := normalizationCurveHom X
  let V := ν ⁻¹ᵁ U
  have hUne : (U : Set X).Nonempty := hU_dense.nonempty
  have : Surjective (U.ι ≫ (X ↘ Spec (.of K))) :=
    ⟨fun _ ↦ let ⟨u, hu⟩ := hUne; ⟨⟨u, hu⟩, Subsingleton.elim _ _⟩⟩
  have hU_gi : GeometricallyIrreducible (U.ι ≫ (X ↘ Spec (.of K))) := inferInstance
  have : GeometricallyIrreducible (V.ι ≫ (normalizationCurve X ↘ Spec (.of K))) := by
    have hcomp : V.ι ≫ (normalizationCurve X ↘ Spec (.of K)) =
        (ν ∣_ U) ≫ (U.ι ≫ (X ↘ Spec (.of K))) := by
      rw [normalizationCurve_over, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (morphismRestrict_ι ν U).symm
    rw [hcomp, GeometricallyIrreducible.eq_geometrically]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := geometrically (IrreducibleSpace ·)) (ν ∣_ U) (U.ι ≫ (X ↘ Spec (.of K)))).mpr
      (GeometricallyIrreducible.eq_geometrically ▸ hU_gi)
  have : IsDominant V.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hV_dense⟩
  exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant
    V.ι (normalizationCurve X ↘ Spec (.of K))

/-- Over a perfect field `K`, if `X` is a geometrically irreducible curve over `K`, then its
normalization `normalizationCurve X` is geometrically integral over `Spec K`. -/
theorem geometricallyIntegral_normalizationCurve (K : Type u) [Field K] [PerfectField K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [GeometricallyIrreducible (X ↘ Spec (.of K))] :
    GeometricallyIntegral (normalizationCurve X ↘ Spec (.of K)) := by
  have : SmoothOfRelativeDimension 1 (normalizationCurve X ↘ Spec (.of K)) :=
    smoothOfRelativeDimension_one_normalizationCurve K X
  have : Smooth (normalizationCurve X ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth 1 (normalizationCurve X ↘ Spec (.of K))
  have : GeometricallyIrreducible (normalizationCurve X ↘ Spec (.of K)) :=
    geometricallyIrreducible_normalizationCurve K X
  have : GeometricallyConnected (normalizationCurve X ↘ Spec (.of K)) := inferInstance
  infer_instance

/-- For any normal integral scheme `X`, the normalization morphism `normalizationCurveHom X` is an
isomorphism. -/
theorem isIso_normalizationCurveHom_of_isNormalScheme (X : Scheme.{u}) [IsIntegral X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] :
    IsIso (normalizationCurveHom X) := by
  rw [Scheme.Hom.isIso_fromNormalization_iff]
  intro U hU
  set f := X.fromSpecStalk (genericPoint X)
  by_cases hη : genericPoint X ∈ U
  · have : Nonempty U := ⟨⟨_, hη⟩⟩
    let _ := (f.app U).hom.toAlgebra
    have := TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hU
    have := hU.isIntegrallyClosed fun _ _ ↦ inferInstance
    refine ⟨IsFractionRing.injective Γ(X, U) _, fun s hs ↦ ?_⟩
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
    exact ⟨b, hb⟩
  · have := TauCeti.AlgebraicGeometry.Scheme.subsingleton_of_genericPoint_notMem hη
    have := TauCeti.AlgebraicGeometry.Scheme.subsingleton_preimage_of_genericPoint_notMem f hη
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- For any smooth integral scheme `X` over a field `K`, the normalization morphism
`normalizationCurveHom X` is an isomorphism. -/
theorem isIso_normalizationCurveHom_of_smooth (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [Smooth (X ↘ Spec (.of K))] :
    IsIso (normalizationCurveHom X) := by
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of K)) := inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular X :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of K))
  exact isIso_normalizationCurveHom_of_isNormalScheme X

/-- For any normal proper integral scheme `X` over a field `K` with finite-dimensional
`H¹(X, 𝒪_X)`, its normalization `normalizationCurve X` has the same genus as `X`. -/
theorem genus_normalizationCurve_eq_of_isNormalScheme (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1)]
    [FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (normalizationCurve X)).obj 1)] :
    (normalizationCurve X).genus K = X.genus K := by
  have : IsIso (normalizationCurveHom X) := isIso_normalizationCurveHom_of_isNormalScheme X
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [hid]; infer_instance
  have H : IsPullback (normalizationCurveHom X) (normalizationCurve X ↘ Spec (.of K))
      (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K K))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hid, Category.comp_id, normalizationCurve_over]⟩
  exact TauCeti.AlgebraicGeometry.genus_eq_of_isPullback_of_isProper H

/-- For any smooth proper integral curve `X` over a field `K`, its normalization
`normalizationCurve X` has the same cohomological genus as `X`. -/
theorem genus_normalizationCurve_eq_of_smooth (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] :
    have : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
    (normalizationCurve X).genus K = X.genus K := by
  have : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of K)) := inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular X :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of K))
  exact genus_normalizationCurve_eq_of_isNormalScheme K X

end NormalizationGeometry

/-! ### 3. Under standard Lean axioms, rational-point finiteness transfer across normalization -/

section RationalPointTransfer

/-- In a Noetherian irreducible `T₀` space of Krull dimension at most `1`, every proper closed
subset is finite. -/
private theorem finite_of_isClosed_ne_univ {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] [IrreducibleSpace α] [T0Space α]
    (hdim : topologicalKrullDim α ≤ 1) {Z : Set α} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    Z.Finite := by
  have hZdim : topologicalKrullDim Z + 1 ≤ 1 :=
    (hZ.topologicalKrullDim_add_one_le hne).trans hdim
  have hcomp_fin : ∀ C ∈ irreducibleComponents Z, C.Finite := by
    intro C hC
    have : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
    have hCle : topologicalKrullDim C + 1 ≤ 1 :=
      (add_le_add Topology.IsInducing.subtypeVal.topologicalKrullDim_le le_rfl).trans hZdim
    have hCne_bot : topologicalKrullDim C ≠ ⊥ := fun hbot ↦
      (Order.bot_lt_krullDim_iff.mpr
        ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ C, isClosed_univ⟩⟩).ne' hbot
    have hC0 : topologicalKrullDim C = 0 := by
      cases h : topologicalKrullDim C with
      | bot => exact (hCne_bot h).elim
      | coe n =>
        cases n with
        | top => rw [h] at hCle; exact absurd hCle (by decide)
        | coe m =>
          rw [h] at hCle
          have hm : m + 1 ≤ 1 := by exact_mod_cast hCle
          have hm0 : m = 0 := by omega
          subst hm0; rfl
    have : Subsingleton C := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hC0
    have hCsub : C.Subsingleton := fun x hx y hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : C) ⟨y, hy⟩)
    exact hCsub.finite
  have huniv : (Set.univ : Set Z).Finite := by
    rw [← sUnion_irreducibleComponents]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sUnion hcomp_fin
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp huniv)

/-- **Reverse rational-point finiteness transfer**: if `X` is a (possibly singular) curve over a
field `K` whose normalization `normalizationCurve X` has finitely many `K`-rational points, then
`X` itself has finitely many `K`-rational points. -/
theorem finite_rationalPoint_of_finite_normalization {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [Finite ((normalizationCurve X ↘ Spec (.of K)).RationalPoint K)] :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian K X
  have hmod := isModification_normalizationCurveHom K X
  obtain ⟨U, hU_dense, _, hIso⟩ :=
    TauCeti.AlgebraicGeometry.IsModification.exists_isIso_morphismRestrict
      (f := normalizationCurveHom X)
  let ν := normalizationCurveHom X
  let hν_over : ν ≫ (X ↘ Spec (.of K)) = (normalizationCurve X ↘ Spec (.of K)) := rfl
  let Z : Set X := (U : Set X)ᶜ
  have hZ_ne : Z ≠ Set.univ := fun huniv ↦
    let ⟨u, hu⟩ := hU_dense.nonempty
    (huniv.symm ▸ Set.mem_univ u : u ∈ Z) hu
  have hZ_fin : Z.Finite :=
    finite_of_isClosed_ne_univ (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
      U.isOpen.isClosed_compl hZ_ne
  let evalPt : (X ↘ Spec (.of K)).RationalPoint K → X :=
    fun p ↦ p.hom (IsLocalRing.closedPoint K)
  have heval_inj : Function.Injective evalPt := fun _ _ h ↦
    Scheme.Hom.RationalPoint.eq_iff_closedPoint_eq.mpr h
  have hcompl_fin : {p : (X ↘ Spec (.of K)).RationalPoint K | evalPt p ∈ Z}.Finite :=
    hZ_fin.preimage heval_inj.injOn
  have hsub : (Set.univ : Set ((X ↘ Spec (.of K)).RationalPoint K)) ⊆
      Set.range (Scheme.Hom.RationalPoint.map (L := K) hν_over) ∪
        {p : (X ↘ Spec (.of K)).RationalPoint K | evalPt p ∈ Z} := by
    intro p _
    by_cases hpU : evalPt p ∈ (U : Set X)
    · left
      have hrange : evalPt p ∈ Set.range U.ι := by
        simpa [Scheme.Opens.range_ι] using hpU
      obtain ⟨u, hu⟩ := (Set.ext_iff.mp (Scheme.Hom.range_rationalPointMap_of_isPreimmersion
        (rfl : U.ι ≫ (X ↘ Spec (.of K)) = _)) p).mpr hrange
      let q_hom : Spec (.of K) ⟶ normalizationCurve X :=
        u.hom ≫ inv (ν ∣_ U) ≫ (ν ⁻¹ᵁ U).ι
      have hqν : q_hom ≫ ν = p.hom := by
        dsimp only [q_hom]
        rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
          ← Scheme.Hom.RationalPoint.map_hom (rfl : U.ι ≫ (X ↘ Spec (.of K)) = _), hu]
      let q : (normalizationCurve X ↘ Spec (.of K)).RationalPoint K :=
        Scheme.Hom.RationalPoint.mk q_hom (by
          rw [normalizationCurve_over, ← Category.assoc, hqν, p.comp_eq])
      exact ⟨q, Scheme.Hom.RationalPoint.ext (by
        rw [Scheme.Hom.RationalPoint.map_hom]; exact hqν)⟩
    · exact Or.inr hpU
  exact Set.finite_univ_iff.mp (((Set.finite_range _).union hcompl_fin).subset hsub)

/-- **Forward rational-point finiteness transfer**: if an integral scheme `X` locally of finite
type over a field `K` has finitely many `K`-rational points, then its normalization
`normalizationCurve X` also has finitely many `K`-rational points. -/
theorem finite_rationalPoint_normalization_of_finite {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Finite ((X ↘ Spec (.of K)).RationalPoint K)] :
    Finite ((normalizationCurve X ↘ Spec (.of K)).RationalPoint K) := by
  have : IsFinite (normalizationCurveHom X) := isFinite_normalizationCurveHom K X
  let hν_over : normalizationCurveHom X ≫ (X ↘ Spec (.of K)) =
      (normalizationCurve X ↘ Spec (.of K)) := rfl
  refine finite_rationalPoint_of_finite_fibers hν_over fun y ↦ ?_
  have hfib_pt : (normalizationCurveHom X ⁻¹' {y.hom (IsLocalRing.closedPoint K)}).Finite :=
    (normalizationCurveHom X).finite_preimage_singleton (y.hom (IsLocalRing.closedPoint K))
  let evalPt : (normalizationCurve X ↘ Spec (.of K)).RationalPoint K → normalizationCurve X :=
    fun q ↦ q.hom (IsLocalRing.closedPoint K)
  have heval_inj : Function.Injective evalPt := fun _ _ h ↦
    Scheme.Hom.RationalPoint.eq_iff_closedPoint_eq.mpr h
  have hsub : Scheme.Hom.RationalPoint.map (L := K) hν_over ⁻¹' {y} ⊆
      evalPt ⁻¹' (normalizationCurveHom X ⁻¹' {y.hom (IsLocalRing.closedPoint K)}) := by
    intro q hq
    simp only [Set.mem_preimage, Set.mem_singleton_iff, evalPt] at hq ⊢
    have hcomp : q.hom ≫ normalizationCurveHom X = y.hom := by
      rw [← Scheme.Hom.RationalPoint.map_hom hν_over, hq]
    exact (Scheme.Hom.comp_apply q.hom (normalizationCurveHom X)
      (IsLocalRing.closedPoint K)).symm.trans
      (congrArg (fun m : Spec (.of K) ⟶ X ↦ m (IsLocalRing.closedPoint K)) hcomp)
  exact Set.finite_coe_iff.mpr ((hfib_pt.preimage heval_inj.injOn).subset hsub)

/-- **Bijective finiteness equivalence across normalization**: a (possibly singular) curve `X`
over a field `K` has finitely many `K`-rational points if and only if its normalization
`normalizationCurve X` has finitely many `K`-rational points. -/
theorem finite_rationalPoint_iff_finite_normalization {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsCurveOver K] :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) ↔
      Finite ((normalizationCurve X ↘ Spec (.of K)).RationalPoint K) :=
  ⟨fun _ ↦ finite_rationalPoint_normalization_of_finite X,
    fun _ ↦ finite_rationalPoint_of_finite_normalization X⟩

/-- **Under standard Lean axioms, conditional singular-curve finiteness**: over a perfect field
`K` satisfying
`HasFaltingsMordell K`, any (possibly singular) geometrically irreducible curve `X` over `K`
whose normalization has genus at least `2` has only finitely many `K`-rational points. -/
theorem finite_rationalPoint_of_hasFaltingsMordell_of_two_le_genus_normalization
    {K : Type u} [Field K] [PerfectField K] [HasFaltingsMordell K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsCurveOver K] [GeometricallyIrreducible (X ↘ Spec (.of K))]
    (hg : 2 ≤ (normalizationCurve X).genus K) :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have : IsProper (normalizationCurve X ↘ Spec (.of K)) := isProper_normalizationCurve K X
  have : SmoothOfRelativeDimension 1 (normalizationCurve X ↘ Spec (.of K)) :=
    smoothOfRelativeDimension_one_normalizationCurve K X
  have : GeometricallyIntegral (normalizationCurve X ↘ Spec (.of K)) :=
    geometricallyIntegral_normalizationCurve K X
  have : Finite ((normalizationCurve X ↘ Spec (.of K)).RationalPoint K) :=
    HasFaltingsMordell.finite_rationalPoint_of_two_le_genus (normalizationCurve X) hg
  exact finite_rationalPoint_of_finite_normalization X

/-- **Under standard Lean axioms, conditional singular-curve finiteness for integral proper
one-dimensional schemes**:
explicit form without `X.IsCurveOver K` in scope. -/
theorem finite_rationalPoint_of_hasFaltingsMordell_of_isIntegral_normalization
    {K : Type u} [Field K] [PerfectField K] [HasFaltingsMordell K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X = 1) [GeometricallyIrreducible (X ↘ Spec (.of K))]
    (hg : have : X.IsCurveOver K := ⟨hdim⟩; 2 ≤ (normalizationCurve X).genus K) :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have : X.IsCurveOver K := ⟨hdim⟩
  exact finite_rationalPoint_of_hasFaltingsMordell_of_two_le_genus_normalization X hg

/-- **Under standard Lean axioms, conditional singular-curve finiteness for reduced proper
geometrically irreducible
curves**: explicit form assuming `[IsReduced X]` rather than `[IsIntegral X]`. -/
theorem finite_rationalPoint_of_hasFaltingsMordell_of_isReduced_normalization
    {K : Type u} [Field K] [PerfectField K] [HasFaltingsMordell K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsReduced X] [IsProper (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X = 1) [GeometricallyIrreducible (X ↘ Spec (.of K))]
    (hg : have : IrreducibleSpace X :=
        GeometricallyIrreducible.irreducibleSpace_of_subsingleton (X ↘ Spec (.of K))
      have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
      have : X.IsCurveOver K := ⟨hdim⟩
      2 ≤ (normalizationCurve X).genus K) :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have : IrreducibleSpace X :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (X ↘ Spec (.of K))
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  exact finite_rationalPoint_of_hasFaltingsMordell_of_isIntegral_normalization X hdim hg

end RationalPointTransfer

/-! ### 4. Faltings finiteness for singular curves over number fields -/

section NumberFieldCorollaries

/-- **Faltings's theorem for potentially singular curves over number fields**: let `K` be an
algebraic number field and let `X` be a geometrically irreducible curve over `Spec K`
(`X.IsCurveOver K`) whose normalization `normalizationCurve X` has genus at least `2`. Then `X`
has only finitely many `K`-rational points. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_of_two_le_genus_normalization_of_numberField
    {K : Type u} [Field K] [NumberField K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsCurveOver K] [GeometricallyIrreducible (X ↘ Spec (.of K))]
    (hg : 2 ≤ (normalizationCurve X).genus K) :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have : HasFaltingsMordell K := hasFaltingsMordell_of_numberField K
  exact finite_rationalPoint_of_hasFaltingsMordell_of_two_le_genus_normalization X hg

end NumberFieldCorollaries

/-! ### 5. Under standard Lean axioms, positive and sharpness witnesses -/

section Witnesses

open TauCeti.AlgebraicGeometry

private theorem isIso_normalizationCurveHom_fermatCurve_rat (n : ℕ) (hn : (n : ℚ) ≠ 0) :
    have : GeometricallyIntegral (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
      geometricallyIntegral_fermatCurve hn
    have : IsIntegral (fermatCurve ℚ n) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ n ↘ Spec (.of ℚ))
    IsIso (normalizationCurveHom (fermatCurve ℚ n)) :=
  have : GeometricallyIntegral (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
    geometricallyIntegral_fermatCurve hn
  have : IsIntegral (fermatCurve ℚ n) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ n ↘ Spec (.of ℚ))
  have : SmoothOfRelativeDimension 1 (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
    smoothOfRelativeDimension_one_fermatCurve hn
  have : Smooth (fermatCurve ℚ n ↘ Spec (.of ℚ)) := SmoothOfRelativeDimension.smooth 1 _
  isIso_normalizationCurveHom_of_smooth ℚ (fermatCurve ℚ n)

private theorem genus_normalizationCurve_fermatCurve_rat (n : ℕ) [NeZero n] [NeZero (n : ℚ)] :
    have : GeometricallyIntegral (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
      geometricallyIntegral_fermatCurve (NeZero.ne (n : ℚ))
    have : IsIntegral (fermatCurve ℚ n) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ n ↘ Spec (.of ℚ))
    have : SmoothOfRelativeDimension 1 (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
      smoothOfRelativeDimension_one_fermatCurve (NeZero.ne (n : ℚ))
    have : (fermatCurve ℚ n).IsCurveOver ℚ := Scheme.IsCurveOver.of_smooth ℚ _
    (normalizationCurve (fermatCurve ℚ n)).genus ℚ = (n - 1) * (n - 2) / 2 :=
  have : GeometricallyIntegral (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
    geometricallyIntegral_fermatCurve (NeZero.ne (n : ℚ))
  have : IsIntegral (fermatCurve ℚ n) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ n ↘ Spec (.of ℚ))
  have : SmoothOfRelativeDimension 1 (fermatCurve ℚ n ↘ Spec (.of ℚ)) :=
    smoothOfRelativeDimension_one_fermatCurve (NeZero.ne (n : ℚ))
  (genus_normalizationCurve_eq_of_smooth ℚ (fermatCurve ℚ n)).trans
    (genus_fermatCurve_of_neZero ℚ n)

/-- Positive witness: the normalization morphism of `fermatCurve ℚ 4` is an isomorphism. -/
theorem isIso_normalizationCurveHom_fermatCurve_four_rat :
    have : GeometricallyIntegral (fermatCurve ℚ 4 ↘ Spec (.of ℚ)) :=
      geometricallyIntegral_fermatCurve (by norm_num)
    have : IsIntegral (fermatCurve ℚ 4) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ 4 ↘ Spec (.of ℚ))
    IsIso (normalizationCurveHom (fermatCurve ℚ 4)) :=
  isIso_normalizationCurveHom_fermatCurve_rat 4 (by norm_num)

/-- Positive witness: `normalizationCurve (fermatCurve ℚ 4)` has genus `3` (`≥ 2`). -/
theorem genus_normalizationCurve_fermatCurve_four_rat :
    have : GeometricallyIntegral (fermatCurve ℚ 4 ↘ Spec (.of ℚ)) :=
      geometricallyIntegral_fermatCurve (by norm_num)
    have : IsIntegral (fermatCurve ℚ 4) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ 4 ↘ Spec (.of ℚ))
    have : SmoothOfRelativeDimension 1 (fermatCurve ℚ 4 ↘ Spec (.of ℚ)) :=
      smoothOfRelativeDimension_one_fermatCurve (by norm_num)
    have : (fermatCurve ℚ 4).IsCurveOver ℚ := Scheme.IsCurveOver.of_smooth ℚ _
    (normalizationCurve (fermatCurve ℚ 4)).genus ℚ = 3 :=
  genus_normalizationCurve_fermatCurve_rat 4

/-- Sharpness witness: the normalization morphism of `fermatCurve ℚ 1` is an isomorphism. -/
theorem isIso_normalizationCurveHom_fermatCurve_one_rat :
    have : GeometricallyIntegral (fermatCurve ℚ 1 ↘ Spec (.of ℚ)) :=
      geometricallyIntegral_fermatCurve (by norm_num)
    have : IsIntegral (fermatCurve ℚ 1) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ 1 ↘ Spec (.of ℚ))
    IsIso (normalizationCurveHom (fermatCurve ℚ 1)) :=
  isIso_normalizationCurveHom_fermatCurve_rat 1 (by norm_num)

/-- Sharpness witness: the normalization of `fermatCurve ℚ 1` has cohomological genus `0`. -/
theorem genus_normalizationCurve_fermatCurve_one_rat :
    have : GeometricallyIntegral (fermatCurve ℚ 1 ↘ Spec (.of ℚ)) :=
      geometricallyIntegral_fermatCurve (by norm_num)
    have : IsIntegral (fermatCurve ℚ 1) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (fermatCurve ℚ 1 ↘ Spec (.of ℚ))
    have : SmoothOfRelativeDimension 1 (fermatCurve ℚ 1 ↘ Spec (.of ℚ)) :=
      smoothOfRelativeDimension_one_fermatCurve (by norm_num)
    have : (fermatCurve ℚ 1).IsCurveOver ℚ := Scheme.IsCurveOver.of_smooth ℚ _
    (normalizationCurve (fermatCurve ℚ 1)).genus ℚ = 0 :=
  genus_normalizationCurve_fermatCurve_rat 1

/-- Sharpness witness: `fermatCurve ℚ 1` has infinitely many `ℚ`-rational points. -/
theorem infinite_rationalPoint_fermatCurve_one_rat :
    Infinite ((fermatCurve ℚ 1 ↘ Spec (.of ℚ)).RationalPoint ℚ) := by
  let f : ℚ → (fermatCurve ℚ 1 ↘ Spec (.of ℚ)).RationalPoint ℚ :=
    fun x ↦ projectivePlaneCurve.affineChartPoint
      (TauCeti.isHomogeneous_fermatPoly ℚ 1) 2 ![x, 1 - x] (by
        rw [TauCeti.dehomogenize_two_fermatPoly]; simp)
  refine Infinite.of_injective f fun _ _ h ↦ ?_
  have hxy := projectivePlaneCurve.eq_of_affineChartPoint_eq
    (TauCeti.isHomogeneous_fermatPoly ℚ 1) 2 h
  simpa using congrFun hxy 0

/-- Sharpness witness: the normalization morphism of `ℙ¹_ℚ` is an isomorphism. -/
theorem isIso_normalizationCurveHom_projectiveLine_rat :
    IsIso (normalizationCurveHom (projectiveLine ℚ)) := by
  have : ∀ y : CodimensionOnePoint (projectiveLine ℚ),
      IsDiscreteValuationRing ((projectiveLine ℚ).presheaf.stalk (y : _)) :=
    fun _ ↦ inferInstance
  have : SmoothOfRelativeDimension 1 (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
    Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField ℚ _
  have : Smooth (projectiveLine ℚ ↘ Spec (.of ℚ)) := SmoothOfRelativeDimension.smooth 1 _
  exact isIso_normalizationCurveHom_of_smooth ℚ (projectiveLine ℚ)

/-- Sharpness witness: the normalization of `ℙ¹_ℚ` has cohomological genus `0`. -/
theorem genus_normalizationCurve_projectiveLine_rat :
    (normalizationCurve (projectiveLine ℚ)).genus ℚ = 0 := by
  have : ∀ y : CodimensionOnePoint (projectiveLine ℚ),
      IsDiscreteValuationRing ((projectiveLine ℚ).presheaf.stalk (y : _)) :=
    fun _ ↦ inferInstance
  have : SmoothOfRelativeDimension 1 (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
    Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField ℚ _
  exact (genus_normalizationCurve_eq_of_smooth ℚ (projectiveLine ℚ)).trans
    (genus_projectiveLine_eq_zero ℚ)

/-- Sharpness witness: the normalization of `ℙ¹_ℚ` has infinitely many `ℚ`-points. -/
theorem infinite_rationalPoint_normalizationCurve_projectiveLine_rat :
    Infinite ((normalizationCurve (projectiveLine ℚ) ↘ Spec (.of ℚ)).RationalPoint ℚ) := by
  have : IsIso (normalizationCurveHom (projectiveLine ℚ)) :=
    isIso_normalizationCurveHom_projectiveLine_rat
  let hν : normalizationCurveHom (projectiveLine ℚ) ≫ (projectiveLine ℚ ↘ Spec (.of ℚ)) =
      (normalizationCurve (projectiveLine ℚ) ↘ Spec (.of ℚ)) := rfl
  let e := Scheme.Hom.rationalPointEquivOfIso (k := ℚ) ℚ
    (asIso (normalizationCurveHom (projectiveLine ℚ))) hν
  have : Infinite ((projectiveLine ℚ ↘ Spec (.of ℚ)).RationalPoint ℚ) :=
    infinite_rationalPoint_projectiveLine ℚ
  exact Infinite.of_injective e.symm e.symm.injective

end Witnesses

end AlgebraicGeometry
