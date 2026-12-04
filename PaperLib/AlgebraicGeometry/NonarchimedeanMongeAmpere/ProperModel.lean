module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichAnalytification
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Proper Flat Models, Reduction Centers, Vertical Nefness, and SNC Dual Complexes

Canonical (under standard Lean axioms) integral-model geometry over the valuation ring `K°` of an
ultrametric normed
field `K`, built directly on `Scheme`, `InvertibleSheaf`, `BerkovichAnalytification`,
`LineBundleClass.intersectionNumber`, and `TauCeti.AlgebraicGeometry.IsRegular`:

1. **Proper flat models and reduction centers**: `BerkovichAnalytification.valuationSubring`,
   `IsProperFlatModelOver`, `reductionLift`, `reductionCenter`, `specializes_reductionCenter`,
   `evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter`, plus `Spec K`, `ℙ¹_K`, and `𝔸¹_K`
   witnesses.
2. **Vertically nef invertible sheaves**: `IsVerticallyNefOver` (nonnegative intersection with
   every regular proper vertical curve over `κ(K°)`), closure under isomorphism, tensor product,
   and powers, and positive/negative witnesses on `Spec K°` and `ℙ¹_{K°}`.
3. **Simple normal crossings (SNC) models and Berkovich skeletons**: `IsSncModelOver` (DVR-guarded
   regular proper flat model whose special fiber is locally cut out by a monomial in part of a
   regular system of parameters), `sncDualComplex` (monomial maximality characterization of the
   dual complex `Δ_𝒳 ⊆ X^{\mathrm{an}}`), `IsSupportedOnSncDualComplex`, and witnesses.

## Main declarations

- `AlgebraicGeometry.Scheme.BerkovichAnalytification.valuationSubring`: valuation ring `R_p` of a
  Berkovich point `p ∈ X^{\mathrm{an}}`.
- `AlgebraicGeometry.IsProperFlatModelOver`, `AlgebraicGeometry.reductionLift`,
  `AlgebraicGeometry.reductionCenter`: proper flat models over `Spec K°` and valuative reduction.
- `AlgebraicGeometry.IsVerticallyNefOver`: vertical nefness on a `K°`-model.
- `AlgebraicGeometry.IsSncModelOver`, `AlgebraicGeometry.sncDualComplex`,
  `AlgebraicGeometry.IsSupportedOnSncDualComplex`: SNC models and Berkovich dual complexes.
- `AlgebraicGeometry.isProperFlatModelOver_projectiveLine`,
  `AlgebraicGeometry.not_isVerticallyNefOver_projectiveLine_twistingSheaf_neg_one`,
  `AlgebraicGeometry.not_isSncModelOver_of_not_dvr`: nontrivial (under standard Lean axioms)
  base-case and sharpness
  witnesses.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal TensorProduct

namespace AlgebraicGeometry

/-! ### Part 1: Proper Flat Models over `K°` and Valuative-Criterion Reduction Center -/

section ProperFlatModel

namespace Scheme.BerkovichAnalytification

/-- The valuation subring `{a ∈ κ(p.point) | p.seminorm a ≤ 1}` attached to a Berkovich point. -/
@[expose] noncomputable def valuationSubring
    {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (p : X.BerkovichAnalytification K) : ValuationSubring (X.residueField p.point) where
  carrier := {a | p.seminorm a ≤ 1}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg p.seminorm b) ha).trans hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (p.isUltrametric a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, map_neg_eq_map] using ha
  mem_or_inv_mem' a := by
    rcases le_total (p.seminorm a) 1 with h | h
    · exact Or.inl h
    · right
      have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at h; linarith
      have hmul : p.seminorm a * p.seminorm a⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      have hinv : p.seminorm a⁻¹ = (p.seminorm a)⁻¹ := eq_inv_of_mul_eq_one_right hmul
      rw [Set.mem_ofPred_eq, hinv]
      exact inv_le_one_of_one_le₀ h

/-- An element of `κ(p.point)` lies in the valuation subring `p.valuationSubring` if and only if
its seminorm at `p` is at most `1`. -/
@[simp, grind =]
theorem mem_valuationSubring_iff
    {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (p : X.BerkovichAnalytification K) {a : X.residueField p.point} :
    a ∈ p.valuationSubring ↔ p.seminorm a ≤ 1 := Iff.rfl

/-- An element of `p.valuationSubring` is a nonunit if and only if its seminorm at `p` is
strictly less than `1`. -/
theorem mem_nonunits_valuationSubring_iff
    {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (p : X.BerkovichAnalytification K) {a : p.valuationSubring} :
    a ∈ nonunits p.valuationSubring ↔ p.seminorm (a : X.residueField p.point) < 1 := by
  rw [mem_nonunits_iff]
  refine ⟨fun hnu ↦ lt_of_le_of_ne a.2 fun h1 ↦ hnu ?_, fun hlt hu ↦ ?_⟩
  · have ha : (a : X.residueField p.point) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : p.seminorm (a : X.residueField p.point)⁻¹ = 1 := by
      have hmul : p.seminorm (a : X.residueField p.point) *
          p.seminorm (a : X.residueField p.point)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      rwa [h1, one_mul] at hmul
    exact isUnit_iff_exists_inv.mpr ⟨⟨(a : X.residueField p.point)⁻¹, hinv.le⟩,
      Subtype.ext (mul_inv_cancel₀ ha)⟩
  · obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    have hmul : p.seminorm (a : X.residueField p.point) *
        p.seminorm (b : X.residueField p.point) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, hb, Subring.coe_one, map_one]
    linarith [mul_le_of_le_one_right (apply_nonneg p.seminorm (a : X.residueField p.point)) b.2]

/-- Every unit of `p.valuationSubring` has evaluation seminorm equal to `1` at `p`. -/
theorem seminorm_eq_one_of_isUnit_valuationSubring
    {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (p : X.BerkovichAnalytification K) {a : p.valuationSubring} (ha : IsUnit a) :
    p.seminorm (a : X.residueField p.point) = 1 := by
  refine le_antisymm a.2 (not_lt.mp fun hlt ↦ ?_)
  exact (p.mem_nonunits_valuationSubring_iff.mpr hlt) ha

end Scheme.BerkovichAnalytification

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- A proper flat model `(𝒳, j)` of a `K`-scheme `X` over `Spec K°`: `𝒳 ↘ Spec K°` is proper
and flat, and `X` is identified with its generic fiber via the pullback square `j`. -/
def IsProperFlatModelOver (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (j : X ⟶ 𝒳) : Prop :=
  IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
    Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
    IsPullback j (X ↘ Spec (.of K))
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (NormedField.specValuationSubringMap K)

/-- Definitional equality expanding `IsProperFlatModelOver K X 𝒳 j` into properness, flatness,
and the generic-fiber pullback square. -/
theorem isProperFlatModelOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (j : X ⟶ 𝒳) :
    IsProperFlatModelOver K X 𝒳 j =
      (IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
        Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
        IsPullback j (X ↘ Spec (.of K))
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
          (NormedField.specValuationSubringMap K)) := by rfl

/-- Characterization of a proper flat model `(𝒳, j)` of `X` over `Spec K°`: `𝒳 ↘ Spec K°` is
proper and flat, and `j` fits into a pullback square identifying `X` with the generic fiber. -/
@[grind =]
theorem isProperFlatModelOver_iff (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (j : X ⟶ 𝒳) :
    IsProperFlatModelOver K X 𝒳 j ↔
      IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
        Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
        IsPullback j (X ↘ Spec (.of K))
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
          (NormedField.specValuationSubringMap K) := by rfl

variable {K}

/-- The structural morphism `𝒳 ↘ Spec K°` of a proper flat model is proper. -/
theorem IsProperFlatModelOver.isProper_model {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.1

/-- The structural morphism `𝒳 ↘ Spec K°` of a proper flat model is flat. -/
theorem IsProperFlatModelOver.flat_model {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.2.1

/-- The generic-fiber morphism `j : X ⟶ 𝒳` of a proper flat model forms a pullback square over
`Spec K ⟶ Spec K°`. -/
theorem IsProperFlatModelOver.isPullback {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    IsPullback j (X ↘ Spec (.of K))
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (NormedField.specValuationSubringMap K) := h𝒳.2.2

/-- Base change of a proper flat model to the generic fiber `Spec K` is proper over `Spec K`. -/
theorem IsProperFlatModelOver.isProper_over {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    IsProper (X ↘ Spec (.of K)) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback h𝒳.isPullback h𝒳.isProper_model

variable (K) in
/-- Under standard Lean axioms, witness: `Spec K°` is a proper flat model of `Spec K` over `K°`.
-/
theorem isProperFlatModelOver_spec_self :
    IsProperFlatModelOver K (Spec (.of K)) (Spec (.of (NormedField.valuationSubring K)))
      (NormedField.specValuationSubringMap K) := by
  have h1 : (Spec (.of (NormedField.valuationSubring K)) ↘
      Spec (.of (NormedField.valuationSubring K))) =
      𝟙 (Spec (.of (NormedField.valuationSubring K))) := by
    rw [specOverSpec_over]; exact Spec.map_id _
  have h2 : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [specOverSpec_over]; exact Spec.map_id _
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; infer_instance
  · rw [h1]; infer_instance
  · rw [h1, h2]; exact IsPullback.of_vert_isIso ⟨by simp⟩

variable (K) in
/-- Under standard Lean axioms, dimension-1 witness: the integral projective line `ℙ¹_{K°}` is a
proper flat model of
`ℙ¹_K` over `Spec K°`. -/
theorem isProperFlatModelOver_projectiveLine :
    IsProperFlatModelOver K (TauCeti.AlgebraicGeometry.projectiveLine K)
      (TauCeti.AlgebraicGeometry.projectiveLine (NormedField.valuationSubring K))
      (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection
        (NormedField.valuationSubring K) K) := by
  let _ : Smooth (TauCeti.AlgebraicGeometry.projectiveLine (NormedField.valuationSubring K) ↘
      Spec (.of (NormedField.valuationSubring K))) :=
    SmoothOfRelativeDimension.smooth 1 _
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [NormedField.specValuationSubringMap_def]
  exact TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection
    (NormedField.valuationSubring K) K

variable (K) in
/-- Sharpness (under standard Lean axioms) witness: the affine line `𝔸¹_K = Spec K[X]` admits no
proper flat model
over `K°`. -/
theorem not_isProperFlatModelOver_affineLine
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (j : Spec (.of (Polynomial K)) ⟶ 𝒳) :
    ¬ IsProperFlatModelOver K (Spec (.of (Polynomial K))) 𝒳 j := fun h𝒳 ↦ by
  have hP : IsProper (Spec (.of (Polynomial K)) ↘ Spec (.of K)) := h𝒳.isProper_over
  exact Scheme.not_isProperVarietyOver_spec_polynomial K
    ((Scheme.isProperVarietyOver_iff_isIntegral_and_isProper K).mpr ⟨inferInstance, hP⟩)

section ReductionCenter

variable {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
  [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}

namespace Scheme.BerkovichAnalytification

/-- The canonical local ring homomorphism `K° →+* p.valuationSubring` induced by `X ↘ Spec K`. -/
@[expose] noncomputable def baseToValuationSubring
    (p : X.BerkovichAnalytification K) :
    NormedField.valuationSubring K →+* p.valuationSubring :=
  ((X.residueFieldFromBase K p.point).comp (NormedField.valuationSubring K).subtype).codRestrict
    p.valuationSubring.toSubring fun c ↦ by
      change p.seminorm (X.residueFieldFromBase K p.point (c : K)) ≤ 1
      rw [p.extends_norm]
      exact c.2

/-- The canonical ring homomorphism `K° →+* p.valuationSubring` is a local homomorphism. -/
instance isLocalHom_baseToValuationSubring
    (p : X.BerkovichAnalytification K) :
    IsLocalHom p.baseToValuationSubring where
  map_nonunit c hc := by
    by_contra hnu
    have hlt : ‖(c : K)‖ < 1 := (NormedField.mem_nonunits_valuationSubring_iff).mp hnu
    have hge : 1 ≤ p.seminorm ((p.baseToValuationSubring c : p.valuationSubring) :
        X.residueField p.point) :=
      (p.seminorm_eq_one_of_isUnit_valuationSubring hc).ge
    change 1 ≤ p.seminorm (X.residueFieldFromBase K p.point (c : K)) at hge
    rw [p.extends_norm] at hge
    linarith

end Scheme.BerkovichAnalytification

private lemma appLE_top_top {A B : Scheme.{u}} (f : A ⟶ B) :
    f.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = f.appTop := by
  change f.app ⊤ ≫ A.presheaf.map (𝟙 (op (⊤ : A.Opens))) = f.app ⊤
  simp only [Opens.map_top, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

private lemma fromSpecResidueField_appLE {X : Scheme.{u}} (x : X) (U : X.Opens) (hxU : x ∈ U)
    (hU : ⊤ ≤ (X.fromSpecResidueField x) ⁻¹ᵁ U) :
    (X.fromSpecResidueField x).appLE U ⊤ hU =
      X.evaluation U x hxU ≫ (Scheme.ΓSpecIso (X.residueField x)).inv := by
  have hst : ⊤ ≤ (X.fromSpecStalk x) ⁻¹ᵁ U := fun z _ ↦
    (IsLocalRing.specializes_closedPoint z).mem_open ((X.fromSpecStalk x) ⁻¹ᵁ U).isOpen <| by
      change X.fromSpecStalk x (IsLocalRing.closedPoint _) ∈ U
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hxU
  have hcomp : (X.fromSpecResidueField x).appLE U ⊤ hU =
      (X.fromSpecStalk x).appLE U ⊤ hst ≫ (Spec.map (X.residue x)).appTop := by
    rw [← appLE_top_top (Spec.map (X.residue x))]
    exact (Scheme.Hom.appLE_comp_appLE (Spec.map (X.residue x)) (X.fromSpecStalk x)
      U ⊤ ⊤ hst (fun _ _ ↦ trivial)).symm
  rw [hcomp]
  have h1 : (X.fromSpecStalk x).appLE U ⊤ hst =
      X.presheaf.germ U x hxU ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hxU, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← op_comp,
      show homOfLE hst ≫ homOfLE le_top = 𝟙 ⊤ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h1, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc]
  rfl

omit [IsUltrametricDist K] in
private theorem fromSpecResidueField_comp_over (x : X) :
    X.fromSpecResidueField x ≫ (X ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (X.residueFieldFromBase K x)) := by
  have h1 := (X ↘ Spec (.of K)).SpecMap_residueFieldMap_fromSpecResidueField x
  rw [← h1]
  have h2 : (Spec (.of K)).fromSpecResidueField ((X ↘ Spec (.of K)) x) =
      Spec.map (Scheme.Spec.residueFieldIsoOfField ((X ↘ Spec (.of K)) x)).inv := by
    let y : Spec (.of K) := (X ↘ Spec (.of K)) x
    obtain ⟨g, hg⟩ := Spec.map_surjective ((Spec (.of K)).fromSpecResidueField y)
    rw [← hg]
    congr 1
    have hL : (Spec.map g).appTop =
        (Spec (.of K)).Γevaluation y ≫
          (Scheme.ΓSpecIso ((Spec (.of K)).residueField y)).inv := by
      rw [hg, ← appLE_top_top]
      exact fromSpecResidueField_appLE (X := Spec (.of K)) y ⊤ trivial (fun _ _ ↦ trivial)
    have hnat := (Scheme.ΓSpecIso_inv_naturality g).symm
    rw [hL, ← Category.assoc] at hnat
    exact ((cancel_mono (Scheme.ΓSpecIso ((Spec (.of K)).residueField y)).inv).mp hnat).symm
  rw [h2, ← Spec.map_comp]
  rfl

private noncomputable def valuativeCommSqOfModel (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) :
    ValuativeCommSq (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) where
  R := p.valuationSubring
  K := X.residueField p.point
  i₁ := X.fromSpecResidueField p.point ≫ j
  i₂ := Spec.map (CommRingCat.ofHom p.baseToValuationSubring)
  commSq := ⟨by
    rw [Category.assoc, h𝒳.isPullback.w, ← Category.assoc, fromSpecResidueField_comp_over,
      NormedField.specValuationSubringMap_def, ← Spec.map_comp, ← Spec.map_comp]
    congr 1⟩

/-- The unique valuative-criterion lift `Spec R_p ⟶ 𝒳` attached to a Berkovich point
`p ∈ X^{\mathrm{an}}` and a proper flat model `h𝒳 : IsProperFlatModelOver K X 𝒳 j`. -/
noncomputable def reductionLift (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) : Spec (.of p.valuationSubring) ⟶ 𝒳 :=
  have hvc : ValuativeCriterion (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    (IsProper.eq_valuativeCriterion ▸ h𝒳.isProper_model).1.1.1
  (Classical.choice (hvc (valuativeCommSqOfModel h𝒳 p))).default.l

/-- The valuative-criterion lift `reductionLift h𝒳 p` restricts on the generic point
`Spec κ(p.point)` to `X.fromSpecResidueField p.point ≫ j`. -/
theorem reductionLift_fac_left (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) :
    Spec.map (CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))) ≫
        reductionLift h𝒳 p =
      X.fromSpecResidueField p.point ≫ j := by
  have hvc : ValuativeCriterion (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    (IsProper.eq_valuativeCriterion ▸ h𝒳.isProper_model).1.1.1
  exact (Classical.choice (hvc (valuativeCommSqOfModel h𝒳 p))).default.fac_left

/-- The valuative-criterion lift `reductionLift h𝒳 p` commutes with the structural morphism
`𝒳 ↘ Spec K°` and `Spec p.baseToValuationSubring`. -/
theorem reductionLift_fac_right (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) :
    reductionLift h𝒳 p ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      Spec.map (CommRingCat.ofHom p.baseToValuationSubring) := by
  have hvc : ValuativeCriterion (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    (IsProper.eq_valuativeCriterion ▸ h𝒳.isProper_model).1.1.1
  exact (Classical.choice (hvc (valuativeCommSqOfModel h𝒳 p))).default.fac_right

/-- The reduction center `red_𝒳(p) ∈ 𝒳` of a Berkovich point `p ∈ X^{\mathrm{an}}`, obtained as
the image of the closed point of `Spec R_p` under the valuative-criterion lift. -/
noncomputable def reductionCenter (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) : 𝒳 :=
  reductionLift h𝒳 p (IsLocalRing.closedPoint p.valuationSubring)

/-- Definitional characterization of `reductionCenter h𝒳 p` as the image of the closed point of
`Spec p.valuationSubring` under `reductionLift h𝒳 p`. -/
theorem reductionCenter_def (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) :
    reductionCenter h𝒳 p =
      reductionLift h𝒳 p (IsLocalRing.closedPoint p.valuationSubring) := by rfl

/-- In any proper flat model `𝒳`, the generic-fiber image `j p.point` specializes to
`reductionCenter h𝒳 p`. -/
theorem specializes_reductionCenter (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) :
    j p.point ⤳ reductionCenter h𝒳 p := by
  let α : CommRingCat.of p.valuationSubring ⟶ X.residueField p.point :=
    CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))
  let pt : Spec (X.residueField p.point) := IsLocalRing.closedPoint (X.residueField p.point)
  have hpt : j p.point = (reductionLift h𝒳 p) (Spec.map α pt) := by
    have hfac := congrArg (fun f : Spec (X.residueField p.point) ⟶ 𝒳 ↦ f pt)
      (reductionLift_fac_left h𝒳 p)
    have hL : (X.fromSpecResidueField p.point ≫ j) pt = j p.point := by
      rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have hR : (Spec.map α ≫ reductionLift h𝒳 p) pt = (reductionLift h𝒳 p) (Spec.map α pt) := rfl
    exact hL.symm.trans (hfac.symm.trans hR)
  rw [hpt, reductionCenter_def]
  exact (IsLocalRing.specializes_closedPoint _).map (reductionLift h𝒳 p).continuous

/-- Any open neighborhood of `reductionCenter h𝒳 p` in `𝒳` contains `j p.point`. -/
theorem mem_of_reductionCenter_mem (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {p : X.BerkovichAnalytification K} {𝒰 : 𝒳.Opens} (h : reductionCenter h𝒳 p ∈ 𝒰) :
    p.point ∈ j ⁻¹ᵁ 𝒰 :=
  (specializes_reductionCenter h𝒳 p).mem_open 𝒰.isOpen h

/-- On `Spec K` with its canonical model `Spec K°`, the reduction center of every Berkovich point
is the closed point of `Spec K°`. -/
theorem reductionCenter_spec_self (p : (Spec (.of K)).BerkovichAnalytification K) :
    reductionCenter (isProperFlatModelOver_spec_self K) p =
      IsLocalRing.closedPoint (NormedField.valuationSubring K) := by
  have h1 : (Spec (.of (NormedField.valuationSubring K)) ↘
      Spec (.of (NormedField.valuationSubring K))) =
      𝟙 (Spec (.of (NormedField.valuationSubring K))) := by
    rw [specOverSpec_over]; exact Spec.map_id _
  have hlift : reductionLift (isProperFlatModelOver_spec_self K) p =
      Spec.map (CommRingCat.ofHom p.baseToValuationSubring) := by
    simpa [h1, Category.comp_id] using reductionLift_fac_right (isProperFlatModelOver_spec_self K) p
  rw [reductionCenter_def, hlift]
  exact IsLocalRing.comap_closedPoint p.baseToValuationSubring

private lemma appLE_eq_of_eq {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (U : B.Opens)
    (V : A.Opens) (hU : V ≤ f ⁻¹ᵁ U) (hV : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hU = g.appLE U V hV := by
  subst h; rfl

/-- Any regular function on an open `𝒰 ⊆ 𝒳` nonvanishing at `reductionCenter h𝒳 p` pulls back
to a function on `j ⁻¹ᵁ 𝒰` of evaluation seminorm `1` at `p`. -/
theorem evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (p : X.BerkovichAnalytification K)
    {𝒰 : 𝒳.Opens} (u : Γ(𝒳, 𝒰)) (hu : reductionCenter h𝒳 p ∈ 𝒳.basicOpen u) :
    X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 u) p = 1 := by
  let ℓ := reductionLift h𝒳 p
  have hmem𝒰 : reductionCenter h𝒳 p ∈ 𝒰 := 𝒳.basicOpen_le u hu
  have hpre_top : ℓ ⁻¹ᵁ 𝒰 = ⊤ := top_unique fun z _ ↦
    (IsLocalRing.specializes_closedPoint z).mem_open (ℓ ⁻¹ᵁ 𝒰).isOpen hmem𝒰
  let r : CommRingCat.of p.valuationSubring :=
    (Scheme.ΓSpecIso (.of p.valuationSubring)).hom (ℓ.appLE 𝒰 ⊤ hpre_top.ge u)
  have hru : IsUnit r := by
    have hcl : IsLocalRing.closedPoint p.valuationSubring ∈
        (Spec (.of p.valuationSubring)).basicOpen (ℓ.appLE 𝒰 ⊤ hpre_top.ge u) := by
      have h1 : IsLocalRing.closedPoint p.valuationSubring ∈
          (Spec (.of p.valuationSubring)).basicOpen (ℓ.app 𝒰 u) := by
        rw [← Scheme.Hom.preimage_basicOpen]; exact hu
      have h2 := congrArg (fun V : (Spec (.of p.valuationSubring)).Opens ↦
        IsLocalRing.closedPoint p.valuationSubring ∈ V)
        ((Spec (.of p.valuationSubring)).basicOpen_res (ℓ.app 𝒰 u) (homOfLE hpre_top.ge).op)
      simp only [Scheme.Hom.appLE, eq_iff_iff] at h2 ⊢
      exact h2.mpr ⟨trivial, h1⟩
    have hinv_r : (Scheme.ΓSpecIso (.of p.valuationSubring)).inv r =
        ℓ.appLE 𝒰 ⊤ hpre_top.ge u := by
      change ((Scheme.ΓSpecIso (.of p.valuationSubring)).hom ≫
        (Scheme.ΓSpecIso (.of p.valuationSubring)).inv) _ = _
      rw [Iso.hom_inv_id]; rfl
    have hmem_basic : IsLocalRing.closedPoint p.valuationSubring ∈
        PrimeSpectrum.basicOpen r := by
      have hbo : (Spec (.of p.valuationSubring)).basicOpen (ℓ.appLE 𝒰 ⊤ hpre_top.ge u) =
          PrimeSpectrum.basicOpen r := by
        rw [← hinv_r]; exact basicOpen_eq_of_affine r
      exact hbo ▸ hcl
    exact (IsLocalRing.notMem_maximalIdeal).mp hmem_basic
  have hp_mem : p.point ∈ j ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒳 hmem𝒰
  rw [X.evalNorm_of_mem (j.app 𝒰 u) hp_mem]
  have hev_eq : X.evaluation (j ⁻¹ᵁ 𝒰) p.point hp_mem (j.app 𝒰 u) =
      (r : X.residueField p.point) := by
    let α : CommRingCat.of p.valuationSubring ⟶ X.residueField p.point :=
      CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))
    let φ : Spec (X.residueField p.point) ⟶ Spec (.of p.valuationSubring) := Spec.map α
    have hfac : φ ≫ ℓ = X.fromSpecResidueField p.point ≫ j := reductionLift_fac_left h𝒳 p
    have hfrom_pre : (X.fromSpecResidueField p.point) ⁻¹ᵁ (j ⁻¹ᵁ 𝒰) = ⊤ :=
      top_unique fun z _ ↦ by
        change (X.fromSpecResidueField p.point z) ∈ j ⁻¹ᵁ 𝒰
        rw [Scheme.fromSpecResidueField_apply]
        exact hp_mem
    have hφℓ_app : (X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge (j.app 𝒰 u) =
        φ.appTop (ℓ.appLE 𝒰 ⊤ hpre_top.ge u) := by
      have hL : (X.fromSpecResidueField p.point ≫ j).appLE 𝒰 ⊤
          (by rw [Scheme.Hom.comp_preimage]; exact hfrom_pre.ge) =
          j.app 𝒰 ≫ (X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge := by
        simp [Scheme.Hom.appLE]
      have hR : (φ ≫ ℓ).appLE 𝒰 ⊤
          (by rw [Scheme.Hom.comp_preimage, hpre_top]; exact fun _ _ ↦ trivial) =
          ℓ.appLE 𝒰 ⊤ hpre_top.ge ≫ φ.appTop := by
        rw [← appLE_top_top φ]
        exact (Scheme.Hom.appLE_comp_appLE φ ℓ 𝒰 ⊤ ⊤ hpre_top.ge (fun _ _ ↦ trivial)).symm
      have hcongr := appLE_eq_of_eq hfac.symm 𝒰 ⊤
        (by rw [Scheme.Hom.comp_preimage]; exact hfrom_pre.ge)
        (by rw [Scheme.Hom.comp_preimage, hpre_top]; exact fun _ _ ↦ trivial)
      have happ := ConcreteCategory.congr_hom (hL.symm.trans (hcongr.trans hR)) u
      simpa using happ
    have hΓ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality α)
      (ℓ.appLE 𝒰 ⊤ hpre_top.ge u)
    have htop : (Scheme.ΓSpecIso (X.residueField p.point)).hom
        ((X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge (j.app 𝒰 u)) =
        (r : X.residueField p.point) := by
      rw [hφℓ_app]
      exact hΓ
    have hev : (X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge ≫
        (Scheme.ΓSpecIso (X.residueField p.point)).hom =
        X.evaluation (j ⁻¹ᵁ 𝒰) p.point hp_mem := by
      rw [fromSpecResidueField_appLE p.point (j ⁻¹ᵁ 𝒰) hp_mem hfrom_pre.ge, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [← htop]
    exact (ConcreteCategory.congr_hom hev (j.app 𝒰 u)).symm
  rw [hev_eq]
  exact p.seminorm_eq_one_of_isUnit_valuationSubring hru

end ReductionCenter
end ProperFlatModel

/-! ### Part 2: Vertically Nef Models, Model Metrics, and Model Functions -/

section VerticallyNef

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- An invertible sheaf `ℒ` on a scheme `𝒳` over `Spec K°` is **vertically nef** if its
intersection number `(ℒ · C)` with every regular proper integral curve `C` over the residue field
`κ(K°)` mapping into the special fiber of `𝒳` is nonnegative. -/
def IsVerticallyNefOver (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (ℒ : InvertibleSheaf 𝒳) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C]
    [C.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [C.IsProperVarietyOver (IsLocalRing.ResidueField (NormedField.valuationSubring K))]
    [TauCeti.AlgebraicGeometry.IsRegular C],
    C.varietyDim (IsLocalRing.ResidueField (NormedField.valuationSubring K)) = 1 →
    ∀ (f : C ⟶ 𝒳),
      f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
          Spec.map (CommRingCat.ofHom
            (IsLocalRing.residue (NormedField.valuationSubring K))) →
      0 ≤ TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber
        (IsLocalRing.ResidueField (NormedField.valuationSubring K)) f
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk ℒ)

/-- Definitional characterization of `IsVerticallyNefOver K 𝒳 ℒ` as nonnegativity of the
intersection number `(ℒ · C)` for every regular proper integral vertical curve `C` over `κ(K°)`. -/
theorem isVerticallyNefOver_def {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (ℒ : InvertibleSheaf 𝒳) :
    IsVerticallyNefOver K 𝒳 ℒ ↔
      ∀ (C : Scheme.{u}) [IsIntegral C]
        [C.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
        [C.IsProperVarietyOver (IsLocalRing.ResidueField (NormedField.valuationSubring K))]
        [TauCeti.AlgebraicGeometry.IsRegular C],
        C.varietyDim (IsLocalRing.ResidueField (NormedField.valuationSubring K)) = 1 →
        ∀ (f : C ⟶ 𝒳),
          f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
            (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
              Spec.map (CommRingCat.ofHom
                (IsLocalRing.residue (NormedField.valuationSubring K))) →
          0 ≤ TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber
            (IsLocalRing.ResidueField (NormedField.valuationSubring K)) f
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk ℒ) := by rfl

/-- Equivalence characterizing `IsVerticallyNefOver K 𝒳 ℒ` via nonnegative intersection numbers
with all regular proper integral vertical curves `C` over `κ(K°)`. -/
theorem isVerticallyNefOver_iff {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (ℒ : InvertibleSheaf 𝒳) :
    IsVerticallyNefOver K 𝒳 ℒ ↔
      ∀ (C : Scheme.{u}) [IsIntegral C]
        [C.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
        [C.IsProperVarietyOver (IsLocalRing.ResidueField (NormedField.valuationSubring K))]
        [TauCeti.AlgebraicGeometry.IsRegular C],
        C.varietyDim (IsLocalRing.ResidueField (NormedField.valuationSubring K)) = 1 →
        ∀ (f : C ⟶ 𝒳),
          f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
            (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
              Spec.map (CommRingCat.ofHom
                (IsLocalRing.residue (NormedField.valuationSubring K))) →
          0 ≤ TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber
            (IsLocalRing.ResidueField (NormedField.valuationSubring K)) f
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk ℒ) := by rfl

/-- The trivial invertible sheaf is vertically nef on any scheme over `Spec K°`. -/
theorem isVerticallyNefOver_trivial (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] :
    IsVerticallyNefOver K 𝒳 (InvertibleSheaf.trivial 𝒳) := by
  intro C _ _ _ _ _ f _
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_trivial,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_one]

/-- Vertical nefness is invariant under isomorphism of invertible sheaves. -/
theorem IsVerticallyNefOver.of_iso {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (h : IsVerticallyNefOver K 𝒳 ℒ₁) (e : ℒ₁ ≅ ℒ₂) :
    IsVerticallyNefOver K 𝒳 ℒ₂ := by
  intro C _ _ _ _ hdim f hf
  have hmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk ℒ₁ =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk ℒ₂ :=
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳).ι.mapIso e⟩
  rw [← hmk]
  exact h C hdim f hf

private lemma curve_regular_cohom {κ : Type u} [Field κ] (C : Scheme.{u}) [IsIntegral C]
    [C.Over (Spec (.of κ))] [C.IsProperVarietyOver κ]
    [TauCeti.AlgebraicGeometry.IsRegular C] (hdim : C.varietyDim κ = 1) :
    (∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C))) ∧
    TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of κ)) ∧
    FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have hkrull : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have hdvr : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C)) := fun _ ↦ inferInstance
  have hrel : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of κ)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (C ↘ Spec (.of κ))).mpr hkrull.le
  have hfd : FiniteDimensional κ
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_isProper κ hkrull
  exact ⟨hdvr, hrel, hfd⟩

/-- The tensor product of vertically nef invertible sheaves is vertically nef. -/
theorem IsVerticallyNefOver.tensorProduct {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (h₁ : IsVerticallyNefOver K 𝒳 ℒ₁) (h₂ : IsVerticallyNefOver K 𝒳 ℒ₂) :
    IsVerticallyNefOver K 𝒳 (ℒ₁.tensorProduct ℒ₂) := by
  intro C _ _ _ _ hdim f hf
  obtain ⟨hdvr, hrel, hfd⟩ :=
    curve_regular_cohom (κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)) C hdim
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mul]
  exact add_nonneg (h₁ C hdim f hf) (h₂ C hdim f hf)

/-- Every `ℕ`-tensor power of a vertically nef invertible sheaf is vertically nef. -/
theorem IsVerticallyNefOver.pow {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {ℒ : InvertibleSheaf 𝒳}
    (h : IsVerticallyNefOver K 𝒳 ℒ) (n : ℕ) :
    IsVerticallyNefOver K 𝒳 (ℒ.npow n) := by
  induction n with
  | zero => exact isVerticallyNefOver_trivial K 𝒳
  | succ n ih => exact IsVerticallyNefOver.tensorProduct K ih h

/-- If a positive tensor power `ℒ^{\otimes n}` is vertically nef, then `ℒ` is vertically nef. -/
theorem IsVerticallyNefOver.of_pow {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {ℒ : InvertibleSheaf 𝒳}
    {n : ℕ} (hn : 0 < n) (h : IsVerticallyNefOver K 𝒳 (ℒ.npow n)) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  intro C _ _ _ _ hdim f hf
  obtain ⟨hdvr, hrel, hfd⟩ :=
    curve_regular_cohom (κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)) C hdim
  have hpow := h C hdim f hf
  rw [InvertibleSheaf.mk_npow,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pow] at hpow
  exact nonneg_of_mul_nonneg_right hpow (Int.natCast_pos.mpr hn)

/-- Every invertible sheaf on `Spec K°` is vertically nef (every vertical curve is contracted to
the closed point of `Spec K°`). -/
theorem isVerticallyNefOver_spec_valuationSubring
    (ℒ : InvertibleSheaf (Spec (.of (NormedField.valuationSubring K)))) :
    IsVerticallyNefOver K (Spec (.of (NormedField.valuationSubring K))) ℒ := by
  intro C _ _ _ _ _ f hf
  have h1 : (Spec (.of (NormedField.valuationSubring K)) ↘
      Spec (.of (NormedField.valuationSubring K))) =
      𝟙 (Spec (.of (NormedField.valuationSubring K))) := by
    rw [specOverSpec_over]; exact Spec.map_id _
  rw [h1, Category.comp_id] at hf
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_eq_zero_of_eq_comp
    (IsLocalRing.ResidueField (NormedField.valuationSubring K)) f
    (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))
    hf (t := IsLocalRing.closedPoint _) (fun y ↦ IsLocalRing.specializes_closedPoint y)]

/-- Under standard Lean axioms, dimension-1 negative witness: on the integral projective line
`ℙ¹_{K°}`, the
twisting sheaf `𝒪(-1)` is NOT vertically nef, since its intersection number with the special
fiber `ℙ¹_{κ(K°)}` is `-1 < 0`. -/
theorem not_isVerticallyNefOver_projectiveLine_twistingSheaf_neg_one :
    ¬ IsVerticallyNefOver K
        (TauCeti.AlgebraicGeometry.projectiveLine (NormedField.valuationSubring K))
        (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule (NormedField.valuationSubring K)
              (Fin 2 → NormedField.valuationSubring K)) (-1))
          inferInstance) := by
  intro hnef
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let 𝒜R := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  let 𝒜κ := TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)
  let ψ₁ : 𝒜R →+*ᵍ (fun n ↦ (𝒜R n).baseChange κ) := TauCeti.GradedAlgebra.baseChangeMap κ 𝒜R
  let ψ₂ : (fun n ↦ (𝒜R n).baseChange κ) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (κ ⊗[R] (Fin 2 → R)) :=
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom
  let ψ₃ : TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (κ ⊗[R] (Fin 2 → R)) →+*ᵍ 𝒜κ :=
    SymmetricAlgebra.gradedMap κ (TensorProduct.piScalarRight R κ κ (Fin 2)).toLinearMap
  let ψ : 𝒜R →+*ᵍ 𝒜κ := ψ₃.comp (ψ₂.comp ψ₁)
  have h₁ : HomogeneousIdeal.irrelevant (fun n ↦ (𝒜R n).baseChange κ) ≤
      (HomogeneousIdeal.irrelevant 𝒜R).map ψ₁ :=
    HomogeneousIdeal.irrelevant_le_map_baseChangeMap κ 𝒜R
  have h₂ : HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (κ ⊗[R] (Fin 2 → R))) ≤
      (HomogeneousIdeal.irrelevant (fun n ↦ (𝒜R n).baseChange κ)).map ψ₂ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _
      TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective
  have h₃ : HomogeneousIdeal.irrelevant 𝒜κ ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (κ ⊗[R] (Fin 2 → R)))).map ψ₃ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _ (fun b ↦ by
      obtain ⟨a, ha⟩ := SymmetricAlgebra.map_surjective κ
        (TensorProduct.piScalarRight R κ κ (Fin 2)).toLinearMap
        (TensorProduct.piScalarRight R κ κ (Fin 2)).surjective b
      exact ⟨a, (SymmetricAlgebra.gradedMap_apply κ _ a).trans ha⟩)
  have hψ : HomogeneousIdeal.irrelevant 𝒜κ ≤ (HomogeneousIdeal.irrelevant 𝒜R).map ψ := by
    have h21 : HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (κ ⊗[R] (Fin 2 → R))) ≤
        (HomogeneousIdeal.irrelevant 𝒜R).map (ψ₂.comp ψ₁) :=
      h₂.trans ((Ideal.map_mono h₁).trans (by
        change Ideal.map ψ₂.toRingHom
            (Ideal.map ψ₁.toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal) ≤
          Ideal.map (ψ₂.comp ψ₁).toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal
        rw [Ideal.map_map]; rfl))
    exact h₃.trans ((Ideal.map_mono h21).trans (by
      change Ideal.map ψ₃.toRingHom
          (Ideal.map (ψ₂.comp ψ₁).toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal) ≤
        Ideal.map ψ.toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal
      rw [Ideal.map_map]; rfl))
  let f : TauCeti.AlgebraicGeometry.projectiveLine κ ⟶
      TauCeti.AlgebraicGeometry.projectiveLine R :=
    Proj.map ψ hψ
  have hf_eq : f = (Proj.symmetricAlgebraMapIso κ (TensorProduct.piScalarRight R κ κ (Fin 2))).hom ≫
      (Proj.symmetricAlgebraScalarTensorIso R κ (Fin 2 → R)).hom ≫
        Proj.baseChangeProjection 𝒜R κ := by
    rw [Proj.symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom,
      Proj.baseChangeProjection_def, ← Proj.map_comp, ← Proj.map_comp]
  have hf : f ≫ (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) =
      (TauCeti.AlgebraicGeometry.projectiveLine κ ↘ Spec (.of κ)) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
    rw [hf_eq, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.over_eq_projToSpec, Category.assoc,
      (Proj.isPullback_symmetricAlgebra_baseChange R κ (Fin 2 → R)).w,
      Proj.symmetricAlgebraMapIso_hom_projToSpec_assoc]
    rfl
  have hdim : (TauCeti.AlgebraicGeometry.projectiveLine κ).varietyDim κ = 1 := by
    have hkrull : topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveLine κ) = 1 :=
      (TauCeti.AlgebraicGeometry.projectiveLine.isCurveOver κ).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim κ
      (X := TauCeti.AlgebraicGeometry.projectiveLine κ)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  let _ : TauCeti.AlgebraicGeometry.IsRegular (TauCeti.AlgebraicGeometry.projectiveLine κ) :=
    ⟨fun _ ↦ inferInstance⟩
  have hge := hnef (TauCeti.AlgebraicGeometry.projectiveLine κ) hdim f hf
  let ℒR : InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine R) :=
    ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜R (-1)) inferInstance
  let ℒκ : InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine κ) :=
    ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜κ (-1)) inferInstance
  let e : (Scheme.Modules.pullback f).obj ℒR.obj ≅ ℒκ.obj :=
    asIso (Proj.pullbackTwistingSheafMap ψ hψ (-1))
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj ℒR) =
      LineBundleClass.mk ℒκ :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩
  rw [LineBundleClass.intersectionNumber_mk,
    show InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback f).obj ℒR) =
      LineBundleClass.eulerDegree κ (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj ℒR)) from
      (LineBundleClass.eulerDegree_mk κ _).symm,
    hmk, LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf κ (-1)] at hge
  omega

end VerticallyNef

/-! ### Part 3: Simple Normal Crossings Models and Berkovich Dual Complexes -/

section SncModels

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- A proper flat model `(𝒳, j)` of `X` over `Spec K°` is a **simple normal crossings (SNC) model**
if `K°` is a discrete valuation ring, `𝒳` is regular, and at every point `x` of the special fiber,
every uniformizer `ϖ` of `K°` maps in the regular local ring `𝒪_{𝒳, x}` to a unit multiple of a
monomial in elements of `m_x` whose classes in the Zariski cotangent space `m_x / m_x²` are
`κ(x)`-linearly independent. -/
def IsSncModelOver (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (j : X ⟶ 𝒳) : Prop :=
  IsDiscreteValuationRing (NormedField.valuationSubring K) ∧
    IsProperFlatModelOver K X 𝒳 j ∧
    TauCeti.AlgebraicGeometry.IsRegular 𝒳 ∧
    ∀ (x : 𝒳),
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) x =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      ∀ (ϖ : NormedField.valuationSubring K), Irreducible ϖ →
        ∃ (r : ℕ) (u : (𝒳.presheaf.stalk x)ˣ) (b : Fin r → ℕ)
          (z : Fin r → IsLocalRing.maximalIdeal (𝒳.presheaf.stalk x)),
          (∀ i, 0 < b i) ∧
          LinearIndependent (IsLocalRing.ResidueField (𝒳.presheaf.stalk x))
            (fun i ↦ IsLocalRing.toCotangentSpace (𝒳.presheaf.stalk x) (z i)) ∧
          (𝒳.presheaf.germ ⊤ x trivial
            ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
              ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ))) =
            (u : 𝒳.presheaf.stalk x) * ∏ i : Fin r, (z i : 𝒳.presheaf.stalk x) ^ b i

/-- Definitional equality expanding `IsSncModelOver K X 𝒳 j` into the DVR base condition,
proper flatness, regularity of `𝒳`, and local monomial factorization of uniformizers on the
special fiber. -/
theorem isSncModelOver_def (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (j : X ⟶ 𝒳) :
    IsSncModelOver K X 𝒳 j =
      (IsDiscreteValuationRing (NormedField.valuationSubring K) ∧
        IsProperFlatModelOver K X 𝒳 j ∧
        TauCeti.AlgebraicGeometry.IsRegular 𝒳 ∧
        ∀ (x : 𝒳),
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) x =
            IsLocalRing.closedPoint (NormedField.valuationSubring K) →
          ∀ (ϖ : NormedField.valuationSubring K), Irreducible ϖ →
            ∃ (r : ℕ) (u : (𝒳.presheaf.stalk x)ˣ) (b : Fin r → ℕ)
              (z : Fin r → IsLocalRing.maximalIdeal (𝒳.presheaf.stalk x)),
              (∀ i, 0 < b i) ∧
              LinearIndependent (IsLocalRing.ResidueField (𝒳.presheaf.stalk x))
                (fun i ↦ IsLocalRing.toCotangentSpace (𝒳.presheaf.stalk x) (z i)) ∧
              (𝒳.presheaf.germ ⊤ x trivial
                ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
                  ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ))) =
                (u : 𝒳.presheaf.stalk x) * ∏ i : Fin r, (z i : 𝒳.presheaf.stalk x) ^ b i) := by
  rfl

/-- Characterization of an SNC model `IsSncModelOver K X 𝒳 j`: `K°` is a discrete valuation ring,
`(𝒳, j)` is a proper flat model of `X`, `𝒳` is regular, and uniformizers of `K°` locally factor as
a unit times a monomial in cotangent-independent maximal-ideal generators on the special fiber. -/
theorem isSncModelOver_iff (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (j : X ⟶ 𝒳) :
    IsSncModelOver K X 𝒳 j ↔
      IsDiscreteValuationRing (NormedField.valuationSubring K) ∧
        IsProperFlatModelOver K X 𝒳 j ∧
        TauCeti.AlgebraicGeometry.IsRegular 𝒳 ∧
        ∀ (x : 𝒳),
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) x =
            IsLocalRing.closedPoint (NormedField.valuationSubring K) →
          ∀ (ϖ : NormedField.valuationSubring K), Irreducible ϖ →
            ∃ (r : ℕ) (u : (𝒳.presheaf.stalk x)ˣ) (b : Fin r → ℕ)
              (z : Fin r → IsLocalRing.maximalIdeal (𝒳.presheaf.stalk x)),
              (∀ i, 0 < b i) ∧
              LinearIndependent (IsLocalRing.ResidueField (𝒳.presheaf.stalk x))
                (fun i ↦ IsLocalRing.toCotangentSpace (𝒳.presheaf.stalk x) (z i)) ∧
              (𝒳.presheaf.germ ⊤ x trivial
                ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
                  ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ))) =
                (u : 𝒳.presheaf.stalk x) * ∏ i : Fin r, (z i : 𝒳.presheaf.stalk x) ^ b i := by
  rfl

/-- Sharpness (under standard Lean axioms) witness: when `K°` is not a discrete valuation ring (for
instance over a
trivially valued field), no model satisfies `IsSncModelOver`. -/
theorem not_isSncModelOver_of_not_dvr (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] (j : X ⟶ 𝒳)
    (hndvr : ¬ IsDiscreteValuationRing (NormedField.valuationSubring K)) :
    ¬ IsSncModelOver K X 𝒳 j := fun h ↦ hndvr h.1

/-- Under standard Lean axioms, witness: over a discretely valued ultrametric field `K`, `Spec K°`
is an SNC model of
`Spec K`. -/
theorem isSncModelOver_spec_self [hdvr : IsDiscreteValuationRing (NormedField.valuationSubring K)] :
    IsSncModelOver K (Spec (.of K)) (Spec (.of (NormedField.valuationSubring K)))
      (NormedField.specValuationSubringMap K) := by
  have h1 : (Spec (.of (NormedField.valuationSubring K)) ↘
      Spec (.of (NormedField.valuationSubring K))) =
      𝟙 (Spec (.of (NormedField.valuationSubring K))) := by
    rw [specOverSpec_over]; exact Spec.map_id _
  have hreg : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (NormedField.valuationSubring K))) :=
    inferInstance
  refine ⟨hdvr, isProperFlatModelOver_spec_self K, hreg, fun x hx ϖ hϖ ↦ ?_⟩
  rw [h1] at hx ⊢
  change x = (IsLocalRing.closedPoint (NormedField.valuationSubring K) :
    Spec (.of (NormedField.valuationSubring K))) at hx
  rw [Scheme.Hom.id_appTop]
  let iso : (Spec (.of (NormedField.valuationSubring K))).presheaf.stalk x ≅
      CommRingCat.of (NormedField.valuationSubring K) :=
    (Spec (.of (NormedField.valuationSubring K))).presheaf.stalkCongr
      (Inseparable.of_eq hx) ≪≫ stalkClosedPointIso (.of (NormedField.valuationSubring K))
  let z₀ : (Spec (.of (NormedField.valuationSubring K))).presheaf.stalk x :=
    (Spec (.of (NormedField.valuationSubring K))).presheaf.germ ⊤ x trivial
      ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)
  have hz₀_eq : iso.hom z₀ = ϖ := by
    have h2 : ((Spec (.of (NormedField.valuationSubring K))).presheaf.germ ⊤ x trivial ≫
        iso.hom) ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ) = ϖ := by
      dsimp only [iso]
      rw [Iso.trans_hom, ← Category.assoc]
      have hcg : (Spec (.of (NormedField.valuationSubring K))).presheaf.germ ⊤ x trivial ≫
          ((Spec (.of (NormedField.valuationSubring K))).presheaf.stalkCongr
            (Inseparable.of_eq hx)).hom =
          (Spec (.of (NormedField.valuationSubring K))).presheaf.germ ⊤
            (IsLocalRing.closedPoint (NormedField.valuationSubring K)) trivial :=
        TopCat.Presheaf.germ_stalkSpecializes _ trivial (Inseparable.of_eq hx).specializes'
      rw [hcg, germ_stalkClosedPointIso_hom]
      change ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ≫
        (Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).hom) ϖ = ϖ
      rw [Iso.inv_hom_id]; rfl
    exact h2
  have hz₀_mem : z₀ ∈ IsLocalRing.maximalIdeal
      ((Spec (.of (NormedField.valuationSubring K))).presheaf.stalk x) := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    exact hϖ.not_isUnit (hz₀_eq ▸ hu.map iso.hom.hom)
  have hz₀_not_sq : z₀ ∉ (IsLocalRing.maximalIdeal
      ((Spec (.of (NormedField.valuationSubring K))).presheaf.stalk x)) ^ 2 := by
    intro hsq
    have hmap : iso.hom z₀ ∈ (IsLocalRing.maximalIdeal (NormedField.valuationSubring K)) ^ 2 := by
      have hle : Ideal.map iso.hom.hom (IsLocalRing.maximalIdeal _) ≤
          IsLocalRing.maximalIdeal (NormedField.valuationSubring K) := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
        intro hu
        have ha' : IsUnit a := by
          have h := hu.map iso.inv.hom
          have heq : iso.inv (iso.hom a) = a := by
            change (iso.hom ≫ iso.inv) a = a; rw [iso.hom_inv_id]; rfl
          rwa [heq] at h
        exact (IsLocalRing.mem_maximalIdeal _).mp ha ha'
      have hsq' := Ideal.mem_map_of_mem iso.hom.hom hsq
      rw [Ideal.map_pow] at hsq'
      exact Ideal.pow_right_mono hle 2 hsq'
    rw [hz₀_eq, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmap
    obtain ⟨c, hc⟩ := hmap
    have hc' : ϖ * (1 - ϖ * c) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hc, sub_self]
    have h0 : 1 - ϖ * c = 0 := (mul_eq_zero.mp hc').resolve_left hϖ.ne_zero
    have hunit : IsUnit ϖ := isUnit_iff_exists_inv.mpr ⟨c, sub_eq_zero.mp h0 |>.symm⟩
    exact hϖ.not_isUnit hunit
  refine ⟨1, 1, fun _ ↦ 1, fun _ ↦ ⟨z₀, hz₀_mem⟩, fun _ ↦ Nat.one_pos, ?_, by simp [z₀]⟩
  rw [linearIndependent_unique_iff]
  intro hzero
  rw [IsLocalRing.toCotangentSpace_eq_toCotangent, Ideal.toCotangent_eq_zero] at hzero
  exact hz₀_not_sq hzero

variable {K}

/-- A local regular function `f ∈ Γ(𝒳, 𝒰)` is **vertical** on `𝒰` if its zero locus on `𝒰` lies
entirely in the special fiber of `𝒳 → Spec K°`. -/
def IsVerticalSection {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {𝒰 : 𝒳.Opens} (f : Γ(𝒳, 𝒰)) : Prop :=
  ∀ y ∈ 𝒰, y ∉ 𝒳.basicOpen f →
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) y =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)

/-- The **Berkovich dual complex (skeleton)** `Δ_𝒳 ⊆ X^{\mathrm{an}}` of a proper flat model
`h𝒳 : IsProperFlatModelOver K X 𝒳 j`: the set of points `p ∈ X^{\mathrm{an}}` whose evaluation
seminorms near `reductionCenter h𝒳 p` are maximal among all points with the same reduction center
and the same seminorms on vertical regular functions near `reductionCenter h𝒳 p`. -/
def sncDualComplex {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : Set (X.BerkovichAnalytification K) :=
  {p | ∀ q : X.BerkovichAnalytification K,
    reductionCenter h𝒳 q = reductionCenter h𝒳 p →
    (∀ (𝒰 : 𝒳.Opens) (v : Γ(𝒳, 𝒰)), reductionCenter h𝒳 p ∈ 𝒰 →
      IsVerticalSection (K := K) v →
      X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 v) q = X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 v) p) →
    ∀ (𝒰 : 𝒳.Opens) (f : Γ(𝒳, 𝒰)), reductionCenter h𝒳 p ∈ 𝒰 →
      X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 f) q ≤ X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 f) p}

/-- Membership criterion for the Berkovich dual complex `sncDualComplex h𝒳`: a point `p` lies in
`Δ_𝒳` if and only if its evaluation seminorms near `reductionCenter h𝒳 p` dominate those of every
point with the same reduction center and the same seminorms on local vertical regular sections. -/
theorem mem_sncDualComplex_iff {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (p : X.BerkovichAnalytification K) :
    p ∈ sncDualComplex h𝒳 ↔
      ∀ q : X.BerkovichAnalytification K,
        reductionCenter h𝒳 q = reductionCenter h𝒳 p →
        (∀ (𝒰 : 𝒳.Opens) (v : Γ(𝒳, 𝒰)), reductionCenter h𝒳 p ∈ 𝒰 →
          IsVerticalSection (K := K) v →
          X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 v) q = X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 v) p) →
        ∀ (𝒰 : 𝒳.Opens) (f : Γ(𝒳, 𝒰)), reductionCenter h𝒳 p ∈ 𝒰 →
          X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 f) q ≤ X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 f) p := by
  rfl

/-- A finite positive Borel measure `μ` on `X^{\mathrm{an}}` is **supported on the dual complex**
`Δ_𝒳` of a proper flat model `h𝒳` if `μ(Δ_𝒳ᶜ) = 0`. -/
def IsSupportedOnSncDualComplex {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (μ : MeasureTheory.FiniteMeasure (X.BerkovichAnalytification K)) : Prop :=
  (μ : MeasureTheory.Measure (X.BerkovichAnalytification K)) (sncDualComplex h𝒳)ᶜ = 0

/-- A finite positive Borel measure `μ` on `X^{\mathrm{an}}` is supported on the dual complex
`sncDualComplex h𝒳` if and only if the complement `(sncDualComplex h𝒳)ᶜ` has `μ`-measure zero. -/
@[simp, grind =]
theorem isSupportedOnSncDualComplex_iff {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (μ : MeasureTheory.FiniteMeasure (X.BerkovichAnalytification K)) :
    IsSupportedOnSncDualComplex h𝒳 μ ↔
      (μ : MeasureTheory.Measure (X.BerkovichAnalytification K)) (sncDualComplex h𝒳)ᶜ = 0 := by
  rfl

variable (K) in
/-- On `Spec K`, the dual complex of the canonical model `Spec K°` is the whole analytification. -/
theorem sncDualComplex_spec_self :
    sncDualComplex (isProperFlatModelOver_spec_self K) = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true, mem_sncDualComplex_iff]
  intro q _ _ _ _ _
  rw [Subsingleton.elim q p]

variable (K) in
/-- On `Spec K`, every finite positive Borel measure is supported on the dual complex of
`Spec K°`. -/
theorem isSupportedOnSncDualComplex_spec_self
    (μ : MeasureTheory.FiniteMeasure ((Spec (.of K)).BerkovichAnalytification K)) :
    IsSupportedOnSncDualComplex (isProperFlatModelOver_spec_self K) μ := by
  rw [isSupportedOnSncDualComplex_iff, sncDualComplex_spec_self, Set.compl_univ,
    MeasureTheory.measure_empty]

end SncModels

end AlgebraicGeometry
