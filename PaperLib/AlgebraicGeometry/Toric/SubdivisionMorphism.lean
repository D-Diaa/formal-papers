module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.Geometry.Toric.Algebraic.Examples.AffinePlane.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Analytic.Cone.Manifold
public import TauCeti.Geometry.Toric.Analytic.Fan.Affine.Space
public import TauCeti.Geometry.Toric.Analytic.Fan.Boundary.NormalForm
public import TauCeti.Geometry.Toric.Analytic.Fan.Manifold
public import TauCeti.Geometry.Toric.Analytic.Fan.Map.Holomorphic
public import TauCeti.Geometry.Toric.Analytic.Fan.Map.Subdivision
public import TauCeti.Geometry.Toric.Analytic.Fan.Map.Torus

import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization

/-!
# Proper Birational Subdivision Morphisms and Analytic Monomial Coordinates

Scheme-theoretic and complex-analytic morphisms induced by subdivisions of toric fans:

1. **Proper birationality of fan subdivision morphisms**: for any subdivision
   `h : Φ.IsSubdivision Ψ` of finite fans in an integral lattice, the induced toric morphism
   `h.toFanHom.algebraicMap : Φ.algebraicRealization ⟶ Ψ.algebraicRealization` restricts to the
   identity on the dense torus, has maximal isomorphism open containing the target dense torus,
   and is birational (`IsBirational`). Over `Spec ℂ`, it is separated, locally of finite type,
   quasi-compact, satisfies the valuative criterion (`ValuativeCriterion`), and is therefore a
   proper birational modification (`IsProper` and `IsModification`) under standard Lean axioms.
2. **Analytic blowdown to affine space and monomial chart coordinates (`X = Y^M`)**: for any
   regular subdivision of the standard orthant fan `Fan.affineSpace b hi`, the global analytic map
   to `ι → ℂ` is proper, holomorphic (`ContMDiff` of any order `m : ℕ∞ω`), and torus-equivariant.
   In a full-dimensional regular cone chart parameterized by `ℂⁿ` via a primitive ray basis `v`,
   the blowdown coordinates evaluate as monomials `∏ k, y k ^ (b.coord j (v k)).toNat`, and the
   toric boundary components passing through the chart are cut out by the coordinate hyperplanes
   `y k = 0`.
3. **Positive and sharpness witnesses**: the blowup fan of the affine plane induces a proper
   birational modification, whereas the open subfan inclusion `𝔸¹_ℂ ↪ ℙ¹_ℂ` induces a birational
   open immersion that fails to be surjective, proper, or a modification, witnessing sharpness of
   the equal-support condition `Φ.support = Ψ.support`.

## Main declarations

- `TauCeti.Toric.Fan.IsSubdivision.isBirational_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.isSeparated_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.locallyOfFiniteType_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.quasiCompact_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.valuativeCriterion_existence_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.valuativeCriterion_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.isProper_algebraicMap`,
  `TauCeti.Toric.Fan.IsSubdivision.isModification_algebraicMap`
- `TauCeti.Toric.Fan.IsSubdivision.analyticToAffineSpace`,
  `TauCeti.Toric.Fan.IsSubdivision.isProperMap_analyticToAffineSpace`,
  `TauCeti.Toric.Fan.IsSubdivision.contMDiff_analyticToAffineSpace`,
  `TauCeti.Toric.Fan.chartFromEuclidean`,
  `TauCeti.Toric.Fan.chartFromEuclideanPartialDiffeomorph`,
  `TauCeti.Toric.Fan.chartFromEuclidean_mem_analyticBoundaryComponent_ray_iff`,
  `TauCeti.Toric.Fan.IsSubdivision.analyticToAffineSpace_chartFromEuclidean`
- `Toric.isModification_affinePlaneBlowUpFan_algebraicMap`,
  `Toric.affineLineToProjectiveLineFanHom`,
  `Toric.isBirational_affineLineToProjectiveLine_algebraicMap`,
  `Toric.not_isProper_affineLineToProjectiveLine_algebraicMap`,
  `Toric.not_isModification_affineLineToProjectiveLine_algebraicMap`
-/

public section

open AlgebraicGeometry CategoryTheory Limits Multiplicative Set Topology
open scoped ContDiff Manifold
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan.IsSubdivision

/-! ### Part 1A: Dense Torus Compatibility and Birationality of Subdivision Morphisms -/

section Birational

universe u
variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ Ψ : Fan i}

/-- Two fans related by a subdivision are simultaneously nonempty or empty. -/
theorem nonempty_cones_iff (h : Φ.IsSubdivision Ψ) : Nonempty Φ.cones ↔ Nonempty Ψ.cones := by
  refine ⟨fun ⟨σ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ?_⟩
  · obtain ⟨τ, hτ, -⟩ := h.exists_cone_le σ.2; exact ⟨⟨τ, hτ⟩⟩
  · obtain ⟨σ, hσ, -, -⟩ := h.exists_mem_cone τ.2 τ.1.zero_mem; exact ⟨⟨σ, hσ⟩⟩

private lemma isEmpty_algebraicRealization_of_isEmpty_cones (Ω : Fan i) [IsEmpty Ω.cones] :
    IsEmpty Ω.algebraicRealization :=
  ⟨fun x ↦ isEmptyElim (Ω.exists_affineToricChartι_apply_eq x).choose⟩

private lemma isIso_of_isEmpty {X Y : Scheme.{u}} [IsEmpty X] [IsEmpty Y] (f : X ⟶ Y) :
    IsIso f := by
  have : Surjective f := ⟨fun y ↦ isEmptyElim y⟩
  have : IsOpenImmersion f :=
    IsOpenImmersion.of_forall_source_exists f (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
  exact (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨inferInstance, inferInstance⟩

private lemma exists_cone_le_of_algebraicMap_mem_range (h : Φ.IsSubdivision Ψ)
    {x : Φ.algebraicRealization} (τ : Ψ.cones)
    (hx : h.toFanHom.algebraicMap x ∈ Set.range (Ψ.affineToricChartι τ)) :
    ∃ (σ' : Φ.cones) (y' : Φ.affineToricChart σ'),
      Φ.affineToricChartι σ' y' = x ∧ σ'.1 ≤ τ.1 := by
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineToricChartι_apply_eq x
  let υ : Ψ.cones := ⟨h.toFanHom.leastCone σ.2, h.toFanHom.leastCone_mem σ.2⟩
  have hυ := Ψ.isToricCone υ.2
  obtain ⟨m, hm, hmυτ⟩ := hυ.rational.exists_mem_dualSemigroup_inf_ker_eq Ψ.lattice
    (Ψ.inf_isFaceOf_left υ.2 τ.2)
  have hρ := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Ψ.lattice m).mp hm)
  have hy' : h.toFanHom.affineToricChartMap σ y ∈
      Set.range (faceAffineToricSchemeMap Ψ.lattice hρ) := by
    rw [← Scheme.Hom.comp_apply, h.toFanHom.affineToricChartι_comp_algebraicMap,
      Scheme.Hom.comp_apply] at hx
    have hυτ : Ψ.affineToricChartι υ (h.toFanHom.affineToricChartMap σ y) ∈
        Set.range (Ψ.affineToricChartι (υ ⊓ τ)) := by
      rw [← Fan.range_affineToricChartι_inter_range_affineToricChartι]; exact ⟨⟨_, rfl⟩, hx⟩
    have hinf : υ ⊓ τ = ⟨_, Ψ.mem_of_isFaceOf υ.2 hρ⟩ := Subtype.ext hmυτ.symm
    rw [hinf, ← Fan.faceAffineToricSchemeMap_comp_affineToricChartι hρ] at hυτ
    obtain ⟨z, hz⟩ := hυτ; rw [Scheme.Hom.comp_apply] at hz
    exact ⟨z, (Ψ.affineToricChartι υ).isOpenEmbedding.injective hz⟩
  have hmaps : Set.MapsTo h.toFanHom.realMap (σ.1 : Set V) (υ.1 : Set V) :=
    fun v hv ↦ h.toFanHom.map_le_leastCone σ.2 ⟨v, hv, rfl⟩
  rw [← Set.mem_preimage, FanHom.affineToricChartMap_def,
    preimage_range_faceAffineToricSchemeMap_inf_ker Φ.lattice Ψ.lattice _ _ _ hmaps
      (Φ.isToricCone σ.2).fg hυ.fg ⟨m, hm⟩] at hy'
  obtain ⟨y', hy'⟩ := hy'
  have hσ' := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice _).mp
    (dualSemigroupMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap h.toFanHom.realMap
      h.toFanHom.map_lattice hmaps ⟨m, hm⟩).2)
  refine ⟨⟨_, Φ.mem_of_isFaceOf σ.2 hσ'⟩, y', ?_, fun v hv ↦ ?_⟩
  · rw [← hy', ← Scheme.Hom.comp_apply,
      Fan.faceAffineToricSchemeMap_comp_affineToricChartι (τ := ⟨_, Φ.mem_of_isFaceOf σ.2 hσ'⟩)]
  · have hv_ker : v ∈ PointedCone.ofSubmodule (LinearMap.ker (Ψ.lattice.realCharacter m)) := by
      have hk := LinearMap.mem_ker.mp hv.2
      rw [coe_dualSemigroupMap,
        Φ.lattice.realCharacter_comp Ψ.lattice h.toFanHom.latticeMap h.toFanHom.realMap
          h.toFanHom.map_lattice, h.toFanHom_realMap, LinearMap.comp_id] at hk
      have hlat : Φ.lattice = Ψ.lattice := Subsingleton.elim _ _
      exact LinearMap.mem_ker.mpr (hlat ▸ hk)
    have hv_inf : v ∈ υ.1 ⊓ τ.1 := hmυτ ▸ ⟨h.le_leastCone σ.2 hv.1, hv_ker⟩
    exact hv_inf.2

/-- On the canonical dense torus inclusions, the algebraic morphism of a fan subdivision commutes
on the nose (`Φ.denseTorus = Ψ.denseTorus` by proof irrelevance of `IsIntegralLattice`). -/
@[reassoc]
theorem denseTorusι_comp_algebraicMap_eq (h : Φ.IsSubdivision Ψ) (hΦ : Nonempty Φ.cones)
    (hΨ : Nonempty Ψ.cones) :
    Φ.denseTorusι hΦ ≫ h.toFanHom.algebraicMap = Ψ.denseTorusι hΨ := by
  rw [h.toFanHom.denseTorusι_comp_algebraicMap hΦ,
    Ψ.denseTorusι_eq ⟨⟨_, h.toFanHom.leastCone_mem hΦ.some.2⟩⟩ hΨ]
  have hid : affineToricSchemeMap (σ := (⊥ : PointedCone ℝ V)) (τ := (⊥ : PointedCone ℝ V))
      Φ.lattice Ψ.lattice h.toFanHom.latticeMap h.toFanHom.realMap
      h.toFanHom.map_lattice (by simp [Set.MapsTo]) = 𝟙 Φ.denseTorus := by
    have hlat : Ψ.lattice = Φ.lattice := Subsingleton.elim _ _
    cases hlat
    simpa only [h.toFanHom_latticeMap, h.toFanHom_realMap] using
      affineToricSchemeMap_id Φ.lattice (⊥ : PointedCone ℝ V)
  rw [hid, Category.id_comp]

/-- Under a fan subdivision `h : Φ.IsSubdivision Ψ`, the preimage of the target dense torus open is
exactly the source dense torus open. -/
theorem preimage_opensRange_denseTorusι (h : Φ.IsSubdivision Ψ) (hΦ : Nonempty Φ.cones)
    (hΨ : Nonempty Ψ.cones) :
    h.toFanHom.algebraicMap ⁻¹ᵁ (Ψ.denseTorusι hΨ).opensRange =
      (Φ.denseTorusι hΦ).opensRange := by
  apply TopologicalSpace.Opens.ext
  change h.toFanHom.algebraicMap ⁻¹' Set.range (Ψ.denseTorusι hΨ) = Set.range (Φ.denseTorusι hΦ)
  ext x; constructor
  · intro hx
    rw [Set.mem_preimage, Ψ.denseTorusι_eq_affineToricChartι hΨ (Ψ.bot_mem hΨ.some.2)] at hx
    obtain ⟨⟨σ'c, hσ'c⟩, y', rfl, hle⟩ :=
      h.exists_cone_le_of_algebraicMap_mem_range ⟨⊥, Ψ.bot_mem hΨ.some.2⟩ hx
    obtain rfl : σ'c = ⊥ := le_bot_iff.mp hle
    rw [← Φ.denseTorusι_eq_affineToricChartι hΦ hσ'c]; exact ⟨y', rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [← Scheme.Hom.comp_apply, h.denseTorusι_comp_algebraicMap_eq hΦ hΨ]⟩

/-- The open dense torus of `Ψ` is contained in the maximal isomorphism open of
`h.toFanHom.algebraicMap`. -/
theorem opensRange_denseTorusι_le_maxIsoOpen (h : Φ.IsSubdivision Ψ) (hΨ : Nonempty Ψ.cones) :
    (Ψ.denseTorusι hΨ).opensRange ≤ h.toFanHom.algebraicMap.maxIsoOpen := by
  have hΦ : Nonempty Φ.cones := h.nonempty_cones_iff.mpr hΨ
  rw [Scheme.Hom.le_maxIsoOpen_iff]
  let f := h.toFanHom.algebraicMap; let U := (Ψ.denseTorusι hΨ).opensRange
  have hpre_set : (f ⁻¹ᵁ U : Set Φ.algebraicRealization) = Set.range (Φ.denseTorusι hΦ) :=
    congrArg SetLike.coe (h.preimage_opensRange_denseTorusι hΦ hΨ)
  let iΦ : Φ.denseTorus ⟶ (f ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ U).ι (Φ.denseTorusι hΦ) (by rw [Scheme.Opens.range_ι, hpre_set])
  let iΨ : Ψ.denseTorus ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (Ψ.denseTorusι hΨ) (by simp [U])
  have hiΦ : IsIso iΦ := by
    refine (isIso_iff_isOpenImmersion_and_surjective iΦ).mpr ⟨inferInstance, ⟨fun x ↦ ?_⟩⟩
    obtain ⟨t, ht⟩ : x.1 ∈ Set.range (Φ.denseTorusι hΦ) := hpre_set ▸ x.2
    exact ⟨t, (f ⁻¹ᵁ U).ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]; exact ht)⟩
  have hiΨ : IsIso iΨ := by
    refine (isIso_iff_isOpenImmersion_and_surjective iΨ).mpr ⟨inferInstance, ⟨fun y ↦ ?_⟩⟩
    obtain ⟨t, ht⟩ := y.2
    exact ⟨t, U.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]; exact ht)⟩
  have hcomm : iΦ ≫ (f ∣_ U) = iΨ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    exact h.denseTorusι_comp_algebraicMap_eq hΦ hΨ
  have : IsIso (iΦ ≫ (f ∣_ U)) := hcomm ▸ hiΨ
  exact IsIso.of_isIso_comp_left iΦ (f ∣_ U)

/-- **Birationality of fan subdivision morphisms**: for any subdivision `h : Φ.IsSubdivision Ψ`,
the induced morphism `h.toFanHom.algebraicMap` is birational. -/
theorem isBirational_algebraicMap (h : Φ.IsSubdivision Ψ) :
    IsBirational h.toFanHom.algebraicMap := by
  by_cases hΦ : Nonempty Φ.cones
  · have hΨ : Nonempty Ψ.cones := h.nonempty_cones_iff.mp hΦ
    have hle := h.opensRange_denseTorusι_le_maxIsoOpen hΨ
    have hpre_le : (Φ.denseTorusι hΦ).opensRange ≤
        h.toFanHom.algebraicMap ⁻¹ᵁ h.toFanHom.algebraicMap.maxIsoOpen := by
      rw [← h.preimage_opensRange_denseTorusι hΦ hΨ]
      exact h.toFanHom.algebraicMap.preimage_mono hle
    rw [isBirational_iff_dense_maxIsoOpen]
    exact ⟨(Ψ.denseRange_denseTorusι hΨ).mono hle, (Φ.denseRange_denseTorusι hΦ).mono hpre_le⟩
  · rw [not_nonempty_iff] at hΦ
    have hΨ : IsEmpty Ψ.cones := not_nonempty_iff.mp (h.nonempty_cones_iff.not.mp
      (not_nonempty_iff.mpr hΦ))
    have := isEmpty_algebraicRealization_of_isEmpty_cones Φ
    have := isEmpty_algebraicRealization_of_isEmpty_cones Ψ
    have := isIso_of_isEmpty h.toFanHom.algebraicMap
    infer_instance

end Birational

/-! ### Part 1B: Separatedness, Finite Type, Valuative Criterion, and Properness -/

section ProperModification

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ Ψ : Fan i}

/-- For any fan subdivision `h : Φ.IsSubdivision Ψ`, `h.toFanHom.algebraicMap` is separated. -/
theorem isSeparated_algebraicMap (h : Φ.IsSubdivision Ψ) :
    IsSeparated h.toFanHom.algebraicMap := by
  have : IsSeparated (h.toFanHom.algebraicMap ≫ Ψ.algebraicRealizationStructureMap) := by
    rw [h.toFanHom.algebraicMap_comp_algebraicRealizationStructureMap]; infer_instance
  exact IsSeparated.of_comp h.toFanHom.algebraicMap Ψ.algebraicRealizationStructureMap

/-- For any fan subdivision `h : Φ.IsSubdivision Ψ`, `h.toFanHom.algebraicMap` is
quasi-separated. -/
theorem quasiSeparated_algebraicMap (h : Φ.IsSubdivision Ψ) :
    QuasiSeparated h.toFanHom.algebraicMap := by
  have := h.isSeparated_algebraicMap; infer_instance

/-- For any fan subdivision `h : Φ.IsSubdivision Ψ`, `h.toFanHom.algebraicMap` is locally of
finite type. -/
theorem locallyOfFiniteType_algebraicMap (h : Φ.IsSubdivision Ψ) :
    LocallyOfFiniteType h.toFanHom.algebraicMap := by
  have : LocallyOfFiniteType (h.toFanHom.algebraicMap ≫ Ψ.algebraicRealizationStructureMap) := by
    rw [h.toFanHom.algebraicMap_comp_algebraicRealizationStructureMap]; infer_instance
  exact locallyOfFiniteType_of_comp h.toFanHom.algebraicMap Ψ.algebraicRealizationStructureMap

/-- For any fan subdivision `h : Φ.IsSubdivision Ψ`, `h.toFanHom.algebraicMap` is quasi-compact. -/
theorem quasiCompact_algebraicMap (h : Φ.IsSubdivision Ψ) :
    QuasiCompact h.toFanHom.algebraicMap := by
  refine MorphismProperty.of_postcomp (W' := @QuasiSeparated) @QuasiCompact
    h.toFanHom.algebraicMap Ψ.algebraicRealizationStructureMap inferInstance ?_
  rw [h.toFanHom.algebraicMap_comp_algebraicRealizationStructureMap]; infer_instance

private lemma exists_mem_dualSemigroup_apply_lt_zero (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) {n₀ : N} (hn₀ : i n₀ ∉ σ) :
    ∃ μ ∈ dualSemigroup hi σ, μ n₀ < 0 := by
  classical
  have := hi.free; have := hi.finite
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.mp hσ
  obtain ⟨x, μ, hsum, hμ, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos
      (Option.elim · (-n₀) (fun a : s ↦ (a : N)))
  have hμs : ∀ a ∈ s, 0 ≤ μ a := fun a ha ↦ by simpa using hμ (some ⟨a, ha⟩)
  have hx0 : x none = 0 := by
    by_contra hne
    have hp : (0 : ℝ) < (x none : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have h1 : x none • n₀ = ∑ a : s, x (some a) • (a : N) := by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, smul_neg] at hsum
      exact neg_add_eq_zero.mp hsum
    have heq : (x none : ℝ) • i n₀ = ∑ a : s, (x (some a) : ℝ) • i (a : N) := by
      simpa only [Nat.cast_smul_eq_nsmul, map_nsmul, map_sum] using congrArg i h1
    have hmem : (x none : ℝ) • i n₀ ∈ PointedCone.hull ℝ (i '' (s : Set N)) := by
      rw [heq]
      exact Submodule.sum_mem _ fun a _ ↦ PointedCone.smul_mem _ (Nat.cast_nonneg _)
        (PointedCone.subset_hull (Set.mem_image_of_mem i a.2))
    exact hn₀ ((PointedCone.smul_mem_iff _ hp).mp hmem)
  refine ⟨μ, (mem_dualSemigroup_hull_image hi s μ).mpr hμs, ?_⟩
  have hp : 0 < -μ n₀ := by simpa [hx0] using hpos none
  omega

private lemma exists_cone_between_forall_combination_mem_dualSemigroup
    (h : Φ.IsSubdivision Ψ) (ρ : Φ.cones) (τ : Ψ.cones) (hρτ : ρ.1 ≤ τ.1)
    [Fintype {σ : Φ.cones // ρ.1 ≤ σ.1 ∧ σ.1 ≤ τ.1}]
    (P : ∀ σ : Φ.cones, ρ.1 ≤ σ.1 → σ.1 ≤ τ.1 → dualSemigroup Φ.lattice σ.1 → Prop)
    (hP_perp : ∀ (σ : Φ.cones) (hρσ : ρ.1 ≤ σ.1) (hστ : σ.1 ≤ τ.1)
      (m : dualSemigroup Φ.lattice σ.1), ¬ P σ hρσ hστ m →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.1)
    (hP_no_comb : ∀ (mS : ∀ s : {σ : Φ.cones // ρ.1 ≤ σ.1 ∧ σ.1 ≤ τ.1},
        dualSemigroup Φ.lattice s.1.1),
      (∀ s, ¬ P s.1 s.2.1 s.2.2 (mS s)) →
      ∀ c : {σ : Φ.cones // ρ.1 ≤ σ.1 ∧ σ.1 ≤ τ.1} → ℕ,
        ∑ s, c s • (mS s : N →+ ℤ) ∈ dualSemigroup Ψ.lattice τ.1 → c = 0) :
    ∃ (σ : Φ.cones) (hρσ : ρ.1 ≤ σ.1) (hστ : σ.1 ≤ τ.1),
      ∀ m : dualSemigroup Φ.lattice σ.1, P σ hρσ hστ m := by
  classical
  by_contra! hbad
  let S := {σ : Φ.cones // ρ.1 ≤ σ.1 ∧ σ.1 ≤ τ.1}
  choose mS hmS using fun s : S ↦ hbad s.1 s.2.1 s.2.2
  have hm_perp : ∀ s : S, (mS s : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.1 :=
    fun s ↦ hP_perp s.1 s.2.1 s.2.2 (mS s) (hmS s)
  obtain ⟨sρ, hsρ⟩ := isLatticeRational_iff.mp (Φ.isToricCone ρ.2).rational
  let n₀ : N := ∑ a ∈ sρ, a
  have hn₀_mem : i n₀ ∈ ρ.1 := by
    rw [hsρ]; change i (∑ a ∈ sρ, a) ∈ PointedCone.hull ℝ (i '' (sρ : Set N)); rw [map_sum]
    exact Submodule.sum_mem _ fun a ha ↦ PointedCone.subset_hull (Set.mem_image_of_mem i ha)
  have hn₀_le : ∀ σ' : Φ.cones, i n₀ ∈ σ'.1 → ρ.1 ≤ σ'.1 := by
    intro σ' hn₀'
    have hface : (ρ.1 ⊓ σ'.1).IsFaceOf ρ.1 := Φ.inf_isFaceOf_left ρ.2 σ'.2
    have hsum_mem : ∑ a : sρ, (1 : ℝ) • i (a : N) ∈ ρ.1 ⊓ σ'.1 := by
      have heq : ∑ a : sρ, (1 : ℝ) • i (a : N) = i n₀ := by
        simpa [n₀, map_sum] using Finset.sum_attach sρ fun a ↦ i a
      exact heq ▸ ⟨hn₀_mem, hn₀'⟩
    rw [hsρ, PointedCone.hull, Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    exact (hface.mem_of_sum_smul_mem
      (fun b : sρ ↦ hsρ ▸ PointedCone.subset_hull (Set.mem_image_of_mem i b.2))
      (fun _ ↦ zero_le_one) hsum_mem ⟨a, ha⟩ zero_lt_one).2
  obtain ⟨tτ, htτ⟩ := isLatticeRational_iff.mp (Ψ.isToricCone τ.2).rational
  let A : S ⊕ tτ → (tτ → ℤ) :=
    Sum.elim (fun s b ↦ (mS s : N →+ ℤ) (b : N)) (fun b ↦ -Pi.single b (1 : ℤ))
  obtain ⟨x, φ, hsum, hφ, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos A
  have hx_inl : (fun s : S ↦ x (Sum.inl s)) = 0 := by
    refine hP_no_comb mS hmS (fun s ↦ x (Sum.inl s)) ?_
    have hmem_hull : ∑ s : S, x (Sum.inl s) • (mS s : N →+ ℤ) ∈
        dualSemigroup Ψ.lattice (PointedCone.hull ℝ (i '' (tτ : Set N))) := by
      refine (mem_dualSemigroup_hull_image Ψ.lattice tτ _).mpr fun b hb ↦ ?_
      have hb1 : ∑ s : S, (x (Sum.inl s) : ℤ) * (mS s : N →+ ℤ) b +
          -(x (Sum.inr ⟨b, hb⟩) : ℤ) = 0 := by
        simpa [A, Fintype.sum_sum_type, Pi.single_apply, nsmul_eq_mul] using
          congrFun hsum ⟨b, hb⟩
      have hsum_apply : (∑ s : S, x (Sum.inl s) • (mS s : N →+ ℤ)) b =
          ∑ s : S, (x (Sum.inl s) : ℤ) * (mS s : N →+ ℤ) b := by simp
      rw [hsum_apply]; omega
    rwa [← htτ] at hmem_hull
  let c : tτ → ℕ := fun b ↦ (-φ (Pi.single b 1)).toNat
  have hc : ∀ b : tτ, φ (Pi.single b 1) = -(c b : ℤ) := fun b ↦ by
    have hnonneg : 0 ≤ -φ (Pi.single b 1) := by simpa [A] using hφ (Sum.inr b)
    have hto := Int.toNat_of_nonneg hnonneg
    change ((c b : ℕ) : ℤ) = -φ (Pi.single b 1) at hto; omega
  let z : N := ∑ b : tτ, c b • (b : N)
  have hz_mem : i z ∈ τ.1 := by
    rw [htτ, map_sum]
    exact Submodule.sum_mem _ fun b _ ↦ map_nsmul i (c b) (b : N) ▸
      nsmul_mem (PointedCone.subset_hull (Set.mem_image_of_mem i b.2)) (c b)
  have hz_neg : ∀ s : S, (mS s : N →+ ℤ) z < 0 := by
    intro s
    have hxs : x (Sum.inl s) = 0 := congrFun hx_inl s
    have hp := hpos (Sum.inl s); rw [hxs, Nat.cast_zero, zero_add] at hp
    have hφA : φ (A (Sum.inl s)) = -(mS s : N →+ ℤ) z := by
      have hexp : A (Sum.inl s) = ∑ b : tτ, ((mS s : N →+ ℤ) (b : N)) • Pi.single b (1 : ℤ) := by
        ext b; simp [A, Pi.single_apply]
      have hmz : -(mS s : N →+ ℤ) z = ∑ b : tτ, -((mS s : N →+ ℤ) (c b • (b : N))) := by
        simp [z, map_sum, Finset.sum_neg_distrib]
      rw [hexp, map_sum, hmz]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, hc b]
      simp only [Int.cast_id, mul_neg, mul_comm]
    omega
  let Bad := {σ' : Φ.cones // ¬ ρ.1 ≤ σ'.1}
  have : Fintype Bad := Fintype.ofFinite Bad
  choose μB hμB_mem hμB_neg using fun b : Bad ↦
    exists_mem_dualSemigroup_apply_lt_zero Φ.lattice (Φ.isToricCone b.1.2).rational
      (fun hn ↦ b.2 (hn₀_le b.1 hn))
  let M : ℕ := ∑ b : Bad, ((μB b z).natAbs + 1)
  have hp_mem : i (M • n₀ + z) ∈ τ.1 := by
    rw [map_add, map_nsmul]; exact τ.1.add_mem (nsmul_mem (hρτ hn₀_mem) M) hz_mem
  obtain ⟨σ, hσ_mem, hστ, hp_σ⟩ := h.exists_mem_cone τ.2 hp_mem
  have hρσ : ρ.1 ≤ σ := by
    by_contra hnot
    let b : Bad := ⟨⟨σ, hσ_mem⟩, hnot⟩
    have hle_M : (μB b z).natAbs + 1 ≤ M :=
      Finset.single_le_sum (f := fun b' : Bad ↦ (μB b' z).natAbs + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have hval_nonneg := (mem_dualSemigroup Φ.lattice (μB b)).mp (hμB_mem b) hp_σ
    rw [Φ.lattice.realCharacter_apply] at hval_nonneg
    have hint_nonneg : 0 ≤ (μB b) (M • n₀ + z) := by exact_mod_cast hval_nonneg
    rw [map_add, map_nsmul, nsmul_eq_mul] at hint_nonneg
    have h1 : μB b n₀ ≤ -1 := by have := hμB_neg b; omega
    have h2 : μB b z ≤ (μB b z).natAbs := Int.le_natAbs
    have h3 : (M : ℤ) * μB b n₀ ≤ -(M : ℤ) := by have : (0 : ℤ) ≤ M := Nat.cast_nonneg M; nlinarith
    omega
  let s₀ : S := ⟨⟨σ, hσ_mem⟩, hρσ, hστ⟩
  have hval_nonneg := (mem_dualSemigroup Φ.lattice (mS s₀ : N →+ ℤ)).mp (mS s₀).2 hp_σ
  rw [Φ.lattice.realCharacter_apply] at hval_nonneg
  have hint_nonneg : 0 ≤ (mS s₀ : N →+ ℤ) (M • n₀ + z) := by exact_mod_cast hval_nonneg
  have hm_n0 : (mS s₀ : N →+ ℤ) n₀ = 0 := by
    have hr := (mem_conePerpSubgroup_iff.mp (hm_perp s₀)) (i n₀) hn₀_mem
    rw [Φ.lattice.realCharacter_apply] at hr; exact_mod_cast hr
  rw [map_add, map_nsmul, nsmul_eq_mul, hm_n0, mul_zero, zero_add] at hint_nonneg
  exact (hz_neg s₀).not_ge hint_nonneg

private lemma spec_factors_through_openImmersion_of_closedPoint_mem
    {A : Type} [CommRing A] [IsLocalRing A] {U X : Scheme.{0}}
    (j : U ⟶ X) [IsOpenImmersion j] (g : Spec (CommRingCat.of A) ⟶ X)
    (hpt : g (IsLocalRing.closedPoint A) ∈ Set.range j) :
    ∃ b : Spec (CommRingCat.of A) ⟶ U, b ≫ j = g := by
  refine ⟨IsOpenImmersion.lift j g ?_, IsOpenImmersion.lift_fac j g _⟩
  rintro _ ⟨p, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint p).map g.continuous).mem_open
    j.isOpenEmbedding.isOpen_range hpt

/-- **Existence part of the valuative criterion for toric fan subdivisions**: every valuative
commutative square over `h.toFanHom.algebraicMap` admits a lift. -/
theorem valuativeCriterion_existence_algebraicMap (h : Φ.IsSubdivision Ψ) :
    ValuativeCriterion.Existence h.toFanHom.algebraicMap := by
  classical
  intro S
  let f := h.toFanHom.algebraicMap
  let spRK : Spec (CommRingCat.of S.K) ⟶ Spec (CommRingCat.of S.R) :=
    Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
  let ptR : Spec (CommRingCat.of S.R) := IsLocalRing.closedPoint S.R
  let ptK : Spec (CommRingCat.of S.K) := IsLocalRing.closedPoint S.K
  obtain ⟨τ, xτ, hxτ⟩ := Ψ.exists_affineToricChartι_apply_eq (S.i₂ ptR)
  obtain ⟨bτ, hbτ⟩ := spec_factors_through_openImmersion_of_closedPoint_mem
    (Ψ.affineToricChartι τ) S.i₂ ⟨xτ, hxτ⟩
  obtain ⟨φR_cat, rfl⟩ := Spec.map_surjective bτ
  let φR : affineCoordinateRing Ψ.lattice τ.1 →+* S.R := φR_cat.hom
  have hi₁_mem : f (S.i₁ ptK) ∈ Set.range (Ψ.affineToricChartι τ) := by
    have heq : (S.i₁ ≫ f) ptK = (spRK ≫ Spec.map φR_cat ≫ Ψ.affineToricChartι τ) ptK := by
      rw [S.commSq.w, hbτ]
    change (S.i₁ ≫ f) ptK ∈ Set.range (Ψ.affineToricChartι τ)
    rw [heq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
  obtain ⟨σ₁, xσ₁, hxσ₁, hσ₁_le_τ⟩ := h.exists_cone_le_of_algebraicMap_mem_range τ hi₁_mem
  have : Fintype Φ.cones := Fintype.ofFinite Φ.cones
  let FactorCones : Set Φ.cones :=
    {ρ : Φ.cones | ρ.1 ≤ σ₁.1 ∧ S.i₁ ptK ∈ Set.range (Φ.affineToricChartι ρ)}
  obtain ⟨ρ, hρ_mem, hρ_min⟩ :=
    FactorCones.toFinset.exists_min_image (fun ρ' : Φ.cones ↦ (Set.Iic ρ').toFinset.card)
      (Set.toFinset_nonempty.mpr ⟨σ₁, le_rfl, ⟨xσ₁, hxσ₁⟩⟩)
  rw [Set.mem_toFinset] at hρ_mem
  have hρ_le_τ : ρ.1 ≤ τ.1 := hρ_mem.1.trans hσ₁_le_τ
  obtain ⟨bρ, hbρ⟩ := spec_factors_through_openImmersion_of_closedPoint_mem
    (Φ.affineToricChartι ρ) S.i₁ hρ_mem.2
  obtain ⟨φK_cat, rfl⟩ := Spec.map_surjective bρ
  let φK : affineCoordinateRing Φ.lattice ρ.1 →+* S.K := φK_cat.hom
  have hφK_perp : ∀ m : dualSemigroup Φ.lattice ρ.1,
      φK (MonoidAlgebra.single (ofAdd m) 1) ≠ 0 →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.1 := by
    intro m hm_ne
    have hface_m := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice m).mp m.2)
    let ρ' : Φ.cones := ⟨_, Φ.mem_of_isFaceOf ρ.2 hface_m⟩
    have hpt_basic : (Spec.map φK_cat) ptK ∈
        Set.range (faceAffineToricSchemeMap Φ.lattice hface_m) := by
      rw [range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone ρ.2).fg m]
      let ptK' : PrimeSpectrum S.K := ptK
      change MonoidAlgebra.single (ofAdd m) (1 : ℂ) ∉ ((Spec.map φK_cat) ptK).asIdeal
      rw [Spec.map_apply]
      change MonoidAlgebra.single (ofAdd m) (1 : ℂ) ∉ (PrimeSpectrum.comap φK ptK').asIdeal
      rw [PrimeSpectrum.comap_asIdeal,
        (Ideal.eq_bot_or_top ptK'.asIdeal).resolve_right ptK'.isPrime.ne_top]
      exact fun hmem_id ↦ hm_ne (Ideal.mem_bot.mp hmem_id)
    have hρ'_fac : ρ' ∈ FactorCones := by
      refine ⟨hface_m.le.trans hρ_mem.1, ?_⟩
      obtain ⟨z, hz⟩ := hpt_basic
      exact ⟨z, by rw [← hbρ, Scheme.Hom.comp_apply, ← hz, ← Scheme.Hom.comp_apply,
        Fan.faceAffineToricSchemeMap_comp_affineToricChartι (τ := ρ') hface_m]⟩
    have hsub_iic : (Set.Iic ρ').toFinset ⊆ (Set.Iic ρ).toFinset := fun κ hκ ↦ by
      rw [Set.mem_toFinset] at hκ ⊢; exact hκ.trans hface_m.le
    have heq_iic := Finset.eq_of_subset_of_card_le hsub_iic
      (hρ_min ρ' (Set.mem_toFinset.mpr hρ'_fac))
    have hρ_in : ρ ∈ (Set.Iic ρ').toFinset := by
      rw [heq_iic, Set.mem_toFinset]; exact Set.mem_Iic.mpr le_rfl
    rw [Set.mem_toFinset] at hρ_in
    have hρ_eq : ρ.1 = ρ'.1 := le_antisymm hρ_in hface_m.le
    exact mem_conePerpSubgroup_iff.mpr fun x hx ↦
      LinearMap.mem_ker.mp ((hρ_eq ▸ hx : x ∈ ρ'.1).2)
  have hmaps_ρτ : Set.MapsTo h.toFanHom.realMap (ρ.1 : Set V) (τ.1 : Set V) := by
    rw [h.toFanHom_realMap]; exact fun x hx ↦ hρ_le_τ hx
  have hcomm_ρτ : (algebraMap S.R S.K).comp φR =
      φK.comp (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
        h.toFanHom.realMap h.toFanHom.map_lattice hmaps_ρτ).toRingHom := by
    have hsch : Spec.map φK_cat ≫ affineToricSchemeMap Φ.lattice Ψ.lattice
          h.toFanHom.latticeMap h.toFanHom.realMap h.toFanHom.map_lattice hmaps_ρτ =
        spRK ≫ Spec.map φR_cat := by
      rw [← cancel_mono (Ψ.affineToricChartι τ), Category.assoc,
        ← h.toFanHom.affineToricChartι_comp_algebraicMap_of_mapsTo ρ τ hmaps_ρτ,
        ← Category.assoc, hbρ, S.commSq.w, Category.assoc, hbτ]
    rw [affineToricSchemeMap_def, ← Spec.map_comp, ← Spec.map_comp] at hsch
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective hsch)).symm
  have hφK_on_τ : ∀ m : dualSemigroup Ψ.lattice τ.1,
      φK (MonoidAlgebra.single (ofAdd ⟨(m : N →+ ℤ), dualSemigroup_anti Φ.lattice hρ_le_τ m.2⟩) 1) =
        algebraMap S.R S.K (φR (MonoidAlgebra.single (ofAdd m) 1)) := by
    intro m
    have hc := RingHom.congr_fun hcomm_ρτ (MonoidAlgebra.single (ofAdd m) 1)
    rw [RingHom.comp_apply, RingHom.comp_apply] at hc; rw [hc]; congr 1
    change _ = affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
      h.toFanHom.realMap h.toFanHom.map_lattice hmaps_ρτ (MonoidAlgebra.single (ofAdd m) 1)
    rw [affineCoordinateRingMap_single]; congr 2; ext n; simp
  let P : ∀ σ : Φ.cones, ρ.1 ≤ σ.1 → σ.1 ≤ τ.1 → dualSemigroup Φ.lattice σ.1 → Prop :=
    fun σ hρσ _ m ↦
      φK (MonoidAlgebra.single (ofAdd ⟨(m : N →+ ℤ), dualSemigroup_anti Φ.lattice hρσ m.2⟩) 1) ∈
        Set.range (algebraMap S.R S.K)
  have hP_perp : ∀ (σ : Φ.cones) (hρσ : ρ.1 ≤ σ.1) (hστ : σ.1 ≤ τ.1)
      (m : dualSemigroup Φ.lattice σ.1), ¬ P σ hρσ hστ m →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.1 :=
    fun σ hρσ _ m hnot ↦ hφK_perp ⟨(m : N →+ ℤ), dualSemigroup_anti Φ.lattice hρσ m.2⟩
      fun h0 ↦ hnot ⟨0, by simp [h0]⟩
  let Idx := {σ : Φ.cones // ρ.1 ≤ σ.1 ∧ σ.1 ≤ τ.1}
  have : Fintype Idx := Fintype.ofFinite Idx
  have hP_no_comb : ∀ (mS : ∀ s : Idx, dualSemigroup Φ.lattice s.1.1),
      (∀ s, ¬ P s.1 s.2.1 s.2.2 (mS s)) →
      ∀ c : Idx → ℕ, ∑ s, c s • (mS s : N →+ ℤ) ∈ dualSemigroup Ψ.lattice τ.1 → c = 0 := by
    intro mS hmS c hcomb; by_contra hc_ne
    have hex : ∃ s₀ : Idx, 0 < c s₀ := by
      by_contra! hall; exact hc_ne (funext fun s ↦ Nat.eq_zero_of_le_zero (hall s))
    obtain ⟨s₀, hs₀⟩ := hex
    let u : Idx → S.K := fun s ↦ φK (MonoidAlgebra.single (ofAdd ⟨(mS s : N →+ ℤ),
      dualSemigroup_anti Φ.lattice s.2.1 (mS s).2⟩) 1)
    have hu_notMem : ∀ s : Idx, u s ∉ Set.range (algebraMap S.R S.K) := hmS
    have hu_inv_mem : ∀ s : Idx, ∃ r : S.R, algebraMap S.R S.K r = (u s)⁻¹ ∧ ¬ IsUnit r := by
      intro s
      obtain ⟨a, b, hb, hub⟩ := IsFractionRing.div_surjective (A := S.R) (u s)
      have hb0 : algebraMap S.R S.K b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      have ha0 : algebraMap S.R S.K a ≠ 0 := fun h0 ↦ hu_notMem s ⟨0, by simp [← hub, h0]⟩
      obtain ⟨r, har | hbr⟩ := ValuationRing.cond a b
      · have hr_eq : algebraMap S.R S.K r = (u s)⁻¹ := by
          have hmul : algebraMap S.R S.K a * algebraMap S.R S.K r = algebraMap S.R S.K b := by
            rw [← map_mul, har]
          rw [← hub, inv_div]; exact (eq_div_iff ha0).mpr (by rw [mul_comm, hmul])
        refine ⟨r, hr_eq, fun ⟨ur, hur⟩ ↦ hu_notMem s ⟨↑ur⁻¹, ?_⟩⟩
        have hmul : algebraMap S.R S.K (↑ur * ↑ur⁻¹) = 1 := by simp
        rw [map_mul, hur, hr_eq] at hmul
        exact (inv_eq_of_mul_eq_one_right hmul).symm.trans (inv_inv (u s))
      · exfalso; refine hu_notMem s ⟨r, ?_⟩
        have hmul : algebraMap S.R S.K b * algebraMap S.R S.K r = algebraMap S.R S.K a := by
          rw [← map_mul, hbr]
        rw [← hub]; exact (eq_div_iff hb0).mpr (by rw [mul_comm, hmul])
    choose rS hrS_eq hrS_nonunit using hu_inv_mem
    let m₀ : dualSemigroup Ψ.lattice τ.1 := ⟨∑ s, c s • (mS s : N →+ ℤ), hcomb⟩
    have hprod_u :
        ∏ s : Idx, u s ^ c s = algebraMap S.R S.K (φR (MonoidAlgebra.single (ofAdd m₀) 1)) := by
      rw [← hφK_on_τ m₀]
      have hsingle_prod : (∏ s : Idx,
          (MonoidAlgebra.single (ofAdd (⟨(mS s : N →+ ℤ),
            dualSemigroup_anti Φ.lattice s.2.1 (mS s).2⟩ : dualSemigroup Φ.lattice ρ.1))
              (1 : ℂ)) ^ c s) =
          MonoidAlgebra.single (ofAdd ⟨(m₀ : N →+ ℤ),
            dualSemigroup_anti Φ.lattice hρ_le_τ m₀.2⟩) 1 := by
        have hpow : ∀ s : Idx,
            (MonoidAlgebra.single (ofAdd (⟨(mS s : N →+ ℤ),
              dualSemigroup_anti Φ.lattice s.2.1 (mS s).2⟩ : dualSemigroup Φ.lattice ρ.1))
                (1 : ℂ)) ^ c s =
            MonoidAlgebra.single (ofAdd (c s • (⟨(mS s : N →+ ℤ),
              dualSemigroup_anti Φ.lattice s.2.1 (mS s).2⟩ :
                dualSemigroup Φ.lattice ρ.1))) 1 :=
          fun s ↦ by rw [MonoidAlgebra.single_pow, one_pow, ofAdd_nsmul]
        simp_rw [hpow, MonoidAlgebra.prod_single, Finset.prod_const_one, ← ofAdd_sum]
        congr 2; ext n; simp [m₀]
      have hmp := map_prod φK (fun s : Idx ↦
        (MonoidAlgebra.single (ofAdd (⟨(mS s : N →+ ℤ),
          dualSemigroup_anti Φ.lattice s.2.1 (mS s).2⟩ : dualSemigroup Φ.lattice ρ.1))
            (1 : ℂ)) ^ c s) Finset.univ
      simpa only [map_pow, hsingle_prod] using hmp.symm
    have hu_ne : ∀ s : Idx, u s ≠ 0 := fun s h0 ↦ hu_notMem s ⟨0, by simp [h0]⟩
    have hone_K :
        algebraMap S.R S.K (φR (MonoidAlgebra.single (ofAdd m₀) 1) * ∏ s, rS s ^ c s) = 1 := by
      rw [map_mul, ← hprod_u, map_prod]; simp_rw [map_pow, hrS_eq]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun s _ ↦ by rw [← mul_pow, mul_inv_cancel₀ (hu_ne s), one_pow]
    have hone_R : φR (MonoidAlgebra.single (ofAdd m₀) 1) * ∏ s, rS s ^ c s = 1 :=
      FaithfulSMul.algebraMap_injective S.R S.K (by simpa using hone_K)
    have hunit_prod : IsUnit (∏ s : Idx, rS s ^ c s) :=
      ⟨⟨∏ s, rS s ^ c s, φR (MonoidAlgebra.single (ofAdd m₀) 1),
        by rw [mul_comm, hone_R], hone_R⟩, rfl⟩
    have hunit_pow : IsUnit (rS s₀ ^ c s₀) := IsUnit.prod_univ_iff.mp hunit_prod s₀
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs₀.ne'
    rw [hk, pow_succ'] at hunit_pow
    exact hrS_nonunit s₀ (isUnit_of_mul_isUnit_left hunit_pow)
  obtain ⟨σ, hρσ, hστ, hσ_memR⟩ :=
    exists_cone_between_forall_combination_mem_dualSemigroup h ρ τ hρ_le_τ P hP_perp hP_no_comb
  have hinj : Function.Injective (algebraMap S.R S.K) :=
    FaithfulSMul.algebraMap_injective S.R S.K
  have hc_in_R : ∀ z : ℂ, ∃ r : S.R,
      algebraMap S.R S.K r = φK (algebraMap ℂ (affineCoordinateRing Φ.lattice ρ.1) z) := by
    intro z
    have hc := RingHom.congr_fun hcomm_ρτ (algebraMap ℂ (affineCoordinateRing Ψ.lattice τ.1) z)
    rw [RingHom.comp_apply, RingHom.comp_apply] at hc
    refine ⟨φR (algebraMap ℂ (affineCoordinateRing Ψ.lattice τ.1) z), ?_⟩
    rw [hc]; congr 1; exact AlgHom.commutes _ z
  choose cFun hcFun using hc_in_R
  choose gFun hgFun using fun m : dualSemigroup Φ.lattice σ.1 ↦
    (hσ_memR m : ∃ r : S.R, algebraMap S.R S.K r =
      φK (MonoidAlgebra.single (ofAdd ⟨(m : N →+ ℤ), dualSemigroup_anti Φ.lattice hρσ m.2⟩) 1))
  let cR : ℂ →+* S.R :=
    { toFun := cFun
      map_one' := hinj (by rw [hcFun 1, map_one, map_one, map_one])
      map_mul' x y := hinj (by rw [map_mul, hcFun (x * y), hcFun x, hcFun y, map_mul, map_mul])
      map_zero' := hinj (by rw [hcFun 0, map_zero, map_zero, map_zero])
      map_add' x y := hinj (by rw [map_add, hcFun (x + y), hcFun x, hcFun y, map_add, map_add]) }
  let gMon : Multiplicative (dualSemigroup Φ.lattice σ.1) →* S.R :=
    { toFun u := gFun (toAdd u)
      map_one' := hinj <| by
        rw [hgFun (toAdd 1), toAdd_one]
        have h1 : (MonoidAlgebra.single (ofAdd (0 : dualSemigroup Φ.lattice ρ.1)) (1 : ℂ) :
            affineCoordinateRing Φ.lattice ρ.1) = 1 := rfl
        rw [show (⟨((0 : dualSemigroup Φ.lattice σ.1) : N →+ ℤ), _⟩ :
            dualSemigroup Φ.lattice ρ.1) = 0 from rfl, h1, map_one, map_one]
      map_mul' u v := hinj <| by
        rw [(algebraMap S.R S.K).map_mul, toAdd_mul, hgFun (toAdd u + toAdd v), hgFun (toAdd u),
          hgFun (toAdd v), ← φK.map_mul, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        congr 3 }
  let ψR : affineCoordinateRing Φ.lattice σ.1 →+* S.R :=
    MonoidAlgebra.liftNCRingHom cR gMon (fun _ _ ↦ Commute.all _ _)
  have hψR_comp : (algebraMap S.R S.K).comp ψR =
      φK.comp (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ)).toRingHom := by
    apply MonoidAlgebra.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change algebraMap S.R S.K (ψR (MonoidAlgebra.single 1 z)) = _
      rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
      change algebraMap S.R S.K (cFun z) = _
      rw [hcFun z]; congr 1
      exact (AlgHom.commutes
        (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ)) z).symm
    · intro u
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change algebraMap S.R S.K (ψR (MonoidAlgebra.single u 1)) = _
      rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
      change algebraMap S.R S.K (gFun (toAdd u)) = _
      rw [hgFun (toAdd u)]; congr 1
      obtain ⟨m, rfl⟩ := ofAdd.surjective u
      change _ = faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ)
        (MonoidAlgebra.single (ofAdd m) 1)
      rw [faceAffineCoordinateRingMap_single, toAdd_ofAdd]
  have hmaps_στ : Set.MapsTo h.toFanHom.realMap (σ.1 : Set V) (τ.1 : Set V) := by
    rw [h.toFanHom_realMap]; exact fun x hx ↦ hστ hx
  have hψR_φR : ψR.comp (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
        h.toFanHom.realMap h.toFanHom.map_lattice hmaps_στ).toRingHom = φR := by
    apply RingHom.ext; intro x; apply hinj
    have h1 := RingHom.congr_fun hψR_comp
      (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
        h.toFanHom.realMap h.toFanHom.map_lattice hmaps_στ x)
    have h2 := RingHom.congr_fun hcomm_ρτ x
    rw [RingHom.comp_apply, RingHom.comp_apply] at h1 h2
    change algebraMap S.R S.K (ψR ((affineCoordinateRingMap Φ.lattice Ψ.lattice
      h.toFanHom.latticeMap h.toFanHom.realMap h.toFanHom.map_lattice hmaps_στ) x)) =
      algebraMap S.R S.K (φR x)
    rw [h1, h2]; congr 1
    have hcomp_ring :
        ((faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ)).comp
          (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
            h.toFanHom.realMap h.toFanHom.map_lattice hmaps_στ)).toRingHom =
        (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
          h.toFanHom.realMap h.toFanHom.map_lattice hmaps_ρτ).toRingHom := by
      apply MonoidAlgebra.ringHom_ext
      · intro z
        exact (((faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ)).comp
          (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
            h.toFanHom.realMap h.toFanHom.map_lattice hmaps_στ)).commutes z).trans
          ((affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
            h.toFanHom.realMap h.toFanHom.map_lattice hmaps_ρτ).commutes z).symm
      · intro u
        obtain ⟨m, rfl⟩ := ofAdd.surjective u
        change faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ)
          (affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
            h.toFanHom.realMap h.toFanHom.map_lattice hmaps_στ (MonoidAlgebra.single (ofAdd m) 1)) =
          affineCoordinateRingMap Φ.lattice Ψ.lattice h.toFanHom.latticeMap
            h.toFanHom.realMap h.toFanHom.map_lattice hmaps_ρτ (MonoidAlgebra.single (ofAdd m) 1)
        rw [affineCoordinateRingMap_single, faceAffineCoordinateRingMap_single,
          affineCoordinateRingMap_single]
        congr 2; ext n; simp
    exact RingHom.congr_fun hcomp_ring x
  refine ⟨⟨Spec.map (CommRingCat.ofHom ψR) ≫ Φ.affineToricChartι σ, ?_, ?_⟩⟩
  · have htop : spRK ≫ Spec.map (CommRingCat.ofHom ψR) =
        Spec.map φK_cat ≫ faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.2 ρ.2 hρσ) := by
      rw [faceAffineToricSchemeMap_def, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hψR_comp, CommRingCat.ofHom_comp]
      rfl
    rw [← Category.assoc, htop, Category.assoc,
      Fan.faceAffineToricSchemeMap_comp_affineToricChartι, hbρ]
  · rw [Category.assoc, h.toFanHom.affineToricChartι_comp_algebraicMap_of_mapsTo σ τ hmaps_στ,
      ← Category.assoc, affineToricSchemeMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hψR_φR]
    exact hbτ

/-- **Valuative criterion of properness for toric fan subdivisions**: every valuative commutative
square over `h.toFanHom.algebraicMap` has a unique lift. -/
theorem valuativeCriterion_algebraicMap (h : Φ.IsSubdivision Ψ) :
    ValuativeCriterion h.toFanHom.algebraicMap := by
  have := h.isSeparated_algebraicMap
  exact ValuativeCriterion.iff.mpr
    ⟨h.valuativeCriterion_existence_algebraicMap,
      IsSeparated.valuativeCriterion h.toFanHom.algebraicMap⟩

/-- **Properness of fan subdivision morphisms**: for any subdivision `h : Φ.IsSubdivision Ψ`,
the induced scheme morphism `h.toFanHom.algebraicMap` is proper. -/
theorem isProper_algebraicMap (h : Φ.IsSubdivision Ψ) : IsProper h.toFanHom.algebraicMap := by
  have := h.quasiCompact_algebraicMap; have := h.quasiSeparated_algebraicMap
  have := h.locallyOfFiniteType_algebraicMap
  exact IsProper.of_valuativeCriterion h.toFanHom.algebraicMap h.valuativeCriterion_algebraicMap

/-- **Subdivision morphisms are modifications**: for any subdivision `h : Φ.IsSubdivision Ψ`,
the induced scheme morphism `h.toFanHom.algebraicMap` is a proper birational modification. -/
theorem isModification_algebraicMap (h : Φ.IsSubdivision Ψ) :
    IsModification h.toFanHom.algebraicMap := by
  have := h.isBirational_algebraicMap; have := h.isProper_algebraicMap
  exact IsBirational.isModification h.toFanHom.algebraicMap

end ProperModification

/-! ### Part 2A: Global Analytic Blowdown Morphism to Complex Affine Space -/

section AnalyticToAffineSpace

universe u
variable {N V : Type u} {ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {b : Module.Basis ι ℤ N} {i : N →+ V} {hi : IsIntegralLattice i} {Φ : Fan i}

/-- For a subdivision `h : Φ.IsSubdivision (Fan.affineSpace b hi)`, every coordinate functional
`(b.coord j).toAddMonoidHom` lies in `dualSemigroup Φ.lattice σ.1` for every cone `σ` of `Φ`. -/
theorem coord_mem_dualSemigroup (h : Φ.IsSubdivision (Fan.affineSpace b hi)) (j : ι)
    (σ : Φ.cones) : (b.coord j).toAddMonoidHom ∈ dualSemigroup Φ.lattice σ.1 := by
  obtain ⟨τ, hτ, hle⟩ := h.exists_cone_le σ.2
  have hlat : Φ.lattice = (Fan.affineSpace b hi).lattice := Subsingleton.elim _ _
  rw [hlat]; exact dualSemigroup_anti _ hle (Fan.coord_mem_dualSemigroup_affineSpace b hi j ⟨τ, hτ⟩)

/-- Canonical global analytic blowdown map from the analytic realization of a regular subdivision
of `Fan.affineSpace b hi` to complex affine space `ι → ℂ`. -/
noncomputable def analyticToAffineSpace (h : Φ.IsSubdivision (Fan.affineSpace b hi))
    (hΦ : Φ.IsRegular) : Φ.analyticRealization hΦ → (ι → ℂ) :=
  fun x ↦ Fan.affineSpaceHomeomorph b hi
    (h.toFanHom.analyticMap hΦ (Fan.isRegular_affineSpace b hi) x)

/-- Definitional unfolding of `TauCeti.Toric.Fan.IsSubdivision.analyticToAffineSpace`. -/
theorem analyticToAffineSpace_def (h : Φ.IsSubdivision (Fan.affineSpace b hi)) (hΦ : Φ.IsRegular) :
    h.analyticToAffineSpace hΦ = fun x ↦ Fan.affineSpaceHomeomorph b hi
      (h.toFanHom.analyticMap hΦ (Fan.isRegular_affineSpace b hi) x) := (rfl)

/-- Evaluation of `analyticToAffineSpace` at a point `x` and coordinate `j : ι` equals the global
analytic character of `b.coord j` on `Φ`. -/
@[simp, grind =]
theorem analyticToAffineSpace_apply (h : Φ.IsSubdivision (Fan.affineSpace b hi))
    (hΦ : Φ.IsRegular) (x : Φ.analyticRealization hΦ) (j : ι) :
    h.analyticToAffineSpace hΦ x j =
      Φ.analyticCharacter hΦ (b.coord j).toAddMonoidHom (h.coord_mem_dualSemigroup j) x := by
  rw [analyticToAffineSpace, Fan.affineSpaceHomeomorph_apply,
    h.toFanHom.analyticCharacter_analyticMap hΦ (Fan.isRegular_affineSpace b hi)]
  congr 1; simp

/-- **Properness of the analytic blowdown to affine space**: `h.analyticToAffineSpace hΦ` is a
proper continuous map. -/
theorem isProperMap_analyticToAffineSpace (h : Φ.IsSubdivision (Fan.affineSpace b hi))
    (hΦ : Φ.IsRegular) : IsProperMap (h.analyticToAffineSpace hΦ) :=
  (Fan.affineSpaceHomeomorph b hi).isProperMap.comp
    (h.isProperMap_analyticMap hΦ (Fan.isRegular_affineSpace b hi))

/-- **Holomorphy of the analytic blowdown to affine space**: `h.analyticToAffineSpace hΦ` is
`ContMDiff` of every smoothness order `m : ℕ∞ω`. -/
theorem contMDiff_analyticToAffineSpace (h : Φ.IsSubdivision (Fan.affineSpace b hi))
    (hΦ : Φ.IsRegular) (m : ℕ∞ω) :
    let _ := Φ.analyticChartedSpace hΦ
    ContMDiff 𝓘(ℂ, Fin (Module.finrank ℤ N) → ℂ) 𝓘(ℂ, ι → ℂ) m (h.analyticToAffineSpace hΦ) := by
  let _ := Φ.analyticChartedSpace hΦ
  let _ := (Fan.affineSpace b hi).analyticChartedSpace (Fan.isRegular_affineSpace b hi)
  exact (Fan.contMDiff_affineSpaceHomeomorph b hi m).comp
    (h.toFanHom.contMDiff_analyticMap hΦ (Fan.isRegular_affineSpace b hi) m)

/-- **Torus equivariance of the analytic blowdown**: torus action scales the `j`-th coordinate by
`t (b.coord j)`. -/
@[grind =]
theorem analyticToAffineSpace_smul (h : Φ.IsSubdivision (Fan.affineSpace b hi))
    (hΦ : Φ.IsRegular) (t : ComplexTorus N) (x : Φ.analyticRealization hΦ) (j : ι) :
    h.analyticToAffineSpace hΦ (t • x) j =
      (t (b.coord j).toAddMonoidHom : ℂ) * h.analyticToAffineSpace hΦ x j := by
  simp only [analyticToAffineSpace_apply, Fan.analyticCharacter_smul]

/-- Restriction of `analyticToAffineSpace` to the dense complex torus evaluates the coordinate
characters `b.coord j`. -/
@[grind =]
theorem analyticToAffineSpace_analyticTorusι (h : Φ.IsSubdivision (Fan.affineSpace b hi))
    (hΦ : Φ.IsRegular) (hΦ₀ : Nonempty Φ.cones) (t : ComplexTorus N) (j : ι) :
    h.analyticToAffineSpace hΦ (Φ.analyticTorusι hΦ hΦ₀ t) j =
      (t (b.coord j).toAddMonoidHom : ℂ) := by
  simp only [analyticToAffineSpace_apply, Fan.analyticCharacter_analyticTorusι]

end AnalyticToAffineSpace

end TauCeti.Toric.Fan.IsSubdivision

/-! ### Part 2B: Full-Dimensional Regular Cone Charts and Boundary Hyperplane Equations -/

namespace TauCeti.Toric.Fan

section EuclideanChart

universe u
variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i) (hΦ : Φ.IsRegular) (σ : Φ.cones) {n : ℕ} (κ : ToricRay σ.1 ≃ Fin n)
  {v : Module.Basis (Fin n) ℤ N}

/-- Integral basis of `N` indexed by `ToricRay σ.1 ⊕ Fin 0` obtained by reindexing a `Fin n`-basis
`v` along a ray equivalence `κ : ToricRay σ.1 ≃ Fin n`. -/
noncomputable def coneRayBasis (κ : ToricRay σ.1 ≃ Fin n) (v : Module.Basis (Fin n) ℤ N) :
    Module.Basis (ToricRay σ.1 ⊕ Fin 0) ℤ N :=
  v.reindex (κ.symm.trans (Equiv.sumEmpty (ToricRay σ.1) (Fin 0)).symm)

/-- Definitional unfolding of `TauCeti.Toric.Fan.coneRayBasis`. -/
theorem coneRayBasis_def (κ : ToricRay σ.1 ≃ Fin n) (v : Module.Basis (Fin n) ℤ N) :
    Φ.coneRayBasis σ κ v =
      v.reindex (κ.symm.trans (Equiv.sumEmpty (ToricRay σ.1) (Fin 0)).symm) := (rfl)

/-- Evaluation of `coneRayBasis` at a ray index `Sum.inl ρ`. -/
@[simp, grind =]
theorem coneRayBasis_inl (κ : ToricRay σ.1 ≃ Fin n) (v : Module.Basis (Fin n) ℤ N)
    (ρ : ToricRay σ.1) : Φ.coneRayBasis σ κ v (Sum.inl ρ) = v (κ ρ) := by
  simp [coneRayBasis]

/-- Primitivity of `coneRayBasis` along all rays of `σ` from primitivity of `v`. -/
theorem coneRayBasis_isPrimitive
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) :
    ∀ ρ : ToricRay σ.1, IsPrimitiveGenerator i ρ (Φ.coneRayBasis σ κ v (Sum.inl ρ)) := by
  intro ρ; rw [coneRayBasis_inl]; simpa only [Equiv.symm_apply_apply] using hv (κ ρ)

/-- Euclidean chart parameterization `(Fin n → ℂ) → Φ.analyticRealization hΦ` of the affine
analytic chart of a full-dimensional regular cone `σ` with `n` rays. -/
noncomputable def chartFromEuclidean
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) :
    (Fin n → ℂ) → Φ.analyticRealization hΦ :=
  fun y ↦ Φ.analyticAffineChartι hΦ σ
    ((coneChartEquiv Φ.lattice ((isRegular_iff.mp hΦ) σ.1 σ.2).toIsToricCone
      (Φ.coneRayBasis_isPrimitive σ κ hv)).symm (y ∘ κ, Fin.elim0))

/-- Definitional unfolding of `TauCeti.Toric.Fan.chartFromEuclidean`. -/
theorem chartFromEuclidean_def (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) :
    Φ.chartFromEuclidean hΦ σ κ hv = fun y ↦ Φ.analyticAffineChartι hΦ σ
      ((coneChartEquiv Φ.lattice ((isRegular_iff.mp hΦ) σ.1 σ.2).toIsToricCone
        (Φ.coneRayBasis_isPrimitive σ κ hv)).symm (y ∘ κ, Fin.elim0)) := (rfl)

/-- Pointwise evaluation of `chartFromEuclidean`. -/
theorem chartFromEuclidean_apply (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k))
    (y : Fin n → ℂ) :
    Φ.chartFromEuclidean hΦ σ κ hv y = Φ.analyticAffineChartι hΦ σ
      ((coneChartEquiv Φ.lattice ((isRegular_iff.mp hΦ) σ.1 σ.2).toIsToricCone
        (Φ.coneRayBasis_isPrimitive σ κ hv)).symm (y ∘ κ, Fin.elim0)) := (rfl)

private noncomputable def euclideanProdFinZeroCLE (n : ℕ) :
    (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × (Fin 0 → ℂ) where
  toLinearEquiv :=
    { toFun y := (y, Fin.elim0)
      map_add' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
      map_smul' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
      invFun := Prod.fst
      left_inv _ := rfl
      right_inv _ := Prod.ext rfl (Subsingleton.elim _ _) }
  continuous_toFun := continuous_id.prodMk (continuous_pi fun c ↦ Fin.elim0 c)
  continuous_invFun := continuous_fst

private noncomputable def euclideanToConePointDiffeomorph
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (m : ℕ∞ω) :
    let hσ := (isRegular_iff.mp hΦ) σ.1 σ.2
    let g := (Φ.analyticChartGenerators σ).2
    let _ := affinePointTopology g
    let _ := coneChartedSpace Φ.lattice hσ.toIsToricCone (Φ.coneRayBasis_isPrimitive σ κ hv) κ g
    Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, (Fin n → ℂ) × (Fin 0 → ℂ))
      (Fin n → ℂ) (AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.1)) m := by
  dsimp only
  let hσ := (isRegular_iff.mp hΦ) σ.1 σ.2; let hB := Φ.coneRayBasis_isPrimitive σ κ hv
  let g := (Φ.analyticChartGenerators σ).2
  let _ := affinePointTopology g
  let _ := coneChartedSpace Φ.lattice hσ.toIsToricCone hB κ g
  let toPt : (Fin n → ℂ) → AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.1) :=
    fun y ↦ (coneChartEquiv Φ.lattice hσ.toIsToricCone hB).symm (y ∘ κ, Fin.elim0)
  let fromPt : AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.1) → (Fin n → ℂ) :=
    fun x ↦ (coneChartAmbient Φ.lattice hσ.toIsToricCone hB κ x).1
  have hamb : coneChartAmbient Φ.lattice hσ.toIsToricCone hB κ ∘ toPt =
      euclideanProdFinZeroCLE n := by
    ext y a
    · simp [toPt, euclideanProdFinZeroCLE, coneChartAmbient_fst_apply]
    · exact Fin.elim0 a
  refine
    { toFun := toPt, invFun := fromPt
      left_inv := fun y ↦ congrArg Prod.fst (congrFun hamb y)
      right_inv := fun x ↦ by
        apply (coneChartEquiv Φ.lattice hσ.toIsToricCone hB).injective
        simp only [toPt, Equiv.apply_symm_apply]
        exact Prod.ext (funext fun ρ ↦ by simp [fromPt, coneChartAmbient_fst_apply])
          (Subsingleton.elim _ _)
      contMDiff_toFun :=
        (contMDiff_coneChartAmbient_comp_iff Φ.lattice hσ.toIsToricCone hB κ g).mp
          (hamb ▸ (euclideanProdFinZeroCLE n).contDiff.contMDiff)
      contMDiff_invFun := (euclideanProdFinZeroCLE n).symm.contDiff.contMDiff.comp
        (contMDiff_coneChartAmbient Φ.lattice hσ.toIsToricCone hB κ g m) }

/-- Open partial biholomorphism (`PartialDiffeomorph` of any smoothness order `m : ℕ∞ω`) from
`Fin n → ℂ` onto the affine chart `Set.range (Φ.analyticAffineChartι hΦ σ)` in
`Φ.analyticRealization hΦ`. -/
noncomputable def chartFromEuclideanPartialDiffeomorph
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (m : ℕ∞ω) :
    let _ := Φ.analyticChartedSpace hΦ
    PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (Module.finrank ℤ N) → ℂ)
      (Fin n → ℂ) (Φ.analyticRealization hΦ) m :=
  let hσ := (isRegular_iff.mp hΦ) σ.1 σ.2; let hB := Φ.coneRayBasis_isPrimitive σ κ hv
  let g := (Φ.analyticChartGenerators σ).2
  let _ := affinePointTopology g
  let _ := coneChartedSpace Φ.lattice hσ.toIsToricCone hB κ g
  let _ := Φ.analyticChartedSpace hΦ
  let e := euclideanToConePointDiffeomorph Φ hΦ σ κ hv m
  let P := Φ.analyticAffineChartPartialDiffeomorph hΦ σ hB κ g m
  { toFun := fun y ↦ P (e y), invFun := fun p ↦ e.symm (P.toPartialEquiv.symm p)
    source := Set.univ, target := P.target
    map_source' := fun _ _ ↦ P.toPartialEquiv.map_source (by simp [P])
    map_target' := fun _ _ ↦ Set.mem_univ _
    left_inv' := fun _ _ ↦ by
      dsimp only; rw [P.toPartialEquiv.left_inv (by simp [P]), e.symm_apply_apply]
    right_inv' := fun _ hp ↦ by
      dsimp only; rw [e.apply_symm_apply]; exact P.toPartialEquiv.right_inv hp
    open_source := isOpen_univ, open_target := P.open_target
    contMDiffOn_toFun := P.contMDiffOn_toFun.comp e.contMDiff.contMDiffOn fun _ _ ↦ by simp [P]
    contMDiffOn_invFun := e.symm.contMDiff.comp_contMDiffOn P.contMDiffOn_invFun }

/-- The Euclidean chart partial diffeomorphism has source `Set.univ`. -/
@[simp]
theorem chartFromEuclideanPartialDiffeomorph_source
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (m : ℕ∞ω) :
    let _ := Φ.analyticChartedSpace hΦ
    (Φ.chartFromEuclideanPartialDiffeomorph hΦ σ κ hv m).source = Set.univ := by intro _; rfl

/-- The Euclidean chart partial diffeomorphism has target
`Set.range (Φ.analyticAffineChartι hΦ σ)`. -/
@[simp]
theorem chartFromEuclideanPartialDiffeomorph_target
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (m : ℕ∞ω) :
    let _ := Φ.analyticChartedSpace hΦ
    (Φ.chartFromEuclideanPartialDiffeomorph hΦ σ κ hv m).target =
      Set.range (Φ.analyticAffineChartι hΦ σ) := by
  intro _
  exact Φ.analyticAffineChartPartialDiffeomorph_target hΦ σ
    (Φ.coneRayBasis_isPrimitive σ κ hv) κ (Φ.analyticChartGenerators σ).2 m

/-- On points of `Fin n → ℂ`, `chartFromEuclideanPartialDiffeomorph` agrees with
`chartFromEuclidean`. -/
@[simp]
theorem chartFromEuclideanPartialDiffeomorph_apply
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (m : ℕ∞ω) (y : Fin n → ℂ) :
    let _ := Φ.analyticChartedSpace hΦ
    Φ.chartFromEuclideanPartialDiffeomorph hΦ σ κ hv m y =
      Φ.chartFromEuclidean hΦ σ κ hv y := by
  intro _; let g := (Φ.analyticChartGenerators σ).2
  let _ := affinePointTopology g
  let _ := coneChartedSpace Φ.lattice ((isRegular_iff.mp hΦ) σ.1 σ.2).toIsToricCone
    (Φ.coneRayBasis_isPrimitive σ κ hv) κ g
  let _ := Φ.analyticChartedSpace hΦ
  exact Φ.analyticAffineChartPartialDiffeomorph_apply hΦ σ
    (Φ.coneRayBasis_isPrimitive σ κ hv) κ g m (euclideanToConePointDiffeomorph Φ hΦ σ κ hv m y)

/-- `chartFromEuclidean` is `ContMDiff` of every smoothness order `m : ℕ∞ω`. -/
theorem contMDiff_chartFromEuclidean
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (m : ℕ∞ω) :
    let _ := Φ.analyticChartedSpace hΦ
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (Module.finrank ℤ N) → ℂ) m
      (Φ.chartFromEuclidean hΦ σ κ hv) := by
  let _ := Φ.analyticChartedSpace hΦ
  have hc := (Φ.chartFromEuclideanPartialDiffeomorph hΦ σ κ hv m).contMDiffOn_toFun
  rw [Φ.chartFromEuclideanPartialDiffeomorph_source hΦ σ κ hv m, contMDiffOn_univ] at hc
  exact hc.congr fun y ↦ (Φ.chartFromEuclideanPartialDiffeomorph_apply hΦ σ κ hv m y).symm

/-- `chartFromEuclidean` is an open topological embedding onto the chart of `σ`. -/
theorem isOpenEmbedding_chartFromEuclidean
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) :
    IsOpenEmbedding (Φ.chartFromEuclidean hΦ σ κ hv) := by
  let g := (Φ.analyticChartGenerators σ).2; let _ := affinePointTopology g
  let _ := coneChartedSpace Φ.lattice ((isRegular_iff.mp hΦ) σ.1 σ.2).toIsToricCone
    (Φ.coneRayBasis_isPrimitive σ κ hv) κ g
  exact (Φ.isOpenEmbedding_analyticAffineChartι hΦ σ).comp
    (euclideanToConePointDiffeomorph Φ hΦ σ κ hv ⊤).toHomeomorph.isOpenEmbedding

/-- The image of `chartFromEuclidean` is `Set.range (Φ.analyticAffineChartι hΦ σ)`. -/
@[simp]
theorem range_chartFromEuclidean
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) :
    Set.range (Φ.chartFromEuclidean hΦ σ κ hv) = Set.range (Φ.analyticAffineChartι hΦ σ) := by
  let g := (Φ.analyticChartGenerators σ).2; let _ := affinePointTopology g
  let _ := coneChartedSpace Φ.lattice ((isRegular_iff.mp hΦ) σ.1 σ.2).toIsToricCone
    (Φ.coneRayBasis_isPrimitive σ κ hv) κ g
  exact (euclideanToConePointDiffeomorph Φ hΦ σ κ hv ⊤).surjective.range_comp
    (Φ.analyticAffineChartι hΦ σ)

/-- In the Euclidean chart of `σ`, a point `y : Fin n → ℂ` lies in the analytic boundary component
of a ray `ρ : Φ.Ray` if and only if `ρ.toCone ≤ σ` and the corresponding coordinate vanishes. -/
theorem chartFromEuclidean_mem_analyticBoundaryComponent_iff
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (y : Fin n → ℂ) (ρ : Φ.Ray) :
    Φ.chartFromEuclidean hΦ σ κ hv y ∈ Φ.analyticBoundaryComponent hΦ ρ ↔
      ∃ hle : ρ.toCone ≤ σ, y (κ (ρ.toToricRay Φ σ hle)) = 0 := by
  rw [Φ.chartFromEuclidean_apply hΦ σ κ hv y,
    Φ.analyticAffineChartι_mem_analyticBoundaryComponent_iff hΦ σ
      (Φ.coneRayBasis_isPrimitive σ κ hv) ρ]
  simp only [Equiv.apply_symm_apply, Function.comp_apply]

/-- **Local boundary hyperplane equation**: for each `k : Fin n`, `chartFromEuclidean y` lies in
the boundary divisor of the `k`-th ray `Ray.ofToricRay Φ σ (κ.symm k)` iff `y k = 0`. -/
@[simp, grind =]
theorem chartFromEuclidean_mem_analyticBoundaryComponent_ray_iff
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (y : Fin n → ℂ) (k : Fin n) :
    Φ.chartFromEuclidean hΦ σ κ hv y ∈
      Φ.analyticBoundaryComponent hΦ (Ray.ofToricRay Φ σ (κ.symm k)) ↔ y k = 0 := by
  rw [Φ.chartFromEuclidean_mem_analyticBoundaryComponent_iff hΦ σ κ hv y]
  have hle : (Ray.ofToricRay Φ σ (κ.symm k)).toCone ≤ σ := Ray.toCone_ofToricRay_le Φ σ (κ.symm k)
  rw [exists_prop_of_true hle]
  have hray : (Ray.ofToricRay Φ σ (κ.symm k)).toToricRay Φ σ hle = κ.symm k := by
    apply Subtype.ext; apply PointedCone.Face.ext; intro x
    exact SetLike.ext_iff.mp ((Ray.toPointedCone_toToricRay Φ _ σ hle).trans
      (Ray.toCone_ofToricRay Φ σ (κ.symm k))) x
  rw [hray, Equiv.apply_symm_apply]

/-- Boundary components of rays outside `σ` are disjoint from the Euclidean chart of `σ`. -/
theorem chartFromEuclidean_notMem_analyticBoundaryComponent_of_not_le
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k))
    (y : Fin n → ℂ) {ρ : Φ.Ray} (hρ : ¬ ρ.toCone ≤ σ) :
    Φ.chartFromEuclidean hΦ σ κ hv y ∉ Φ.analyticBoundaryComponent hΦ ρ := by
  rw [Φ.chartFromEuclidean_mem_analyticBoundaryComponent_iff hΦ σ κ hv y]
  exact fun ⟨hle, _⟩ ↦ hρ hle

end EuclideanChart

end TauCeti.Toric.Fan

/-! ### Part 2C: Monomial Coordinate Formula (`X = Y^M`) for Blowdowns to Affine Space -/

namespace TauCeti.Toric.Fan.IsSubdivision

section MonomialFormula

universe u
variable {N V : Type u} {ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {b : Module.Basis ι ℤ N} {i : N →+ V} {hi : IsIntegralLattice i} {Φ : Fan i}

/-- For a subdivision `h : Φ.IsSubdivision (Fan.affineSpace b hi)`, every primitive ray generator
`v k` of a cone `σ : Φ.cones` has nonnegative `b`-coordinates `0 ≤ b.coord j (v k)`. -/
theorem coord_primitive_nonneg (h : Φ.IsSubdivision (Fan.affineSpace b hi)) (σ : Φ.cones)
    {n : ℕ} (κ : ToricRay σ.1 ≃ Fin n) {v : Module.Basis (Fin n) ℤ N}
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (k : Fin n) (j : ι) :
    0 ≤ b.coord j (v k) := by
  have hm := h.coord_mem_dualSemigroup j σ
  have hv_mem : i (v k) ∈ σ.1 := (κ.symm k).1.isFaceOf.le (hv k).mem
  have hr := (mem_dualSemigroup Φ.lattice (b.coord j).toAddMonoidHom).mp hm hv_mem
  rw [Φ.lattice.realCharacter_apply] at hr; exact_mod_cast hr

/-- **Monomial blowdown formula (`X = Y^M`) over an arbitrary integral basis `b`**: in the
Euclidean chart of a full-dimensional regular cone `σ` with primitive ray basis `v`, the `j`-th
blowdown coordinate is `∏ k : Fin n, y k ^ (b.coord j (v k)).toNat`. -/
theorem analyticToAffineSpace_chartFromEuclidean_coord
    (h : Φ.IsSubdivision (Fan.affineSpace b hi)) (hΦ : Φ.IsRegular) (σ : Φ.cones)
    {n : ℕ} (κ : ToricRay σ.1 ≃ Fin n) {v : Module.Basis (Fin n) ℤ N}
    (hv : ∀ k : Fin n, IsPrimitiveGenerator i (κ.symm k) (v k)) (y : Fin n → ℂ) (j : ι) :
    h.analyticToAffineSpace hΦ (Φ.chartFromEuclidean hΦ σ κ hv y) j =
      ∏ k : Fin n, y k ^ (b.coord j (v k)).toNat := by
  classical
  have hσ := (Fan.isRegular_iff.mp hΦ) σ.1 σ.2; have hB := Φ.coneRayBasis_isPrimitive σ κ hv
  have _ : Finite (ToricRay σ.1) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ.1) := Fintype.ofFinite (ToricRay σ.1)
  rw [analyticToAffineSpace_apply, Φ.chartFromEuclidean_apply hΦ σ κ hv y]
  let pt := (coneChartEquiv Φ.lattice hσ.toIsToricCone hB).symm (y ∘ κ, Fin.elim0)
  have hchar : Φ.analyticCharacter hΦ (b.coord j).toAddMonoidHom (h.coord_mem_dualSemigroup j)
        (Φ.analyticAffineChartι hΦ σ pt) =
      pt (MonoidAlgebra.single
        (ofAdd ⟨(b.coord j).toAddMonoidHom, h.coord_mem_dualSemigroup j σ⟩) 1) :=
    Φ.analyticCharacter_analyticAffineChartι hΦ (b.coord j).toAddMonoidHom
      (h.coord_mem_dualSemigroup j) σ pt
  rw [hchar]; dsimp only [pt]; rw [coneChartEquiv_symm_apply_single]
  have hzero : (regularDualSemigroupEquiv Φ.lattice hσ.toIsToricCone hB
      ⟨(b.coord j).toAddMonoidHom, h.coord_mem_dualSemigroup j σ⟩).2 = 0 :=
    Finsupp.ext fun c ↦ Fin.elim0 c
  rw [hzero, Finsupp.prod_zero_index, Units.val_one, mul_one,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hexp : ∀ ρ : ToricRay σ.1,
      (regularDualSemigroupEquiv Φ.lattice hσ.toIsToricCone hB
        ⟨(b.coord j).toAddMonoidHom, h.coord_mem_dualSemigroup j σ⟩).1 ρ =
      (b.coord j (v (κ ρ))).toNat := fun ρ ↦ Nat.cast_injective (R := ℤ) <| by
    rw [coe_regularDualSemigroupEquiv_fst_apply, Φ.coneRayBasis_inl,
      Int.toNat_of_nonneg (h.coord_primitive_nonneg σ κ hv (κ ρ) j)]
    rfl
  simp_rw [Function.comp_apply, hexp]; exact Fintype.prod_equiv κ _ _ fun _ ↦ rfl

end MonomialFormula

section StandardEuclidean

variable {n : ℕ} {Ω : Fan ((Int.castAddHom ℝ).compLeft (Fin n))}

/-- For a subdivision of the standard orthant fan in `ℤⁿ ⊆ ℝⁿ`, every primitive ray generator entry
`v k j` on a cone `σ : Ω.cones` is nonnegative. -/
theorem basis_entry_nonneg
    (h : Ω.IsSubdivision (Fan.affineSpace (Pi.basisFun ℤ (Fin n)) (isIntegralLattice_intCast n)))
    (σ : Ω.cones) (κ : ToricRay σ.1 ≃ Fin n) {v : Module.Basis (Fin n) ℤ (Fin n → ℤ)}
    (hv : ∀ k : Fin n, IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin n)) (κ.symm k) (v k))
    (k j : Fin n) : 0 ≤ v k j := by simpa using h.coord_primitive_nonneg σ κ hv k j

/-- **Monomial coordinate formula (`X = Y^M`) for standard `ℂⁿ` blowdowns**: on a full-dimensional
regular cone chart of a subdivision `Ω` of the standard orthant fan in `ℤⁿ ⊆ ℝⁿ`, the `j`-th
coordinate of the analytic blowdown to `ℂⁿ` is `∏ k : Fin n, y k ^ (v k j).toNat`. -/
@[grind =]
theorem analyticToAffineSpace_chartFromEuclidean
    (h : Ω.IsSubdivision (Fan.affineSpace (Pi.basisFun ℤ (Fin n)) (isIntegralLattice_intCast n)))
    (hΩ : Ω.IsRegular) (σ : Ω.cones) (κ : ToricRay σ.1 ≃ Fin n)
    {v : Module.Basis (Fin n) ℤ (Fin n → ℤ)}
    (hv : ∀ k : Fin n, IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin n)) (κ.symm k) (v k))
    (y : Fin n → ℂ) (j : Fin n) :
    h.analyticToAffineSpace hΩ (Ω.chartFromEuclidean hΩ σ κ hv y) j =
      ∏ k : Fin n, y k ^ (v k j).toNat := by
  simpa using h.analyticToAffineSpace_chartFromEuclidean_coord hΩ σ κ hv y j

end StandardEuclidean

end TauCeti.Toric.Fan.IsSubdivision

/-! ### Part 3: Positive and Sharpness Witnesses -/

namespace Toric

open TauCeti.Toric

/-- **Positive witness**: the blowup fan of the affine plane induces a proper scheme morphism
`X_{Bl_0(𝔸²)} ⟶ X_{𝔸²}`. -/
theorem isProper_affinePlaneBlowUpFan_algebraicMap :
    IsProper affinePlaneBlowUpFan_isSubdivision.toFanHom.algebraicMap :=
  affinePlaneBlowUpFan_isSubdivision.isProper_algebraicMap

/-- **Positive witness**: the blowup fan of the affine plane induces a birational scheme morphism
`X_{Bl_0(𝔸²)} ⟶ X_{𝔸²}`. -/
theorem isBirational_affinePlaneBlowUpFan_algebraicMap :
    IsBirational affinePlaneBlowUpFan_isSubdivision.toFanHom.algebraicMap :=
  affinePlaneBlowUpFan_isSubdivision.isBirational_algebraicMap

/-- **Positive witness**: the blowup fan of the affine plane induces a proper birational
modification `X_{Bl_0(𝔸²)} ⟶ X_{𝔸²}`. -/
theorem isModification_affinePlaneBlowUpFan_algebraicMap :
    IsModification affinePlaneBlowUpFan_isSubdivision.toFanHom.algebraicMap :=
  affinePlaneBlowUpFan_isSubdivision.isModification_algebraicMap

/-- Open-subfan morphism from the standard nonnegative-ray fan of `𝔸¹_ℂ` to the complete two-ray
fan of `ℙ¹_ℂ` in `ℤ¹ ⊆ ℝ¹`. -/
noncomputable def affineLineToProjectiveLineFanHom :
    FanHom (Fan.affineSpace (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1))
      (Fan.projectiveSpace (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1)) :=
  FanHom.ofLatticeMap _ _ (AddMonoidHom.id (Fin 1 → ℤ)) fun _ hσ ↦
    ⟨projectiveSpaceCone (Pi.basisFun ℤ (Fin 1)) ((Int.castAddHom ℝ).compLeft (Fin 1)) {none}ᶜ,
      (Fan.projectiveSpaceMaximalCone (Pi.basisFun ℤ (Fin 1))
        (isIntegralLattice_intCast 1) none).2,
      by
        rw [IsIntegralLattice.extend_id, PointedCone.map_id, projectiveSpaceCone_compl_none]
        exact ((Fan.mem_affineSpace_cones (Pi.basisFun ℤ (Fin 1))
          (isIntegralLattice_intCast 1)).mp hσ).le⟩

/-- Definitional unfolding of `Toric.affineLineToProjectiveLineFanHom`. -/
theorem affineLineToProjectiveLineFanHom_def :
    affineLineToProjectiveLineFanHom =
      FanHom.ofLatticeMap
        (Fan.affineSpace (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1))
        (Fan.projectiveSpace (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1))
        (AddMonoidHom.id (Fin 1 → ℤ)) (fun _ hσ ↦
          ⟨projectiveSpaceCone (Pi.basisFun ℤ (Fin 1)) ((Int.castAddHom ℝ).compLeft (Fin 1))
            {none}ᶜ,
            (Fan.projectiveSpaceMaximalCone (Pi.basisFun ℤ (Fin 1))
              (isIntegralLattice_intCast 1) none).2,
            by
              rw [IsIntegralLattice.extend_id, PointedCone.map_id, projectiveSpaceCone_compl_none]
              exact ((Fan.mem_affineSpace_cones (Pi.basisFun ℤ (Fin 1))
                (isIntegralLattice_intCast 1)).mp hσ).le⟩) := (rfl)

private lemma chart_comp_affineLineToProjectiveLine :
    (Fan.affineSpace (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1)).affineToricChartι
        (Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1)) ≫
      affineLineToProjectiveLineFanHom.algebraicMap =
    (Fan.projectiveSpace (Pi.basisFun ℤ (Fin 1)) (isIntegralLattice_intCast 1)).affineToricChartι
      (Fan.projectiveSpaceMaximalCone (Pi.basisFun ℤ (Fin 1))
        (isIntegralLattice_intCast 1) none) := by
  let b := Pi.basisFun ℤ (Fin 1); let hi := isIntegralLattice_intCast 1
  have hmaps : Set.MapsTo affineLineToProjectiveLineFanHom.realMap
      ((Fan.affineSpaceMaximalCone b hi).1 : Set (Fin 1 → ℝ))
      ((Fan.projectiveSpaceMaximalCone b hi none).1 : Set (Fin 1 → ℝ)) := by
    rw [affineLineToProjectiveLineFanHom, FanHom.ofLatticeMap_realMap, IsIntegralLattice.extend_id]
    exact fun _ hx ↦ hx
  rw [affineLineToProjectiveLineFanHom.affineToricChartι_comp_algebraicMap_of_mapsTo _ _ hmaps]
  have hid : affineToricSchemeMap
      (Fan.affineSpace b hi).lattice (Fan.projectiveSpace b hi).lattice
      affineLineToProjectiveLineFanHom.latticeMap affineLineToProjectiveLineFanHom.realMap
      affineLineToProjectiveLineFanHom.map_lattice hmaps =
      𝟙 ((Fan.affineSpace b hi).affineToricChart (Fan.affineSpaceMaximalCone b hi)) := by
    have hlat : (Fan.projectiveSpace b hi).lattice = (Fan.affineSpace b hi).lattice :=
      Subsingleton.elim _ _
    cases hlat
    simpa only [affineLineToProjectiveLineFanHom, FanHom.ofLatticeMap_latticeMap,
      FanHom.ofLatticeMap_realMap, IsIntegralLattice.extend_id] using
      affineToricSchemeMap_id (Fan.affineSpace b hi).lattice (Fan.affineSpaceMaximalCone b hi).1
  rw [hid, Category.id_comp]

/-- The open-subfan inclusion `𝔸¹_ℂ ↪ ℙ¹_ℂ` induces an open immersion of schemes. -/
theorem isOpenImmersion_affineLineToProjectiveLine_algebraicMap :
    IsOpenImmersion affineLineToProjectiveLineFanHom.algebraicMap := by
  let b := Pi.basisFun ℤ (Fin 1); let hi := isIntegralLattice_intCast 1
  let c₀ := (Fan.affineSpace b hi).affineToricChartι (Fan.affineSpaceMaximalCone b hi)
  have hfac : affineLineToProjectiveLineFanHom.algebraicMap =
      inv c₀ ≫ (Fan.projectiveSpace b hi).affineToricChartι
        (Fan.projectiveSpaceMaximalCone b hi none) := by
    rw [IsIso.eq_inv_comp]; exact chart_comp_affineLineToProjectiveLine
  rw [hfac]; infer_instance

/-- **Sharpness witness (birationality)**: the open-subfan inclusion `𝔸¹_ℂ ↪ ℙ¹_ℂ` induces a
birational morphism of schemes even though its fan support is strictly smaller (`ℝ≥0 ⊊ ℝ`). -/
theorem isBirational_affineLineToProjectiveLine_algebraicMap :
    IsBirational affineLineToProjectiveLineFanHom.algebraicMap := by
  let b := Pi.basisFun ℤ (Fin 1); let hi := isIntegralLattice_intCast 1
  let f := affineLineToProjectiveLineFanHom.algebraicMap
  have := isOpenImmersion_affineLineToProjectiveLine_algebraicMap
  have _ := (Fan.projectiveSpace b hi).irreducibleSpace_algebraicRealization
    (Fan.isComplete_projectiveSpace b hi).nonempty_cones
  have _ := (Fan.affineSpace b hi).irreducibleSpace_algebraicRealization
    ⟨Fan.affineSpaceMaximalCone b hi⟩
  have : IsDominant f := ⟨f.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace f⟩
  exact IsBirational.of_isOpenImmersion_of_isDominant f

/-- The open-subfan inclusion `𝔸¹_ℂ ↪ ℙ¹_ℂ` is not surjective on underlying scheme points (its
image misses the closed point at infinity on the negative-ray chart). -/
theorem not_surjective_affineLineToProjectiveLine_algebraicMap :
    ¬ Surjective affineLineToProjectiveLineFanHom.algebraicMap := by
  intro hsurj
  let b := Pi.basisFun ℤ (Fin 1); let i₁ := (Int.castAddHom ℝ).compLeft (Fin 1)
  let hi := isIntegralLattice_intCast 1; let P₁ := Fan.projectiveSpace b hi
  let c₀ := Fan.projectiveSpaceMaximalCone b hi none
  let c₁ := Fan.projectiveSpaceMaximalCone b hi (some 0)
  have hneg_mem : ∀ m : dualSemigroup P₁.lattice c₁.1,
      (m : (Fin 1 → ℤ) →+ ℤ) (b 0) ≤ 0 := fun m ↦ by
    have h0 := (mem_dualSemigroup_projectiveSpaceCone b hi {some 0}ᶜ m.1).mp m.2 none (by simp)
    rw [projectiveSpaceGenerator_none, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, map_neg] at h0
    omega
  let augMon : Multiplicative (dualSemigroup P₁.lattice c₁.1) →* ℂ :=
    { toFun u := (0 : ℂ) ^ (-((toAdd u : dualSemigroup P₁.lattice c₁.1) :
        (Fin 1 → ℤ) →+ ℤ) (b 0)).toNat
      map_one' := by simp
      map_mul' u v := by
        have hu : 0 ≤ -((toAdd u : dualSemigroup P₁.lattice c₁.1) : (Fin 1 → ℤ) →+ ℤ) (b 0) := by
          have := hneg_mem (toAdd u); omega
        have hv : 0 ≤ -((toAdd v : dualSemigroup P₁.lattice c₁.1) : (Fin 1 → ℤ) →+ ℤ) (b 0) := by
          have := hneg_mem (toAdd v); omega
        simp only [toAdd_mul, AddSubmonoid.coe_add, AddMonoidHom.add_apply, neg_add_rev]
        rw [add_comm, Int.toNat_add hu hv, pow_add] }
  let aug : affineCoordinateRing P₁.lattice c₁.1 →+* ℂ :=
    MonoidAlgebra.liftNCRingHom (RingHom.id ℂ) augMon (fun _ _ ↦ Commute.all _ _)
  let ptC : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  let ptC' : PrimeSpectrum ℂ := ptC
  let pInf : P₁.affineToricChart c₁ := Spec.map (CommRingCat.ofHom aug) ptC
  obtain ⟨x₀, hx₀⟩ := hsurj.surj (P₁.affineToricChartι c₁ pInf)
  let cAff := (Fan.affineSpace b hi).affineToricChartι (Fan.affineSpaceMaximalCone b hi)
  obtain ⟨y₀, rfl⟩ := cAff.surjective x₀
  rw [← Scheme.Hom.comp_apply, chart_comp_affineLineToProjectiveLine] at hx₀
  have hinter : P₁.affineToricChartι c₁ pInf ∈ Set.range (P₁.affineToricChartι (c₀ ⊓ c₁)) := by
    rw [← P₁.range_affineToricChartι_inter_range_affineToricChartι]
    exact ⟨⟨y₀, hx₀⟩, ⟨pInf, rfl⟩⟩
  have hinf_bot : c₀.1 ⊓ c₁.1 = ⊥ := by
    change projectiveSpaceCone b i₁ {none}ᶜ ⊓ projectiveSpaceCone b i₁ {some 0}ᶜ = ⊥
    rw [projectiveSpaceCone_inf b (hi.linearIndependent_basis b)]
    have hemp : ({none}ᶜ ∩ {some (0 : Fin 1)}ᶜ : Set (Option (Fin 1))) = ∅ := by
      ext (_ | j) <;> [simp; (fin_cases j; simp)]
    rw [hemp, projectiveSpaceCone_empty]
  have hc₀₁ : c₀ ⊓ c₁ = ⟨⊥, Fan.bot_mem_projectiveSpace_cones b hi⟩ := Subtype.ext hinf_bot
  rw [hc₀₁] at hinter; obtain ⟨q, hq⟩ := hinter
  have hbot_face : (⊥ : PointedCone ℝ (Fin 1 → ℝ)).IsFaceOf c₁.1 :=
    (P₁.isToricCone c₁.2).salient.bot_isFaceOf
  rw [← P₁.faceAffineToricSchemeMap_comp_affineToricChartι
      (τ := ⟨⊥, Fan.bot_mem_projectiveSpace_cones b hi⟩) (σ := c₁) hbot_face,
    Scheme.Hom.comp_apply] at hq
  have hpq : faceAffineToricSchemeMap P₁.lattice hbot_face q = pInf :=
    (P₁.affineToricChartι c₁).isOpenEmbedding.injective hq
  have hm_neg_mem : -(b.coord 0).toAddMonoidHom ∈ dualSemigroup P₁.lattice c₁.1 := by
    refine (mem_dualSemigroup_projectiveSpaceCone b hi {some 0}ᶜ _).mpr ?_
    rintro (_ | j) hk
    · simp [projectiveSpaceGenerator_none, Finset.univ_unique]
    · fin_cases j; exact False.elim (hk (Set.mem_singleton _))
  let mNeg : dualSemigroup P₁.lattice c₁.1 := ⟨-(b.coord 0).toAddMonoidHom, hm_neg_mem⟩
  have hmem_pInf : MonoidAlgebra.single (ofAdd mNeg) (1 : ℂ) ∈ pInf.asIdeal := by
    dsimp only [pInf]; rw [Spec.map_apply]
    change MonoidAlgebra.single (ofAdd mNeg) (1 : ℂ) ∈ (PrimeSpectrum.comap aug ptC').asIdeal
    rw [PrimeSpectrum.comap_asIdeal,
      (Ideal.eq_bot_or_top ptC'.asIdeal).resolve_right ptC'.isPrime.ne_top,
      Ideal.mem_comap, Ideal.mem_bot]
    simp [aug, augMon, mNeg, b]
  let qSpec : Spec (CommRingCat.of (affineCoordinateRing P₁.lattice ⊥)) := q
  let qPrime : PrimeSpectrum (affineCoordinateRing P₁.lattice ⊥) := q
  have hpq' : Spec.map (CommRingCat.ofHom
      (faceAffineCoordinateRingMap P₁.lattice hbot_face).toRingHom) qSpec = pInf := by
    rw [← faceAffineToricSchemeMap_def]; exact hpq
  rw [← hpq', Spec.map_apply] at hmem_pInf
  change MonoidAlgebra.single (ofAdd mNeg) (1 : ℂ) ∈
    (PrimeSpectrum.comap (faceAffineCoordinateRingMap P₁.lattice hbot_face).toRingHom
      qPrime).asIdeal at hmem_pInf
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hmem_pInf
  change faceAffineCoordinateRingMap P₁.lattice hbot_face
    (MonoidAlgebra.single (ofAdd mNeg) 1) ∈ q.asIdeal at hmem_pInf
  rw [faceAffineCoordinateRingMap_single] at hmem_pInf
  let mPos_bot : dualSemigroup P₁.lattice ⊥ := ⟨(b.coord 0).toAddMonoidHom, by simp⟩
  have hmul_one : MonoidAlgebra.single (ofAdd ⟨mNeg.1, dualSemigroup_anti P₁.lattice hbot_face.le
        mNeg.2⟩) (1 : ℂ) *
      MonoidAlgebra.single (ofAdd mPos_bot) (1 : ℂ) = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
    have hsum0 : (⟨mNeg.1, dualSemigroup_anti P₁.lattice hbot_face.le mNeg.2⟩ :
        dualSemigroup P₁.lattice ⊥) + mPos_bot = 0 := by ext v; simp [mNeg, mPos_bot]
    rw [hsum0, ofAdd_zero]; rfl
  have hone_mem : (1 : affineCoordinateRing P₁.lattice ⊥) ∈ q.asIdeal :=
    hmul_one ▸ q.asIdeal.mul_mem_right _ hmem_pInf
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone_mem isUnit_one)

/-- **Sharpness witness (non-properness)**: the open-subfan inclusion `𝔸¹_ℂ ↪ ℙ¹_ℂ` is birational
yet not proper, demonstrating sharpness of the equal-support condition `Φ.support = Ψ.support` in
`Fan.IsSubdivision`. -/
theorem not_isProper_affineLineToProjectiveLine_algebraicMap :
    ¬ IsProper affineLineToProjectiveLineFanHom.algebraicMap := by
  intro hprop
  let f := affineLineToProjectiveLineFanHom.algebraicMap
  have : IsProper f := hprop
  have := isBirational_affineLineToProjectiveLine_algebraicMap
  have hdom : IsDominant f := inferInstance
  have huniv : Set.range f = Set.univ := by
    rw [← f.isClosedMap.isClosed_range.closure_eq, hdom.denseRange.closure_eq]
  exact not_surjective_affineLineToProjectiveLine_algebraicMap
    ⟨fun y ↦ Set.mem_range.mp (huniv.symm ▸ Set.mem_univ y)⟩

/-- **Sharpness witness (not a modification)**: `𝔸¹_ℂ ↪ ℙ¹_ℂ` is birational yet not a
modification. -/
theorem not_isModification_affineLineToProjectiveLine_algebraicMap :
    ¬ IsModification affineLineToProjectiveLineFanHom.algebraicMap := by
  have := isBirational_affineLineToProjectiveLine_algebraicMap
  rw [IsBirational.isModification_iff_isProper]
  exact not_isProper_affineLineToProjectiveLine_algebraicMap

end Toric
