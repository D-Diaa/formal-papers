/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AlexanderDuality
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ThomProduct
import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting

/-!
# Tubular Gysin Morphism and Relative Cup–Triple Compatibility

Given a finite-dimensional real normed space `F` of dimension `r = Module.finrank ℝ F`, compact
Hausdorff `Y`, Hausdorff `M`, and an open embedding `Φ : B₁(F) × Y ↪ M` with zero-section
`Φ₀(y) = Φ(0, y)`, this module constructs the tubular Gysin pushforward on neighborhood
cohomology `thomGysin : ℋ^m(Y; A₀, B₀) ⟶ ℋ^{r + m}(M; A, B)` for closed subsets `A, B ⊆ M` with
`Φ₀ ⁻¹' A ⊆ A₀` and `Φ₀ ⁻¹' B ⊆ B₀`, together with the relative cup–triple compatibility law.

## Main declarations

* `AlgebraicGeometry.UnitBall`, `AlgebraicGeometry.unitBallZero`,
  `AlgebraicGeometry.thomClassUnitBall`, `AlgebraicGeometry.zeroSection`:
  unit ball Thom class and zero-section map of a tubular neighborhood embedding.
* `AlgebraicGeometry.IsTubeRadius`, `AlgebraicGeometry.exists_isTubeRadius`,
  `AlgebraicGeometry.tubeTargetPair`, `AlgebraicGeometry.tubeExcisionMap`,
  `AlgebraicGeometry.isIso_singularCohomologyMap_tubeExcisionMap`:
  valid tube radii, target open neighborhood pairs, and tubular excision isomorphism.
* `AlgebraicGeometry.thomGysinComp`, `AlgebraicGeometry.thomGysin`,
  `AlgebraicGeometry.nbhdCohomologyι_thomGysin`, `AlgebraicGeometry.thomGysin_res`,
  `AlgebraicGeometry.thomGysin_naturality`:
  tubular Gysin morphism, radius independence, and restriction/Cartesian naturality.
* `AlgebraicGeometry.tripleCupExcisionMap`,
  `AlgebraicGeometry.isIso_singularCohomologyMap_tripleCupExcisionMap`,
  `AlgebraicGeometry.tripleCohomologyδ_singularRelativeCup`:
  excision isomorphism and compatibility of relative cup product with the triple connecting map.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology TopologicalSpace Topology TauCeti

namespace AlgebraicGeometry

/-! ### 1. Unit Ball Thom Class and Pair Helpers -/

section UnitBallThom

/-- The open unit ball of a normed space `F`, as a `Type 0` subtype. -/
abbrev UnitBall (F : Type 0) [NormedAddCommGroup F] : Type 0 := ↥(Metric.ball (0 : F) 1)

/-- The center `0 ∈ B₁(F)` of the open unit ball. -/
def unitBallZero (F : Type 0) [NormedAddCommGroup F] : UnitBall F :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- The underlying point of `unitBallZero F` in `F` is `0`. -/
@[simp]
lemma unitBallZero_val (F : Type 0) [NormedAddCommGroup F] : (unitBallZero F : F) = 0 := by rfl

/-- The inclusion `B₁(F) ⟶ F`. -/
abbrev unitBallIncl (F : Type 0) [NormedAddCommGroup F] : TopCat.of (UnitBall F) ⟶ TopCat.of F :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The closed ball of radius `δ` viewed inside `UnitBall F`. -/
abbrev unitBallClosedBall (F : Type 0) [NormedAddCommGroup F] (δ : ℝ) :
    Set (TopCat.of (UnitBall F)) :=
  Subtype.val ⁻¹' Metric.closedBall (0 : F) δ

/-- The complement of `closedBall 0 δ` inside `UnitBall F`. -/
abbrev unitBallComplClosedBall (F : Type 0) [NormedAddCommGroup F] (δ : ℝ) :
    Set (TopCat.of (UnitBall F)) :=
  Subtype.val ⁻¹' (Metric.closedBall (0 : F) δ)ᶜ

/-- The complement of `closedBall 0 δ` inside `UnitBall F` is open. -/
lemma isOpen_unitBallComplClosedBall (F : Type 0) [NormedAddCommGroup F] (δ : ℝ) :
    IsOpen (unitBallComplClosedBall F δ) :=
  Metric.isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val

/-- For `δ < 1`, `closedBall 0 δ` viewed inside `UnitBall F` is compact. -/
lemma isCompact_unitBallClosedBall (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ1 : δ < 1) :
    IsCompact (unitBallClosedBall F δ) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.2 (Metric.closedBall_subset_ball hδ1)]
  exact isCompact_closedBall (0 : F) δ

/-- The Thom class of `B₁(F)` relative to `B₁(F) \ closedBall 0 δ`. -/
def thomClassUnitBall (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ : 0 < δ) :
    (TopPair.ofSubset (unitBallComplClosedBall F δ)).singularCohomology
      ratMod ℚ ratMod (Module.finrank ℝ F) :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (unitBallIncl F) (Set.mapsTo_preimage _ _))
    (Module.finrank ℝ F) (thomClassBall F hδ)

/-- Definitional formula for `thomClassUnitBall F hδ` as the pullback of `thomClassBall F hδ`. -/
lemma thomClassUnitBall_def (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ : 0 < δ) :
    thomClassUnitBall F hδ =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (unitBallIncl F) (Set.mapsTo_preimage _ _))
        (Module.finrank ℝ F) (thomClassBall F hδ) := by rfl

/-- Pulling back `thomClassUnitBall F hδ₁` along `δ₁ ≤ δ₂` yields `thomClassUnitBall F hδ₂`. -/
lemma thomClassUnitBall_pullback_le (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (h : δ₁ ≤ δ₂) :
    TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (UnitBall F)))
        (mapsTo_id_of_subset (Set.preimage_mono
          (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall h)))))
      (Module.finrank ℝ F) (thomClassUnitBall F hδ₁) = thomClassUnitBall F hδ₂ := by
  rw [thomClassUnitBall, ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
  have hcomp : TopPair.ofSubsetMap (𝟙 (TopCat.of (UnitBall F)))
        (mapsTo_id_of_subset (Set.preimage_mono
          (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall (x := (0 : F)) h)))) ≫
        TopPair.ofSubsetMap (unitBallIncl F)
          (Set.mapsTo_preimage (unitBallIncl F) (Metric.closedBall (0 : F) δ₁)ᶜ) =
      TopPair.ofSubsetMap (unitBallIncl F)
          (Set.mapsTo_preimage (unitBallIncl F) (Metric.closedBall (0 : F) δ₂)ᶜ) ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (mapsTo_id_of_subset (Set.compl_subset_compl.2
            (Metric.closedBall_subset_closedBall (x := (0 : F)) h))) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  rw [hcomp, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
    thomClassBall_pullback_le F hδ₁ hδ₂ h]; rfl

/-- Canonical isomorphism between `TopPair.ofInclusion hVU` and
`TopPair.ofSubset (Subtype.val ⁻¹' V : Set (TopCat.of ↥U))`. -/
def ofInclusionIsoOfSubset {Y : TopCat.{0}} {U V : Set Y} (hVU : V ⊆ U) :
    TopPair.ofInclusion hVU ≅ TopPair.ofSubset (Subtype.val ⁻¹' V : Set (TopCat.of ↥U)) where
  hom := TopPair.ofHom (𝟙 (TopCat.of ↥U))
    (TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, hVU x.2⟩, x.2⟩, by fun_prop⟩) (by ext x; rfl)
  inv := TopPair.ofHom (𝟙 (TopCat.of ↥U))
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩) (by ext x; rfl)
  hom_inv_id := by ext x : 2 <;> rfl
  inv_hom_id := by ext x : 2 <;> rfl

/-- The forward first component of `ofInclusionIsoOfSubset hVU` is the identity on `U`. -/
@[simp]
lemma ofInclusionIsoOfSubset_hom_fst {Y : TopCat.{0}} {U V : Set Y} (hVU : V ⊆ U) :
    TopPair.Hom.fst (ofInclusionIsoOfSubset hVU).hom = 𝟙 (TopCat.of ↥U) := by rfl

/-- The inverse first component of `ofInclusionIsoOfSubset hVU` is the identity on `U`. -/
@[simp]
lemma ofInclusionIsoOfSubset_inv_fst {Y : TopCat.{0}} {U V : Set Y} (hVU : V ⊆ U) :
    TopPair.Hom.fst (ofInclusionIsoOfSubset hVU).inv = 𝟙 (TopCat.of ↥U) := by rfl

/-- The zero-section `y ↦ Φ (0, y)` associated to a map `Φ : UnitBall F × Y ⟶ M`. -/
def zeroSection {F : Type 0} [NormedAddCommGroup F] {Y M : TopCat.{0}}
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) : Y ⟶ M :=
  TopCat.ofHom ⟨fun y ↦ Φ (unitBallZero F, y),
    Φ.hom.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Evaluation formula for the zero section `zeroSection Φ`. -/
@[simp]
lemma zeroSection_apply {F : Type 0} [NormedAddCommGroup F] {Y M : TopCat.{0}}
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) (y : Y) :
    zeroSection Φ y = Φ (unitBallZero F, y) := by rfl

end UnitBallThom

/-! ### 2. Construction of the Tubular Gysin Morphism -/

section TubularGysinDef

variable {F : Type 0} [NormedAddCommGroup F]
variable {Y M : TopCat.{0}}

/-- Validity of a tube radius `δ ∈ (0, 1)` for a neighborhood pair `P` of `(A₀, B₀)` and
target subsets `(A, B)` under `Φ : UnitBall F × Y ⟶ M`. -/
abbrev IsTubeRadius (Φ : TopCat.of (UnitBall F × Y) ⟶ M) (A B : Set M)
    {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ unitBallClosedBall F δ ×ˢ P.Uᶜ ⊆ Φ ⁻¹' Aᶜ ∧
    unitBallClosedBall F δ ×ˢ P.Vᶜ ⊆ Φ ⁻¹' Bᶜ

/-- A valid tube radius is strictly positive. -/
lemma IsTubeRadius.pos {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B : Set M}
    {A₀ B₀ : Set Y} {P : OpenNhdPair Y A₀ B₀} {δ : ℝ} (h : IsTubeRadius Φ A B P δ) : 0 < δ := h.1

/-- A valid tube radius is strictly less than `1`. -/
lemma IsTubeRadius.lt_one {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B : Set M}
    {A₀ B₀ : Set Y} {P : OpenNhdPair Y A₀ B₀} {δ : ℝ} (h : IsTubeRadius Φ A B P δ) :
    δ < 1 := h.2.1

/-- A tube of valid radius over `P.Uᶜ` avoids `A`. -/
lemma IsTubeRadius.disjoint_U {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B : Set M}
    {A₀ B₀ : Set Y} {P : OpenNhdPair Y A₀ B₀} {δ : ℝ} (h : IsTubeRadius Φ A B P δ) :
    unitBallClosedBall F δ ×ˢ P.Uᶜ ⊆ Φ ⁻¹' Aᶜ := h.2.2.1

/-- A tube of valid radius over `P.Vᶜ` avoids `B`. -/
lemma IsTubeRadius.disjoint_V {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B : Set M}
    {A₀ B₀ : Set Y} {P : OpenNhdPair Y A₀ B₀} {δ : ℝ} (h : IsTubeRadius Φ A B P δ) :
    unitBallClosedBall F δ ×ˢ P.Vᶜ ⊆ Φ ⁻¹' Bᶜ := h.2.2.2

/-- Shrinking a valid tube radius to a positive `δ₁ ≤ δ₂` preserves `IsTubeRadius`. -/
lemma IsTubeRadius.mono_radius {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B : Set M}
    {A₀ B₀ : Set Y} {P : OpenNhdPair Y A₀ B₀} {δ₁ δ₂ : ℝ}
    (h : IsTubeRadius Φ A B P δ₂) (hpos : 0 < δ₁) (hle : δ₁ ≤ δ₂) : IsTubeRadius Φ A B P δ₁ :=
  ⟨hpos, lt_of_le_of_lt hle h.lt_one,
    (Set.prod_mono_left (Set.preimage_mono
      (Metric.closedBall_subset_closedBall hle))).trans h.disjoint_U,
    (Set.prod_mono_left (Set.preimage_mono
      (Metric.closedBall_subset_closedBall hle))).trans h.disjoint_V⟩

/-- Passing to a larger neighborhood pair `P ≤ Q` preserves `IsTubeRadius`. -/
lemma IsTubeRadius.mono_pair {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B : Set M}
    {A₀ B₀ : Set Y} {P Q : OpenNhdPair Y A₀ B₀} {δ : ℝ}
    (h : IsTubeRadius Φ A B Q δ) (hPQ : P ≤ Q) : IsTubeRadius Φ A B P δ :=
  ⟨h.pos, h.lt_one,
    (Set.prod_mono_right (Set.compl_subset_compl.2 hPQ.1)).trans h.disjoint_U,
    (Set.prod_mono_right (Set.compl_subset_compl.2 hPQ.2)).trans h.disjoint_V⟩

/-- Shrinking target subsets `A' ⊆ A` and `B' ⊆ B` preserves `IsTubeRadius`. -/
lemma IsTubeRadius.mono_target {Φ : TopCat.of (UnitBall F × Y) ⟶ M} {A B A' B' : Set M}
    {A₀ B₀ : Set Y} {P : OpenNhdPair Y A₀ B₀} {δ : ℝ}
    (h : IsTubeRadius Φ A B P δ) (hA : A' ⊆ A) (hB : B' ⊆ B) : IsTubeRadius Φ A' B' P δ :=
  ⟨h.pos, h.lt_one,
    h.disjoint_U.trans (Set.preimage_mono (Set.compl_subset_compl.2 hA)),
    h.disjoint_V.trans (Set.preimage_mono (Set.compl_subset_compl.2 hB))⟩

private lemma exists_closedBall_prod_subset [CompactSpace Y]
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) {C : Set M} (hC : IsClosed C)
    {U : Set Y} (hU : IsOpen U) (hsub : zeroSection Φ ⁻¹' C ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ unitBallClosedBall F δ ×ˢ Uᶜ ⊆ Φ ⁻¹' Cᶜ := by
  have h0sub : ({unitBallZero F} : Set (UnitBall F)) ×ˢ Uᶜ ⊆ Φ ⁻¹' Cᶜ := by
    rintro ⟨w, y⟩ ⟨rfl, hy⟩ hmem; exact hy (hsub hmem)
  obtain ⟨W_F, W_Y, hWF, _, h0WF, hUWY, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hU.isClosed_compl.isCompact
      (hC.isOpen_compl.preimage Φ.hom.continuous) h0sub
  obtain ⟨W₀, hW₀, hW₀eq⟩ := isOpen_induced_iff.1 hWF
  have h0W₀ : (0 : F) ∈ W₀ := by
    have : unitBallZero F ∈ Subtype.val ⁻¹' W₀ := hW₀eq.symm ▸ (h0WF rfl); exact this
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hW₀ 0 h0W₀
  refine ⟨min (1 / 2) (r / 2), lt_min (by norm_num) (half_pos hr_pos),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun ⟨w, y⟩ ⟨hw, hy⟩ ↦ hprod ⟨?_, hUWY hy⟩⟩
  rw [← hW₀eq]
  exact hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.1 hw)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)))

/-- Every open neighborhood pair `P` admits a valid tube radius when `Y` is compact. -/
lemma exists_isTubeRadius [CompactSpace Y]
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set Y} (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀) (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (P : OpenNhdPair Y A₀ B₀) : ∃ δ : ℝ, IsTubeRadius Φ A B P δ := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hU₁⟩ :=
    exists_closedBall_prod_subset Φ hA P.isOpen_U (hA₀.trans P.subset_U)
  obtain ⟨δ₂, hδ₂_pos, _, hV₂⟩ :=
    exists_closedBall_prod_subset Φ hB P.isOpen_V (hB₀.trans P.subset_V)
  exact ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, lt_of_le_of_lt (min_le_left _ _) hδ₁_lt,
    (Set.prod_mono_left (Set.preimage_mono
      (Metric.closedBall_subset_closedBall (min_le_left _ _)))).trans hU₁,
    (Set.prod_mono_left (Set.preimage_mono
      (Metric.closedBall_subset_closedBall (min_le_right _ _)))).trans hV₂⟩

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The open neighborhood pair `((Φ '' (K_δ × P.Uᶜ))ᶜ, (Φ '' (K_δ × P.Vᶜ))ᶜ)` of `(A, B)`
in `M`. -/
def tubeTargetPair [CompactSpace Y] [T2Space M]
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) {A B : Set M} {A₀ B₀ : Set Y}
    (P : OpenNhdPair Y A₀ B₀) {δ : ℝ} (hδ : IsTubeRadius Φ A B P δ) :
    OpenNhdPair M A B where
  U := (Φ '' (unitBallClosedBall F δ ×ˢ P.Uᶜ))ᶜ
  V := (Φ '' (unitBallClosedBall F δ ×ˢ P.Vᶜ))ᶜ
  isOpen_U := (((isCompact_unitBallClosedBall F hδ.lt_one).prod
    P.isOpen_U.isClosed_compl.isCompact).image Φ.hom.continuous).isClosed.isOpen_compl
  isOpen_V := (((isCompact_unitBallClosedBall F hδ.lt_one).prod
    P.isOpen_V.isClosed_compl.isCompact).image Φ.hom.continuous).isClosed.isOpen_compl
  subset_U := fun _ hm ⟨_, hwy, heq⟩ ↦ hδ.disjoint_U hwy (heq ▸ hm)
  subset_V := fun _ hm ⟨_, hwy, heq⟩ ↦ hδ.disjoint_V hwy (heq ▸ hm)
  V_subset_U := Set.compl_subset_compl.2 (Set.image_mono
    (Set.prod_mono_right (Set.compl_subset_compl.2 P.V_subset_U)))

/-- The outer open set of `tubeTargetPair Φ P hδ`. -/
@[simp]
lemma tubeTargetPair_U [CompactSpace Y] [T2Space M]
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) {A B : Set M} {A₀ B₀ : Set Y}
    (P : OpenNhdPair Y A₀ B₀) {δ : ℝ} (hδ : IsTubeRadius Φ A B P δ) :
    (tubeTargetPair Φ P hδ).U = (Φ '' (unitBallClosedBall F δ ×ˢ P.Uᶜ))ᶜ := by rfl

/-- The inner open set of `tubeTargetPair Φ P hδ`. -/
@[simp]
lemma tubeTargetPair_V [CompactSpace Y] [T2Space M]
    (Φ : TopCat.of (UnitBall F × Y) ⟶ M) {A B : Set M} {A₀ B₀ : Set Y}
    (P : OpenNhdPair Y A₀ B₀) {δ : ℝ} (hδ : IsTubeRadius Φ A B P δ) :
    (tubeTargetPair Φ P hδ).V = (Φ '' (unitBallClosedBall F δ ×ˢ P.Vᶜ))ᶜ := by rfl

private lemma tubeExcisionMap_mem_U [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ) (x : ↥(TopCat.of (UnitBall F) ⊗ TopCat.of ↥P.U)) :
    Φ (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x,
      (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x).1) ∈ (tubeTargetPair Φ P hδ).U := by
  rintro ⟨⟨w, y⟩, ⟨_, hyU⟩, heq⟩
  exact hyU ((congrArg Prod.snd (hΦ.injective heq)) ▸
    (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x).2)

private lemma tubeExcisionMap_mem_V [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ)
    (x : ↥(fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) ⁻¹' unitBallComplClosedBall F δ ∪
      snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) ⁻¹'
        (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)))) :
    Φ (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x.1,
      (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x.1).1) ∈ (tubeTargetPair Φ P hδ).V := by
  rintro ⟨⟨w, y⟩, ⟨hw, hyV⟩, heq⟩
  have ⟨h1, h2⟩ := Prod.mk.inj (hΦ.injective heq)
  rcases x.2 with hx1 | hx2
  · exact hx1 (by rw [← h1]; exact hw)
  · exact hyV (by rw [h2]; exact hx2)

/-- The excision pair morphism from
`(B₁(F) × P.U, (B₁(F) \ K_δ) × P.U ∪ B₁(F) × P.V)` into
`TopPair.ofInclusion (tubeTargetPair Φ P hδ).V_subset_U`. -/
def tubeExcisionMap [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ) :
    TopPair.ofSubset
        (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) ⁻¹' unitBallComplClosedBall F δ ∪
          snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) ⁻¹'
            (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U))) ⟶
      TopPair.ofInclusion (tubeTargetPair Φ P hδ).V_subset_U :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨Φ (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x,
        (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x).1),
      tubeExcisionMap_mem_U hΦ P hδ x⟩,
      Continuous.subtype_mk
        (Φ.hom.continuous.comp
          ((fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)).hom.continuous.prodMk
            (continuous_subtype_val.comp
              (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)).hom.continuous))) _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨Φ (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x.1,
        (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x.1).1),
      tubeExcisionMap_mem_V hΦ P hδ x⟩,
      Continuous.subtype_mk
        (Φ.hom.continuous.comp
          (((fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)).hom.continuous.comp
            continuous_subtype_val).prodMk
            (continuous_subtype_val.comp
              ((snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)).hom.continuous.comp
                continuous_subtype_val)))) _⟩)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))

/-- The underlying value in `M` of the first component of `tubeExcisionMap`. -/
lemma tubeExcisionMap_fst_val [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ) (x : ↥(TopCat.of (UnitBall F) ⊗ TopCat.of ↥P.U)) :
    (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ) x).1 =
      Φ (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x,
        (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P.U) x).1) := by rfl

/-- The excision map `tubeExcisionMap` induces an isomorphism on relative singular cohomology in
every degree. -/
theorem isIso_singularCohomologyMap_tubeExcisionMap [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (tubeExcisionMap hΦ P hδ) n) := by
  let B₁ := TopCat.of (UnitBall F)
  let PU := TopCat.of ↥P.U
  have hf_open : IsOpenEmbedding (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ)) := by
    have hcomp : IsOpenEmbedding (Subtype.val ∘ TopPair.Hom.fst (tubeExcisionMap hΦ P hδ)) :=
      hΦ.comp (IsOpenEmbedding.id.prodMap P.isOpen_U.isOpenEmbedding_subtypeVal)
    exact ((tubeTargetPair Φ P hδ).isOpen_U.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hcomp
  refine TopPair.isIso_singularCohomologyMap_of_open_cover (tubeExcisionMap hΦ P hδ)
    hf_open.isEmbedding ?_
    ![Subtype.val ⁻¹' (tubeTargetPair Φ P hδ).V,
      Set.range (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ))] ?_ ?_ ?_ n
  · intro x ⟨⟨m, hmV⟩, hm_eq⟩
    have hΦV : Φ (fst B₁ PU x, (snd B₁ PU x).1) ∈ (tubeTargetPair Φ P hδ).V :=
      ((congrArg Subtype.val hm_eq).trans (tubeExcisionMap_fst_val hΦ P hδ x)) ▸ hmV
    by_contra hnot
    have hnot' : ¬ (fst B₁ PU x ∈ unitBallComplClosedBall F δ ∨ (snd B₁ PU x).1 ∈ P.V) :=
      fun hmem ↦ hnot ⟨⟨x, hmem⟩, rfl⟩
    push Not at hnot'
    exact hΦV ⟨(fst B₁ PU x, (snd B₁ PU x).1), ⟨Set.notMem_compl_iff.1 hnot'.1, hnot'.2⟩, rfl⟩
  · intro i; fin_cases i
    · exact (tubeTargetPair Φ P hδ).isOpen_V.preimage continuous_subtype_val
    · exact hf_open.isOpen_range
  · refine Set.eq_univ_of_forall fun ⟨m, hmU⟩ ↦ ?_
    by_cases hmV : m ∈ (tubeTargetPair Φ P hδ).V
    · exact Set.mem_iUnion.2 ⟨0, hmV⟩
    · change m ∉ (Φ '' (unitBallClosedBall F δ ×ˢ P.Vᶜ))ᶜ at hmV
      obtain ⟨⟨w, y⟩, ⟨hw, _⟩, rfl⟩ := Set.notMem_compl_iff.1 hmV
      have hyU : y ∈ P.U := by by_contra hyU; exact hmU ⟨(w, y), ⟨hw, hyU⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨1, ⟨(w, ⟨y, hyU⟩), Subtype.ext rfl⟩⟩
  · intro i; fin_cases i
    · exact Or.inl fun x hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · exact Or.inr fun _ hx ↦ hx

/-- The component of `thomGysin` on an open neighborhood pair `P` using a valid tube radius `δ`. -/
def thomGysinComp [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ) (m : ℕ) :
    (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod m ⟶
      nbhdCohomology M A B (Module.finrank ℝ F + m) :=
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ (Module.finrank ℝ F + m)
  TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m ≫
    ModuleCat.ofHom (relProdCross (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)
      (isOpen_unitBallComplClosedBall F δ) (P.isOpen_V.preimage continuous_subtype_val)
      (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl (thomClassUnitBall F hδ.pos)) ≫
    inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) (Module.finrank ℝ F + m)) ≫
    nbhdCohomologyι (Module.finrank ℝ F + m) (tubeTargetPair Φ P hδ)

/-- Evaluation formula for the neighborhood component `thomGysinComp` of `thomGysin`. -/
lemma thomGysinComp_apply [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ : ℝ}
    (hδ : IsTubeRadius Φ A B P δ) (m : ℕ)
    (β : (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod m) :
    thomGysinComp hΦ P hδ m β =
      have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ (Module.finrank ℝ F + m)
      nbhdCohomologyι (Module.finrank ℝ F + m) (tubeTargetPair Φ P hδ)
        (inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ)
            (Module.finrank ℝ F + m))
          (relProdCross (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)
            (isOpen_unitBallComplClosedBall F δ)
            (P.isOpen_V.preimage continuous_subtype_val)
            (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl
            (thomClassUnitBall F hδ.pos)
            (TopPair.singularCohomologyMap
              (ofInclusionIsoOfSubset P.V_subset_U).inv m β))) := by rfl

private lemma thomGysinComp_eq_of_radius_le [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ₁ δ₂ : ℝ}
    (hδ₁ : IsTubeRadius Φ A B P δ₁) (hδ₂ : IsTubeRadius Φ A B P δ₂)
    (hle : δ₁ ≤ δ₂) (m : ℕ) :
    thomGysinComp hΦ P hδ₁ m = thomGysinComp hΦ P hδ₂ m := by
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ₁ (Module.finrank ℝ F + m)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ₂ (Module.finrank ℝ F + m)
  have hQle : tubeTargetPair Φ P hδ₁ ≤ tubeTargetPair Φ P hδ₂ :=
    ⟨Set.compl_subset_compl.2 (Set.image_mono (Set.prod_mono_left
        (Set.preimage_mono (Metric.closedBall_subset_closedBall hle)))),
      Set.compl_subset_compl.2 (Set.image_mono (Set.prod_mono_left
        (Set.preimage_mono (Metric.closedBall_subset_closedBall hle))))⟩
  have hincB : Set.MapsTo (𝟙 (TopCat.of (UnitBall F)))
      (unitBallComplClosedBall F δ₂) (unitBallComplClosedBall F δ₁) :=
    mapsTo_id_of_subset (Set.preimage_mono
      (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hle)))
  have hincV : Set.MapsTo (𝟙 (TopCat.of ↥P.U))
      (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)) (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)) :=
    mapsTo_id_of_subset Set.Subset.rfl
  have hφ_maps :=
    (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (TopCat.of (UnitBall F))) (𝟙 (TopCat.of ↥P.U))
      hincB).union_union
      (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 (TopCat.of (UnitBall F))) (𝟙 (TopCat.of ↥P.U))
        hincV)
  let φ := TopPair.ofSubsetMap (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ 𝟙 (TopCat.of ↥P.U)) hφ_maps
  have h_exc_comm : φ ≫ tubeExcisionMap hΦ P hδ₁ =
      tubeExcisionMap hΦ P hδ₂ ≫ OpenNhdPair.inclMap hQle := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x; apply Subtype.ext
      have h1 := TopPair.ofSubsetMap_fst_apply
        (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ 𝟙 (TopCat.of ↥P.U)) hφ_maps x
      have h2 := OpenNhdPair.inclMap_fst_apply hQle
        (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ₂) x)
      exact ((congrArg (fun p ↦ (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ₁) p).1) h1).trans
        (tubeExcisionMap_fst_val hΦ P hδ₁ _)).trans
        (h2.trans (tubeExcisionMap_fst_val hΦ P hδ₂ x)).symm)
  have h_inv_comm :
      inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (tubeExcisionMap hΦ P hδ₁) (Module.finrank ℝ F + m)) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQle) (Module.finrank ℝ F + m) =
      TopPair.singularCohomologyMap φ (Module.finrank ℝ F + m) ≫
        inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ₂)
          (Module.finrank ℝ F + m)) := by
    rw [← cancel_mono (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ₂) _),
      Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← cancel_epi (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ₁) _),
      IsIso.hom_inv_id_assoc, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, h_exc_comm]
  ext β
  simp only [thomGysinComp_apply]
  rw [← singularCohomologyMap_comp_nbhdCohomologyι (Module.finrank ℝ F + m) hQle,
    ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (inv _), h_inv_comm,
    ConcreteCategory.comp_apply]
  congr 2
  have hnat := relProdCross_naturality
    (isOpen_unitBallComplClosedBall F δ₂) (P.isOpen_V.preimage continuous_subtype_val)
    (isOpen_unitBallComplClosedBall F δ₁) (P.isOpen_V.preimage continuous_subtype_val)
    (𝟙 (TopCat.of (UnitBall F))) (𝟙 (TopCat.of ↥P.U)) hincB hincV
    (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl (thomClassUnitBall F hδ₁.pos)
    (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β)
  rw [thomClassUnitBall_pullback_le F hδ₁.pos hδ₂.pos hle,
    TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id] at hnat
  exact hnat.symm

/-- The neighborhood component `thomGysinComp` is independent of the choice of valid tube radius. -/
lemma thomGysinComp_radius_indep [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} (P : OpenNhdPair Y A₀ B₀) {δ₁ δ₂ : ℝ}
    (hδ₁ : IsTubeRadius Φ A B P δ₁) (hδ₂ : IsTubeRadius Φ A B P δ₂) (m : ℕ) :
    thomGysinComp hΦ P hδ₁ m = thomGysinComp hΦ P hδ₂ m := by
  have hmin : IsTubeRadius Φ A B P (min δ₁ δ₂) :=
    hδ₁.mono_radius (lt_min hδ₁.pos hδ₂.pos) (min_le_left _ _)
  exact (thomGysinComp_eq_of_radius_le hΦ P hmin hδ₁ (min_le_left _ _) m).symm.trans
    (thomGysinComp_eq_of_radius_le hΦ P hmin hδ₂ (min_le_right _ _) m)

private lemma thomGysinComp_eq_of_pair_le [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y} {P Q : OpenNhdPair Y A₀ B₀} (hPQ : P ≤ Q)
    {δ : ℝ} (hδP : IsTubeRadius Φ A B P δ) (hδQ : IsTubeRadius Φ A B Q δ)
    (m : ℕ) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (OpenNhdPair.inclMap hPQ) m ≫ thomGysinComp hΦ Q hδQ m =
      thomGysinComp hΦ P hδP m := by
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδP (Module.finrank ℝ F + m)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ Q hδQ (Module.finrank ℝ F + m)
  have hQle : tubeTargetPair Φ P hδP ≤ tubeTargetPair Φ Q hδQ :=
    ⟨Set.compl_subset_compl.2 (Set.image_mono (Set.prod_mono_right
        (Set.compl_subset_compl.2 hPQ.1))),
      Set.compl_subset_compl.2 (Set.image_mono (Set.prod_mono_right
        (Set.compl_subset_compl.2 hPQ.2)))⟩
  let incU : TopCat.of ↥Q.U ⟶ TopCat.of ↥P.U := TopCat.ofHom (ContinuousMap.inclusion hPQ.1)
  have hincV : Set.MapsTo incU (Subtype.val ⁻¹' Q.V : Set (TopCat.of ↥Q.U))
      (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)) := fun _ hx ↦ hPQ.2 hx
  have hpair_inc : OpenNhdPair.inclMap hPQ ≫ (ofInclusionIsoOfSubset P.V_subset_U).hom =
      (ofInclusionIsoOfSubset Q.V_subset_U).hom ≫ TopPair.ofSubsetMap incU hincV := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      have h1 := OpenNhdPair.inclMap_fst_apply hPQ x
      have h2 := TopPair.ofSubsetMap_fst_apply incU hincV x
      exact h1.trans (congrArg Subtype.val h2).symm)
  have hpair_inv : TopPair.ofSubsetMap incU hincV ≫ (ofInclusionIsoOfSubset P.V_subset_U).inv =
      (ofInclusionIsoOfSubset Q.V_subset_U).inv ≫ OpenNhdPair.inclMap hPQ := by
    rw [← cancel_epi (ofInclusionIsoOfSubset Q.V_subset_U).hom, ← Category.assoc, ← hpair_inc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hincB : Set.MapsTo (𝟙 (TopCat.of (UnitBall F)))
      (unitBallComplClosedBall F δ) (unitBallComplClosedBall F δ) :=
    mapsTo_id_of_subset Set.Subset.rfl
  have hφ_maps :=
    (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (TopCat.of (UnitBall F))) incU hincB).union_union
      (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 (TopCat.of (UnitBall F))) incU hincV)
  let φ := TopPair.ofSubsetMap (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ incU) hφ_maps
  have h_exc_comm : φ ≫ tubeExcisionMap hΦ P hδP =
      tubeExcisionMap hΦ Q hδQ ≫ OpenNhdPair.inclMap hQle := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      have h1 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ incU) hφ_maps x
      have h2 := OpenNhdPair.inclMap_fst_apply hQle
        (TopPair.Hom.fst (tubeExcisionMap hΦ Q hδQ) x)
      exact ((congrArg (fun p ↦ (TopPair.Hom.fst (tubeExcisionMap hΦ P hδP) p).1) h1).trans
        (tubeExcisionMap_fst_val hΦ P hδP _)).trans
        (h2.trans (tubeExcisionMap_fst_val hΦ Q hδQ x)).symm)
  have h_inv_comm :
      inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (tubeExcisionMap hΦ P hδP) (Module.finrank ℝ F + m)) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQle) (Module.finrank ℝ F + m) =
      TopPair.singularCohomologyMap φ (Module.finrank ℝ F + m) ≫
        inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ Q hδQ)
          (Module.finrank ℝ F + m)) := by
    rw [← cancel_mono (TopPair.singularCohomologyMap (tubeExcisionMap hΦ Q hδQ) _),
      Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← cancel_epi (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδP) _),
      IsIso.hom_inv_id_assoc, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, h_exc_comm]
  ext β
  simp only [ConcreteCategory.comp_apply, thomGysinComp_apply]
  symm
  rw [← singularCohomologyMap_comp_nbhdCohomologyι (Module.finrank ℝ F + m) hQle,
    ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (inv _), h_inv_comm,
    ConcreteCategory.comp_apply]
  congr 2
  have hpull : TopPair.singularCohomologyMap (ofInclusionIsoOfSubset Q.V_subset_U).inv m
      (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) m β) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap incU hincV) m
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, hpair_inv]
  have hnat := relProdCross_naturality
    (isOpen_unitBallComplClosedBall F δ) (Q.isOpen_V.preimage continuous_subtype_val)
    (isOpen_unitBallComplClosedBall F δ) (P.isOpen_V.preimage continuous_subtype_val)
    (𝟙 (TopCat.of (UnitBall F))) incU
    (mapsTo_id_of_subset Set.Subset.rfl) hincV
    (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl
    (thomClassUnitBall F hδP.pos)
    (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β)
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id] at hnat
  rw [hpull]
  exact hnat.symm

/-- **The tubular Gysin morphism** `ℋ^m(Y; A₀, B₀) ⟶ ℋ^{r + m}(M; A, B)` for an open
embedding `Φ : B₁(F) × Y ↪ M` (`Y` compact Hausdorff, `M` Hausdorff), closed subsets `A, B ⊆ M`,
and `Φ₀ ⁻¹' A ⊆ A₀`, `Φ₀ ⁻¹' B ⊆ B₀`. -/
def thomGysin [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set Y} (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀)
    (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀) (m : ℕ) :
    nbhdCohomology Y A₀ B₀ m ⟶ nbhdCohomology M A B (Module.finrank ℝ F + m) :=
  nbhdCohomologyDesc
    (fun P ↦ thomGysinComp hΦ P
      (exists_isTubeRadius Φ hA hB hA₀ hB₀ P).choose_spec m)
    (fun P Q hPQ ↦ by
      have hδP := (exists_isTubeRadius Φ hA hB hA₀ hB₀ P).choose_spec
      have hδQ := (exists_isTubeRadius Φ hA hB hA₀ hB₀ Q).choose_spec
      rw [thomGysinComp_eq_of_pair_le hΦ hPQ (hδQ.mono_pair hPQ) hδQ m,
        thomGysinComp_radius_indep hΦ P (hδQ.mono_pair hPQ) hδP m])

/-- Characterization of `thomGysin` on any open neighborhood pair `P` and any valid tube radius
`δ`. -/
@[reassoc]
lemma nbhdCohomologyι_thomGysin [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set Y} (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀)
    (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (P : OpenNhdPair Y A₀ B₀) {δ : ℝ} (hδ : IsTubeRadius Φ A B P δ) (m : ℕ) :
    nbhdCohomologyι m P ≫ thomGysin hΦ hA hB hA₀ hB₀ m = thomGysinComp hΦ P hδ m := by
  rw [thomGysin, nbhdCohomologyι_desc]
  exact thomGysinComp_radius_indep hΦ P _ hδ m

end TubularGysinDef

/-! ### 3. Naturality of the Tubular Gysin Morphism -/

section TubularGysinNaturality

variable {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {Y M Y' M' : TopCat.{0}}

/-- Compatibility of `thomGysin` with restriction maps `nbhdCohomologyRes`. -/
@[reassoc]
lemma thomGysin_res [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B A' B' : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hA' : IsClosed A') (hB' : IsClosed B') (hAA' : A' ⊆ A) (hBB' : B' ⊆ B)
    {A₀ B₀ A₀' B₀' : Set Y} (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀)
    (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (hA₀' : zeroSection Φ ⁻¹' A' ⊆ A₀') (hB₀' : zeroSection Φ ⁻¹' B' ⊆ B₀')
    (hA₀sub : A₀' ⊆ A₀) (hB₀sub : B₀' ⊆ B₀) (m : ℕ) :
    nbhdCohomologyRes hA₀sub hB₀sub m ≫ thomGysin hΦ hA' hB' hA₀' hB₀' m =
      thomGysin hΦ hA hB hA₀ hB₀ m ≫
        nbhdCohomologyRes hAA' hBB' (Module.finrank ℝ F + m) := by
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  obtain ⟨δ, hδ⟩ := exists_isTubeRadius Φ hA hB hA₀ hB₀ P
  let P' : OpenNhdPair Y A₀' B₀' :=
    ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, hA₀sub.trans P.subset_U, hB₀sub.trans P.subset_V,
      P.V_subset_U⟩
  have hδ' : IsTubeRadius Φ A' B' P' δ :=
    ⟨hδ.pos, hδ.lt_one,
      hδ.disjoint_U.trans (Set.preimage_mono (Set.compl_subset_compl.2 hAA')),
      hδ.disjoint_V.trans (Set.preimage_mono (Set.compl_subset_compl.2 hBB'))⟩
  rw [nbhdCohomologyι_res_assoc, nbhdCohomologyι_thomGysin hΦ hA' hB' hA₀' hB₀' P' hδ' m,
    nbhdCohomologyι_thomGysin_assoc hΦ hA hB hA₀ hB₀ P hδ m]
  ext β
  simp only [ConcreteCategory.comp_apply, thomGysinComp_apply]
  exact (ConcreteCategory.congr_hom
    (nbhdCohomologyι_res hAA' hBB' (Module.finrank ℝ F + m) (tubeTargetPair Φ P hδ)) _).symm

/-- Naturality of `thomGysin` along a Cartesian square `g ∘ Φ' = Φ ∘ (id × f)`. -/
@[reassoc]
lemma thomGysin_naturality [CompactSpace Y] [CompactSpace Y'] [T2Space M] [T2Space M']
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {Φ' : TopCat.of (UnitBall F × Y') ⟶ M'} (hΦ' : IsOpenEmbedding Φ')
    (f : Y' ⟶ Y) (g : M' ⟶ M)
    (hcomm : ∀ (w : UnitBall F) (y' : Y'), g (Φ' (w, y')) = Φ (w, f y'))
    (hcart : ∀ (m' : M') (w : UnitBall F) (y : Y), g m' = Φ (w, y) →
      ∃ y' : Y', f y' = y ∧ m' = Φ' (w, y'))
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    {A' B' : Set M'} (hA' : IsClosed A') (hB' : IsClosed B')
    (hgA : Set.MapsTo g A' A) (hgB : Set.MapsTo g B' B)
    {A₀ B₀ : Set Y} (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀)
    (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    {A₀' B₀' : Set Y'} (hA₀' : zeroSection Φ' ⁻¹' A' ⊆ A₀')
    (hB₀' : zeroSection Φ' ⁻¹' B' ⊆ B₀')
    (hfA₀ : Set.MapsTo f A₀' A₀) (hfB₀ : Set.MapsTo f B₀' B₀) (m : ℕ) :
    nbhdCohomologyMap f hfA₀ hfB₀ m ≫ thomGysin hΦ' hA' hB' hA₀' hB₀' m =
      thomGysin hΦ hA hB hA₀ hB₀ m ≫
        nbhdCohomologyMap g hgA hgB (Module.finrank ℝ F + m) := by
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  let P' : OpenNhdPair Y' A₀' B₀' := P.comap f hfA₀ hfB₀
  obtain ⟨δ₁, hδ₁⟩ := exists_isTubeRadius Φ hA hB hA₀ hB₀ P
  obtain ⟨δ₂, hδ₂⟩ := exists_isTubeRadius Φ' hA' hB' hA₀' hB₀' P'
  let δ := min δ₁ δ₂
  have hδ : IsTubeRadius Φ A B P δ :=
    hδ₁.mono_radius (lt_min hδ₁.pos hδ₂.pos) (min_le_left _ _)
  have hδ' : IsTubeRadius Φ' A' B' P' δ :=
    hδ₂.mono_radius (lt_min hδ₁.pos hδ₂.pos) (min_le_right _ _)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ (Module.finrank ℝ F + m)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ' P' hδ' (Module.finrank ℝ F + m)
  rw [nbhdCohomologyι_map_assoc, nbhdCohomologyι_thomGysin hΦ' hA' hB' hA₀' hB₀' P' hδ' m,
    nbhdCohomologyι_thomGysin_assoc hΦ hA hB hA₀ hB₀ P hδ m]
  let Q := tubeTargetPair Φ P hδ
  let Q' := tubeTargetPair Φ' P' hδ'
  have hQle : Q.comap g hgA hgB ≤ Q' := by
    constructor
    · intro m' hm' hbad
      obtain ⟨⟨w, y⟩, ⟨hw, hyU⟩, heq⟩ := hbad
      obtain ⟨y', rfl, rfl⟩ := hcart m' w y heq.symm
      exact hm' ⟨(w, y'), ⟨hw, hyU⟩, rfl⟩
    · intro m' hm' hbad
      obtain ⟨⟨w, y⟩, ⟨hw, hyV⟩, heq⟩ := hbad
      obtain ⟨y', rfl, rfl⟩ := hcart m' w y heq.symm
      exact hm' ⟨(w, y'), ⟨hw, hyV⟩, rfl⟩
  let fU : TopCat.of ↥P'.U ⟶ TopCat.of ↥P.U :=
    TopCat.ofHom ⟨fun y' ↦ ⟨f y'.1, y'.2⟩, by fun_prop⟩
  have hfV : Set.MapsTo fU (Subtype.val ⁻¹' P'.V : Set (TopCat.of ↥P'.U))
      (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)) := fun _ hx ↦ hx
  have hpair_inv : TopPair.ofSubsetMap fU hfV ≫ (ofInclusionIsoOfSubset P.V_subset_U).inv =
      (ofInclusionIsoOfSubset P'.V_subset_U).inv ≫ P.comapPair f hfA₀ hfB₀ := by
    refine TopPair.hom_ext_of_fst _ (by
      ext y'
      apply Subtype.ext
      have h1 := TopPair.ofSubsetMap_fst_apply fU hfV y'
      have h2 := P.comapPair_fst_apply f hfA₀ hfB₀ y'
      exact (congrArg Subtype.val h1).trans h2.symm)
  have hincB : Set.MapsTo (𝟙 (TopCat.of (UnitBall F)))
      (unitBallComplClosedBall F δ) (unitBallComplClosedBall F δ) :=
    mapsTo_id_of_subset Set.Subset.rfl
  have hφ_maps :=
    (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (TopCat.of (UnitBall F))) fU hincB).union_union
      (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 (TopCat.of (UnitBall F))) fU hfV)
  let φ := TopPair.ofSubsetMap (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ fU) hφ_maps
  have h_exc_comm : φ ≫ tubeExcisionMap hΦ P hδ =
      tubeExcisionMap hΦ' P' hδ' ≫ OpenNhdPair.inclMap hQle ≫ Q.comapPair g hgA hgB := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      have h1 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ fU) hφ_maps x
      have h2 := OpenNhdPair.inclMap_fst_apply hQle
        (TopPair.Hom.fst (tubeExcisionMap hΦ' P' hδ') x)
      have h3 := Q.comapPair_fst_apply g hgA hgB
        (TopPair.Hom.fst (OpenNhdPair.inclMap hQle)
          (TopPair.Hom.fst (tubeExcisionMap hΦ' P' hδ') x))
      have hL : (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ)
          (TopPair.Hom.fst φ x)).1 =
          Φ (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P'.U) x,
            f (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P'.U) x).1) :=
        (congrArg (fun p ↦ (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ) p).1) h1).trans
          (tubeExcisionMap_fst_val hΦ P hδ _)
      have hR : (TopPair.Hom.fst (Q.comapPair g hgA hgB)
          (TopPair.Hom.fst (OpenNhdPair.inclMap hQle)
            (TopPair.Hom.fst (tubeExcisionMap hΦ' P' hδ') x))).1 =
          g (Φ' (fst (TopCat.of (UnitBall F)) (TopCat.of ↥P'.U) x,
            (snd (TopCat.of (UnitBall F)) (TopCat.of ↥P'.U) x).1)) :=
        h3.trans (congrArg g (h2.trans (tubeExcisionMap_fst_val hΦ' P' hδ' x)))
      exact hL.trans ((hcomm _ _).symm.trans hR.symm))
  have h_inv_comm :
      inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (tubeExcisionMap hΦ P hδ) (Module.finrank ℝ F + m)) ≫
        TopPair.singularCohomologyMap (Q.comapPair g hgA hgB) (Module.finrank ℝ F + m) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQle) (Module.finrank ℝ F + m) =
      TopPair.singularCohomologyMap φ (Module.finrank ℝ F + m) ≫
        inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ' P' hδ')
          (Module.finrank ℝ F + m)) := by
    rw [← cancel_mono (TopPair.singularCohomologyMap (tubeExcisionMap hΦ' P' hδ') _),
      Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← cancel_epi (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) _),
      IsIso.hom_inv_id_assoc, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
      Category.assoc, h_exc_comm]
  ext β
  simp only [ConcreteCategory.comp_apply, thomGysinComp_apply]
  symm
  rw [← ConcreteCategory.comp_apply (nbhdCohomologyι _ _), nbhdCohomologyι_map,
    ← singularCohomologyMap_comp_nbhdCohomologyι (Module.finrank ℝ F + m) hQle,
    ← Category.assoc, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (inv _),
    h_inv_comm, ConcreteCategory.comp_apply]
  congr 2
  have hpull : TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P'.V_subset_U).inv m
      (TopPair.singularCohomologyMap (P.comapPair f hfA₀ hfB₀) m β) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap fU hfV) m
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, hpair_inv]
  have hnat := relProdCross_naturality
    (isOpen_unitBallComplClosedBall F δ) (P'.isOpen_V.preimage continuous_subtype_val)
    (isOpen_unitBallComplClosedBall F δ) (P.isOpen_V.preimage continuous_subtype_val)
    (𝟙 (TopCat.of (UnitBall F))) fU
    hincB hfV
    (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl
    (thomClassUnitBall F hδ.pos)
    (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β)
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id] at hnat
  rw [hpull]
  exact hnat.symm

end TubularGysinNaturality

/-! ### 4. Relative Cup–Triple Compatibility and Connecting Morphisms -/

section RelativeCupTriple

private lemma isSplitMono_of_mono_ratMod {M₁ M₂ : ModuleCat.{0} ℚ}
    (f : M₁ ⟶ M₂) [Mono f] :
    IsSplitMono f := by
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  obtain ⟨g, hg⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨⟨ModuleCat.ofHom g, ?_⟩⟩
  ext x
  exact LinearMap.congr_fun hg x

/-- Excision map `(V, A_V ∪ W_V) ⟶ (A ∪ V, A ∪ W)` for subsets `W ⊆ V` of `X`. -/
def tripleCupExcisionMap {X : TopCat.{0}} (A : Set X) {V W : Set X} (hWV : W ⊆ V) :
    TopPair.ofSubset
        ((Subtype.val ⁻¹' A : Set (TopCat.of ↥V)) ∪
          (Subtype.val ⁻¹' W : Set (TopCat.of ↥V))) ⟶
      TopPair.ofInclusion (Set.union_subset_union_right A hWV) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, Or.inr x.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, by
        rcases x.2 with hx | hx
        · exact Or.inl hx
        · exact Or.inr hx⟩,
      by fun_prop⟩)
    (by ext x; rfl)

/-- The underlying value in `X` of the first component of `tripleCupExcisionMap`. -/
@[simp]
lemma tripleCupExcisionMap_fst_val {X : TopCat.{0}} (A : Set X) {V W : Set X} (hWV : W ⊆ V)
    (x : TopCat.of ↥V) :
    (TopPair.Hom.fst (tripleCupExcisionMap A hWV) x).1 = x.1 := by rfl

/-- `tripleCupExcisionMap` induces an isomorphism on relative singular cohomology in every
degree. -/
lemma isIso_singularCohomologyMap_tripleCupExcisionMap {X : TopCat.{0}} {A V W : Set X}
    (hA : IsOpen A) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (tripleCupExcisionMap A hWV) n) := by
  have hf_open : IsOpenEmbedding (TopPair.Hom.fst (tripleCupExcisionMap A hWV)) := by
    have hcomp : IsOpenEmbedding (Subtype.val ∘ TopPair.Hom.fst (tripleCupExcisionMap A hWV)) :=
      hV.isOpenEmbedding_subtypeVal
    exact ((hA.union hV).isOpenEmbedding_subtypeVal.of_comp_iff _).1 hcomp
  refine TopPair.isIso_singularCohomologyMap_of_open_cover (tripleCupExcisionMap A hWV)
    hf_open.isEmbedding ?_
    ![Subtype.val ⁻¹' (A ∪ W), Set.range (TopPair.Hom.fst (tripleCupExcisionMap A hWV))]
    ?_ ?_ ?_ n
  · rintro x ⟨⟨y, hy⟩, hyx⟩
    have heq : y = x.1 := congrArg Subtype.val hyx
    rw [heq] at hy
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro i
    fin_cases i
    · exact (hA.union hW).preimage continuous_subtype_val
    · exact hf_open.isOpen_range
  · refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
    rcases hx with hxA | hxV
    · exact Set.mem_iUnion.2 ⟨0, Or.inl hxA⟩
    · exact Set.mem_iUnion.2 ⟨1, ⟨⟨x, hxV⟩, Subtype.ext rfl⟩⟩
  · intro i
    fin_cases i
    · exact Or.inl fun x hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · exact Or.inr fun _ hx ↦ hx

/-- **Master compatibility of relative cup product with the triple connecting morphism**:
for open subsets `A, V, W ⊆ X` with `W ⊆ V`, `α ∈ H^p(X, A; ℚ)`, and `β ∈ H^q(V, W; ℚ)`,
the connecting morphism of `(X, A ∪ V, A ∪ W)` carries the excised relative cup product
`α|_V ⌣ β ∈ H^{p+q}(A ∪ V, A ∪ W; ℚ)` to
`(-1)^p • (α ⌣ δ β) ∈ H^{p+q+1}(X, A ∪ V; ℚ)`. -/
theorem tripleCohomologyδ_singularRelativeCup {X : TopCat.{0}} {A V W : Set X}
    (hA : IsOpen A) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    {p q n : ℕ} (h : p + q = n)
    (α : (TopPair.ofSubset A).singularCohomology ratMod ℚ ratMod p)
    (β : (TopPair.ofInclusion hWV).singularCohomology ratMod ℚ ratMod q)
    (γ : (TopPair.ofInclusion (Set.union_subset_union_right A hWV)).singularCohomology
      ratMod ℚ ratMod n)
    (hγ : TopPair.singularCohomologyMap (tripleCupExcisionMap A hWV) n γ =
      TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
        (Subtype.val ⁻¹' A : Set (TopCat.of ↥V)) (Subtype.val ⁻¹' W : Set (TopCat.of ↥V))
        ((hA.preimage continuous_subtype_val).preimage continuous_subtype_val)
        ((hW.preimage continuous_subtype_val).preimage continuous_subtype_val) p q n h
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V))
            (fun _ hx ↦ hx : Set.MapsTo (TopCat.ofHom (ContinuousMap.subtypeVal V))
              (Subtype.val ⁻¹' A : Set (TopCat.of ↥V)) A)) p α)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV).inv q β)) :
    tripleCohomologyδ (TopTriple.ofSubset (Set.union_subset_union_right A hWV)) n (n + 1) rfl γ =
      ((-1 : ℚ) ^ p) •
        TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom A V
          (hA.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
          p (q + 1) (n + 1) (by omega) α
          (tripleCohomologyδ (TopTriple.ofSubset hWV) q (q + 1) rfl β) := by
  let T_VW : TopTriple.{0} := TopTriple.ofSubset hWV
  let T_AW : TopTriple.{0} := TopTriple.ofSubset (Set.union_subset_union_right A hWV)
  -- Step 1: Small singular subcomplex triple `K_W ⟶ K_V ⟶ toSSet X`.
  let K_W := X.smallSingularSubcomplex ![A, W]
  let K_V := X.smallSingularSubcomplex ![A, V]
  let i_KVW : (K_W : SSet.{0}) ⟶ (K_V : SSet.{0}) :=
    X.smallSingularSubcomplexMap ![A, W] ![A, V] (𝟙 X) id
      (Fin.forall_fin_two.2 ⟨mapsTo_id_of_subset Set.Subset.rfl, mapsTo_id_of_subset hWV⟩)
  have hi_comp : i_KVW ≫ K_V.ι = K_W.ι := by
    refine (TopCat.smallSingularSubcomplexMap_ι ![A, W] ![A, V] (𝟙 X) id
      (Fin.forall_fin_two.2 ⟨mapsTo_id_of_subset Set.Subset.rfl,
        mapsTo_id_of_subset hWV⟩)).trans ?_
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hi_mono : Mono i_KVW := mono_of_mono_fac hi_comp
  let P_in : SSetPair.{0} := { left := K_W, right := K_V, hom := i_KVW, prop := hi_mono }
  let P_tot : SSetPair.{0} := K_W.pair
  let P_out : SSetPair.{0} := K_V.pair
  let p_inToTot : P_in ⟶ P_tot :=
    SSetPair.homMk (𝟙 K_W.toSSet) K_V.ι ((Category.id_comp K_W.ι).trans hi_comp.symm)
  let p_totToOut : P_tot ⟶ P_out :=
    TopCat.smallSingularSubcomplexPairMap (𝟙 X) (mapsTo_id_of_subset Set.Subset.rfl)
      (mapsTo_id_of_subset hWV)
  let f_K := SSetPair.chainComplexMap p_inToTot ratMod
  let g_K := SSetPair.chainComplexMap p_totToOut ratMod
  have hr_totToOut : SSet.chainComplexMap p_totToOut.right ratMod =
      𝟙 ((TopCat.toSSet.obj X).chainComplex ratMod) := by
    rw [TopCat.smallSingularSubcomplexPairMap_right, CategoryTheory.Functor.map_id]
    exact CategoryTheory.Functor.map_id ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod)
      (TopCat.toSSet.obj X)
  have hfg_K : f_K ≫ g_K = 0 := by
    rw [← cancel_epi (P_in.chainComplexπ ratMod), ← SSetPair.chainComplexπ_naturality_assoc,
      ← SSetPair.chainComplexπ_naturality, comp_zero]
    have hcomp_r : SSet.chainComplexMap p_inToTot.right ratMod ≫
        SSet.chainComplexMap p_totToOut.right ratMod = SSet.chainComplexMap K_V.ι ratMod :=
      (congrArg (SSet.chainComplexMap K_V.ι ratMod ≫ ·) hr_totToOut).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P_out.chainComplexπ ratMod) hcomp_r).trans
        (P_out.chainComplexShortComplex ratMod).zero)
  let S_K : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ) := ShortComplex.mk f_K g_K hfg_K
  have hS_K : S_K.ShortExact := by
    refine TauCeti.shortExact_of_isColimit_cokernelCofork
      (f := SSet.chainComplexMap i_KVW ratMod) (g := SSet.chainComplexMap K_V.ι ratMod)
      (k := SSet.chainComplexMap K_W.ι ratMod)
      (by rw [← CategoryTheory.Functor.map_comp, hi_comp]) inferInstance
      (P_in.isColimitCokernelCoforkChainComplex ratMod)
      (P_tot.isColimitCokernelCoforkChainComplex ratMod)
      (P_out.isColimitCokernelCoforkChainComplex ratMod)
      (SSetPair.chainComplexπ_naturality ratMod p_inToTot).symm ?_
    exact (SSetPair.chainComplexπ_naturality ratMod p_totToOut).symm.trans
      ((congrArg (· ≫ P_out.chainComplexπ ratMod) hr_totToOut).trans (Category.id_comp _))
  -- Dual cochain short exact sequence for `S_K`.
  let F_yon := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) (C := ModuleCat.{0} ℚ) ℚ ratMod
  let S_K_co : ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℕ) := S_K.op.map F_yon
  have hS_K_co : S_K_co.ShortExact := by
    have : ∀ i, IsSplitMono (S_K.f.f i) := fun i ↦ by
      have : Mono S_K.f := hS_K.mono_f
      have : Mono (S_K.f.f i) :=
        Functor.map_mono (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) i) _
      exact isSplitMono_of_mono_ratMod _
    exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor ℚ ratMod hS_K
  -- Step 2: Comparison morphism `S_K ⟶ T_AW.singularChainComplexShortComplex ratMod`.
  let φ_in : P_in ⟶ TopPair.toSSetPair.obj (TopTriple.innerPair.obj T_AW) :=
    SSetPair.homMk (TopCat.smallSingularSubcomplexToUnion A W)
      (TopCat.smallSingularSubcomplexToUnion A V) (by
        refine (cancel_mono (TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map)).1 ?_
        have hsub : (TopTriple.innerPair.obj T_AW).map ≫ (TopPair.ofSubset (A ∪ V)).map =
            (TopPair.ofSubset (A ∪ W)).map := by ext x; rfl
        have htri : (TopPair.toSSetPair.obj (TopTriple.innerPair.obj T_AW)).hom ≫
            TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map =
            TopCat.toSSet.map (TopPair.ofSubset (A ∪ W)).map :=
          (CategoryTheory.Functor.map_comp TopCat.toSSet
            (TopTriple.innerPair.obj T_AW).map (TopPair.ofSubset (A ∪ V)).map).symm.trans
            (congrArg TopCat.toSSet.map hsub)
        have h1 : (TopCat.smallSingularSubcomplexToUnion A W ≫
            (TopPair.toSSetPair.obj (TopTriple.innerPair.obj T_AW)).hom) ≫
            TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map = K_W.ι :=
          (Category.assoc _ _ _).trans
            ((congrArg (TopCat.smallSingularSubcomplexToUnion A W ≫ ·) htri).trans
              (TopCat.smallSingularSubcomplexToUnion_comp A W))
        have h2 : (i_KVW ≫ TopCat.smallSingularSubcomplexToUnion A V) ≫
            TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map = K_W.ι :=
          (Category.assoc _ _ _).trans
            ((congrArg (i_KVW ≫ ·) (TopCat.smallSingularSubcomplexToUnion_comp A V)).trans hi_comp)
        exact h1.trans h2.symm)
  let φ_tot : P_tot ⟶ TopPair.toSSetPair.obj (TopTriple.totalPair.obj T_AW) :=
    TopCat.smallSingularSubcomplexPairToUnion A W
  let φ_out : P_out ⟶ TopPair.toSSetPair.obj (TopTriple.outerPair.obj T_AW) :=
    TopCat.smallSingularSubcomplexPairToUnion A V
  let Φ_chain : S_K ⟶ T_AW.singularChainComplexShortComplex ratMod :=
    { τ₁ := SSetPair.chainComplexMap φ_in ratMod
      τ₂ := SSetPair.chainComplexMap φ_tot ratMod
      τ₃ := SSetPair.chainComplexMap φ_out ratMod
      comm₁₂ := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1
        refine MorphismProperty.Arrow.Hom.ext ?_ ?_
        · change TopCat.smallSingularSubcomplexToUnion A W ≫
              TopCat.toSSet.map (𝟙 (TopCat.of ↥(A ∪ W))) =
            𝟙 K_W.toSSet ≫ (TopCat.smallSingularSubcomplexPairToUnion A W).left
          rw [TopCat.smallSingularSubcomplexPairToUnion_left, CategoryTheory.Functor.map_id]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · change TopCat.smallSingularSubcomplexToUnion A V ≫
              TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map =
            K_V.ι ≫ (TopCat.smallSingularSubcomplexPairToUnion A W).right
          rw [TopCat.smallSingularSubcomplexPairToUnion_right]
          exact (TopCat.smallSingularSubcomplexToUnion_comp A V).trans (Category.comp_id _).symm
      comm₂₃ := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1
        have h := TopCat.smallSingularSubcomplexPairToUnion_comp_ofSubsetMap (X := X) (Y := X)
          (U := A) (V := W) (U' := A) (V' := V) (𝟙 X)
          (mapsTo_id_of_subset Set.Subset.rfl) (mapsTo_id_of_subset hWV)
        have hmap : TopTriple.totalToOuter.app T_AW =
            TopPair.ofSubsetMap (𝟙 X)
              ((mapsTo_id_of_subset (Set.Subset.rfl : A ⊆ A)).union_union
                (mapsTo_id_of_subset hWV)) :=
          TopPair.hom_ext_of_fst _ (by
            ext x; exact (TopPair.ofSubsetMap_fst_apply _ _ x).symm)
        exact (congrArg (φ_tot ≫ TopPair.toSSetPair.map ·) hmap).trans h }
  let Φ_co : tripleCochainShortComplex T_AW ⟶ S_K_co :=
    { τ₁ := F_yon.map Φ_chain.τ₃.op
      τ₂ := F_yon.map Φ_chain.τ₂.op
      τ₃ := F_yon.map Φ_chain.τ₁.op
      comm₁₂ := by
        change F_yon.map Φ_chain.τ₃.op ≫ F_yon.map S_K.g.op =
          F_yon.map (T_AW.singularChainComplexShortComplex ratMod).g.op ≫
            F_yon.map Φ_chain.τ₂.op
        rw [← F_yon.map_comp, ← F_yon.map_comp, ← op_comp, ← op_comp, Φ_chain.comm₂₃]
      comm₂₃ := by
        change F_yon.map Φ_chain.τ₂.op ≫ F_yon.map S_K.f.op =
          F_yon.map (T_AW.singularChainComplexShortComplex ratMod).f.op ≫
            F_yon.map Φ_chain.τ₁.op
        rw [← F_yon.map_comp, ← F_yon.map_comp, ← op_comp, ← op_comp, Φ_chain.comm₁₂] }
  -- Step 3: Tensor `T_VW` on the left with `C_*(X, A)` and lift `f_K ≫ D_W` to `D_inner`.
  let S_VW := T_VW.singularChainComplexShortComplex ratMod
  have hS_VW : S_VW.ShortExact := T_VW.shortExact_singularChainComplexShortComplex ratMod
  have hsplit_VW : ∀ i, IsSplitMono (S_VW.f.f i) := fun i ↦ by
    have : Mono S_VW.f := hS_VW.mono_f
    have : Mono (S_VW.f.f i) :=
      Functor.map_mono (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) i) _
    exact isSplitMono_of_mono_ratMod _
  let C_A := (TopPair.ofSubset A).singularChainComplex ratMod
  have hS_tens : (HomologicalComplex.tensorLeftShortComplex C_A S_VW).ShortExact :=
    HomologicalComplex.shortExact_tensorLeftShortComplex C_A hS_VW
  let D_W := TopCat.relativeAlexanderWhitneyDiagonal (C := ModuleCat.{0} ℚ) A W (λ_ ratMod).inv
  let D_V := TopCat.relativeAlexanderWhitneyDiagonal (C := ModuleCat.{0} ℚ) A V (λ_ ratMod).inv
  have hDW_g : g_K ≫ D_V = D_W ≫ HomologicalComplex.tensorHom (𝟙 C_A) S_VW.g := by
    have hnat := TopCat.relativeAlexanderWhitneyDiagonal_naturality (C := ModuleCat.{0} ℚ)
      (𝟙 X) (mapsTo_id_of_subset (Set.Subset.rfl : A ⊆ A)) (mapsTo_id_of_subset hWV) (λ_ ratMod).inv
    have hidA : TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.Subset.rfl : A ⊆ A))) ratMod =
        𝟙 C_A := by
      rw [TopPair.ofSubsetMap_id, TopPair.singularChainComplexMap, TopPair.toSSetPair.map_id]
      exact CategoryTheory.Functor.map_id
        ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod) _
    have hgV : TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset hWV)) ratMod = S_VW.g := by
      congr 1
      exact TopPair.hom_ext_of_fst _ (by ext x; exact TopPair.ofSubsetMap_fst_apply _ _ x)
    rw [hidA, hgV] at hnat
    exact hnat
  have hfDW_zero :
      (f_K ≫ D_W) ≫ (HomologicalComplex.tensorLeftShortComplex C_A S_VW).g = 0 :=
    (Category.assoc f_K D_W (HomologicalComplex.tensorHom (𝟙 C_A) S_VW.g)).trans
      ((congrArg (f_K ≫ ·) hDW_g.symm).trans
        ((Category.assoc f_K g_K D_V).symm.trans
          ((congrArg (· ≫ D_V) hfg_K).trans zero_comp)))
  have := hS_tens.mono_f
  let D_inner : P_in.chainComplex ratMod ⟶
      HomologicalComplex.tensorObj C_A ((TopPair.ofInclusion hWV).singularChainComplex ratMod) :=
    hS_tens.exact.fIsKernel.lift (KernelFork.ofι (f_K ≫ D_W) hfDW_zero)
  have hD_inner : D_inner ≫ HomologicalComplex.tensorHom (𝟙 C_A) S_VW.f = f_K ≫ D_W :=
    hS_tens.exact.fIsKernel.fac (KernelFork.ofι (f_K ≫ D_W) hfDW_zero) WalkingParallelPair.zero
  -- Step 4: Cochain-level proof that `δ (cup D_inner α β) = (-1)^p • cup D_V α (δ β)`.
  have hδ_cup : (hS_K_co.δ n (n + 1) (by simp)).hom
      (TauCeti.ChainComplex.cup ℚ D_inner (λ_ ratMod).hom p q n h α β) =
      ((-1 : ℚ) ^ p) •
        TauCeti.ChainComplex.cup ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega) α
          (tripleCohomologyδ T_VW q (q + 1) rfl β) := by
    obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
    obtain ⟨ζ, hζ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (q + 1)
      (tripleCohomologyδ T_VW q (q + 1) rfl β)
    have hζ' : ((shortExact_tripleCochainShortComplex T_VW).δ q (q + 1) (by simp)).hom β =
        ((tripleCochainShortComplex T_VW).X₁.homologyπ (q + 1)).hom ζ := by
      rw [← tripleCohomologyδ_eq T_VW q (q + 1) rfl]; exact hζ.symm
    obtain ⟨y₂, b, hdy₂, hgy₂, rfl⟩ :=
      (shortExact_tripleCochainShortComplex T_VW).moduleCat_exists_d_eq_of_δ_eq q (q + 1) rfl
        β ζ hζ'
    let b' : (((TopPair.ofInclusion hWV).singularChainComplex ratMod).linearYonedaObj ℚ
        ratMod).cycles q := b
    let ζ' : (((TopPair.ofSubset V).singularChainComplex ratMod).linearYonedaObj ℚ
        ratMod).cycles (q + 1) := ζ
    let c₃ : S_K_co.X₃.cycles n :=
      TauCeti.ChainComplex.cupCycles ℚ D_inner (λ_ ratMod).hom p q n h a b'
    let c₁ : S_K_co.X₁.cycles (n + 1) :=
      TauCeti.ChainComplex.cupCycles ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega) a ζ'
    have hcup1 : TauCeti.ChainComplex.cup ℚ D_inner (λ_ ratMod).hom p q n h
        (((C_A.linearYonedaObj ℚ ratMod).homologyπ p) a)
        ((((TopPair.ofInclusion hWV).singularChainComplex ratMod).linearYonedaObj ℚ
          ratMod).homologyπ q b') =
        (S_K_co.X₃.homologyπ n) c₃ :=
      TauCeti.ChainComplex.cup_homologyπ (k := ℚ) D_inner (λ_ ratMod).hom p q n h a b'
    have hcup2 : TauCeti.ChainComplex.cup ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
        (((C_A.linearYonedaObj ℚ ratMod).homologyπ p) a)
        ((((TopPair.ofSubset V).singularChainComplex ratMod).linearYonedaObj ℚ
          ratMod).homologyπ (q + 1) ζ') =
        (S_K_co.X₁.homologyπ (n + 1)) c₁ :=
      TauCeti.ChainComplex.cup_homologyπ (k := ℚ) D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
        a ζ'
    rw [← hζ]
    change (hS_K_co.δ n (n + 1) (by simp)).hom
        (TauCeti.ChainComplex.cup ℚ D_inner (λ_ ratMod).hom p q n h
          (((C_A.linearYonedaObj ℚ ratMod).homologyπ p) a)
          ((((TopPair.ofInclusion hWV).singularChainComplex ratMod).linearYonedaObj ℚ
            ratMod).homologyπ q b')) =
      ((-1 : ℚ) ^ p) •
        TauCeti.ChainComplex.cup ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
          (((C_A.linearYonedaObj ℚ ratMod).homologyπ p) a)
          ((((TopPair.ofSubset V).singularChainComplex ratMod).linearYonedaObj ℚ
            ratMod).homologyπ (q + 1) ζ')
    let w₂ : (S_K_co.X₂).X n :=
      TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom p q n h
        ((C_A.linearYonedaObj ℚ ratMod).iCycles p a) y₂
    have hδ_c₃ : (hS_K_co.δ n (n + 1) (by simp)).hom ((S_K_co.X₃.homologyπ n).hom c₃) =
        (S_K_co.X₁.homologyπ (n + 1)).hom (((-1 : ℚ) ^ p) • c₁) := by
      refine hS_K_co.moduleCat_δ_homologyπ n (n + 1) (by simp) c₃ w₂ ?_ (((-1 : ℚ) ^ p) • c₁) ?_
      · -- `(S_K_co.g.f n) w₂ = iCycles n c₃`
        let f_a : C_A.X p ⟶ ratMod := (C_A.linearYonedaObj ℚ ratMod).iCycles p a
        let f_y₂ : ((TopPair.ofSubset W).singularChainComplex ratMod).X q ⟶ ratMod := y₂
        have hnat := TauCeti.ChainComplex.cupCochain_naturality (k := ℚ) D_W (λ_ ratMod).hom
          D_inner f_K (𝟙 C_A) S_VW.f hD_inner.symm p q n h f_a f_y₂
        have h1 : HomologicalComplex.Hom.f (𝟙 C_A) p ≫ f_a = f_a := Category.id_comp f_a
        have hgy₂' : S_VW.f.f q ≫ f_y₂ =
            (((TopPair.ofInclusion hWV).singularChainComplex ratMod).linearYonedaObj ℚ
              ratMod).iCycles q b' := hgy₂
        exact hnat.symm.trans
          ((congrArg₂ (fun u v ↦ TauCeti.ChainComplex.cupCochain ℚ D_inner (λ_ ratMod).hom p q n h
              u v) h1 hgy₂').trans
            (TauCeti.ChainComplex.iCycles_cupCycles (k := ℚ) D_inner (λ_ ratMod).hom
              p q n h a b').symm)
      · -- `(S_K_co.f.f (n+1)) (iCycles (n+1) ((-1)^p • c₁)) = d w₂`
        let f_a : C_A.X p ⟶ ratMod := (C_A.linearYonedaObj ℚ ratMod).iCycles p a
        let f_y₂ : ((TopPair.ofSubset W).singularChainComplex ratMod).X q ⟶ ratMod := y₂
        let f_ζ : ((TopPair.ofSubset V).singularChainComplex ratMod).X (q + 1) ⟶ ratMod :=
          (((TopPair.ofSubset V).singularChainComplex ratMod).linearYonedaObj ℚ ratMod).iCycles
            (q + 1) ζ'
        have hd := TauCeti.ChainComplex.d_comp_cupCochain (k := ℚ) D_W (λ_ ratMod).hom p q n h
          f_a f_y₂
        have hda : C_A.d (p + 1) p ≫ f_a = 0 :=
          TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles p (p + 1) a
        have hdy₂' : ((TopPair.ofSubset W).singularChainComplex ratMod).d (q + 1) q ≫ f_y₂ =
            S_VW.g.f (q + 1) ≫ f_ζ := hdy₂
        have h1 : HomologicalComplex.Hom.f (𝟙 C_A) p ≫ f_a = f_a := Category.id_comp f_a
        have hnat : TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom p (q + 1) (n + 1)
              (by omega) f_a (S_VW.g.f (q + 1) ≫ f_ζ) =
            g_K.f (n + 1) ≫ TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1)
              (n + 1) (by omega) f_a f_ζ :=
          (congrArg (fun u ↦ TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom p (q + 1)
              (n + 1) (by omega) u (S_VW.g.f (q + 1) ≫ f_ζ)) h1.symm).trans
            (TauCeti.ChainComplex.cupCochain_naturality (k := ℚ) D_V (λ_ ratMod).hom
              D_W g_K (𝟙 C_A) S_VW.g hDW_g p (q + 1) (n + 1) (by omega) f_a f_ζ)
        have hi_c₁ : (((P_out.chainComplex ratMod).linearYonedaObj ℚ ratMod).iCycles (n + 1)).hom
            (((-1 : ℚ) ^ p) • c₁) =
            ((-1 : ℚ) ^ p) • TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1)
              (n + 1) (by omega) f_a f_ζ :=
          (map_smul (((P_out.chainComplex ratMod).linearYonedaObj ℚ ratMod).iCycles (n + 1)).hom
              ((-1 : ℚ) ^ p) c₁).trans
            (congrArg (((-1 : ℚ) ^ p) • ·)
              (TauCeti.ChainComplex.iCycles_cupCycles (k := ℚ) D_V (λ_ ratMod).hom p (q + 1)
                (n + 1) (by omega) a ζ'))
        have hL : (S_K_co.f.f (n + 1)).hom
            ((((P_out.chainComplex ratMod).linearYonedaObj ℚ ratMod).iCycles (n + 1)).hom
              (((-1 : ℚ) ^ p) • c₁)) =
            ((-1 : ℚ) ^ p) • (g_K.f (n + 1) ≫
              TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
                f_a f_ζ) :=
          (congrArg (S_K_co.f.f (n + 1)).hom hi_c₁).trans
            (map_smul (S_K_co.f.f (n + 1)).hom ((-1 : ℚ) ^ p) _)
        have hterm1 : TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom (p + 1) q (n + 1)
            (by omega) (C_A.d (p + 1) p ≫ f_a) f_y₂ = 0 :=
          (congrArg (fun u ↦ TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom (p + 1) q
              (n + 1) (by omega) u f_y₂) hda).trans
            (LinearMap.map_zero₂ _ f_y₂)
        have hterm2 : TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom p (q + 1) (n + 1)
            (by omega) f_a
            (((TopPair.ofSubset W).singularChainComplex ratMod).d (q + 1) q ≫ f_y₂) =
            g_K.f (n + 1) ≫ TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1)
              (n + 1) (by omega) f_a f_ζ :=
          (congrArg (TauCeti.ChainComplex.cupCochain ℚ D_W (λ_ ratMod).hom p (q + 1) (n + 1)
              (by omega) f_a) hdy₂').trans hnat
        have hR : (S_K_co.X₂.d n (n + 1)).hom w₂ =
            ((-1 : ℤ) ^ p : ℤ) • (g_K.f (n + 1) ≫
              TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
                f_a f_ζ) :=
          hd.trans ((congrArg₂ (· + ·) hterm1 (congrArg (((-1 : ℤ) ^ p) • ·) hterm2)).trans
            (zero_add _))
        have hsign : ((-1 : ℚ) ^ p) • (g_K.f (n + 1) ≫
            TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
              f_a f_ζ) =
            ((-1 : ℤ) ^ p : ℤ) • (g_K.f (n + 1) ≫
              TauCeti.ChainComplex.cupCochain ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega)
                f_a f_ζ) := by
          rw [← Int.cast_smul_eq_zsmul ℚ]
          norm_cast
        exact hL.trans (hsign.trans hR.symm)
    exact (congrArg (hS_K_co.δ n (n + 1) (by simp)).hom hcup1).trans
      (hδ_c₃.trans ((map_smul (S_K_co.X₁.homologyπ (n + 1)).hom _ c₁).trans
        (congrArg (((-1 : ℚ) ^ p) • ·) hcup2.symm)))
  -- Step 5: Match `Φ_co.τ₃^* γ = cup D_inner α β` via restriction to `(V, A_V + W_V)`.
  let V_top : TopCat.{0} := TopCat.of ↥V
  let A_V : Set V_top := Subtype.val ⁻¹' A
  let W_V : Set V_top := Subtype.val ⁻¹' W
  let K_VW := V_top.smallSingularSubcomplex ![A_V, W_V]
  let j_inc : V_top ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal V)
  have hj_mapsA : Set.MapsTo j_inc A_V A := fun _ hx ↦ hx
  have hj_mapsW : Set.MapsTo j_inc W_V W := fun _ hx ↦ hx
  let j_sub : (V_top.smallSingularSubcomplex ![A_V, W_V] : SSet.{0}) ⟶ (K_W : SSet.{0}) :=
    V_top.smallSingularSubcomplexMap ![A_V, W_V] ![A, W] j_inc id
      (Fin.forall_fin_two.2 ⟨hj_mapsA, hj_mapsW⟩)
  let j_amb : TopCat.toSSet.obj V_top ⟶ (K_V : SSet.{0}) :=
    TopCat.toSmallSingularSubcomplex ![A, V] (i := 1) Set.Subset.rfl
  let j_V : K_VW.pair ⟶ P_in := SSetPair.homMk j_sub j_amb (by
    refine (cancel_mono K_V.ι).1 ?_
    have h1 : (j_sub ≫ i_KVW) ≫ K_V.ι = K_VW.ι ≫ TopCat.toSSet.map j_inc :=
      (Category.assoc _ _ _).trans
        ((congrArg (j_sub ≫ ·) hi_comp).trans (TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _))
    have h2 : (K_VW.ι ≫ j_amb) ≫ K_V.ι = K_VW.ι ≫ TopCat.toSSet.map j_inc :=
      (Category.assoc _ _ _).trans
        (congrArg (K_VW.ι ≫ ·) (TopCat.toSmallSingularSubcomplex_ι ![A, V] (i := 1) Set.Subset.rfl))
    exact h1.trans h2.symm)
  -- Check `j_V ≫ D_inner = D_{V,W} ≫ (inc_V ⊗ inv)`.
  let D_VW_sub := TopCat.relativeAlexanderWhitneyDiagonal (C := ModuleCat.{0} ℚ) A_V W_V
    (λ_ ratMod).inv
  have hj_D : SSetPair.chainComplexMap j_V ratMod ≫ D_inner =
      D_VW_sub ≫ HomologicalComplex.tensorHom
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsA) ratMod)
        (TopPair.singularChainComplexMap (ofInclusionIsoOfSubset hWV).inv ratMod) := by
    have : Mono (HomologicalComplex.tensorHom (𝟙 C_A) S_VW.f) := hS_tens.mono_f
    refine (cancel_mono (HomologicalComplex.tensorHom (𝟙 C_A) S_VW.f)).1 ?_
    have hjf : j_V ≫ p_inToTot =
        TopCat.smallSingularSubcomplexPairMap j_inc hj_mapsA hj_mapsW := by
      refine MorphismProperty.Arrow.Hom.ext ?_ ?_
      · rw [MorphismProperty.Comma.comp_left, TopCat.smallSingularSubcomplexPairMap_left]
        exact Category.comp_id _
      · rw [MorphismProperty.Comma.comp_right, TopCat.smallSingularSubcomplexPairMap_right]
        exact TopCat.toSmallSingularSubcomplex_ι ![A, V] (i := 1) Set.Subset.rfl
    have hnat := TopCat.relativeAlexanderWhitneyDiagonal_naturality (C := ModuleCat.{0} ℚ)
      j_inc hj_mapsA hj_mapsW (λ_ ratMod).inv
    have hW_eq : TopPair.singularChainComplexMap (ofInclusionIsoOfSubset hWV).inv ratMod ≫
        S_VW.f = TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsW) ratMod := by
      have htop : (ofInclusionIsoOfSubset hWV).inv ≫ TopTriple.innerToTotal.app T_VW =
          TopPair.ofSubsetMap j_inc hj_mapsW :=
        TopPair.hom_ext_of_fst _ (by
          ext x
          exact (TopPair.ofSubsetMap_fst_apply j_inc hj_mapsW x).symm)
      exact (CategoryTheory.Functor.map_comp
        ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod) _ _).symm.trans
        (congrArg (fun u ↦ SSetPair.chainComplexMap u ratMod)
          ((TopPair.toSSetPair.map_comp _ _).symm.trans (congrArg TopPair.toSSetPair.map htop)))
    have hL : (SSetPair.chainComplexMap j_V ratMod ≫ D_inner) ≫
        HomologicalComplex.tensorHom (𝟙 C_A) S_VW.f =
        SSetPair.chainComplexMap (j_V ≫ p_inToTot) ratMod ≫ D_W :=
      (Category.assoc _ _ _).trans
        ((congrArg (SSetPair.chainComplexMap j_V ratMod ≫ ·) hD_inner).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ D_W) (CategoryTheory.Functor.map_comp _ j_V p_inToTot).symm)))
    have hR : (D_VW_sub ≫ HomologicalComplex.tensorHom
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsA) ratMod)
          (TopPair.singularChainComplexMap (ofInclusionIsoOfSubset hWV).inv ratMod)) ≫
        HomologicalComplex.tensorHom (𝟙 C_A) S_VW.f =
        SSetPair.chainComplexMap (j_V ≫ p_inToTot) ratMod ≫ D_W := by
      have ht : HomologicalComplex.tensorHom
            (TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsA) ratMod)
            (TopPair.singularChainComplexMap (ofInclusionIsoOfSubset hWV).inv ratMod) ≫
          HomologicalComplex.tensorHom (𝟙 C_A) S_VW.f =
          HomologicalComplex.tensorHom
            (TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsA) ratMod)
            (TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsW) ratMod) :=
        (MonoidalCategory.tensorHom_comp_tensorHom
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap j_inc hj_mapsA) ratMod)
          (TopPair.singularChainComplexMap (ofInclusionIsoOfSubset hWV).inv ratMod)
          (𝟙 C_A) S_VW.f).trans
          (congrArg₂ MonoidalCategory.tensorHom (Category.comp_id _) hW_eq)
      exact (Category.assoc _ _ _).trans
        ((congrArg (D_VW_sub ≫ ·) ht).trans
          (hnat.symm.trans (congrArg (fun u ↦ SSetPair.chainComplexMap u ratMod ≫ D_W) hjf.symm)))
    exact hL.trans hR.symm
  -- Check `j_V ≫ φ_in = smallSingularSubcomplexPairToUnion A_V W_V ≫ toSSetPair.map exc`.
  have hj_φ : j_V ≫ φ_in =
      TopCat.smallSingularSubcomplexPairToUnion A_V W_V ≫
        TopPair.toSSetPair.map (tripleCupExcisionMap A hWV) := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_
    · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
        TopCat.smallSingularSubcomplexPairToUnion_left]
      refine (cancel_mono (TopCat.toSSet.map (TopPair.ofSubset (A ∪ W)).map)).1 ?_
      have hcomm_sub : (TopPair.toSSetPair.map (tripleCupExcisionMap A hWV)).left ≫
          TopCat.toSSet.map (TopPair.ofSubset (A ∪ W)).map =
          TopCat.toSSet.map (TopPair.ofSubset (A_V ∪ W_V)).map ≫ TopCat.toSSet.map j_inc := by
        have htop : (TopPair.Hom.snd (tripleCupExcisionMap A hWV)) ≫
            (TopPair.ofSubset (A ∪ W)).map =
            (TopPair.ofSubset (A_V ∪ W_V)).map ≫ j_inc := by ext x; rfl
        exact (CategoryTheory.Functor.map_comp TopCat.toSSet _ _).symm.trans
          ((congrArg TopCat.toSSet.map htop).trans
            (CategoryTheory.Functor.map_comp TopCat.toSSet _ _))
      have hL : (j_sub ≫ TopCat.smallSingularSubcomplexToUnion A W) ≫
          TopCat.toSSet.map (TopPair.ofSubset (A ∪ W)).map =
          K_VW.ι ≫ TopCat.toSSet.map j_inc :=
        (Category.assoc _ _ _).trans
          ((congrArg (j_sub ≫ ·) (TopCat.smallSingularSubcomplexToUnion_comp A W)).trans
            (TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _))
      have hR : (TopCat.smallSingularSubcomplexToUnion A_V W_V ≫
            (TopPair.toSSetPair.map (tripleCupExcisionMap A hWV)).left) ≫
          TopCat.toSSet.map (TopPair.ofSubset (A ∪ W)).map =
          K_VW.ι ≫ TopCat.toSSet.map j_inc :=
        (Category.assoc _ _ _).trans
          ((congrArg (TopCat.smallSingularSubcomplexToUnion A_V W_V ≫ ·) hcomm_sub).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ TopCat.toSSet.map j_inc)
                (TopCat.smallSingularSubcomplexToUnion_comp A_V W_V))))
      exact hL.trans hR.symm
    · rw [MorphismProperty.Comma.comp_right, MorphismProperty.Comma.comp_right,
        TopCat.smallSingularSubcomplexPairToUnion_right]
      refine (cancel_mono (TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map)).1 ?_
      have htop : (TopPair.Hom.fst (tripleCupExcisionMap A hWV)) ≫
          (TopPair.ofSubset (A ∪ V)).map = j_inc := by ext x; rfl
      have hL : (j_amb ≫ TopCat.smallSingularSubcomplexToUnion A V) ≫
          TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map = TopCat.toSSet.map j_inc :=
        (Category.assoc _ _ _).trans
          ((congrArg (j_amb ≫ ·) (TopCat.smallSingularSubcomplexToUnion_comp A V)).trans
            (TopCat.toSmallSingularSubcomplex_ι ![A, V] (i := 1) Set.Subset.rfl))
      have hR : (𝟙 (TopCat.toSSet.obj V_top) ≫
            (TopPair.toSSetPair.map (tripleCupExcisionMap A hWV)).right) ≫
          TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map = TopCat.toSSet.map j_inc :=
        (congrArg (· ≫ TopCat.toSSet.map (TopPair.ofSubset (A ∪ V)).map)
            (Category.id_comp _)).trans
          ((CategoryTheory.Functor.map_comp TopCat.toSSet _ _).symm.trans
            (congrArg TopCat.toSSet.map htop))
      exact hL.trans hR.symm
  -- Check `IsIso (homologyMap (F_yon.map (SSetPair.chainComplexMap j_V ratMod).op) n)`
  -- via `IsIso (homologyMap Φ_co.τ₃ n)` (Five Lemma on `Φ_co`) and `IsIso exc^*`!
  have hτ₃_iso : ∀ k, IsIso (HomologicalComplex.homologyMap Φ_co.τ₁ k) := fun k ↦
    TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
      ratMod ℚ ratMod A V (hA.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) k
  have hτ₂_iso : ∀ k, IsIso (HomologicalComplex.homologyMap Φ_co.τ₂ k) := fun k ↦
    TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
      ratMod ℚ ratMod A W (hA.preimage continuous_subtype_val)
      (hW.preimage continuous_subtype_val) k
  have hτ₁_iso : IsIso (HomologicalComplex.homologyMap Φ_co.τ₃ n) := by
    have hq₁ : QuasiIso Φ_co.τ₁ := (quasiIso_iff _).2 fun k ↦
      (quasiIsoAt_iff_isIso_homologyMap _ k).2 (hτ₃_iso k)
    have hq₂ : QuasiIso Φ_co.τ₂ := (quasiIso_iff _).2 fun k ↦
      (quasiIsoAt_iff_isIso_homologyMap _ k).2 (hτ₂_iso k)
    have hq₃ : QuasiIso Φ_co.τ₃ :=
      HomologicalComplex.HomologySequence.quasiIso_τ₃ Φ_co
        (shortExact_tripleCochainShortComplex T_AW) hS_K_co hq₁ hq₂
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 hq₃ n)
  have hexc_iso : IsIso (TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
      (M := 𝟙_ (ModuleCat.{0} ℚ)) (tripleCupExcisionMap A hWV) n) :=
    isIso_singularCohomologyMap_tripleCupExcisionMap hA hV hW hWV n
  have hsmV_iso : IsIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
        (M := 𝟙_ (ModuleCat.{0} ℚ))
        (TopCat.smallSingularSubcomplexPairToUnion A_V W_V)) n) :=
    TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
      ratMod ℚ ratMod A_V W_V
      ((hA.preimage continuous_subtype_val).preimage continuous_subtype_val)
      ((hW.preimage continuous_subtype_val).preimage continuous_subtype_val) n
  have hcomp_j : HomologicalComplex.homologyMap Φ_co.τ₃ n ≫
      HomologicalComplex.homologyMap
        (F_yon.map (SSetPair.chainComplexMap j_V ratMod).op) n =
      TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
        (M := 𝟙_ (ModuleCat.{0} ℚ)) (tripleCupExcisionMap A hWV) n ≫
      HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
          (M := 𝟙_ (ModuleCat.{0} ℚ))
          (TopCat.smallSingularSubcomplexPairToUnion A_V W_V)) n := by
    have hco : Φ_co.τ₃ ≫ F_yon.map (SSetPair.chainComplexMap j_V ratMod).op =
        (TopPair.singularCochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
            (M := 𝟙_ (ModuleCat.{0} ℚ)) (tripleCupExcisionMap A hWV)) ≫
          SSetPair.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
            (M := 𝟙_ (ModuleCat.{0} ℚ))
            (TopCat.smallSingularSubcomplexPairToUnion A_V W_V) := by
      change F_yon.map (SSetPair.chainComplexMap φ_in ratMod).op ≫
          F_yon.map (SSetPair.chainComplexMap j_V ratMod).op =
        F_yon.map (SSetPair.chainComplexMap
            (TopPair.toSSetPair.map (tripleCupExcisionMap A hWV)) ratMod).op ≫
          F_yon.map (SSetPair.chainComplexMap
            (TopCat.smallSingularSubcomplexPairToUnion A_V W_V) ratMod).op
      rw [← F_yon.map_comp, ← F_yon.map_comp, ← op_comp, ← op_comp,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hj_φ]
      rfl
    refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
    refine (congrArg (HomologicalComplex.homologyMap · n) hco).trans ?_
    exact HomologicalComplex.homologyMap_comp _ _ n
  have hjV_iso : IsIso (HomologicalComplex.homologyMap
      (F_yon.map (SSetPair.chainComplexMap j_V ratMod).op) n) := by
    have := hτ₁_iso
    have : IsIso (HomologicalComplex.homologyMap Φ_co.τ₃ n ≫
        HomologicalComplex.homologyMap
          (F_yon.map (SSetPair.chainComplexMap j_V ratMod).op) n) := by
      rw [hcomp_j]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hexc_iso hsmV_iso
    exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap Φ_co.τ₃ n) _
  have hγ_eq : HomologicalComplex.homologyMap Φ_co.τ₃ n γ =
      TauCeti.ChainComplex.cup ℚ D_inner (λ_ ratMod).hom p q n h α β := by
    apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
      (F_yon.map (SSetPair.chainComplexMap j_V ratMod).op) n)).1 inferInstance
    have hL : (HomologicalComplex.homologyMap
        (F_yon.map (SSetPair.chainComplexMap j_V ratMod).op) n)
        (HomologicalComplex.homologyMap Φ_co.τ₃ n γ) =
        (HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
            (M := 𝟙_ (ModuleCat.{0} ℚ))
            (TopCat.smallSingularSubcomplexPairToUnion A_V W_V)) n)
          (TopPair.singularCohomologyMap (tripleCupExcisionMap A hWV) n γ) :=
      ConcreteCategory.congr_hom hcomp_j γ
    have hsmCup : (HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
          (M := 𝟙_ (ModuleCat.{0} ℚ))
          (TopCat.smallSingularSubcomplexPairToUnion A_V W_V)) n)
        (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom A_V W_V
          ((hA.preimage continuous_subtype_val).preimage continuous_subtype_val)
          ((hW.preimage continuous_subtype_val).preimage continuous_subtype_val) p q n h
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap j_inc hj_mapsA) p α)
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV).inv q β)) =
        TauCeti.ChainComplex.cup ℚ D_VW_sub (λ_ ratMod).hom p q n h
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap j_inc hj_mapsA) p α)
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV).inv q β) :=
      TopCat.homologyMap_cochainComplexMap_singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
        A_V W_V ((hA.preimage continuous_subtype_val).preimage continuous_subtype_val)
        ((hW.preimage continuous_subtype_val).preimage continuous_subtype_val) p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap j_inc hj_mapsA) p α)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV).inv q β)
    exact (hL.trans ((congrArg _ hγ).trans hsmCup)).trans
      (TauCeti.ChainComplex.cup_naturality D_inner (λ_ ratMod).hom D_VW_sub
        (SSetPair.chainComplexMap j_V ratMod) _ _ hj_D p q n h α β)
  -- Step 6: Finish by `δ_naturality` for `Φ_co` and injectivity of `Φ_co.τ₁^*`!
  have := hτ₃_iso (n + 1)
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap Φ_co.τ₁ (n + 1))).1
    inferInstance
  have hδ_nat : (HomologicalComplex.homologyMap Φ_co.τ₁ (n + 1))
      (tripleCohomologyδ T_AW n (n + 1) rfl γ) =
      (hS_K_co.δ n (n + 1) (by simp)) (HomologicalComplex.homologyMap Φ_co.τ₃ n γ) := by
    have hnat := ConcreteCategory.congr_hom
      (HomologicalComplex.HomologySequence.δ_naturality Φ_co
        (shortExact_tripleCochainShortComplex T_AW) hS_K_co n (n + 1) (by simp)) γ
    rw [tripleCohomologyδ_eq T_AW n (n + 1) rfl]
    exact (ConcreteCategory.comp_apply _ _ γ).symm.trans
      (hnat.trans (ConcreteCategory.comp_apply _ _ γ))
  have hsmV_cup : (HomologicalComplex.homologyMap Φ_co.τ₁ (n + 1))
      (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom A V
        (hA.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
        p (q + 1) (n + 1) (by omega) α
        (tripleCohomologyδ T_VW q (q + 1) rfl β)) =
      TauCeti.ChainComplex.cup ℚ D_V (λ_ ratMod).hom p (q + 1) (n + 1) (by omega) α
        (tripleCohomologyδ T_VW q (q + 1) rfl β) :=
    TopCat.homologyMap_cochainComplexMap_singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
      A V (hA.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      p (q + 1) (n + 1) (by omega) α (tripleCohomologyδ T_VW q (q + 1) rfl β)
  exact hδ_nat.trans ((congrArg (hS_K_co.δ n (n + 1) (by simp)) hγ_eq).trans
    (hδ_cup.trans ((congrArg (((-1 : ℚ) ^ p) • ·) hsmV_cup.symm).trans
      (map_smul (HomologicalComplex.homologyMap Φ_co.τ₁ (n + 1)).hom _ _).symm)))

end RelativeCupTriple

end AlgebraicGeometry
