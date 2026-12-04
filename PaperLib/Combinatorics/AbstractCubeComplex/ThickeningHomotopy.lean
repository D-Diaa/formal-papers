module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.CohomDimGluing
public import PaperLib.Combinatorics.AbstractCubeComplex.Thickening

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Homotopy Equivalence `|Th_α(X)| ≃ₕ |X.barycentricSubdivision|`

This module proves that the geometric realization of the `α`-thickening `X.thickening α` is
homotopy equivalent to `|X.barycentricSubdivision|` whenever `α : Y → V` is surjective on a
finite vertex type `V`, and deduces invariance of integral singular cohomological dimension.

## Main declarations

- `AbstractCubeComplex.isStrongHomotopyEquiv_thickeningProj`,
  `AbstractCubeComplex.thickeningRealizationHomotopyEquivOsajda`,
  `AbstractCubeComplex.thickeningRealizationHomotopyEquivOsajda_toFun_val`.
- `AbstractCubeComplex.cubeBarycenter`, `AbstractCubeComplex.barycentricToOsajdaMap`,
  `AbstractCubeComplex.barycentricToOsajdaMap_val`.
- `AbstractCubeComplex.osajdaThickeningRealizationHomotopyEquiv`,
  `AbstractCubeComplex.thickeningRealizationHomotopyEquiv`,
  `AbstractCubeComplex.hasCohomDimLE_thickening_iff`.
-/

public section

noncomputable section

open Finset Set ContinuousMap Topology
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

universe u

namespace AbstractCubeComplex

section ThickeningHomotopy

/-- For any surjective `α : Y → V`, the projection `α : Th_α(X) → Th_1(X)` is a strong
homotopy equivalence of simplicial complexes. -/
theorem isStrongHomotopyEquiv_thickeningProj {V Y : Type*} (X : AbstractCubeComplex V)
    {α : Y → V} (hα : Function.Surjective α) [DecidableEq V] [DecidableEq Y] :
    IsStrongHomotopyEquiv (X.thickeningProj α) := by
  choose s hs using hα
  refine ⟨X.thickeningSection s hs, ?_, ?_⟩
  · refine Relation.ReflTransGen.single fun τ hτ ↦ ?_
    obtain ⟨hne, σ, hσ, hsub⟩ := mem_thickening_iff.mp hτ
    refine mem_thickening_iff.mpr
      ⟨(hne.image _).mono Finset.subset_union_right, σ, hσ, fun y hy ↦ ?_⟩
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy1
      rw [SimplicialMap.comp_apply, coe_thickeningSection, coe_thickeningProj, hs (α z)]
      exact hsub z hz
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy2
      rw [SimplicialMap.id_apply]; exact hsub z hz
  · have heq : (X.thickeningProj α).comp (X.thickeningSection s hs) =
        SimplicialMap.id X.osajdaThickening.toPreAbstractSimplicialComplex := by
      ext v
      change ((X.thickeningProj α).comp (X.thickeningSection s hs)) v =
        SimplicialMap.id X.osajdaThickening.toPreAbstractSimplicialComplex v
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply, coe_thickeningProj,
        coe_thickeningSection]
      exact hs v
    rw [heq]; exact Relation.ReflTransGen.refl

/-- Homotopy equivalence `|X.thickening α| ≃ₕ |X.osajdaThickening|` for surjective `α`,
without finiteness assumptions. -/
def thickeningRealizationHomotopyEquivOsajda {V Y : Type*} (X : AbstractCubeComplex V)
    {α : Y → V} (hα : Function.Surjective α) :
    (X.thickening α).Realization ≃ₕ X.osajdaThickening.Realization := by
  classical exact (X.isStrongHomotopyEquiv_thickeningProj hα).realizationHomotopyEquiv

@[simp] lemma thickeningRealizationHomotopyEquivOsajda_toFun_val {V Y : Type*}
    (X : AbstractCubeComplex V) {α : Y → V} (hα : Function.Surjective α)
    (x : (X.thickening α).Realization) :
    ((X.thickeningRealizationHomotopyEquivOsajda hα).toFun x : V →₀ ℝ) =
      Finsupp.mapDomain α x.1 := by
  classical
  unfold thickeningRealizationHomotopyEquivOsajda
  rw [IsStrongHomotopyEquiv.realizationHomotopyEquiv_toFun,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_thickeningProj]

/-- Affine barycenter of a cube `σ ∈ X` in `V →₀ ℝ`. -/
def cubeBarycenter {V : Type*} {X : AbstractCubeComplex V}
    (σ : { s : Finset V // s ∈ X }) : V →₀ ℝ :=
  (1 / (σ.1.card : ℝ)) • ∑ v ∈ σ.1, Finsupp.single v (1 : ℝ)

private lemma finset_sum_finsupp_apply {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℝ) (v : V) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  map_sum (Finsupp.applyAddHom v) f s

private lemma cubeBarycenter_mem_convexHull {V : Type*} (X : AbstractCubeComplex V)
    {σ ρ : { s : Finset V // s ∈ X }} (hσρ : σ.1 ⊆ ρ.1) :
    cubeBarycenter σ ∈
      convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (ρ.1 : Set V)) := by
  have hne : σ.1.Nonempty := X.nonempty_of_mem σ.2
  have hcpos : (0 : ℝ) < (σ.1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [cubeBarycenter, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_
    fun v hv ↦ subset_convexHull _ _ ⟨v, hσρ hv, rfl⟩
  simp [ne_of_gt hcpos]

private lemma cubeBarycenter_apply_eq_zero_of_notMem {V : Type*} {X : AbstractCubeComplex V}
    {σ : { s : Finset V // s ∈ X }} {v : V} (hv : v ∉ σ.1) :
    cubeBarycenter σ v = 0 := by
  simp only [cubeBarycenter, Finsupp.smul_apply, finset_sum_finsupp_apply, smul_eq_mul]
  have hsum : (∑ i ∈ σ.1, Finsupp.single i (1 : ℝ) v) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ Finsupp.single_apply_eq_zero.mpr fun h ↦ False.elim (hv (h ▸ hw))
  rw [hsum, mul_zero]

private lemma exists_max_cube_of_mem_barycentric {V : Type*} {X : AbstractCubeComplex V}
    {C : Finset { s : Finset V // s ∈ X }} (hC : C ∈ X.barycentricSubdivision) :
    ∃ σ_max ∈ C, ∀ σ ∈ C, σ.1 ⊆ σ_max.1 := by
  obtain ⟨hCne, hCchain⟩ := mem_orderComplex_iff.mp hC
  obtain ⟨σ_max, hσ_max, hmax⟩ := Finset.exists_max_image C (fun σ ↦ σ.1.card) hCne
  refine ⟨σ_max, hσ_max, fun σ hσ ↦ ?_⟩
  by_cases heq : σ = σ_max
  · subst heq; exact Finset.Subset.rfl
  · rcases hCchain hσ hσ_max heq with hle | hge
    · exact hle
    · exact (Finset.eq_of_subset_of_card_le hge (hmax σ hσ)).symm.le

private lemma barycentricSum_mem_realization {V : Type*} (X : AbstractCubeComplex V)
    (x : AbstractSimplicialComplex.Realization X.barycentricSubdivision) :
    x.1.sum (fun σ r ↦ r • cubeBarycenter σ) ∈
      (standardGeometricComplex X.osajdaThickening).space := by
  classical
  obtain ⟨σ_max, _, hmax⟩ :=
    exists_max_cube_of_mem_barycentric (support_mem X.barycentricSubdivision x)
  refine mem_realization_iff.mpr ⟨σ_max.1, mem_osajdaThickening_of_mem σ_max.2, ?_⟩
  simpa only [Finset.coe_image, Finsupp.sum] using (convex_convexHull ℝ _).sum_mem
    (fun σ _ ↦ Realization.nonneg _ x σ) (Realization.sum_eq_one _ x)
    fun σ hσ ↦ cubeBarycenter_mem_convexHull X (hmax σ hσ)

/-- Canonical affine barycenter map `|X.barycentricSubdivision| → |X.osajdaThickening|` sending
each cube-vertex `σ ∈ X` to its barycenter `(1 / |σ|) ∑_{v ∈ σ} e_v`. -/
def barycentricToOsajdaMap {V : Type*} (X : AbstractCubeComplex V) :
    C(X.barycentricSubdivision.Realization, X.osajdaThickening.Realization) where
  toFun x := ⟨x.1.sum fun σ r ↦ r • cubeBarycenter σ, barycentricSum_mem_realization X x⟩
  continuous_toFun := by
    classical
    rw [continuous_iff_faceInclusion]
    intro C
    let σ_max := (exists_max_cube_of_mem_barycentric C.2).choose
    have hmax := (exists_max_cube_of_mem_barycentric C.2).choose_spec.2
    let g : StandardSimplex C.1 → StandardSimplex σ_max.1 := fun x ↦
      ⟨x.1.sum fun σ r ↦ r • cubeBarycenter σ, by
        simpa only [Finset.coe_image, Finsupp.sum] using
          (convex_convexHull ℝ _).sum_mem (fun σ _ ↦ StandardSimplex.nonneg x σ)
            (StandardSimplex.sum_eq_one x) fun σ hσ ↦
              cubeBarycenter_mem_convexHull X (hmax σ (StandardSimplex.support_subset x hσ))⟩
    have hg : Continuous g := by
      rw [continuous_induced_rng]
      refine continuous_pi fun v ↦ ?_
      have heq : (fun x : StandardSimplex C.1 ↦ (g x).1 v) =
          fun x ↦ ∑ σ ∈ C.1, x.1 σ * cubeBarycenter σ v := by
        ext x; dsimp only [g]
        rw [Finsupp.sum, finset_sum_finsupp_apply,
          Finset.sum_subset (StandardSimplex.support_subset x)
            (fun σ _ hσ ↦ by simp [Finsupp.notMem_support_iff.mp hσ])]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul]
      change Continuous (fun x : StandardSimplex C.1 ↦ (g x).1 v)
      rw [heq]
      exact continuous_finsetSum C.1 fun σ _ ↦
        ((continuous_apply σ).comp (continuous_induced_dom
          (f := fun y : StandardSimplex C.1 ↦ (y.1 : { s : Finset V // s ∈ X } → ℝ)))).mul
          continuous_const
    exact ((continuous_faceInclusion X.osajdaThickening
      ⟨σ_max.1, mem_osajdaThickening_of_mem σ_max.2⟩).comp hg).congr fun x ↦ by
        apply Subtype.ext
        change (X.osajdaThickening.faceInclusion ⟨σ_max.1, mem_osajdaThickening_of_mem σ_max.2⟩
          (g x)).1 =
          (X.barycentricSubdivision.faceInclusion C x).1.sum fun σ r ↦ r • cubeBarycenter σ
        rw [faceInclusion_val, faceInclusion_val]

@[simp] lemma barycentricToOsajdaMap_val {V : Type*} (X : AbstractCubeComplex V)
    (x : X.barycentricSubdivision.Realization) :
    (barycentricToOsajdaMap X x : V →₀ ℝ) = x.1.sum fun σ r ↦ r • cubeBarycenter σ := by
  unfold barycentricToOsajdaMap; rfl

private lemma support_barycentricSum_subset {V : Type*} (X : AbstractCubeComplex V)
    (x : X.barycentricSubdivision.toPreAbstractSimplicialComplex.Realization) :
    ∃ σ_max ∈ x.1.1.support,
      (x.1.1.sum fun σ r ↦ r • cubeBarycenter σ).support ⊆ σ_max.1 ∧
      (x.1.1.sum fun σ r ↦ r • cubeBarycenter σ).support.Nonempty := by
  obtain ⟨σ_max, hσ_max, hmax⟩ := exists_max_cube_of_mem_barycentric x.2
  refine ⟨σ_max, hσ_max, fun v hv ↦ ?_, ?_⟩
  · by_contra hv_not
    rw [Finsupp.mem_support_iff, Finsupp.sum_apply] at hv; apply hv
    rw [Finsupp.sum, Finset.sum_eq_zero]
    intro σ hσ; simp [cubeBarycenter_apply_eq_zero_of_notMem fun h ↦ hv_not (hmax σ hσ h)]
  · rw [Finset.nonempty_iff_ne_empty]; intro h0
    have hsum : (x.1.1.sum fun σ r ↦ r • cubeBarycenter σ).sum (fun _ r ↦ r) = 1 := by
      have hval : (x.1.1.sum fun σ r ↦ r • cubeBarycenter σ) ∈
          (standardGeometricComplex X.osajdaThickening).space := by
        classical
        refine mem_realization_iff.mpr ⟨σ_max.1, mem_osajdaThickening_of_mem σ_max.2, ?_⟩
        simpa only [Finset.coe_image, Finsupp.sum] using (convex_convexHull ℝ _).sum_mem
          (fun σ _ ↦ Realization.nonneg _ x.1 σ) (Realization.sum_eq_one _ x.1)
          fun σ hσ ↦ cubeBarycenter_mem_convexHull X (hmax σ hσ)
      exact Realization.sum_eq_one X.osajdaThickening ⟨_, hval⟩
    rw [Finsupp.sum, h0, Finset.sum_empty] at hsum; exact one_ne_zero hsum.symm

private def sdCubeSub {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V)) :
    PreAbstractSimplicialComplex { s : Finset V // s ∈ X } where
  faces := { C | C ∈ X.barycentricSubdivision ∧ ∀ σ ∈ C, σ.1 ∈ S }
  isRelLowerSet_faces := fun _ ⟨hC, hS⟩ ↦
    ⟨(X.barycentricSubdivision.isRelLowerSet_faces hC).1, fun _ hsub hne ↦
      ⟨(X.barycentricSubdivision.isRelLowerSet_faces hC).2 hsub hne,
        fun σ hσ ↦ hS σ (hsub hσ)⟩⟩

private lemma sdCubeSub_le {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V)) :
    sdCubeSub X S ≤ X.barycentricSubdivision.toPreAbstractSimplicialComplex :=
  fun _ hC ↦ hC.1

private def thCubeSub {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V)) :
    PreAbstractSimplicialComplex V where
  faces := { τ | τ.Nonempty ∧ ∃ σ ∈ S, σ ∈ X ∧ τ ⊆ σ }
  isRelLowerSet_faces := fun _ ⟨hne, σ, hσS, hσX, hτσ⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', σ, hσS, hσX, hle.trans hτσ⟩⟩

private lemma sdCubeSub_insert_eq {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V))
    (σ : Finset V) (hσS : σ ∉ S) (hdown : ∀ τ ∈ S, ∀ η ∈ X, η ⊆ τ → η ∈ S)
    (hsub_bd : ∀ η ∈ X, η ⊂ σ → η ∈ S) :
    sdCubeSub X (insert σ S) = sdCubeSub X S ⊔ sdCubeSub X { τ ∈ X | τ ⊆ σ } := by
  ext C
  change (C ∈ X.barycentricSubdivision ∧ ∀ η ∈ C, η.1 = σ ∨ η.1 ∈ S) ↔
    (C ∈ X.barycentricSubdivision ∧ ∀ η ∈ C, η.1 ∈ S) ∨
      (C ∈ X.barycentricSubdivision ∧ ∀ η ∈ C, η.1 ∈ X ∧ η.1 ⊆ σ)
  constructor
  · rintro ⟨hC, hCmem⟩
    by_cases hσC : ∃ τ ∈ C, τ.1 = σ
    · right; obtain ⟨τ, hτC, hτσ⟩ := hσC; refine ⟨hC, fun η hη ↦ ⟨η.2, ?_⟩⟩
      by_cases heq : η = τ
      · subst heq; exact hτσ.subset
      · rcases (mem_orderComplex_iff.mp hC).2 hη hτC heq with hle | hge
        · exact hτσ ▸ hle
        · rcases hCmem η hη with heq' | hηS
          · exact heq'.subset
          · exact absurd (hτσ ▸ hdown η.1 hηS τ.1 τ.2 (Subtype.coe_le_coe.mpr hge)) hσS
    · left; exact ⟨hC, fun η hη ↦ (hCmem η hη).resolve_left fun heq ↦ hσC ⟨η, hη, heq⟩⟩
  · rintro (⟨hC, hCmem⟩ | ⟨hC, hCmem⟩)
    · exact ⟨hC, fun η hη ↦ Or.inr (hCmem η hη)⟩
    · refine ⟨hC, fun η hη ↦ ?_⟩
      rcases (hCmem η hη).2.eq_or_ssubset with heq | hlt
      · exact Or.inl heq
      · exact Or.inr (hsub_bd η.1 η.2 hlt)

private lemma sdCubeSub_inf_eq {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V))
    (σ : Finset V) (hσS : σ ∉ S) (hsub_bd : ∀ η ∈ X, η ⊂ σ → η ∈ S) :
    sdCubeSub X S ⊓ sdCubeSub X { τ ∈ X | τ ⊆ σ } = sdCubeSub X { τ ∈ X | τ ⊂ σ } := by
  ext C
  change (C ∈ sdCubeSub X S ∧ C ∈ sdCubeSub X { τ ∈ X | τ ⊆ σ }) ↔ _
  simp only [sdCubeSub, mem_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hC, hS⟩, ⟨_, hsub⟩⟩ ↦
      ⟨hC, fun τ hτ ↦ ⟨τ.2, (hsub τ hτ).2.ssubset_of_ne fun heq ↦ hσS (heq ▸ hS τ hτ)⟩⟩,
    fun ⟨hC, hbd⟩ ↦ ⟨⟨hC, fun τ hτ ↦ hsub_bd τ.1 τ.2 (hbd τ hτ).2⟩,
      ⟨hC, fun τ hτ ↦ ⟨τ.2, (hbd τ hτ).2.subset⟩⟩⟩⟩

private lemma thCubeSub_insert_eq {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V))
    (σ : Finset V) (hσ : σ ∈ X) :
    thCubeSub X (insert σ S) = thCubeSub X S ⊔ PreAbstractSimplicialComplex.simplex σ := by
  ext τ
  change τ ∈ thCubeSub X (insert σ S) ↔
    τ ∈ thCubeSub X S ∨ τ ∈ PreAbstractSimplicialComplex.simplex σ
  rw [PreAbstractSimplicialComplex.mem_simplex]
  constructor
  · rintro ⟨hne, ρ, (rfl | hρS), hρX, hτρ⟩
    · exact Or.inr ⟨hne, hτρ⟩
    · exact Or.inl ⟨hne, ρ, hρS, hρX, hτρ⟩
  · rintro (⟨hne, ρ, hρS, hρX, hτρ⟩ | ⟨hne, hτσ⟩)
    · exact ⟨hne, ρ, Or.inr hρS, hρX, hτρ⟩
    · exact ⟨hne, σ, Or.inl rfl, hσ, hτσ⟩

private lemma thCubeSub_inf_eq {V : Type*} (X : AbstractCubeComplex V) (S : Set (Finset V))
    (σ : Finset V) (hσ : σ ∈ X) (hσS : σ ∉ S) (hdown : ∀ τ ∈ S, ∀ η ∈ X, η ⊆ τ → η ∈ S)
    (hsub_bd : ∀ η ∈ X, η ⊂ σ → η ∈ S) :
    thCubeSub X S ⊓ PreAbstractSimplicialComplex.simplex σ =
      thCubeSub X { τ ∈ X | τ ⊂ σ } := by
  classical
  ext τ
  change (τ ∈ thCubeSub X S ∧ τ ∈ PreAbstractSimplicialComplex.simplex σ) ↔ _
  rw [PreAbstractSimplicialComplex.mem_simplex]
  constructor
  · rintro ⟨⟨hne, ρ, hρS, hρX, hτρ⟩, ⟨_, hτσ⟩⟩
    obtain ⟨v, hv⟩ := hne
    have hinter : σ ∩ ρ ∈ X := X.inter_mem hσ hρX ⟨v, Finset.mem_inter.mpr ⟨hτσ hv, hτρ hv⟩⟩
    have hinterS : σ ∩ ρ ∈ S := hdown ρ hρS (σ ∩ ρ) hinter Finset.inter_subset_right
    have hinter_lt : σ ∩ ρ ⊂ σ :=
      Finset.inter_subset_left.ssubset_of_ne fun heq ↦ hσS (heq ▸ hinterS)
    exact ⟨⟨v, hv⟩, σ ∩ ρ, ⟨hinter, hinter_lt⟩, hinter, Finset.subset_inter hτσ hτρ⟩
  · rintro ⟨hne, ρ, ⟨hρX, hρσ⟩, _, hτρ⟩
    exact ⟨⟨hne, ρ, hsub_bd ρ hρX hρσ, hρX, hτρ⟩, ⟨hne, hτρ.trans hρσ.subset⟩⟩

private lemma isCone_sdCubeSub_le {V : Type*} [DecidableEq V] (X : AbstractCubeComplex V)
    {σ : Finset V} (hσ : σ ∈ X) :
    (sdCubeSub X { τ ∈ X | τ ⊆ σ }).IsCone ⟨σ, hσ⟩ := by
  refine ⟨⟨X.barycentricSubdivision.singleton_mem ⟨σ, hσ⟩, fun τ hτ ↦ by
      rw [Finset.mem_singleton.mp hτ]; exact ⟨hσ, Finset.Subset.rfl⟩⟩,
    fun C hC ↦ ⟨mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, fun a ha b hb hab ↦ ?_⟩,
      fun τ hτ ↦ ?_⟩⟩
  · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inr (hC.2 b hb).2
    · exact Or.inl (hC.2 a ha).2
    · exact (mem_orderComplex_iff.mp hC.1).2 ha hb hab
  · rcases Finset.mem_insert.mp hτ with rfl | hτC
    · exact ⟨hσ, Finset.Subset.rfl⟩
    · exact hC.2 τ hτC

private def barycentricToOsajdaPre {V : Type*} (X : AbstractCubeComplex V) :
    C(X.barycentricSubdivision.toPreAbstractSimplicialComplex.Realization,
      X.osajdaThickening.toPreAbstractSimplicialComplex.Realization) :=
  let eB := X.barycentricSubdivision.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
  let eO := X.osajdaThickening.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
  let hFrom : C(X.osajdaThickening.Realization,
      X.osajdaThickening.toPreAbstractSimplicialComplex.Realization) :=
    ⟨fun x ↦ eO.symm ⟨x, support_mem _ x⟩, eO.symm.continuous.comp (continuous_id.subtype_mk _)⟩
  let hUniv : C(X.barycentricSubdivision.toPreAbstractSimplicialComplex.Realization,
      X.barycentricSubdivision.Realization) :=
    ⟨fun x ↦ (eB x).1, continuous_subtype_val.comp eB.continuous⟩
  hFrom.comp ((barycentricToOsajdaMap X).comp hUniv)

private lemma barycentricToOsajdaPre_val {V : Type*} (X : AbstractCubeComplex V)
    (x : X.barycentricSubdivision.toPreAbstractSimplicialComplex.Realization) :
    (barycentricToOsajdaPre X x).1.1 = x.1.1.sum fun σ r ↦ r • cubeBarycenter σ := by
  dsimp [barycentricToOsajdaPre]
  let eB := X.barycentricSubdivision.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
  ext v
  refine (congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val _ le_rfl
    ⟨barycentricToOsajdaMap X (eB x).1, support_mem _ _⟩) v).trans ?_
  rw [barycentricToOsajdaMap_val]
  have heq : (eB x).1.1 = x.1.1 :=
    Finsupp.ext fun σ ↦
      congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_val _ le_rfl x) σ
  exact congrArg (fun f : { s : Finset V // s ∈ X } →₀ ℝ ↦
    (f.sum fun σ r ↦ r • cubeBarycenter σ) v) heq

private def restrictBarycentricToOsajda {V : Type*} (X : AbstractCubeComplex V)
    (S : Set (Finset V)) :
    C((sdCubeSub X S).Realization, (thCubeSub X S).Realization) where
  toFun x := ⟨(barycentricToOsajdaPre X
      (PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X S) x)).1, by
    obtain ⟨σ_max, hσ_max, hsub, hne⟩ := support_barycentricSum_subset X
      (PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X S) x)
    rw [barycentricToOsajdaPre_val]
    exact ⟨hne, σ_max.1, x.2.2 σ_max hσ_max, σ_max.2, hsub⟩⟩
  continuous_toFun :=
    (continuous_subtype_val.comp ((barycentricToOsajdaPre X).continuous.comp
      (PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X S)).continuous)).subtype_mk _

private lemma restrictBarycentricToOsajda_eq_homotopyEquiv_aux {V : Type*}
    (X : AbstractCubeComplex V) :
    ∀ (n : ℕ) (S : Finset (Finset V)),
      S.card ≤ n → (∀ σ ∈ S, σ ∈ X) → (∀ τ ∈ S, ∀ η ∈ X, η ⊆ τ → η ∈ S) →
      ∃ e : (sdCubeSub X (S : Set (Finset V))).Realization ≃ₕ
          (thCubeSub X (S : Set (Finset V))).Realization,
        e.toFun = restrictBarycentricToOsajda X (S : Set (Finset V)) := by
  classical
  have isEmpty_sd : IsEmpty (sdCubeSub X (∅ : Set (Finset V))).Realization := ⟨fun x ↦
    let ⟨σ, hσ⟩ := (X.barycentricSubdivision.isRelLowerSet_faces x.2.1).1
    x.2.2 σ hσ⟩
  have isEmpty_th : IsEmpty (thCubeSub X (∅ : Set (Finset V))).Realization :=
    ⟨fun y ↦ let ⟨_, _, h, _, _⟩ := y.2; h⟩
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [Finset.coe_empty]
    exact ⟨PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty _,
      PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty_toFun _⟩
  | succ n ih =>
    intro S hcard hSX hdown
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Finset.coe_empty]
      exact ⟨PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty _,
        PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty_toFun _⟩
    · obtain ⟨σ, hσS, hσmax⟩ := Finset.exists_max_image S Finset.card hSne
      have hσX : σ ∈ X := hSX σ hσS
      let S' : Finset (Finset V) := S.erase σ
      have hσS' : σ ∉ S' := Finset.notMem_erase σ S
      have hS'lt : S'.card < S.card := Finset.card_erase_lt_of_mem hσS
      have hS'card : S'.card ≤ n := by omega
      have hS'X : ∀ τ ∈ S', τ ∈ X := fun τ hτ ↦ hSX τ (Finset.mem_of_mem_erase hτ)
      have hdown' : ∀ τ ∈ S', ∀ η ∈ X, η ⊆ τ → η ∈ S' := fun τ hτ η hηX hητ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hτ).1
          (Finset.eq_of_subset_of_card_le (heq ▸ hητ)
            (hσmax τ (Finset.mem_of_mem_erase hτ))).symm,
          hdown τ (Finset.mem_of_mem_erase hτ) η hηX hητ⟩
      have hsub_bd : ∀ η ∈ X, η ⊂ σ → η ∈ (S' : Set (Finset V)) := fun η hηX hησ ↦
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hησ.ne, hdown σ hσS η hηX hησ.subset⟩)
      let Bd : Finset (Finset V) := S.filter fun τ ↦ τ ⊂ σ
      have hBd_eq : (Bd : Set (Finset V)) = { τ ∈ X | τ ⊂ σ } := by
        ext τ; simp only [Bd, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hτS, hτ⟩ ↦ ⟨hSX τ hτS, hτ⟩,
          fun ⟨hτX, hτ⟩ ↦ ⟨hdown σ hσS τ hτX hτ.subset, hτ⟩⟩
      have hBd_sub : Bd ⊆ S' := fun τ hτ ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hτ).2.ne, (Finset.mem_filter.mp hτ).1⟩
      obtain ⟨eA, heA⟩ := ih S' hS'card hS'X hdown'
      obtain ⟨eAB0, heAB0⟩ := ih Bd ((Finset.card_le_card hBd_sub).trans hS'card)
        (fun τ hτ ↦ hSX τ (Finset.mem_filter.mp hτ).1)
        (fun τ hτ η hηX hητ ↦ Finset.mem_filter.mpr
          ⟨hdown τ (Finset.mem_filter.mp hτ).1 η hηX hητ,
            hητ.trans_ssubset (Finset.mem_filter.mp hτ).2⟩)
      have hS_ins : (S : Set (Finset V)) = insert σ (S' : Set (Finset V)) := by
        ext τ; simp [S', hσS]
      have hsd_sup := hS_ins ▸ sdCubeSub_insert_eq X (S' : Set (Finset V)) σ hσS' hdown' hsub_bd
      have hsd_inf := sdCubeSub_inf_eq X (S' : Set (Finset V)) σ hσS' hsub_bd
      have hth_sup := hS_ins ▸ thCubeSub_insert_eq X (S' : Set (Finset V)) σ hσX
      have hth_inf := thCubeSub_inf_eq X (S' : Set (Finset V)) σ hσX hσS' hdown' hsub_bd
      let A := sdCubeSub X (S' : Set (Finset V))
      let B := sdCubeSub X { τ ∈ X | τ ⊆ σ }
      let A' := thCubeSub X (S' : Set (Finset V))
      let B' := PreAbstractSimplicialComplex.simplex σ
      let pSd : (A ⊔ B).Realization ≃ₜ (sdCubeSub X (S : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast hsd_sup.symm
      let pTh : (A' ⊔ B').Realization ≃ₜ (thCubeSub X (S : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast hth_sup.symm
      let pSdInf : (A ⊓ B).Realization ≃ₜ (sdCubeSub X (Bd : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast (by rw [hsd_inf, hBd_eq])
      let pThInf : (A' ⊓ B').Realization ≃ₜ (thCubeSub X (Bd : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast (by rw [hth_inf, hBd_eq])
      let F_sup : C((A ⊔ B).Realization, (A' ⊔ B').Realization) :=
        (ContinuousMap.mk pTh.symm pTh.symm.continuous).comp
          ((restrictBarycentricToOsajda X (S : Set (Finset V))).comp
            (ContinuousMap.mk pSd pSd.continuous))
      have hB_con : ContractibleSpace B.Realization :=
        PreAbstractSimplicialComplex.Realization.contractibleSpace_of_isCone
          (isCone_sdCubeSub_le X hσX)
      have hB'_con : ContractibleSpace B'.Realization :=
        let ⟨_, hv⟩ := X.nonempty_of_mem hσX
        PreAbstractSimplicialComplex.Realization.contractibleSpace_of_isCone
          (PreAbstractSimplicialComplex.isCone_simplex hv)
      have hFB : ∀ x : B.Realization,
          ((barycentricToOsajdaPre X
            (PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X { τ ∈ X | τ ⊆ σ })
              x)).1).1.support ∈ B' := fun x ↦ by
        obtain ⟨σ_max, hσ_max, hsub, hne⟩ := support_barycentricSum_subset X
          (PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X { τ ∈ X | τ ⊆ σ }) x)
        rw [barycentricToOsajdaPre_val]
        exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, hsub.trans (x.2.2 σ_max hσ_max).2⟩
      let F_B : C(B.Realization, B'.Realization) :=
        ⟨fun x ↦ ⟨(barycentricToOsajdaPre X
            (PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X { τ ∈ X | τ ⊆ σ }) x)).1,
            hFB x⟩,
          (continuous_subtype_val.comp ((barycentricToOsajdaPre X).continuous.comp
            (PreAbstractSimplicialComplex.inclusion
              (sdCubeSub_le X { τ ∈ X | τ ⊆ σ })).continuous)).subtype_mk hFB⟩
      let eB := PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible F_B
      let eAB : (A ⊓ B).Realization ≃ₕ (A' ⊓ B').Realization :=
        (pSdInf.toHomotopyEquiv.trans eAB0).trans pThInf.symm.toHomotopyEquiv
      have hA_eq : F_sup.comp (PreAbstractSimplicialComplex.inclusion le_sup_left) =
          (PreAbstractSimplicialComplex.inclusion le_sup_left).comp eA.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h1 := congrArg (fun φ ↦ (φ x).1) heA
        have h2 : (pSd (PreAbstractSimplicialComplex.inclusion le_sup_left x)).1 =
            (PreAbstractSimplicialComplex.inclusion
              (sdCubeSub_le X (S' : Set (Finset V))) x).1 := by
          rw [PreAbstractSimplicialComplex.Realization.cast_apply_val]; rfl
        have h3 : PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X (S : Set (Finset V)))
              (pSd (PreAbstractSimplicialComplex.inclusion le_sup_left x)) =
            PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X (S' : Set (Finset V))) x :=
          Subtype.ext h2
        change (pTh.symm (restrictBarycentricToOsajda X (S : Set (Finset V))
          (pSd (PreAbstractSimplicialComplex.inclusion le_sup_left x)))).1 = (eA.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, h1]
        exact congrArg (fun y ↦ (barycentricToOsajdaPre X y).1) h3
      have hB_eq : F_sup.comp (PreAbstractSimplicialComplex.inclusion le_sup_right) =
          (PreAbstractSimplicialComplex.inclusion le_sup_right).comp eB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h2 : (pSd (PreAbstractSimplicialComplex.inclusion le_sup_right x)).1 =
            (PreAbstractSimplicialComplex.inclusion
              (sdCubeSub_le X { τ ∈ X | τ ⊆ σ }) x).1 := by
          rw [PreAbstractSimplicialComplex.Realization.cast_apply_val]; rfl
        have h3 : PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X (S : Set (Finset V)))
              (pSd (PreAbstractSimplicialComplex.inclusion le_sup_right x)) =
            PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X { τ ∈ X | τ ⊆ σ }) x :=
          Subtype.ext h2
        change (pTh.symm (restrictBarycentricToOsajda X (S : Set (Finset V))
          (pSd (PreAbstractSimplicialComplex.inclusion le_sup_right x)))).1 = (eB.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val,
          PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible_toFun]
        exact congrArg (fun y ↦ (barycentricToOsajdaPre X y).1) h3
      have hAB_l : eA.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_left) =
          (PreAbstractSimplicialComplex.inclusion inf_le_left).comp eAB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h1 := congrArg
          (fun φ ↦ (φ (PreAbstractSimplicialComplex.inclusion inf_le_left x)).1) heA
        have h2 := congrArg (fun φ ↦ (φ (pSdInf x)).1) heAB0
        have heAB_val : (eAB.toFun x).1 = (pThInf.symm (eAB0.toFun (pSdInf x))).1 := rfl
        have h3 : PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X (S' : Set (Finset V)))
              (PreAbstractSimplicialComplex.inclusion inf_le_left x) =
            PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X (Bd : Set (Finset V)))
              (pSdInf x) := Subtype.ext <| by
          change x.1 = (pSdInf x).1
          exact (PreAbstractSimplicialComplex.Realization.cast_apply_val _ x).symm
        change (eA.toFun (PreAbstractSimplicialComplex.inclusion inf_le_left x)).1 = (eAB.toFun x).1
        rw [heAB_val, PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, h1, h2]
        exact congrArg (fun y ↦ (barycentricToOsajdaPre X y).1) h3
      have hAB_r : eB.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_right) =
          (PreAbstractSimplicialComplex.inclusion inf_le_right).comp eAB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h2 := congrArg (fun φ ↦ (φ (pSdInf x)).1) heAB0
        have heAB_val : (eAB.toFun x).1 = (pThInf.symm (eAB0.toFun (pSdInf x))).1 := rfl
        have h3 : PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X { τ ∈ X | τ ⊆ σ })
              (PreAbstractSimplicialComplex.inclusion inf_le_right x) =
            PreAbstractSimplicialComplex.inclusion (sdCubeSub_le X (Bd : Set (Finset V)))
              (pSdInf x) := Subtype.ext <| by
          change x.1 = (pSdInf x).1
          exact (PreAbstractSimplicialComplex.Realization.cast_apply_val _ x).symm
        change (eB.toFun (PreAbstractSimplicialComplex.inclusion inf_le_right x)).1 =
          (eAB.toFun x).1
        rw [heAB_val, PreAbstractSimplicialComplex.Realization.cast_symm_apply_val,
          PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible_toFun, h2]
        exact congrArg (fun y ↦ (barycentricToOsajdaPre X y).1) h3
      obtain ⟨eSup, heSup⟩ := PreAbstractSimplicialComplex.Realization.homotopyEquiv_of_sup_inf
        A B A' B' F_sup eA eB eAB hA_eq hB_eq hAB_l hAB_r
      refine ⟨(pSd.symm.toHomotopyEquiv.trans eSup).trans pTh.toHomotopyEquiv,
        ContinuousMap.ext fun x ↦ Subtype.ext ?_⟩
      have h1 := congrArg (fun φ ↦ (φ (pSd.symm x)).1) heSup
      have htr : (((pSd.symm.toHomotopyEquiv.trans eSup).trans pTh.toHomotopyEquiv).toFun x).1 =
          (pTh (eSup.toFun (pSd.symm x))).1 := rfl
      rw [htr, PreAbstractSimplicialComplex.Realization.cast_apply_val, h1]
      change (pTh.symm (restrictBarycentricToOsajda X (S : Set (Finset V))
        (pSd (pSd.symm x)))).1 = _
      rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, pSd.apply_symm_apply]

/-- Homotopy equivalence `|X.osajdaThickening| ≃ₕ |X.barycentricSubdivision|` for finite `V`. -/
def osajdaThickeningRealizationHomotopyEquiv {V : Type*} [Finite V] (X : AbstractCubeComplex V) :
    X.osajdaThickening.Realization ≃ₕ X.barycentricSubdivision.Realization := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_all : Finset (Finset V) := Finset.univ.filter (· ∈ X)
  have hS_set : (S_all : Set (Finset V)) = X.cubes := by ext σ; simp [S_all]
  let e := (restrictBarycentricToOsajda_eq_homotopyEquiv_aux X S_all.card S_all le_rfl
    (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
    (fun τ _ η hη _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη⟩)).choose
  have hsd_eq : sdCubeSub X (S_all : Set (Finset V)) =
      X.barycentricSubdivision.toPreAbstractSimplicialComplex := by
    ext C
    change (C ∈ X.barycentricSubdivision ∧ ∀ σ ∈ C, σ.1 ∈ (S_all : Set (Finset V))) ↔
      C ∈ X.barycentricSubdivision
    rw [hS_set]; exact ⟨And.left, fun hC ↦ ⟨hC, fun σ _ ↦ σ.2⟩⟩
  have hth_eq : thCubeSub X (S_all : Set (Finset V)) =
      X.osajdaThickening.toPreAbstractSimplicialComplex := by
    ext τ
    change (τ.Nonempty ∧ ∃ σ ∈ (S_all : Set (Finset V)), σ ∈ X ∧ τ ⊆ σ) ↔
      τ ∈ X.osajdaThickening
    rw [hS_set, mem_osajdaThickening_iff]
    exact ⟨fun ⟨hne, σ, hσ, _, hτσ⟩ ↦ ⟨hne, σ, hσ, hτσ⟩,
      fun ⟨hne, σ, hσ, hτσ⟩ ↦ ⟨hne, σ, hσ, hσ, hτσ⟩⟩
  let eSd : X.barycentricSubdivision.Realization ≃ₜ
      (sdCubeSub X (S_all : Set (Finset V))).Realization :=
    (PreAbstractSimplicialComplex.Realization.homeomorphAbstract
      X.barycentricSubdivision).symm.trans
      (PreAbstractSimplicialComplex.Realization.cast hsd_eq.symm)
  let eTh : (thCubeSub X (S_all : Set (Finset V))).Realization ≃ₜ
      X.osajdaThickening.Realization :=
    (PreAbstractSimplicialComplex.Realization.cast hth_eq).trans
      (PreAbstractSimplicialComplex.Realization.homeomorphAbstract X.osajdaThickening)
  exact ((eSd.toHomotopyEquiv.trans e).trans eTh.toHomotopyEquiv).symm

/-- **Main homotopy equivalence of `α`-thickenings**: for finite `V` and surjective `α : Y → V`,
`|(X.thickening α)| ≃ₕ |X.barycentricSubdivision|`. -/
def thickeningRealizationHomotopyEquiv {V Y : Type*} [Finite V] (X : AbstractCubeComplex V)
    {α : Y → V} (hα : Function.Surjective α) :
    (X.thickening α).Realization ≃ₕ X.barycentricSubdivision.Realization :=
  (X.thickeningRealizationHomotopyEquivOsajda hα).trans X.osajdaThickeningRealizationHomotopyEquiv

/-- Invariance of integral singular cohomological dimension between `|(X.thickening α)|` and
`|X.barycentricSubdivision|` for surjective `α` on finite vertex types. -/
theorem hasCohomDimLE_thickening_iff {V Y : Type u} [Finite V] (X : AbstractCubeComplex V)
    {α : Y → V} (hα : Function.Surjective α) (n : ℕ) :
    (TopCat.of (X.thickening α).Realization).HasCohomDimLE n ↔
      (TopCat.of X.barycentricSubdivision.Realization).HasCohomDimLE n :=
  TopCat.HasCohomDimLE.homotopyEquiv_iff (X.thickeningRealizationHomotopyEquiv hα)

end ThickeningHomotopy

end AbstractCubeComplex
