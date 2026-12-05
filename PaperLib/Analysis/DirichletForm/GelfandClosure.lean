/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.GelfandBoundary
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Basic
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension

/-!
# Closed Ideals on the Gelfand Spectrum and Ambient Closure Identification

Classifies uniformly closed two-sided ideals of `C₀(GelfandSpace 𝒞, ℝ)` containing `C₀(X, ℝ)` via
the Gelfand extension isomorphism `gelfandExtendIso` (characterizing them as zero-loci `idealOfSet`
of open sets containing `Set.range (gelfandEmbed 𝒞 hdense)`), and identifies `GelfandSpace 𝒞`
homeomorphically with `closure (Ω : Set F)` (sending `gelfandBoundary` onto `frontier Ω`) whenever
`Ω : Opens F` in a locally compact Hausdorff space `F` satisfies
`(𝒞.topologicalClosure : Set (Ω →ᵇ ℝ)) = Set.range (restrictToOpens Ω)`.

## Main declarations

* `Analysis.DirichletForm.closedIdealOfDenseSubalgebraIdeal`: uniform closure of an invariant
  submodule in a dense subalgebra of `C₀(Y, ℝ)` is a closed two-sided ideal.
* `Analysis.DirichletForm.exists_opens_of_isClosed_ideal`: every closed ideal containing
  `C₀(X, ℝ)` via `gelfandExtendIso` equals `idealOfSet ℝ O` for an open set `O ⊇ j(X)`.
* `Analysis.DirichletForm.restrictToOpens`, `Analysis.DirichletForm.norm_restrictToOpens`:
  isometric restriction `C₀(closure Ω, ℝ) →ₙₐ[ℝ] (Ω →ᵇ ℝ)`.
* `Analysis.DirichletForm.gelfandHomeoClosure`,
  `Analysis.DirichletForm.gelfandHomeoClosure_gelfandEmbed`,
  `Analysis.DirichletForm.image_subtype_gelfandHomeoClosure_gelfandBoundary`: homeomorphism
  `GelfandSpace 𝒞 ≃ₜ closure Ω` mapping `j(x) ↦ x` and `∂Ω ↦ frontier Ω`.
-/

public section
noncomputable section

open CompactlySupportedContinuousMap (IsUniformlyDense)
open TopologicalSpace (Opens)
open ZeroAtInftyContinuousMap (idealOfSet)
open scoped BoundedContinuousFunction ZeroAtInfty

namespace Analysis
namespace DirichletForm

section IdealClosure
variable {Y : Type*} [TopologicalSpace Y] (A₀ : NonUnitalSubalgebra ℝ C₀(Y, ℝ))
  (hdense : Dense (A₀ : Set C₀(Y, ℝ))) (I₀ : Submodule ℝ C₀(Y, ℝ))
  (hmul : ∀ a ∈ A₀, ∀ f ∈ I₀, a * f ∈ I₀)

/-- Closure of an `A₀`-invariant submodule `I₀` of a dense subalgebra `A₀ ≤ C₀(Y, ℝ)` is a
closed two-sided ideal of `C₀(Y, ℝ)`. -/
def closedIdealOfDenseSubalgebraIdeal : TwoSidedIdeal C₀(Y, ℝ) :=
  TwoSidedIdeal.mk' (closure (I₀ : Set C₀(Y, ℝ))) (subset_closure I₀.zero_mem)
    (fun ha hb ↦ map_mem_closure₂ continuous_add ha hb fun _ ha' _ hb' ↦ I₀.add_mem ha' hb')
    (fun ha ↦ map_mem_closure continuous_neg ha fun _ ha' ↦ I₀.neg_mem ha')
    (fun {a _} hf ↦ map_mem_closure₂ continuous_mul (hdense.closure_eq ▸ Set.mem_univ a) hf
      fun _ ha' _ hf' ↦ hmul _ ha' _ hf') (fun {_ a} hf ↦ mul_comm _ a ▸ map_mem_closure₂
      continuous_mul (hdense.closure_eq ▸ Set.mem_univ a) hf fun _ ha' _ hf' ↦ hmul _ ha' _ hf')

lemma closedIdealOfDenseSubalgebraIdeal_def :
    (closedIdealOfDenseSubalgebraIdeal A₀ hdense I₀ hmul : Set C₀(Y, ℝ)) =
      closure (I₀ : Set C₀(Y, ℝ)) := by
  rw [closedIdealOfDenseSubalgebraIdeal, TwoSidedIdeal.coe_mk']

@[simp, grind =] lemma mem_closedIdealOfDenseSubalgebraIdeal {f : C₀(Y, ℝ)} :
    f ∈ closedIdealOfDenseSubalgebraIdeal A₀ hdense I₀ hmul ↔
      f ∈ closure (I₀ : Set C₀(Y, ℝ)) := by
  rw [← SetLike.mem_coe, closedIdealOfDenseSubalgebraIdeal_def]

theorem isClosed_closedIdealOfDenseSubalgebraIdeal :
    IsClosed (closedIdealOfDenseSubalgebraIdeal A₀ hdense I₀ hmul : Set C₀(Y, ℝ)) := by
  rw [closedIdealOfDenseSubalgebraIdeal_def]; exact isClosed_closure

end IdealClosure

/-- Every closed two-sided ideal `𝒟` of `C₀(GelfandSpace 𝒞, ℝ)` containing `C₀(X, ℝ)` via
`gelfandExtendIso` equals `idealOfSet ℝ O` for an open set `O ⊇ Set.range (gelfandEmbed 𝒞)`. -/
theorem exists_opens_of_isClosed_ideal {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))
    (hdense : IsUniformlyDense (ccInSubalgebra 𝒞))
    (𝒟 : TwoSidedIdeal C₀(GelfandSpace 𝒞, ℝ)) (h𝒟_cl : IsClosed (𝒟 : Set C₀(GelfandSpace 𝒞, ℝ)))
    (h𝒟_cont : ∀ f : C₀(X, ℝ), (gelfandExtendIso 𝒞 hdense).symm
      ⟨f.toBCF, toBCF_mem_closure_of_isUniformlyDense hdense f⟩ ∈ 𝒟) :
    ∃ O : Opens (GelfandSpace 𝒞), Set.range (gelfandEmbed 𝒞 hdense) ⊆ (O : Set (GelfandSpace 𝒞)) ∧
      𝒟 = idealOfSet ℝ (O : Set (GelfandSpace 𝒞)) := by
  refine ⟨ZeroAtInftyContinuousMap.opensOfIdeal 𝒟, ?_,
    (ZeroAtInftyContinuousMap.idealOfSet_setOfIdeal_of_isClosed 𝒟 h𝒟_cl).symm⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨f, hfx, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (X := X) (𝕜 := ℝ) x
  refine ZeroAtInftyContinuousMap.mem_opensOfIdeal.mpr ⟨_, h𝒟_cont f, ?_⟩
  rw [gelfandExtendIso_symm_apply]; change f x ≠ 0; simp [hfx]

section RestrictOpens
variable {F : Type*} [TopologicalSpace F] (Ω : Opens F)

/-- Restriction homomorphism `C₀(closure (Ω : Set F), ℝ) →ₙₐ[ℝ] (Ω →ᵇ ℝ)`. -/
def restrictToOpens : C₀(closure (Ω : Set F), ℝ) →ₙₐ[ℝ] (Ω →ᵇ ℝ) where
  toFun f := f.toBCF.compContinuous
    ⟨fun x ↦ ⟨x.1, subset_closure x.2⟩, continuous_subtype_val.subtype_mk _⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma restrictToOpens_def (f : C₀(closure (Ω : Set F), ℝ)) :
    restrictToOpens Ω f = f.toBCF.compContinuous
      ⟨fun x ↦ ⟨x.1, subset_closure x.2⟩, continuous_subtype_val.subtype_mk _⟩ := by rfl

@[simp, grind =] theorem restrictToOpens_apply (f : C₀(closure (Ω : Set F), ℝ)) (x : Ω) :
    restrictToOpens Ω f x = f ⟨x.1, subset_closure x.2⟩ := by rw [restrictToOpens_def]; rfl

private lemma denseRange_inclClosure :
    DenseRange (fun x : Ω ↦ (⟨x.1, subset_closure x.2⟩ : closure (Ω : Set F))) := by
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro y; rw [mem_closure_iff]
  intro U hU hyU; rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  obtain ⟨x, hxV, hxΩ⟩ := mem_closure_iff.mp y.2 V hV hyU
  exact ⟨⟨x, subset_closure hxΩ⟩, hxV, ⟨x, hxΩ⟩, rfl⟩

/-- `restrictToOpens Ω` is an isometry for the supremum norm. -/
theorem norm_restrictToOpens (f : C₀(closure (Ω : Set F), ℝ)) : ‖restrictToOpens Ω f‖ = ‖f‖ :=
  le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦
      ZeroAtInftyContinuousMap.norm_coe_le_norm f ⟨x.1, subset_closure x.2⟩)
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun y ↦ closure_minimal
      (by rintro _ ⟨x, rfl⟩; exact (restrictToOpens Ω f).norm_coe_le_norm x)
      (isClosed_le f.continuous.norm continuous_const)
      ((denseRange_inclClosure Ω).closure_range ▸ Set.mem_univ y))

end RestrictOpens

section IsometricAlgEquivHomeo
private lemma continuous_of_isometric_algEquiv {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (Φ : C₀(A, ℝ) ≃ₙₐ[ℝ] C₀(B, ℝ)) (hiso : ∀ g, ‖Φ g‖ = ‖g‖) :
    Continuous Φ := Metric.continuous_iff.mpr fun _ _ hε ↦
  ⟨_, hε, fun _ hg' ↦ by rwa [dist_eq_norm, ← map_sub, hiso, ← dist_eq_norm]⟩

private def pullClosedIdeal {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (ψ : C₀(B, ℝ) ≃ₙₐ[ℝ] C₀(A, ℝ)) (hiso : ∀ g, ‖ψ g‖ = ‖g‖)
    (I : {I : TwoSidedIdeal C₀(A, ℝ) // IsClosed (I : Set C₀(A, ℝ))}) :
    {J : TwoSidedIdeal C₀(B, ℝ) // IsClosed (J : Set C₀(B, ℝ))} :=
  ⟨TwoSidedIdeal.mk' (ψ ⁻¹' (I.1 : Set _)) (by simp [I.1.zero_mem])
    (fun ha hb ↦ by change ψ _ ∈ I.1; rw [map_add]; exact I.1.add_mem ha hb)
    (fun ha ↦ by change ψ _ ∈ I.1; rw [map_neg]; exact I.1.neg_mem ha)
    (fun hb ↦ by change ψ _ ∈ I.1; rw [map_mul]; exact I.1.mul_mem_left _ _ hb)
    (fun ha ↦ by change ψ _ ∈ I.1; rw [map_mul]; exact I.1.mul_mem_right _ _ ha),
    by rw [TwoSidedIdeal.coe_mk']; exact I.2.preimage (continuous_of_isometric_algEquiv ψ hiso)⟩

@[simp] private lemma mem_pullClosedIdeal {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (ψ : C₀(B, ℝ) ≃ₙₐ[ℝ] C₀(A, ℝ)) (hiso : ∀ g, ‖ψ g‖ = ‖g‖)
    (I : {I : TwoSidedIdeal C₀(A, ℝ) // IsClosed (I : Set C₀(A, ℝ))}) (x : C₀(B, ℝ)) :
    x ∈ (pullClosedIdeal ψ hiso I).1 ↔ ψ x ∈ I.1 := by
  rw [← SetLike.mem_coe, pullClosedIdeal, TwoSidedIdeal.coe_mk']; rfl

private lemma symm_isometric {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (Φ : C₀(A, ℝ) ≃ₙₐ[ℝ] C₀(B, ℝ)) (hiso : ∀ g, ‖Φ g‖ = ‖g‖) (h : C₀(B, ℝ)) :
    ‖Φ.symm h‖ = ‖h‖ := (hiso (Φ.symm h)).symm.trans (congrArg norm (Φ.apply_symm_apply h))

private lemma eq_of_zero_iff {W : Type*} [TopologicalSpace W] [LocallyCompactSpace W] [T2Space W]
    {y₁ y₂ : W} (h : ∀ g : C₀(W, ℝ), g y₁ = 0 ↔ g y₂ = 0) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨g, hg1, hg0⟩ :=
    ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero (X := W) (𝕜 := ℝ) hne
  exact one_ne_zero (hg1.symm.trans ((h g).mpr hg0))

section WithEquiv
variable {Y Z : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
  (Φ : C₀(Y, ℝ) ≃ₙₐ[ℝ] C₀(Z, ℝ)) (hiso : ∀ g, ‖Φ g‖ = ‖g‖)

private def mapClosedIdealOrderIso :
    {I : TwoSidedIdeal C₀(Y, ℝ) // IsClosed (I : Set C₀(Y, ℝ))} ≃o
      {J : TwoSidedIdeal C₀(Z, ℝ) // IsClosed (J : Set C₀(Z, ℝ))} where
  toFun := pullClosedIdeal Φ.symm (symm_isometric Φ hiso)
  invFun := pullClosedIdeal Φ hiso
  left_inv _ := Subtype.ext <| TwoSidedIdeal.ext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| TwoSidedIdeal.ext fun _ ↦ by simp
  map_rel_iff' {I₁ I₂} :=
    ⟨fun h g hg ↦ by
        simpa using h ((mem_pullClosedIdeal Φ.symm (symm_isometric Φ hiso) I₁ (Φ g)).mpr
          (by simpa using hg)),
     fun h z hz ↦ (mem_pullClosedIdeal Φ.symm (symm_isometric Φ hiso) I₂ z).mpr
       (h ((mem_pullClosedIdeal Φ.symm (symm_isometric Φ hiso) I₁ z).mp hz))⟩

private def mapPointOfIsometricAlgEquiv (y : Y) : Z :=
  (ZeroAtInftyContinuousMap.isCoatom_closedIdeal_iff.mp
    (((mapClosedIdealOrderIso Φ hiso).isCoatom_iff
      ⟨idealOfSet ℝ ({y}ᶜ : Set Y), ZeroAtInftyContinuousMap.isClosed_idealOfSet ℝ _⟩).mpr
      (ZeroAtInftyContinuousMap.isCoatom_closedIdeal_iff.mpr ⟨y, rfl⟩))).choose

private lemma mapPointOfIsometricAlgEquiv_zero_iff (y : Y) (g : C₀(Y, ℝ)) :
    g y = 0 ↔ Φ g (mapPointOfIsometricAlgEquiv Φ hiso y) = 0 := by
  let Iy : {I : TwoSidedIdeal C₀(Y, ℝ) // IsClosed (I : Set C₀(Y, ℝ))} :=
    ⟨idealOfSet ℝ ({y}ᶜ : Set Y), ZeroAtInftyContinuousMap.isClosed_idealOfSet ℝ _⟩
  have hspec : ((mapClosedIdealOrderIso Φ hiso) Iy).1 =
      idealOfSet ℝ ({mapPointOfIsometricAlgEquiv Φ hiso y}ᶜ : Set Z) :=
    (ZeroAtInftyContinuousMap.isCoatom_closedIdeal_iff.mp (((mapClosedIdealOrderIso Φ hiso)
      |>.isCoatom_iff Iy).mpr (ZeroAtInftyContinuousMap.isCoatom_closedIdeal_iff.mpr ⟨y, rfl⟩)))
      |>.choose_spec
  rw [← ZeroAtInftyContinuousMap.mem_idealOfSet_compl_singleton y g,
    ← ZeroAtInftyContinuousMap.mem_idealOfSet_compl_singleton _ (Φ g), ← hspec]
  have hmem := mem_pullClosedIdeal Φ.symm (symm_isometric Φ hiso) Iy (Φ g)
  rw [Φ.symm_apply_apply] at hmem
  rw [show (mapClosedIdealOrderIso Φ hiso) Iy =
    pullClosedIdeal Φ.symm (symm_isometric Φ hiso) Iy from rfl]
  exact hmem.symm

private lemma continuous_mapPointOfIsometricAlgEquiv :
    Continuous (mapPointOfIsometricAlgEquiv Φ hiso) := by
  rw [continuous_iff_continuousAt]; intro y U hU; obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp hU
  obtain ⟨h, hhy, hh0, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hV hyV
  have hgy : (Φ.symm h) y ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 := (mapPointOfIsometricAlgEquiv_zero_iff Φ hiso y (Φ.symm h)).mp h0
    rwa [Φ.apply_symm_apply, hhy] at h1
  refine mem_nhds_iff.mpr ⟨{y' | (Φ.symm h) y' ≠ 0}, fun y' hy' ↦ hVU ?_,
    isOpen_compl_singleton.preimage (Φ.symm h).continuous, hgy⟩
  by_contra hn; exact hy' ((mapPointOfIsometricAlgEquiv_zero_iff Φ hiso y' (Φ.symm h)).mpr
    (by rw [Φ.apply_symm_apply]; exact hh0 _ hn))

private def homeoOfIsometricAlgEquiv : Y ≃ₜ Z where
  toFun := mapPointOfIsometricAlgEquiv Φ hiso
  invFun := mapPointOfIsometricAlgEquiv Φ.symm (symm_isometric Φ hiso)
  left_inv y := eq_of_zero_iff fun g ↦ ((mapPointOfIsometricAlgEquiv_zero_iff Φ hiso y g).trans
    ((mapPointOfIsometricAlgEquiv_zero_iff Φ.symm (symm_isometric Φ hiso) _ (Φ g)).trans
      (by rw [Φ.symm_apply_apply]))).symm
  right_inv z := eq_of_zero_iff fun h ↦ ((mapPointOfIsometricAlgEquiv_zero_iff Φ.symm
    (symm_isometric Φ hiso) z h).trans ((mapPointOfIsometricAlgEquiv_zero_iff Φ hiso _
      (Φ.symm h)).trans (by rw [Φ.apply_symm_apply]))).symm
  continuous_toFun := continuous_mapPointOfIsometricAlgEquiv Φ hiso
  continuous_invFun := continuous_mapPointOfIsometricAlgEquiv Φ.symm (symm_isometric Φ hiso)

end WithEquiv
end IsometricAlgEquivHomeo

private def restrictAlgEquiv {F : Type*} [TopologicalSpace F] (Ω : Opens F)
    (𝒞 : NonUnitalSubalgebra ℝ (Ω →ᵇ ℝ))
    (hclosure : (𝒞.topologicalClosure : Set (Ω →ᵇ ℝ)) = Set.range (restrictToOpens Ω)) :
    C₀(closure (Ω : Set F), ℝ) ≃ₙₐ[ℝ] 𝒞.topologicalClosure :=
  have hinj : Function.Injective (restrictToOpens Ω) := fun f g hfg ↦ sub_eq_zero.mp <|
    norm_eq_zero.mp ((norm_restrictToOpens Ω (f - g)).symm.trans (by simp [hfg]))
  have hmem : ∀ f, restrictToOpens Ω f ∈ 𝒞.topologicalClosure := fun f ↦
    SetLike.mem_coe.mp (hclosure.symm ▸ Set.mem_range_self f)
  have hrg : ∀ u : 𝒞.topologicalClosure, (u : Ω →ᵇ ℝ) ∈ Set.range (restrictToOpens Ω) := fun u ↦
    hclosure ▸ SetLike.mem_coe.mpr u.2
  { toFun := fun f ↦ ⟨restrictToOpens Ω f, hmem f⟩, invFun := fun u ↦ (hrg u).choose
    left_inv := fun f ↦ hinj (hrg ⟨restrictToOpens Ω f, hmem f⟩).choose_spec
    right_inv := fun u ↦ Subtype.ext (hrg u).choose_spec
    map_mul' := fun f g ↦ Subtype.ext (map_mul (restrictToOpens Ω) f g)
    map_add' := fun f g ↦ Subtype.ext (map_add (restrictToOpens Ω) f g)
    map_smul' := fun r f ↦ Subtype.ext (map_smul (restrictToOpens Ω) r f) }

section ClosureHomeo
variable {F : Type*} [TopologicalSpace F] [LocallyCompactSpace F] [T2Space F]
  (Ω : Opens F) (𝒞 : NonUnitalSubalgebra ℝ (Ω →ᵇ ℝ))
  (hdense : IsUniformlyDense (ccInSubalgebra 𝒞))
  (hclosure : (𝒞.topologicalClosure : Set (Ω →ᵇ ℝ)) = Set.range (restrictToOpens Ω))

private def closureAlgEquiv : C₀(GelfandSpace 𝒞, ℝ) ≃ₙₐ[ℝ] C₀(closure (Ω : Set F), ℝ) :=
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  (gelfandExtendIso 𝒞 hdense).trans (restrictAlgEquiv Ω 𝒞 hclosure).symm

private lemma restrict_closureAlgEquiv (g : C₀(GelfandSpace 𝒞, ℝ)) :
    restrictToOpens Ω (closureAlgEquiv Ω 𝒞 hdense hclosure g) =
      ((@gelfandExtendIso Ω _ Ω.isOpen.locallyCompactSpace _ 𝒞 hdense g :
        𝒞.topologicalClosure) : Ω →ᵇ ℝ) := congrArg (fun u : 𝒞.topologicalClosure ↦ (u : Ω →ᵇ ℝ))
  ((restrictAlgEquiv Ω 𝒞 hclosure).apply_symm_apply
    (@gelfandExtendIso Ω _ Ω.isOpen.locallyCompactSpace _ 𝒞 hdense g))

private lemma norm_closureAlgEquiv (g : C₀(GelfandSpace 𝒞, ℝ)) :
    ‖closureAlgEquiv Ω 𝒞 hdense hclosure g‖ = ‖g‖ := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  rw [← norm_restrictToOpens Ω _, restrict_closureAlgEquiv, norm_gelfandExtendIso]

/-- When `Ω : Opens F` in locally compact Hausdorff `F` and
`𝒞.topologicalClosure = Set.range (restrictToOpens Ω)`, `GelfandSpace 𝒞 ≃ₜ closure Ω`. -/
def gelfandHomeoClosure : GelfandSpace 𝒞 ≃ₜ closure (Ω : Set F) :=
  have : LocallyCompactSpace (closure (Ω : Set F)) := isClosed_closure.locallyCompactSpace
  homeoOfIsometricAlgEquiv (closureAlgEquiv Ω 𝒞 hdense hclosure)
    (norm_closureAlgEquiv Ω 𝒞 hdense hclosure)

/-- `gelfandHomeoClosure` sends `gelfandEmbed x` to `⟨x.1, subset_closure x.2⟩`. -/
theorem gelfandHomeoClosure_gelfandEmbed (x : Ω) :
    gelfandHomeoClosure Ω 𝒞 hdense hclosure (@gelfandEmbed Ω _ Ω.isOpen.locallyCompactSpace _ 𝒞
      hdense x) = ⟨x.1, subset_closure x.2⟩ := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have : LocallyCompactSpace (closure (Ω : Set F)) := isClosed_closure.locallyCompactSpace
  let Φ := closureAlgEquiv Ω 𝒞 hdense hclosure
  refine eq_of_zero_iff (W := closure (Ω : Set F)) fun h ↦ ?_
  have hg : Φ.symm h (gelfandEmbed 𝒞 hdense x) = h ⟨x.1, subset_closure x.2⟩ := by
    rw [← gelfandExtendIso_apply 𝒞 hdense (Φ.symm h) x,
      ← restrict_closureAlgEquiv Ω 𝒞 hdense hclosure, restrictToOpens_apply, Φ.apply_symm_apply]
  have hh0 := (mapPointOfIsometricAlgEquiv_zero_iff Φ (norm_closureAlgEquiv Ω 𝒞 hdense hclosure)
    (gelfandEmbed 𝒞 hdense x) (Φ.symm h)).symm
  rwa [Φ.apply_symm_apply, hg] at hh0

/-- `gelfandHomeoClosure` maps `gelfandBoundary` onto `frontier (Ω : Set F)`. -/
theorem image_subtype_gelfandHomeoClosure_gelfandBoundary :
    Subtype.val '' (gelfandHomeoClosure Ω 𝒞 hdense hclosure ''
        @gelfandBoundary Ω _ Ω.isOpen.locallyCompactSpace _ 𝒞 hdense) = frontier (Ω : Set F) := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let H := gelfandHomeoClosure Ω 𝒞 hdense hclosure
  have himg : H '' Set.range (gelfandEmbed 𝒞 hdense) =
      {y : closure (Ω : Set F) | y.1 ∈ (Ω : Set F)} := by
    ext y; refine ⟨?_, fun hy ↦ ⟨gelfandEmbed 𝒞 hdense ⟨y.1, hy⟩, Set.mem_range_self _,
      gelfandHomeoClosure_gelfandEmbed Ω 𝒞 hdense hclosure ⟨y.1, hy⟩⟩⟩
    rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [gelfandHomeoClosure_gelfandEmbed Ω 𝒞 hdense hclosure x]; exact x.2
  rw [gelfandBoundary_def, Set.image_compl_eq H.bijective, himg, Ω.isOpen.frontier_eq]
  ext p; exact ⟨fun ⟨y, hy, hyp⟩ ↦ hyp ▸ ⟨y.2, hy⟩, fun ⟨hpcl, hpΩ⟩ ↦ ⟨⟨p, hpcl⟩, hpΩ, rfl⟩⟩

end ClosureHomeo
end DirichletForm
end Analysis
