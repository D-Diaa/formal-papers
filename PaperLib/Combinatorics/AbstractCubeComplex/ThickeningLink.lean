module

public import PaperLib.Combinatorics.AbstractCubeComplex.ThickeningLinkCore

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

/-!
# Outer Link Homotopy Equivalence in Alpha-Thickenings

This module completes `\label{thm:acc-three-props}` on top of `ThickeningLinkCore`, proving
`|ZHat.barycentricSubdivision| ≃ₕ |X.cubeLink □_σ|` and composing the stages to obtain
`thickeningLinkOuterRealizationHomotopyEquivCubeLink` (`|lk''(σ, Th_α(X))| ≃ₕ |X.cubeLink □_σ|`)
together with the cohomological-dimension corollaries for outer and active links.

## Main declarations

- `AbstractCubeComplex.thickeningLinkOuterRealizationHomotopyEquivCubeLink`,
  `AbstractCubeComplex.hasCohomDimLE_thickeningLinkOuter_iff`,
  `AbstractCubeComplex.linkActiveThickeningRealizationHomotopyEquivCubeLink`,
  `AbstractCubeComplex.hasCohomDimLE_linkActive_thickening_of_isEmpty`.
-/

public section

noncomputable section

open Finset Set ContinuousMap Topology
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PaperLib (SquareComplex)

universe u

namespace AbstractCubeComplex

section OuterLinkHomotopy

variable {V Y : Type*}

/-! #### Stage 3c: `|ZHat.barycentricSubdivision| ≃ₕ |X.cubeLink □_σ|` -/

private def minSuperCube [DecidableEq V] (X : AbstractCubeComplex V) {cσ : Finset V} (hcσ : cσ ∈ X)
    (η : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }) : { c : Finset V // c ∈ X } :=
  X.minCube ((X.nonempty_of_mem hcσ).mono Finset.subset_union_left)
    (let ⟨ρ, hρ, hcσρ, hηρ⟩ := (mem_outerCubeComplex_iff.mp η.2).2.2
     ⟨ρ, hρ, Finset.union_subset hcσρ.subset (Finset.image_subset_iff.mpr hηρ)⟩)

private lemma cσ_ssubset_minSuperCube [DecidableEq V] (X : AbstractCubeComplex V)
    {cσ : Finset V} (hcσ : cσ ∈ X)
    (η : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }) :
    cσ ⊂ (minSuperCube X hcσ η).1 := by
  dsimp only [minSuperCube]
  refine ⟨Finset.subset_union_left.trans (X.subset_minCube _ _), fun hsub ↦ ?_⟩
  obtain ⟨v, hv⟩ := (mem_outerCubeComplex_iff.mp η.2).1
  exact v.2.1 (hsub (X.subset_minCube _ _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hv))))

private lemma minSuperCube_subset_iff [DecidableEq V] (X : AbstractCubeComplex V)
    {cσ : Finset V} (hcσ : cσ ∈ X)
    (η : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ })
    {ρ : Finset V} (hρ : ρ ∈ X) (hcσρ : cσ ⊆ ρ) :
    (minSuperCube X hcσ η).1 ⊆ ρ ↔ ∀ v ∈ η.1, v.1 ∈ ρ := by
  dsimp only [minSuperCube]
  rw [minCube_subset_iff _ _ hρ, Finset.union_subset_iff, Finset.image_subset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcσρ, h⟩⟩

private lemma minSuperCube_mono [DecidableEq V] (X : AbstractCubeComplex V)
    {cσ : Finset V} (hcσ : cσ ∈ X)
    {η₁ η₂ : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }} (hle : η₁ ≤ η₂) :
    (minSuperCube X hcσ η₁).1 ⊆ (minSuperCube X hcσ η₂).1 := by
  rw [minSuperCube_subset_iff X hcσ η₁ (minSuperCube X hcσ η₂).2
    (cσ_ssubset_minSuperCube X hcσ η₂).subset]
  intro v hv
  dsimp only [minSuperCube]
  exact X.subset_minCube _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hle hv)))

private lemma exists_codimOne_cube_subset (X : AbstractCubeComplex V) {cσ ρ : Finset V}
    (hcσ : cσ ∈ X) (hρ : ρ ∈ X) (hssub : cσ ⊂ ρ) :
    ∃ τ : { τ : { s : Finset V // s ∈ X } // cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 },
      τ.1.1 ⊆ ρ := by
  classical
  obtain ⟨e, he⟩ := exists_coordEquiv hρ
  obtain ⟨fσ, hfσ⟩ := (he cσ hssub.subset).mp hcσ
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (X.cubeDim ρ), fσ i₀ ≠ none := by
    by_contra hall; push Not at hall
    exact hssub.not_subset fun x hx ↦ by
      change x ∈ (cσ : Set V); rw [hfσ]; exact ⟨hx, fun i b hb ↦ by simp [hall i] at hb⟩
  let fτ : Fin (X.cubeDim ρ) → Option Bool := fun j ↦ if j = i₀ then none else fσ j
  obtain ⟨τ, hτρ, hτX, hτmem⟩ := subcube_mem_of_subset he fτ
  have hcστ : cσ ⊆ τ := fun x hx ↦ (hτmem x).mpr ⟨hssub.subset hx, fun j b hb ↦ by
    have hx' : x ∈ (cσ : Set V) := hx; rw [hfσ] at hx'
    by_cases hj : j = i₀
    · simp [fτ, hj] at hb
    · simp only [fτ, ite_eq_right hj] at hb; exact hx'.choose_spec j b hb⟩
  obtain ⟨b₀, hb₀⟩ := Option.ne_none_iff_exists'.mp hi₀
  let ⟨_, hv⟩ := X.nonempty_of_mem hcσ
  let y := SquareComplex.flipBit (e ⟨_, hssub.subset hv⟩) i₀
  have hyτ : (e.symm y).1 ∈ τ := (hτmem _).mpr ⟨(e.symm y).2, fun j b hb ↦ by
    by_cases hj : j = i₀
    · simp [fτ, hj] at hb
    · simp only [fτ, ite_eq_right hj] at hb
      dsimp only [y]
      rw [e.apply_symm_apply, SquareComplex.flipBit_apply_ne _ hj]
      have hv' : _ ∈ (cσ : Set V) := hv; rw [hfσ] at hv'
      exact hv'.choose_spec j b hb⟩
  have hy_not : (e.symm y).1 ∉ cσ := fun hyc ↦ by
    have hyc' : _ ∈ (cσ : Set V) := hyc; rw [hfσ] at hyc'
    have hv' : _ ∈ (cσ : Set V) := hv; rw [hfσ] at hv'
    have h1 := hyc'.choose_spec i₀ b₀ hb₀
    have h2 := hv'.choose_spec i₀ b₀ hb₀
    have h3 : e ⟨(e.symm y).1, (e.symm y).2⟩ i₀ = !(e ⟨_, hssub.subset hv⟩ i₀) := by
      dsimp only [y]; rw [e.apply_symm_apply, SquareComplex.flipBit_self]
    rw [h3, h2] at h1; cases b₀ <;> simp at h1
  have hdim_eq : X.cubeDim τ = X.cubeDim cσ + 1 := by
    rw [cubeDim_subcube_eq_count_none hτX hτρ (Set.ext hτmem),
      cubeDim_subcube_eq_count_none hcσ hssub.subset hfσ]
    have hsp : (Finset.univ.filter fun j ↦ fτ j = none) =
        insert i₀ (Finset.univ.filter fun j ↦ fσ j = none) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, fτ]
      by_cases hj : j = i₀ <;> simp [hj, hi₀]
    rw [hsp, Finset.card_insert_of_notMem (by simp [hi₀])]
  exact ⟨⟨⟨τ, hτX⟩, ⟨hcστ, fun hsub ↦ hy_not (hsub hyτ)⟩, hdim_eq⟩, hτρ⟩

private def linkFiber (X : AbstractCubeComplex V) [Finite V] (cσ : Finset V) (ρ : Finset V) :
    Finset { τ : { s : Finset V // s ∈ X } // cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 } := by
  classical
  let _ : Fintype { τ : { s : Finset V // s ∈ X } //
      cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 } := Fintype.ofFinite _
  exact Finset.univ.filter fun τ ↦ τ.1.1 ⊆ ρ

private def zHatBarycenter [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X)
    (η : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }) :
    { τ : { s : Finset V // s ∈ X } // cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 } →₀ ℝ :=
  let s := linkFiber X cσ (minSuperCube X hcσ η).1
  (1 / (s.card : ℝ)) • ∑ τ ∈ s, Finsupp.single τ (1 : ℝ)

private lemma linkFiber_nonempty (X : AbstractCubeComplex V) [Finite V] {cσ ρ : Finset V}
    (hcσ : cσ ∈ X) (hρ : ρ ∈ X) (hssub : cσ ⊂ ρ) :
    (linkFiber X cσ ρ).Nonempty := by
  classical
  obtain ⟨τ, hτρ⟩ := exists_codimOne_cube_subset X hcσ hρ hssub
  refine ⟨τ, ?_⟩
  simp only [linkFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hτρ

private lemma zHatBarycenter_mem_convexHull [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X)
    {η : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }}
    {ρ : Finset V} (hsub : (minSuperCube X hcσ η).1 ⊆ ρ) :
    zHatBarycenter X hcσ η ∈
      convexHull ℝ ((fun τ ↦ Finsupp.single τ (1 : ℝ)) '' (linkFiber X cσ ρ : Set _)) := by
  classical
  have hne := linkFiber_nonempty X hcσ (minSuperCube X hcσ η).2 (cσ_ssubset_minSuperCube X hcσ η)
  have hcpos : (0 : ℝ) < ((linkFiber X cσ (minSuperCube X hcσ η).1).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [zHatBarycenter, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) (by simp [ne_of_gt hcpos])
    fun τ hτ ↦ subset_convexHull _ _ ⟨τ, ?_, rfl⟩
  simp only [linkFiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
  exact hτ.trans hsub

private lemma zHatBarycenter_apply_eq_zero [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X)
    {η : { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }}
    {τ : { τ : { s : Finset V // s ∈ X } // cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 }}
    (hτ : ¬ τ.1.1 ⊆ (minSuperCube X hcσ η).1) :
    zHatBarycenter X hcσ η τ = 0 := by
  classical
  simp only [zHatBarycenter, Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul]
  have : ∀ x ∈ linkFiber X cσ (minSuperCube X hcσ η).1, Finsupp.single x (1 : ℝ) τ = 0 :=
    fun x hx ↦ Finsupp.single_apply_eq_zero.mpr fun h ↦ by
      simp only [linkFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact absurd (h ▸ hx) hτ
  rw [Finset.sum_eq_zero fun x hx ↦ this x hx, mul_zero]

private lemma exists_max_zHat_chain [DecidableEq V] {X : AbstractCubeComplex V} {cσ : Finset V}
    {C : Finset { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ }}
    (hC : C ∈ (X.outerCubeComplex cσ).barycentricSubdivision) :
    ∃ η_max ∈ C, ∀ η ∈ C, η.1 ⊆ η_max.1 := by
  classical
  obtain ⟨hCne, hCchain⟩ := mem_orderComplex_iff.mp hC
  obtain ⟨η_max, hη_max, hmax⟩ := Finset.exists_max_image C (fun η ↦ η.1.card) hCne
  refine ⟨η_max, hη_max, fun η hη ↦ ?_⟩
  by_cases heq : η = η_max
  · subst heq; exact Finset.Subset.rfl
  · rcases hCchain hη hη_max heq with hle | hge
    · exact hle
    · exact (Finset.eq_of_subset_of_card_le hge (hmax η hη)).symm.le

private lemma zHatSdSum_mem_realization [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X)
    (x : (X.outerCubeComplex cσ).barycentricSubdivision.Realization) :
    x.1.sum (fun η r ↦ r • zHatBarycenter X hcσ η) ∈
      (standardGeometricComplex (X.cubeLink ⟨cσ, hcσ⟩)).space := by
  classical
  obtain ⟨η_max, _, hmax⟩ := exists_max_zHat_chain (support_mem _ x)
  have hface : linkFiber X cσ (minSuperCube X hcσ η_max).1 ∈ X.cubeLink ⟨cσ, hcσ⟩ :=
    ⟨linkFiber_nonempty X hcσ (minSuperCube X hcσ η_max).2
      (cσ_ssubset_minSuperCube X hcσ η_max),
      (minSuperCube X hcσ η_max).1, (minSuperCube X hcσ η_max).2, fun τ hτ ↦ by
        simp only [linkFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ; exact hτ⟩
  refine mem_realization_iff.mpr ⟨_, hface, ?_⟩
  simpa only [Finset.coe_image, Finsupp.sum] using (convex_convexHull ℝ _).sum_mem
    (fun η _ ↦ Realization.nonneg _ x η) (Realization.sum_eq_one _ x)
    fun η hη ↦ zHatBarycenter_mem_convexHull X hcσ (minSuperCube_mono X hcσ (hmax η hη))

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def zHatSdToCubeLinkMap [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X) :
    C((X.outerCubeComplex cσ).barycentricSubdivision.Realization,
      (X.cubeLink ⟨cσ, hcσ⟩).Realization) where
  toFun x := ⟨x.1.sum (fun η r ↦ r • zHatBarycenter X hcσ η),
    zHatSdSum_mem_realization X hcσ x⟩
  continuous_toFun := by
    classical
    rw [continuous_iff_faceInclusion]
    intro C
    obtain ⟨η_max, _, hmax⟩ := exists_max_zHat_chain C.2
    let F_max := linkFiber X cσ (minSuperCube X hcσ η_max).1
    have hface : F_max ∈ X.cubeLink ⟨cσ, hcσ⟩ :=
      ⟨linkFiber_nonempty X hcσ (minSuperCube X hcσ η_max).2
        (cσ_ssubset_minSuperCube X hcσ η_max),
        (minSuperCube X hcσ η_max).1, (minSuperCube X hcσ η_max).2, fun τ hτ ↦ by
          simp only [F_max, linkFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          exact hτ⟩
    let g : StandardSimplex C.1 → StandardSimplex F_max := fun x ↦
      ⟨x.1.sum (fun η r ↦ r • zHatBarycenter X hcσ η), by
        simpa only [Finset.coe_image, Finsupp.sum] using
          (convex_convexHull ℝ _).sum_mem (fun η _ ↦ StandardSimplex.nonneg x η)
            (StandardSimplex.sum_eq_one x) fun η hη ↦ zHatBarycenter_mem_convexHull X hcσ
              (minSuperCube_mono X hcσ (hmax η (StandardSimplex.support_subset x hη)))⟩
    have hg : Continuous g := by
      rw [continuous_induced_rng]
      refine continuous_pi fun τ ↦ ?_
      have heq : (fun x : StandardSimplex C.1 ↦ (g x).1 τ) =
          fun x ↦ ∑ η ∈ C.1, x.1 η * zHatBarycenter X hcσ η τ := by
        ext x; dsimp only [g]
        rw [Finsupp.sum, Finset.sum_apply',
          Finset.sum_subset (StandardSimplex.support_subset x)
            (fun η _ hη ↦ by simp [Finsupp.notMem_support_iff.mp hη])]
        exact Finset.sum_congr rfl fun η _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul]
      change Continuous (fun x : StandardSimplex C.1 ↦ (g x).1 τ)
      rw [heq]
      exact continuous_finset_sum_real C.1 fun η _ ↦
        ((continuous_apply η).comp (continuous_induced_dom
          (f := fun y : StandardSimplex C.1 ↦ (y.1 : _ → ℝ)))).mul continuous_const
    exact ((continuous_faceInclusion (X.cubeLink ⟨cσ, hcσ⟩) ⟨F_max, hface⟩).comp hg).congr
      fun x ↦ Subtype.ext <| by
        change ((X.cubeLink ⟨cσ, hcσ⟩).faceInclusion ⟨F_max, hface⟩ (g x)).1 =
          ((X.outerCubeComplex cσ).barycentricSubdivision.faceInclusion C x).1.sum
            fun η r ↦ r • zHatBarycenter X hcσ η
        rw [faceInclusion_val, faceInclusion_val]

private def zHatSdToCubeLinkPre [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X) :
    C((X.outerCubeComplex cσ).barycentricSubdivision.toPreAbstractSimplicialComplex.Realization,
      (X.cubeLink ⟨cσ, hcσ⟩).toPreAbstractSimplicialComplex.Realization) :=
  let eB := (X.outerCubeComplex cσ).barycentricSubdivision
    |>.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
  let eL := (X.cubeLink ⟨cσ, hcσ⟩).toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
  let hFrom : C((X.cubeLink ⟨cσ, hcσ⟩).Realization,
      (X.cubeLink ⟨cσ, hcσ⟩).toPreAbstractSimplicialComplex.Realization) :=
    ⟨fun x ↦ eL.symm ⟨x, support_mem _ x⟩, eL.symm.continuous.comp (continuous_id.subtype_mk _)⟩
  let hUniv : C((X.outerCubeComplex cσ).barycentricSubdivision
      |>.toPreAbstractSimplicialComplex.Realization,
      (X.outerCubeComplex cσ).barycentricSubdivision.Realization) :=
    ⟨fun x ↦ (eB x).1, continuous_subtype_val.comp eB.continuous⟩
  hFrom.comp ((zHatSdToCubeLinkMap X hcσ).comp hUniv)

private lemma zHatSdToCubeLinkPre_val [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X)
    (x : (X.outerCubeComplex cσ).barycentricSubdivision.toPreAbstractSimplicialComplex
      |>.Realization) :
    (zHatSdToCubeLinkPre X hcσ x).1.1 = x.1.1.sum fun η r ↦ r • zHatBarycenter X hcσ η := by
  dsimp [zHatSdToCubeLinkPre]
  let eB := (X.outerCubeComplex cσ).barycentricSubdivision
    |>.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
  ext τ
  refine (congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val _ le_rfl
    ⟨zHatSdToCubeLinkMap X hcσ (eB x).1, support_mem _ _⟩) τ).trans ?_
  change ((eB x).1.1.sum fun η r ↦ r • zHatBarycenter X hcσ η) τ = _
  have heq : (eB x).1.1 = x.1.1 :=
    Finsupp.ext fun η ↦
      congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_val _ le_rfl x) η
  exact congrArg (fun f : _ →₀ ℝ ↦ (f.sum fun η r ↦ r • zHatBarycenter X hcσ η) τ) heq

private lemma support_zHatSdSum_subset [DecidableEq V] (X : AbstractCubeComplex V) [Finite V]
    {cσ : Finset V} (hcσ : cσ ∈ X)
    (x : (X.outerCubeComplex cσ).barycentricSubdivision.toPreAbstractSimplicialComplex
      |>.Realization) :
    ∃ η_max ∈ x.1.1.support,
      (x.1.1.sum fun η r ↦ r • zHatBarycenter X hcσ η).support ⊆
        linkFiber X cσ (minSuperCube X hcσ η_max).1 ∧
      (x.1.1.sum fun η r ↦ r • zHatBarycenter X hcσ η).support.Nonempty := by
  classical
  obtain ⟨η_max, hη_max, hmax⟩ := exists_max_zHat_chain x.2
  refine ⟨η_max, hη_max, fun τ hτ ↦ ?_, ?_⟩
  · simp only [linkFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    rw [Finsupp.mem_support_iff, Finsupp.sum_apply] at hτ; apply hτ
    rw [Finsupp.sum, Finset.sum_eq_zero]
    intro η hη
    simp [zHatBarycenter_apply_eq_zero X hcσ fun hsub ↦
      hnot (hsub.trans (minSuperCube_mono X hcσ (hmax η hη)))]
  · rw [Finset.nonempty_iff_ne_empty]; intro h0
    let eB := (X.outerCubeComplex cσ).barycentricSubdivision
      |>.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
    have heq : (eB x).1.1 = x.1.1 :=
      Finsupp.ext fun η ↦
        congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_val _ le_rfl x) η
    have hsum : (x.1.1.sum fun η r ↦ r • zHatBarycenter X hcσ η).sum (fun _ r ↦ r) = 1 := by
      rw [← heq]
      exact Realization.sum_eq_one (X.cubeLink ⟨cσ, hcσ⟩)
        ⟨_, zHatSdSum_mem_realization X hcσ (eB x).1⟩
    rw [Finsupp.sum, h0, Finset.sum_empty] at hsum; exact one_ne_zero hsum.symm

private def sdZSub [DecidableEq V] (X : AbstractCubeComplex V) {cσ : Finset V} (hcσ : cσ ∈ X)
    (S : Set (Finset V)) :
    PreAbstractSimplicialComplex { s : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } //
      s ∈ X.outerCubeComplex cσ } where
  faces := { C | C ∈ (X.outerCubeComplex cσ).barycentricSubdivision ∧
    ∀ η ∈ C, (minSuperCube X hcσ η).1 ∈ S }
  isRelLowerSet_faces := fun _ ⟨hC, hS⟩ ↦
    ⟨((X.outerCubeComplex cσ).barycentricSubdivision.isRelLowerSet_faces hC).1,
      fun _ hsub hne ↦ ⟨((X.outerCubeComplex cσ).barycentricSubdivision.isRelLowerSet_faces hC).2
        hsub hne, fun η hη ↦ hS η (hsub hη)⟩⟩

private lemma sdZSub_le [DecidableEq V] (X : AbstractCubeComplex V) {cσ : Finset V} (hcσ : cσ ∈ X)
    (S : Set (Finset V)) :
    sdZSub X hcσ S ≤
      (X.outerCubeComplex cσ).barycentricSubdivision.toPreAbstractSimplicialComplex :=
  fun _ hC ↦ hC.1

private def lkCubeSub (X : AbstractCubeComplex V) (cσ : Finset V) (S : Set (Finset V)) :
    PreAbstractSimplicialComplex
      { τ : { s : Finset V // s ∈ X } // cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 } where
  faces := { T | T.Nonempty ∧ ∃ ρ ∈ S, ρ ∈ X ∧ cσ ⊂ ρ ∧ ∀ τ ∈ T, τ.1.1 ⊆ ρ }
  isRelLowerSet_faces := fun _ ⟨hne, ρ, hρS, hρX, hcσρ, hsub⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', ρ, hρS, hρX, hcσρ, fun τ hτ ↦ hsub τ (hle hτ)⟩⟩

private def lkCubeTop (X : AbstractCubeComplex V) (cσ : Finset V) (ρ : Finset V) :
    PreAbstractSimplicialComplex
      { τ : { s : Finset V // s ∈ X } // cσ ⊂ τ.1 ∧ X.cubeDim τ.1 = X.cubeDim cσ + 1 } where
  faces := { T | T.Nonempty ∧ ∀ τ ∈ T, τ.1.1 ⊆ ρ }
  isRelLowerSet_faces := fun _ ⟨hne, hsub⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', fun τ hτ ↦ hsub τ (hle hτ)⟩⟩

private lemma sdZSub_insert_eq [DecidableEq V] (X : AbstractCubeComplex V) {cσ : Finset V}
    (hcσ : cσ ∈ X) (S : Set (Finset V)) (ρ : Finset V) (hρS : ρ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ η ∈ X, cσ ⊂ η → η ⊆ τ → η ∈ S)
    (hsub_bd : ∀ η ∈ X, cσ ⊂ η → η ⊂ ρ → η ∈ S) :
    sdZSub X hcσ (insert ρ S) =
      sdZSub X hcσ S ⊔ sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ } := by
  classical
  ext C
  change (C ∈ (X.outerCubeComplex cσ).barycentricSubdivision ∧
      ∀ η ∈ C, (minSuperCube X hcσ η).1 = ρ ∨ (minSuperCube X hcσ η).1 ∈ S) ↔
    (C ∈ (X.outerCubeComplex cσ).barycentricSubdivision ∧
      ∀ η ∈ C, (minSuperCube X hcσ η).1 ∈ S) ∨
      (C ∈ (X.outerCubeComplex cσ).barycentricSubdivision ∧
        ∀ η ∈ C, (minSuperCube X hcσ η).1 ∈ X ∧ cσ ⊂ (minSuperCube X hcσ η).1 ∧
          (minSuperCube X hcσ η).1 ⊆ ρ)
  constructor
  · rintro ⟨hC, hCmem⟩
    by_cases hρC : ∃ τ ∈ C, (minSuperCube X hcσ τ).1 = ρ
    · right; obtain ⟨τ, hτC, hτρ⟩ := hρC
      refine ⟨hC, fun η hη ↦ ⟨(minSuperCube X hcσ η).2, cσ_ssubset_minSuperCube X hcσ η, ?_⟩⟩
      by_cases heq : η = τ
      · subst heq; exact hτρ.subset
      · rcases (mem_orderComplex_iff.mp hC).2 hη hτC heq with hle | hge
        · exact hτρ ▸ minSuperCube_mono X hcσ hle
        · rcases hCmem η hη with heq' | hηS
          · exact heq'.subset
          · exact absurd (hτρ ▸ hdown _ hηS _ (minSuperCube X hcσ τ).2
              (cσ_ssubset_minSuperCube X hcσ τ) (minSuperCube_mono X hcσ hge)) hρS
    · left; exact ⟨hC, fun η hη ↦ (hCmem η hη).resolve_left fun heq ↦ hρC ⟨η, hη, heq⟩⟩
  · rintro (⟨hC, hCmem⟩ | ⟨hC, hCmem⟩)
    · exact ⟨hC, fun η hη ↦ Or.inr (hCmem η hη)⟩
    · refine ⟨hC, fun η hη ↦ ?_⟩
      rcases (hCmem η hη).2.2.eq_or_ssubset with heq | hlt
      · exact Or.inl heq
      · exact Or.inr (hsub_bd _ (hCmem η hη).1 (hCmem η hη).2.1 hlt)

private lemma sdZSub_inf_eq [DecidableEq V] (X : AbstractCubeComplex V) {cσ : Finset V}
    (hcσ : cσ ∈ X) (S : Set (Finset V)) (ρ : Finset V) (hρS : ρ ∉ S)
    (hsub_bd : ∀ η ∈ X, cσ ⊂ η → η ⊂ ρ → η ∈ S) :
    sdZSub X hcσ S ⊓ sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ } =
      sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊂ ρ } := by
  ext C
  change (C ∈ sdZSub X hcσ S ∧ C ∈ sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }) ↔ _
  simp only [sdZSub, mem_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hC, hS⟩, ⟨_, hsub⟩⟩ ↦ ⟨hC, fun η hη ↦ ⟨(hsub η hη).1, (hsub η hη).2.1,
      (hsub η hη).2.2.ssubset_of_ne fun heq ↦ hρS (heq ▸ hS η hη)⟩⟩,
    fun ⟨hC, hbd⟩ ↦ ⟨⟨hC, fun η hη ↦ hsub_bd _ (hbd η hη).1 (hbd η hη).2.1 (hbd η hη).2.2⟩,
      ⟨hC, fun η hη ↦ ⟨(hbd η hη).1, (hbd η hη).2.1, (hbd η hη).2.2.subset⟩⟩⟩⟩

private lemma lkCubeSub_insert_eq (X : AbstractCubeComplex V) (cσ : Finset V)
    (S : Set (Finset V)) {ρ : Finset V} (hρ : ρ ∈ X) (hcσρ : cσ ⊂ ρ) :
    lkCubeSub X cσ (insert ρ S) = lkCubeSub X cσ S ⊔ lkCubeTop X cσ ρ := by
  ext T
  change T ∈ lkCubeSub X cσ (insert ρ S) ↔ T ∈ lkCubeSub X cσ S ∨ T ∈ lkCubeTop X cσ ρ
  constructor
  · rintro ⟨hne, ρ', (rfl | hρ'S), hρ'X, hsub', hall⟩
    · exact Or.inr ⟨hne, hall⟩
    · exact Or.inl ⟨hne, ρ', hρ'S, hρ'X, hsub', hall⟩
  · rintro (⟨hne, ρ', hρ'S, hρ'X, hsub', hall⟩ | ⟨hne, hall⟩)
    · exact ⟨hne, ρ', Or.inr hρ'S, hρ'X, hsub', hall⟩
    · exact ⟨hne, ρ, Or.inl rfl, hρ, hcσρ, hall⟩

private lemma lkCubeSub_inf_eq (X : AbstractCubeComplex V) (cσ : Finset V)
    (S : Set (Finset V)) {ρ : Finset V} (hρ : ρ ∈ X) (hρS : ρ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ η ∈ X, cσ ⊂ η → η ⊆ τ → η ∈ S) :
    lkCubeSub X cσ S ⊓ lkCubeTop X cσ ρ = lkCubeSub X cσ { τ ∈ S | τ ⊂ ρ } := by
  classical
  ext T
  change (T ∈ lkCubeSub X cσ S ∧ T ∈ lkCubeTop X cσ ρ) ↔ T ∈ lkCubeSub X cσ { τ ∈ S | τ ⊂ ρ }
  constructor
  · rintro ⟨⟨hne, ρ', hρ'S, hρ'X, hsub', hall'⟩, ⟨_, hall⟩⟩
    obtain ⟨τ₀, hτ₀⟩ := hne
    have hτ₀_sub : τ₀.1.1 ⊆ ρ' ∩ ρ := Finset.subset_inter (hall' τ₀ hτ₀) (hall τ₀ hτ₀)
    have hinter := X.inter_mem hρ'X hρ
      ((X.nonempty_of_mem τ₀.1.2).mono hτ₀_sub)
    have hcσ_inter : cσ ⊂ ρ' ∩ ρ := τ₀.2.1.trans_subset hτ₀_sub
    have hinterS : ρ' ∩ ρ ∈ S := hdown ρ' hρ'S (ρ' ∩ ρ) hinter hcσ_inter Finset.inter_subset_left
    have hinter_lt : ρ' ∩ ρ ⊂ ρ :=
      Finset.inter_subset_right.ssubset_of_ne fun heq ↦ hρS (heq ▸ hinterS)
    exact ⟨⟨τ₀, hτ₀⟩, ρ' ∩ ρ, ⟨hinterS, hinter_lt⟩, hinter, hcσ_inter,
      fun τ hτ ↦ Finset.subset_inter (hall' τ hτ) (hall τ hτ)⟩
  · rintro ⟨hne, ρ', ⟨hρ'S, hρ'ρ⟩, hρ'X, hsub', hall⟩
    exact ⟨⟨hne, ρ', hρ'S, hρ'X, hsub', hall⟩, ⟨hne, fun τ hτ ↦ (hall τ hτ).trans hρ'ρ.subset⟩⟩

private lemma contractibleSpace_sdZSub_top [DecidableEq V] [Finite V] (X : AbstractCubeComplex V)
    {cσ ρ : Finset V} (hcσ : cσ ∈ X) (hρ : ρ ∈ X) (hcσρ : cσ ⊂ ρ) :
    ContractibleSpace (sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }).Realization := by
  classical
  let ZHat := X.outerCubeComplex cσ
  let U : Set { v : V // v ∉ cσ ∧ ∃ ρ' ∈ X, cσ ⊂ ρ' ∧ v ∈ ρ' } := { v | v.1 ∈ ρ }
  let ZHatρ := ZHat.restrict U
  let f : { s : Finset U // s ∈ ZHatρ } ↪ { s : Finset _ // s ∈ ZHat } :=
    ⟨fun η ↦ ⟨η.1.image Subtype.val, (mem_restrict_iff.mp η.2)⟩, fun η₁ η₂ h ↦
      Subtype.ext (Finset.image_injective Subtype.val_injective (congrArg Subtype.val h))⟩
  let P := ZHatρ.barycentricSubdivision.toPreAbstractSimplicialComplex
  let R := sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }
  have hmap : P.map f = R := by
    ext C
    change C ∈ P.map f ↔ C ∈ R
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨C', hC', rfl⟩
      obtain ⟨hC'ne, hC'ch⟩ := mem_orderComplex_iff.mp hC'
      refine ⟨mem_orderComplex_iff.mpr ⟨hC'ne.image _, fun a ha b hb hab ↦ ?_⟩, ?_⟩
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        have hab' : a' ≠ b' := fun h ↦ hab (h ▸ rfl)
        rcases hC'ch ha' hb' hab' with hle | hge
        · exact Or.inl (Finset.image_subset_image hle)
        · exact Or.inr (Finset.image_subset_image hge)
      · intro η hη
        obtain ⟨η', _, rfl⟩ := Finset.mem_image.mp hη
        refine ⟨(minSuperCube X hcσ (f η')).2, cσ_ssubset_minSuperCube X hcσ (f η'),
          (minSuperCube_subset_iff X hcσ (f η') hρ hcσρ.subset).mpr fun v hv ↦ ?_⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact u.2
    · rintro ⟨hC, hsub⟩
      obtain ⟨hCne, hCch⟩ := mem_orderComplex_iff.mp hC
      have hU (η : { s // s ∈ ZHat }) (hη : η ∈ C) : ∀ v ∈ η.1, v ∈ U := fun v hv ↦
        (hsub η hη).2.2 (X.subset_minCube _ _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hv)))
      let lift (η : { s // s ∈ ZHat }) (hη : η ∈ C) : { s : Finset U // s ∈ ZHatρ } :=
        ⟨η.1.subtype (· ∈ U), mem_restrict_iff.mpr (by
          convert η.2; ext v; simp only [Finset.mem_image, Finset.mem_subtype]
          exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨⟨v, hU η hη v hv⟩, hv, rfl⟩⟩)⟩
      let C' : Finset { s : Finset U // s ∈ ZHatρ } := C.attach.image fun ⟨η, hη⟩ ↦ lift η hη
      have hC' : C' ∈ P := by
        refine mem_orderComplex_iff.mpr
          ⟨Finset.image_nonempty.mpr (Finset.attach_nonempty_iff.mpr hCne), fun a ha b hb hab ↦ ?_⟩
        obtain ⟨⟨ηa, hηa⟩, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨⟨ηb, hηb⟩, _, rfl⟩ := Finset.mem_image.mp hb
        have hne : ηa ≠ ηb := fun h ↦ hab (Subtype.ext (Finset.ext fun u ↦ by subst h; rfl))
        rcases hCch hηa hηb hne with hle | hge
        · exact Or.inl fun u hu ↦ by simp only [lift, Finset.mem_subtype] at hu ⊢; exact hle hu
        · exact Or.inr fun u hu ↦ by simp only [lift, Finset.mem_subtype] at hu ⊢; exact hge hu
      have hfl (η : { s // s ∈ ZHat }) (hη : η ∈ C) : f (lift η hη) = η := by
        apply Subtype.ext; ext v
        change v ∈ (η.1.subtype (· ∈ U)).image Subtype.val ↔ v ∈ η.1
        simp only [Finset.mem_image, Finset.mem_subtype]
        exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨⟨v, hU η hη v hv⟩, hv, rfl⟩⟩
      refine ⟨C', hC', ?_⟩
      ext η
      simp only [C', Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨η₀, hη₀⟩, _, rfl⟩, rfl⟩
        rw [hfl η₀ hη₀]; exact hη₀
      · intro hη
        exact ⟨lift η hη, ⟨⟨η, hη⟩, rfl⟩, hfl η hη⟩
  let eTop : ZHatρ.barycentricSubdivision.Realization ≃ₜ
      { y : (⊤ : AbstractSimplicialComplex _).Realization | y.1.support ∈ R } :=
    PreAbstractSimplicialComplex.realizationRelabelingHomeomorph P f hmap rfl (le_top R)
  have eR : ZHatρ.barycentricSubdivision.Realization ≃ₜ R.Realization :=
    eTop.trans (PreAbstractSimplicialComplex.Realization.homeomorphSubtype R (le_top R)).symm
  obtain ⟨u, huρ, hu_not, hext⟩ := exists_opposite_and_extend_subcube hcσ hρ hcσρ
  let uHat : U := ⟨⟨u, hu_not, ρ, hρ, hcσρ, huρ⟩, huρ⟩
  have hcone : ZHatρ.osajdaThickening.toPreAbstractSimplicialComplex.IsCone uHat :=
    { apex_mem := ZHatρ.osajdaThickening.singleton_mem uHat
      insert_mem := fun ξ hξ ↦ by
        obtain ⟨_, η, hη, hsub⟩ := mem_osajdaThickening_iff.mp hξ
        have hηZ := mem_outerCubeComplex_iff.mp (mem_restrict_iff.mp hη)
        obtain ⟨η', hη'X, hη'ρ, hη'dis, hη_sub, hu_mem⟩ := hext
          ((η.image Subtype.val).image Subtype.val) hηZ.2.1
          (Finset.image_subset_iff.mpr fun v hv ↦ by
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact z.2)
          (Finset.disjoint_left.mpr fun x hx hxc ↦ by
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact z.2.1 hxc)
        let mkU : ∀ x ∈ η', U := fun x hx ↦
          ⟨⟨x, fun hxc ↦ Finset.disjoint_left.mp hη'dis hx hxc, ρ, hρ, hcσρ, hη'ρ hx⟩, hη'ρ hx⟩
        let η'U : Finset U := η'.attach.image fun ⟨x, hx⟩ ↦ mkU x hx
        have hη'img : (η'U.image Subtype.val).image Subtype.val = η' := by
          ext x
          simp only [η'U, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩, rfl⟩; exact hy
          · intro hx
            exact ⟨(mkU x hx).1, ⟨mkU x hx, ⟨⟨x, hx⟩, rfl⟩, rfl⟩, rfl⟩
        have hη'U : η'U ∈ ZHatρ := mem_restrict_iff.mpr (mem_outerCubeComplex_iff.mpr
          ⟨Finset.image_nonempty.mpr (Finset.image_nonempty.mpr
              (Finset.attach_nonempty_iff.mpr (X.nonempty_of_mem hη'X))),
            hη'img ▸ hη'X, ρ, hρ, hcσρ, fun z hz ↦ by
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz; exact u.2⟩)
        refine mem_osajdaThickening_iff.mpr ⟨Finset.insert_nonempty _ _, η'U, hη'U, fun z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzξ
        · exact Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, rfl⟩
        · have hv := hη_sub (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hsub hzξ)))
          exact Finset.mem_image.mpr ⟨⟨z.1.1, hv⟩, Finset.mem_attach _ _, rfl⟩ }
  have hcon_th : ContractibleSpace ZHatρ.osajdaThickening.Realization :=
    AbstractSimplicialComplex.contractibleSpace_realization_of_isCone hcone
  have hcon_sd : ContractibleSpace ZHatρ.barycentricSubdivision.Realization :=
    ZHatρ.osajdaThickeningRealizationHomotopyEquiv.symm.contractibleSpace
  exact eR.symm.toHomotopyEquiv.contractibleSpace

private def zHatSdSubToLkSub [DecidableEq V] [Finite V] (X : AbstractCubeComplex V)
    {cσ : Finset V} (hcσ : cσ ∈ X) (S : Set (Finset V)) :
    C((sdZSub X hcσ S).Realization, (lkCubeSub X cσ S).Realization) :=
  let hmem : ∀ x : (sdZSub X hcσ S).Realization,
      ((zHatSdToCubeLinkPre X hcσ
        (PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ S) x)).1).1.support ∈
          lkCubeSub X cσ S := fun x ↦ by
    obtain ⟨η_max, hη_max, hsub, hne⟩ := support_zHatSdSum_subset X hcσ
      (PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ S) x)
    rw [zHatSdToCubeLinkPre_val]
    exact ⟨hne, (minSuperCube X hcσ η_max).1, x.2.2 η_max hη_max,
      (minSuperCube X hcσ η_max).2, cσ_ssubset_minSuperCube X hcσ η_max,
      fun τ hτ ↦ by
        have h := hsub hτ
        simp only [linkFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h⟩
  ⟨fun x ↦ ⟨(zHatSdToCubeLinkPre X hcσ
      (PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ S) x)).1, hmem x⟩,
    (continuous_subtype_val.comp ((zHatSdToCubeLinkPre X hcσ).continuous.comp
      (PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ S)).continuous)).subtype_mk hmem⟩

private lemma restrict_zHatSd_eq_homotopyEquiv_aux [DecidableEq V] [Finite V]
    (X : AbstractCubeComplex V) {cσ : Finset V} (hcσ : cσ ∈ X) :
    ∀ (n : ℕ) (S : Finset (Finset V)),
      S.card ≤ n → (∀ ρ ∈ S, ρ ∈ X ∧ cσ ⊂ ρ) →
      (∀ τ ∈ S, ∀ η ∈ X, cσ ⊂ η → η ⊆ τ → η ∈ S) →
      ∃ e : (sdZSub X hcσ (S : Set (Finset V))).Realization ≃ₕ
          (lkCubeSub X cσ (S : Set (Finset V))).Realization,
        e.toFun = zHatSdSubToLkSub X hcσ (S : Set (Finset V)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have : IsEmpty (sdZSub X hcσ ((∅ : Finset (Finset V)) : Set (Finset V))).Realization :=
      ⟨fun x ↦
        let ⟨η, hη⟩ := ((X.outerCubeComplex cσ).barycentricSubdivision.isRelLowerSet_faces x.2.1).1
        by simpa using x.2.2 η hη⟩
    have : IsEmpty (lkCubeSub X cσ ((∅ : Finset (Finset V)) : Set (Finset V))).Realization :=
      ⟨fun y ↦ let ⟨_, _, h, _⟩ := y.2; by simp at h⟩
    exact ⟨PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty _,
      PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty_toFun _⟩
  | succ n ih =>
    intro S hcard hSX hdown
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have : IsEmpty (sdZSub X hcσ ((∅ : Finset (Finset V)) : Set (Finset V))).Realization :=
        ⟨fun x ↦
          let ⟨η, hη⟩ :=
            ((X.outerCubeComplex cσ).barycentricSubdivision.isRelLowerSet_faces x.2.1).1
          by simpa using x.2.2 η hη⟩
      have : IsEmpty (lkCubeSub X cσ ((∅ : Finset (Finset V)) : Set (Finset V))).Realization :=
        ⟨fun y ↦ let ⟨_, _, h, _⟩ := y.2; by simp at h⟩
      exact ⟨PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty _,
        PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty_toFun _⟩
    · obtain ⟨ρ, hρS, hρmax⟩ := Finset.exists_max_image S Finset.card hSne
      obtain ⟨hρX, hcσρ⟩ := hSX ρ hρS
      let S' : Finset (Finset V) := S.erase ρ
      have hρS' : ρ ∉ S' := Finset.notMem_erase ρ S
      have hS'lt : S'.card < S.card := Finset.card_erase_lt_of_mem hρS
      have hS'card : S'.card ≤ n := by omega
      have hS'X : ∀ τ ∈ S', τ ∈ X ∧ cσ ⊂ τ := fun τ hτ ↦ hSX τ (Finset.mem_of_mem_erase hτ)
      have hdown' : ∀ τ ∈ S', ∀ η ∈ X, cσ ⊂ η → η ⊆ τ → η ∈ S' := fun τ hτ η hηX hsub hητ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hτ).1
          (Finset.eq_of_subset_of_card_le (heq ▸ hητ) (hρmax τ (Finset.mem_of_mem_erase hτ))).symm,
          hdown τ (Finset.mem_of_mem_erase hτ) η hηX hsub hητ⟩
      have hsub_bd : ∀ η ∈ X, cσ ⊂ η → η ⊂ ρ → η ∈ (S' : Set (Finset V)) := fun η hηX hsub hηρ ↦
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hηρ.ne, hdown ρ hρS η hηX hsub hηρ.subset⟩)
      let Bd : Finset (Finset V) := S.filter fun τ ↦ τ ⊂ ρ
      have hBd_eq : (Bd : Set (Finset V)) = { τ ∈ X | cσ ⊂ τ ∧ τ ⊂ ρ } := by
        ext τ; simp only [Bd, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hτS, hτ⟩ ↦ ⟨(hSX τ hτS).1, (hSX τ hτS).2, hτ⟩,
          fun ⟨hτX, hsub, hτ⟩ ↦ ⟨hdown ρ hρS τ hτX hsub hτ.subset, hτ⟩⟩
      have hBd_eq' : (Bd : Set (Finset V)) = { τ ∈ (S' : Set (Finset V)) | τ ⊂ ρ } := by
        ext τ; simp only [Bd, S', Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨hτS, hτ⟩ ↦ ⟨⟨hτ.ne, hτS⟩, hτ⟩, fun ⟨⟨_, hτS⟩, hτ⟩ ↦ ⟨hτS, hτ⟩⟩
      have hBd_sub : Bd ⊆ S' := fun τ hτ ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hτ).2.ne, (Finset.mem_filter.mp hτ).1⟩
      obtain ⟨eA, heA⟩ := ih S' hS'card hS'X hdown'
      obtain ⟨eAB0, heAB0⟩ := ih Bd ((Finset.card_le_card hBd_sub).trans hS'card)
        (fun τ hτ ↦ hSX τ (Finset.mem_filter.mp hτ).1)
        (fun τ hτ η hηX hsub hητ ↦ Finset.mem_filter.mpr
          ⟨hdown τ (Finset.mem_filter.mp hτ).1 η hηX hsub hητ,
            hητ.trans_ssubset (Finset.mem_filter.mp hτ).2⟩)
      have hS_ins : (S : Set (Finset V)) = insert ρ (S' : Set (Finset V)) := by
        ext τ; simp [S', hρS]
      have hsd_sup := hS_ins ▸ sdZSub_insert_eq X hcσ (S' : Set (Finset V)) ρ hρS' hdown' hsub_bd
      have hsd_inf := sdZSub_inf_eq X hcσ (S' : Set (Finset V)) ρ hρS' hsub_bd
      have hlk_sup := hS_ins ▸ lkCubeSub_insert_eq X cσ (S' : Set (Finset V)) hρX hcσρ
      have hlk_inf := lkCubeSub_inf_eq X cσ (S' : Set (Finset V)) hρX hρS' hdown'
      let A := sdZSub X hcσ (S' : Set (Finset V))
      let B := sdZSub X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }
      let A' := lkCubeSub X cσ (S' : Set (Finset V))
      let B' := lkCubeTop X cσ ρ
      let fS := zHatSdSubToLkSub X hcσ (S : Set (Finset V))
      let pSd : (A ⊔ B).Realization ≃ₜ (sdZSub X hcσ (S : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast hsd_sup.symm
      let pLk : (A' ⊔ B').Realization ≃ₜ (lkCubeSub X cσ (S : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast hlk_sup.symm
      let pSdInf : (A ⊓ B).Realization ≃ₜ (sdZSub X hcσ (Bd : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast (by rw [hsd_inf, hBd_eq])
      let pLkInf : (A' ⊓ B').Realization ≃ₜ (lkCubeSub X cσ (Bd : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast (by rw [hlk_inf, hBd_eq'])
      let F_sup : C((A ⊔ B).Realization, (A' ⊔ B').Realization) :=
        (ContinuousMap.mk pLk.symm pLk.symm.continuous).comp
          (fS.comp (ContinuousMap.mk pSd pSd.continuous))
      have hB_con : ContractibleSpace B.Realization := contractibleSpace_sdZSub_top X hcσ hρX hcσρ
      have hB'_con : ContractibleSpace B'.Realization :=
        let ⟨τ₀, hτ₀⟩ := exists_codimOne_cube_subset X hcσ hρX hcσρ
        PreAbstractSimplicialComplex.Realization.contractibleSpace_of_isCone
          { apex_mem := ⟨Finset.singleton_nonempty τ₀, fun τ hτ ↦ by
              rw [Finset.mem_singleton.mp hτ]; exact hτ₀⟩
            insert_mem := fun _ ⟨_, hsub⟩ ↦ ⟨Finset.insert_nonempty _ _, fun τ hτ ↦
              (Finset.mem_insert.mp hτ).elim (fun heq ↦ heq ▸ hτ₀) (fun ht ↦ hsub τ ht)⟩ }
      have hFB : ∀ x : B.Realization,
          ((zHatSdToCubeLinkPre X hcσ (PreAbstractSimplicialComplex.inclusion
            (sdZSub_le X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }) x)).1).1.support ∈ B' := fun x ↦ by
        obtain ⟨η_max, hη_max, hsub, hne⟩ := support_zHatSdSum_subset X hcσ
          (PreAbstractSimplicialComplex.inclusion
            (sdZSub_le X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }) x)
        rw [zHatSdToCubeLinkPre_val]
        refine ⟨hne, fun τ hτ ↦ ?_⟩
        have h := hsub hτ
        simp only [linkFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h.trans (x.2.2 η_max hη_max).2.2
      let F_B : C(B.Realization, B'.Realization) :=
        ⟨fun x ↦ ⟨(zHatSdToCubeLinkPre X hcσ (PreAbstractSimplicialComplex.inclusion
            (sdZSub_le X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }) x)).1, hFB x⟩,
          (continuous_subtype_val.comp ((zHatSdToCubeLinkPre X hcσ).continuous.comp
            (PreAbstractSimplicialComplex.inclusion
              (sdZSub_le X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ })).continuous)).subtype_mk hFB⟩
      let eB := PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible F_B
      let eAB : (A ⊓ B).Realization ≃ₕ (A' ⊓ B').Realization :=
        (pSdInf.toHomotopyEquiv.trans eAB0).trans pLkInf.symm.toHomotopyEquiv
      have hA_eq : F_sup.comp (PreAbstractSimplicialComplex.inclusion le_sup_left) =
          (PreAbstractSimplicialComplex.inclusion le_sup_left).comp eA.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h1 := congrArg (fun φ : C(A.Realization, A'.Realization) ↦ (φ x).1) heA
        have h3 : PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ (S : Set (Finset V)))
              (pSd (PreAbstractSimplicialComplex.inclusion le_sup_left x)) =
            PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ (S' : Set (Finset V))) x :=
          Subtype.ext <| by
            change (pSd (PreAbstractSimplicialComplex.inclusion le_sup_left x)).1 = x.1
            rw [PreAbstractSimplicialComplex.Realization.cast_apply_val]; rfl
        change (pLk.symm (fS (pSd (PreAbstractSimplicialComplex.inclusion le_sup_left x)))).1 =
          (eA.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, h1]
        exact congrArg (fun y ↦ (zHatSdToCubeLinkPre X hcσ y).1) h3
      have hB_eq : F_sup.comp (PreAbstractSimplicialComplex.inclusion le_sup_right) =
          (PreAbstractSimplicialComplex.inclusion le_sup_right).comp eB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h3 : PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ (S : Set (Finset V)))
              (pSd (PreAbstractSimplicialComplex.inclusion le_sup_right x)) =
            PreAbstractSimplicialComplex.inclusion
              (sdZSub_le X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ }) x := Subtype.ext <| by
          change (pSd (PreAbstractSimplicialComplex.inclusion le_sup_right x)).1 = x.1
          rw [PreAbstractSimplicialComplex.Realization.cast_apply_val]; rfl
        change (pLk.symm (fS (pSd (PreAbstractSimplicialComplex.inclusion le_sup_right x)))).1 =
          (eB.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val,
          PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible_toFun]
        exact congrArg (fun y ↦ (zHatSdToCubeLinkPre X hcσ y).1) h3
      have hAB_l : eA.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_left) =
          (PreAbstractSimplicialComplex.inclusion inf_le_left).comp eAB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h1 := congrArg (fun φ : C(A.Realization, A'.Realization) ↦
          (φ (PreAbstractSimplicialComplex.inclusion inf_le_left x)).1) heA
        have h2 := congrArg (fun φ : C((sdZSub X hcσ (Bd : Set (Finset V))).Realization,
            (lkCubeSub X cσ (Bd : Set (Finset V))).Realization) ↦ (φ (pSdInf x)).1) heAB0
        have heAB_val : (eAB.toFun x).1 = (pLkInf.symm (eAB0.toFun (pSdInf x))).1 := rfl
        have h3 : PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ (S' : Set (Finset V)))
              (PreAbstractSimplicialComplex.inclusion inf_le_left x) =
            PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ (Bd : Set (Finset V)))
              (pSdInf x) := Subtype.ext <| by
          change x.1 = (pSdInf x).1
          exact (PreAbstractSimplicialComplex.Realization.cast_apply_val _ x).symm
        change (eA.toFun (PreAbstractSimplicialComplex.inclusion inf_le_left x)).1 = (eAB.toFun x).1
        rw [heAB_val, PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, h1, h2]
        exact congrArg (fun y ↦ (zHatSdToCubeLinkPre X hcσ y).1) h3
      have hAB_r : eB.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_right) =
          (PreAbstractSimplicialComplex.inclusion inf_le_right).comp eAB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h2 := congrArg (fun φ : C((sdZSub X hcσ (Bd : Set (Finset V))).Realization,
            (lkCubeSub X cσ (Bd : Set (Finset V))).Realization) ↦ (φ (pSdInf x)).1) heAB0
        have heAB_val : (eAB.toFun x).1 = (pLkInf.symm (eAB0.toFun (pSdInf x))).1 := rfl
        have h3 : PreAbstractSimplicialComplex.inclusion
              (sdZSub_le X hcσ { τ ∈ X | cσ ⊂ τ ∧ τ ⊆ ρ })
              (PreAbstractSimplicialComplex.inclusion inf_le_right x) =
            PreAbstractSimplicialComplex.inclusion (sdZSub_le X hcσ (Bd : Set (Finset V)))
              (pSdInf x) := Subtype.ext <| by
          change x.1 = (pSdInf x).1
          exact (PreAbstractSimplicialComplex.Realization.cast_apply_val _ x).symm
        change (eB.toFun (PreAbstractSimplicialComplex.inclusion inf_le_right x)).1 =
          (eAB.toFun x).1
        rw [heAB_val, PreAbstractSimplicialComplex.Realization.cast_symm_apply_val,
          PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible_toFun, h2]
        exact congrArg (fun y ↦ (zHatSdToCubeLinkPre X hcσ y).1) h3
      obtain ⟨eSup, heSup⟩ := PreAbstractSimplicialComplex.Realization.homotopyEquiv_of_sup_inf
        A B A' B' F_sup eA eB eAB hA_eq hB_eq hAB_l hAB_r
      refine ⟨(pSd.symm.toHomotopyEquiv.trans eSup).trans pLk.toHomotopyEquiv,
        ContinuousMap.ext fun x ↦ Subtype.ext ?_⟩
      have h1 := congrArg
        (fun φ : C((A ⊔ B).Realization, (A' ⊔ B').Realization) ↦ (φ (pSd.symm x)).1) heSup
      have htr : (((pSd.symm.toHomotopyEquiv.trans eSup).trans pLk.toHomotopyEquiv).toFun x).1 =
          (pLk (eSup.toFun (pSd.symm x))).1 := rfl
      rw [htr, PreAbstractSimplicialComplex.Realization.cast_apply_val, h1]
      change (pLk.symm (fS (pSd (pSd.symm x)))).1 = _
      rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, pSd.apply_symm_apply]

private def zHatSdRealizationHomotopyEquivCubeLink [DecidableEq V] [Finite V]
    (X : AbstractCubeComplex V) {cσ : Finset V} (hcσ : cσ ∈ X) :
    (X.outerCubeComplex cσ).barycentricSubdivision.Realization ≃ₕ
      (X.cubeLink ⟨cσ, hcσ⟩).Realization := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_all : Finset (Finset V) := Finset.univ.filter fun ρ ↦ ρ ∈ X ∧ cσ ⊂ ρ
  have hS_mem : ∀ ρ : Finset V, ρ ∈ S_all ↔ ρ ∈ X ∧ cσ ⊂ ρ := fun ρ ↦ by simp [S_all]
  let e := (restrict_zHatSd_eq_homotopyEquiv_aux X hcσ S_all.card S_all le_rfl
    (fun ρ hρ ↦ (hS_mem ρ).mp hρ)
    (fun τ _ η hη hsub _ ↦ (hS_mem η).mpr ⟨hη, hsub⟩)).choose
  have hsd_eq : sdZSub X hcσ (S_all : Set (Finset V)) =
      (X.outerCubeComplex cσ).barycentricSubdivision.toPreAbstractSimplicialComplex := by
    ext C
    change (C ∈ (X.outerCubeComplex cσ).barycentricSubdivision ∧
        ∀ η ∈ C, (minSuperCube X hcσ η).1 ∈ (S_all : Set (Finset V))) ↔
      C ∈ (X.outerCubeComplex cσ).barycentricSubdivision
    exact ⟨And.left, fun hC ↦ ⟨hC, fun η _ ↦ Finset.mem_coe.mpr ((hS_mem _).mpr
      ⟨(minSuperCube X hcσ η).2, cσ_ssubset_minSuperCube X hcσ η⟩)⟩⟩
  have hlk_eq : lkCubeSub X cσ (S_all : Set (Finset V)) =
      (X.cubeLink ⟨cσ, hcσ⟩).toPreAbstractSimplicialComplex := by
    ext T
    change T ∈ lkCubeSub X cσ (S_all : Set (Finset V)) ↔ T ∈ X.cubeLink ⟨cσ, hcσ⟩
    rw [mem_cubeLink_iff]
    constructor
    · rintro ⟨hne, ρ, _, hρX, _, hall⟩; exact ⟨hne, ρ, hρX, hall⟩
    · rintro ⟨hne, ρ, hρX, hall⟩
      have ⟨τ₀, hτ₀⟩ := hne
      exact ⟨hne, ρ, Finset.mem_coe.mpr ((hS_mem ρ).mpr
        ⟨hρX, τ₀.2.1.trans_subset (hall τ₀ hτ₀)⟩), hρX,
        τ₀.2.1.trans_subset (hall τ₀ hτ₀), hall⟩
  let eSd : (X.outerCubeComplex cσ).barycentricSubdivision.Realization ≃ₜ
      (sdZSub X hcσ (S_all : Set (Finset V))).Realization :=
    (PreAbstractSimplicialComplex.Realization.homeomorphAbstract _).symm.trans
      (PreAbstractSimplicialComplex.Realization.cast hsd_eq.symm)
  let eLk : (lkCubeSub X cσ (S_all : Set (Finset V))).Realization ≃ₜ
      (X.cubeLink ⟨cσ, hcσ⟩).Realization :=
    (PreAbstractSimplicialComplex.Realization.cast hlk_eq).trans
      (PreAbstractSimplicialComplex.Realization.homeomorphAbstract _)
  exact (eSd.toHomotopyEquiv.trans e).trans eLk.toHomotopyEquiv

/-- **Outer link homotopy equivalence**: for finite `V` and surjective `α : Y → V`, the geometric
realization of `lk''(σ, Th_α(X))` is homotopy equivalent to `|X.cubeLink □_σ|`. -/
def thickeningLinkOuterRealizationHomotopyEquivCubeLink [Finite V] [DecidableEq Y]
    (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    (hα : Function.Surjective α) :
    (X.thickeningLinkOuter α hσ).Realization ≃ₕ
      (X.cubeLink (X.minCubeOfThickening hσ)).Realization := by
  classical
  exact ((outerRealizationHomotopyEquivZHatThickening X hα hσ).trans
    ((X.outerCubeComplex (X.minCubeOfThickening hσ).1).thickeningRealizationHomotopyEquiv
      (X.outerProj_surjective hα hσ))).trans
    (zHatSdRealizationHomotopyEquivCubeLink X (X.minCubeOfThickening hσ).2)

/-- Homotopy-invariance of integral singular cohomological dimension between `|lk''(σ, Th_α(X))|`
and `|X.cubeLink □_σ|`. -/
theorem hasCohomDimLE_thickeningLinkOuter_iff {V Y : Type u} [Finite V] [DecidableEq Y]
    (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    (hα : Function.Surjective α) (n : ℕ) :
    (TopCat.of (X.thickeningLinkOuter α hσ).Realization).HasCohomDimLE n ↔
      (TopCat.of (X.cubeLink (X.minCubeOfThickening hσ)).Realization).HasCohomDimLE n :=
  TopCat.HasCohomDimLE.homotopyEquiv_iff
    (X.thickeningLinkOuterRealizationHomotopyEquivCubeLink α hσ hα)

/-- When `lk'(σ, Th_α(X))` is empty, the active link `linkActive σ` of `X.thickening α` is
simplicially equivalent to `lk''(σ, Th_α(X))`, hence homotopy equivalent to `|X.cubeLink □_σ|`. -/
def linkActiveThickeningRealizationHomotopyEquivCubeLink [Finite V] [DecidableEq Y]
    (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    (hα : Function.Surjective α)
    (hempty : IsEmpty { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 }) :
    ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).Realization ≃ₕ
      (X.cubeLink (X.minCubeOfThickening hσ)).Realization := by
  classical
  let eqv : PreAbstractSimplicialComplex.SimplicialEquiv
      ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).toPreAbstractSimplicialComplex
      (X.thickeningLinkOuter α hσ).toPreAbstractSimplicialComplex :=
    { toEquiv :=
        { toFun := fun w ↦ ⟨w.1, w.2, fun hw ↦ hempty.false ⟨w.1, w.2, hw⟩⟩
          invFun := fun w ↦ ⟨w.1, w.2.1⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      map_mem_iff' := fun τ ↦ by
        simp only [Finset.map_eq_image,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          PreAbstractSimplicialComplex.mem_linkActive_iff, mem_thickeningLinkOuter_iff,
          Finset.image_image]
        rfl }
  exact (SimplicialMap.realizationHomeomorph eqv.toSimplicialMap eqv.symm.toSimplicialMap
    (SimplicialMap.ext (funext fun x ↦ by
      change (eqv.symm.toSimplicialMap.comp eqv.toSimplicialMap) x = SimplicialMap.id _ x
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
      exact eqv.symm_apply_apply x))
    (SimplicialMap.ext (funext fun x ↦ by
      change (eqv.toSimplicialMap.comp eqv.symm.toSimplicialMap) x = SimplicialMap.id _ x
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
      exact eqv.apply_symm_apply x))).toHomotopyEquiv.trans
    (X.thickeningLinkOuterRealizationHomotopyEquivCubeLink α hσ hα)

/-- When `lk'(σ, Th_α(X))` is empty, cohomological dimension of `|(X.thickening α).linkActive σ|`
coincides with that of `|X.cubeLink □_σ|`. -/
theorem hasCohomDimLE_linkActive_thickening_of_isEmpty {V Y : Type u} [Finite V] [DecidableEq Y]
    (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    (hα : Function.Surjective α)
    (hempty : IsEmpty { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 })
    (n : ℕ) :
    (TopCat.of
      ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).Realization).HasCohomDimLE
      n ↔
      (TopCat.of (X.cubeLink (X.minCubeOfThickening hσ)).Realization).HasCohomDimLE n :=
  TopCat.HasCohomDimLE.homotopyEquiv_iff
    (X.linkActiveThickeningRealizationHomotopyEquivCubeLink α hσ hα hempty)

end OuterLinkHomotopy

end AbstractCubeComplex

