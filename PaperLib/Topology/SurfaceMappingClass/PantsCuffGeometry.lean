module

public import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
public import PaperLib.Topology.SurfaceMappingClass.PantsCoverRegion
public import PaperLib.Topology.SurfaceMappingClass.PantsCuffSeparation

import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-!
# Pants Isotopy Gluing, Octagon Fundamental Domain, and Seam Disjointness

This module completes the master bridge from `PantsDecomposition Γ ι` to `BaerIsotopy.lean`
(re-exporting `PantsCuffSeparation` and `PantsCoverRegion`):

1. **Locally-finite disjoint-interior isotopy pasting**:
   - `locallyFiniteClosedInteriorAmbientIsotopy`,
     `locallyFiniteClosedInteriorAmbientIsotopy_apply_of_mem`,
     `locallyFiniteClosedInteriorAmbientIsotopy_apply_of_not_mem`.
2. **Master gluing theorem**:
   - `PantsDecomposition.isEquivariantlyIsotopicToId_of_pants_isotopies`: glues per-pants
     `P.pantsSubgroup p`-equivariant ambient isotopies supported in `interior (P.pantsCover p)`
     into a global `Γ`-equivariant ambient isotopy from `id` to `f`.
3. **Octagon fundamental domain & pairwise-disjoint seam segments**:
   - `PantsDecomposition.pantsOctagon`, `isCompact_pantsOctagon`,
     `pantsCover_eq_iUnion_pantsOctagon`, `disjoint_smul_interior_pantsOctagon`.
   - `PantsDecomposition.seamSegment`, `isCompact_seamSegment`, `seamSegment_subset_pantsCover`,
     `disjoint_smul_seamSegment`, `disjoint_smul_seamSegment_of_ne`.
-/

public section

noncomputable section

open Metric Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval

namespace TauCeti.UpperHalfPlane

/-! ### 1. Locally-Finite Disjoint-Interior Pasting of Ambient Isotopies -/

section InteriorPasting

private lemma symm_fix_of_fix_int {X : Type*} [TopologicalSpace X] {S : Set X}
    (Φ : TauCeti.AmbientIsotopy X) (hfix : ∀ (t : I) (x : X), x ∉ S → Φ.toContinuousMap (t, x) = x)
    (t : I) {x : X} (hx : x ∉ S) : Φ.symm.toContinuousMap (t, x) = x := by
  have := congrArg (fun y ↦ Φ.symm.toContinuousMap (t, y)) (hfix t x hx)
  simpa only [Φ.symm_apply_apply_slice] using this.symm

private lemma mem_iff_of_fix_int {X : Type*} [TopologicalSpace X] {S : Set X}
    (Φ : TauCeti.AmbientIsotopy X) (hfix : ∀ (t : I) (x : X), x ∉ S → Φ.toContinuousMap (t, x) = x)
    (t : I) (x : X) : Φ.toContinuousMap (t, x) ∈ S ↔ x ∈ S := by
  constructor
  · intro h; by_contra hx; rw [hfix t x hx] at h; exact hx h
  · intro hx; by_contra h
    have h1 := symm_fix_of_fix_int Φ hfix t h
    rw [Φ.symm_apply_apply_slice] at h1
    exact h (h1 ▸ hx)

private def pasteInteriorFun {X α : Type*} [TopologicalSpace X] (F : α → Set X)
    (Φ : α → TauCeti.AmbientIsotopy X) (p : I × X) : X := by
  classical
  exact if h : ∃ i : α, p.2 ∈ interior (F i) then (Φ h.choose).toContinuousMap p else p.2

private lemma pasteInteriorFun_of_mem {X α : Type*} [TopologicalSpace X] {F : α → Set X}
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (F i)) (interior (F j)))
    (Φ : α → TauCeti.AmbientIsotopy X) (t : I) {i : α} {x : X} (hx : x ∈ interior (F i)) :
    pasteInteriorFun F Φ (t, x) = (Φ i).toContinuousMap (t, x) := by
  classical
  have hex : ∃ j : α, x ∈ interior (F j) := ⟨i, hx⟩
  rw [pasteInteriorFun, dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
  rw [heq]

private lemma pasteInteriorFun_of_not_mem {X α : Type*} [TopologicalSpace X] {F : α → Set X}
    (Φ : α → TauCeti.AmbientIsotopy X) (t : I) {x : X} (hx : x ∉ ⋃ i, interior (F i)) :
    pasteInteriorFun F Φ (t, x) = x := by
  classical
  have hne : ¬ ∃ i : α, x ∈ interior (F i) := fun h ↦ hx (Set.mem_iUnion.mpr h)
  rw [pasteInteriorFun, dite_eq_right hne]

private lemma continuous_pasteInteriorFun {X α : Type*} [TopologicalSpace X] {F : α → Set X}
    (hloc : LocallyFinite F)
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (F i)) (interior (F j)))
    (Φ : α → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : α) (t : I) (x : X), x ∉ interior (F i) → (Φ i).toContinuousMap (t, x) = x) :
    Continuous (pasteInteriorFun F Φ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : ∃ i₀ : α, x₀ ∈ interior (F i₀)
  · obtain ⟨i₀, hi₀⟩ := hx₀
    have hEq : pasteInteriorFun F Φ =ᶠ[𝓝 (t₀, x₀)] (Φ i₀).toContinuousMap := by
      rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem (isOpen_interior.mem_nhds hi₀)]
        with ⟨t, x⟩ ⟨_, hx⟩
      exact pasteInteriorFun_of_mem hdisj Φ t hx
    exact ((Φ i₀).continuous.continuousAt).congr hEq.symm
  · have hx₀' : x₀ ∉ ⋃ i, interior (F i) := fun h ↦ hx₀ (Set.mem_iUnion.mp h)
    rw [ContinuousAt, pasteInteriorFun_of_not_mem Φ t₀ hx₀']
    intro N hN
    rw [Filter.mem_map]
    obtain ⟨V, hV_nhds, hV_fin⟩ := hloc x₀
    let S : Set α := {i | (F i ∩ V).Nonempty}
    have hpre_i : ∀ i ∈ S, (Φ i).toContinuousMap ⁻¹' N ∈ 𝓝 (t₀, x₀) := fun i _ ↦ by
      have hval : (Φ i).toContinuousMap (t₀, x₀) = x₀ :=
        hfix i t₀ x₀ fun h ↦ hx₀ ⟨i, h⟩
      have hcont := (Φ i).continuous.continuousAt (x := (t₀, x₀))
      rw [ContinuousAt, hval] at hcont
      exact hcont hN
    have hW1 : (Set.univ ×ˢ (V ∩ N) : Set (I × X)) ∈ 𝓝 (t₀, x₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem (Filter.inter_mem hV_nhds hN)
    have hW2 : (⋂ i ∈ S, (Φ i).toContinuousMap ⁻¹' N) ∈ 𝓝 (t₀, x₀) :=
      (Filter.biInter_mem hV_fin).mpr hpre_i
    refine Filter.mem_of_superset (Filter.inter_mem hW1 hW2) ?_
    rintro ⟨t, x⟩ ⟨⟨_, hxV, hxN⟩, hxS⟩
    by_cases hx : ∃ i : α, x ∈ interior (F i)
    · obtain ⟨i, hi⟩ := hx
      have hiS : i ∈ S := ⟨x, interior_subset hi, hxV⟩
      rw [Set.mem_preimage, pasteInteriorFun_of_mem hdisj Φ t hi]
      exact Set.mem_iInter₂.mp hxS i hiS
    · rw [Set.mem_preimage, pasteInteriorFun_of_not_mem Φ t fun h ↦ hx (Set.mem_iUnion.mp h)]
      exact hxN

/-- **Locally-finite disjoint-interior pasting of ambient isotopies**: given a locally finite
family `F : α → Set X` with pairwise disjoint interiors and ambient isotopies `Φ i` fixing
`(interior (F i))ᶜ` pointwise, pastes them into a single global ambient isotopy of `X`. -/
def locallyFiniteClosedInteriorAmbientIsotopy {X α : Type*} [TopologicalSpace X]
    {F : α → Set X} (hloc : LocallyFinite F)
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (F i)) (interior (F j)))
    (Φ : α → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : α) (t : I) (x : X), x ∉ interior (F i) → (Φ i).toContinuousMap (t, x) = x) :
    TauCeti.AmbientIsotopy X := by
  have hfix_symm : ∀ (i : α) (t : I) (x : X), x ∉ interior (F i) →
      (Φ i).symm.toContinuousMap (t, x) = x :=
    fun i t _ hx ↦ symm_fix_of_fix_int (Φ i) (hfix i) t hx
  have hcont_fwd := continuous_pasteInteriorFun hloc hdisj Φ hfix
  have hcont_inv := continuous_pasteInteriorFun hloc hdisj (fun i ↦ (Φ i).symm) hfix_symm
  let totalH : (I × X) ≃ₜ (I × X) :=
    { toFun := fun p ↦ (p.1, pasteInteriorFun F Φ p)
      invFun := fun p ↦ (p.1, pasteInteriorFun F (fun i ↦ (Φ i).symm) p)
      left_inv := fun ⟨t, x⟩ ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        by_cases hx : ∃ i, x ∈ interior (F i)
        · obtain ⟨i, hi⟩ := hx
          have him : (Φ i).toContinuousMap (t, x) ∈ interior (F i) :=
            (mem_iff_of_fix_int (Φ i) (hfix i) t x).mpr hi
          rw [pasteInteriorFun_of_mem hdisj Φ t hi, pasteInteriorFun_of_mem hdisj _ t him,
            (Φ i).symm_apply_apply_slice]
        · have hx' : x ∉ ⋃ i, interior (F i) := fun h ↦ hx (Set.mem_iUnion.mp h)
          rw [pasteInteriorFun_of_not_mem Φ t hx', pasteInteriorFun_of_not_mem _ t hx']
      right_inv := fun ⟨t, x⟩ ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        by_cases hx : ∃ i, x ∈ interior (F i)
        · obtain ⟨i, hi⟩ := hx
          have him : (Φ i).symm.toContinuousMap (t, x) ∈ interior (F i) :=
            (mem_iff_of_fix_int (Φ i).symm (hfix_symm i) t x).mpr hi
          rw [pasteInteriorFun_of_mem hdisj _ t hi, pasteInteriorFun_of_mem hdisj Φ t him,
            (Φ i).apply_symm_apply_slice]
        · have hx' : x ∉ ⋃ i, interior (F i) := fun h ↦ hx (Set.mem_iUnion.mp h)
          rw [pasteInteriorFun_of_not_mem _ t hx', pasteInteriorFun_of_not_mem Φ t hx']
      continuous_toFun := continuous_fst.prodMk hcont_fwd
      continuous_invFun := continuous_fst.prodMk hcont_inv }
  exact
    { toContinuousMap := ⟨pasteInteriorFun F Φ, hcont_fwd⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun x ↦ by
        by_cases hx : ∃ i, x ∈ interior (F i)
        · obtain ⟨i, hi⟩ := hx
          rw [pasteInteriorFun_of_mem hdisj Φ 0 hi, (Φ i).map_zero_left]
        · exact pasteInteriorFun_of_not_mem Φ 0 fun h ↦ hx (Set.mem_iUnion.mp h) }

/-- On each `interior (F i)`, `locallyFiniteClosedInteriorAmbientIsotopy` agrees with `Φ i`. -/
theorem locallyFiniteClosedInteriorAmbientIsotopy_apply_of_mem {X α : Type*} [TopologicalSpace X]
    {F : α → Set X} (hloc : LocallyFinite F)
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (F i)) (interior (F j)))
    (Φ : α → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : α) (t : I) (x : X), x ∉ interior (F i) → (Φ i).toContinuousMap (t, x) = x)
    (t : I) {i : α} {x : X} (hx : x ∈ interior (F i)) :
    (locallyFiniteClosedInteriorAmbientIsotopy hloc hdisj Φ hfix).toContinuousMap (t, x) =
      (Φ i).toContinuousMap (t, x) := by
  rw [locallyFiniteClosedInteriorAmbientIsotopy]
  exact pasteInteriorFun_of_mem hdisj Φ t hx

/-- Outside `⋃ i, interior (F i)`, `locallyFiniteClosedInteriorAmbientIsotopy` is the identity. -/
@[simp]
theorem locallyFiniteClosedInteriorAmbientIsotopy_apply_of_not_mem {X α : Type*}
    [TopologicalSpace X] {F : α → Set X} (hloc : LocallyFinite F)
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (F i)) (interior (F j)))
    (Φ : α → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : α) (t : I) (x : X), x ∉ interior (F i) → (Φ i).toContinuousMap (t, x) = x)
    (t : I) {x : X} (hx : x ∉ ⋃ i, interior (F i)) :
    (locallyFiniteClosedInteriorAmbientIsotopy hloc hdisj Φ hfix).toContinuousMap (t, x) = x := by
  rw [locallyFiniteClosedInteriorAmbientIsotopy]
  exact pasteInteriorFun_of_not_mem Φ t hx

end InteriorPasting

/-! ### 2. Master Gluing Theorem -/

namespace PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Master Gluing Theorem**: if a `Γ`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` fixes all cuff axes
pointwise and admits, on each pants universal cover `P.pantsCover p`, a `P.pantsSubgroup p`-
equivariant ambient isotopy fixing `(interior (P.pantsCover p))ᶜ` pointwise and agreeing with `f`
on `P.pantsCover p` at time `1`, then `f` is `Γ`-equivariantly isotopic to the identity. -/
theorem isEquivariantlyIsotopicToId_of_pants_isotopies
    (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    {f : ℍ ≃ₜ ℍ}
    (hf_eq : ∀ (γ : Γ) (z : ℍ), f ((γ : PSL(2, ℝ)) • z) = (γ : PSL(2, ℝ)) • f z)
    (hf_cuff : ∀ z ∈ P.allCuffAxes, f z = z)
    (hΦ : ∀ p : ι, ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      (∀ (t : I) (g : P.pantsSubgroup p) (z : ℍ),
        Φ.toContinuousMap (t, (g.1 : PSL(2, ℝ)) • z) =
          (g.1 : PSL(2, ℝ)) • Φ.toContinuousMap (t, z)) ∧
      (∀ (t : I) (z : ℍ), z ∉ interior (P.pantsCover p) → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ P.pantsCover p, Φ.finalHomeomorph z = f z)) :
    IsEquivariantlyIsotopicToId Γ f := by
  let Φ : ι → TauCeti.AmbientIsotopy ℍ := fun p ↦ (hΦ p).choose
  have hΦ_eq : ∀ (p : ι) (t : I) (g : P.pantsSubgroup p) (z : ℍ),
      (Φ p).toContinuousMap (t, (g.1 : PSL(2, ℝ)) • z) =
        (g.1 : PSL(2, ℝ)) • (Φ p).toContinuousMap (t, z) :=
    fun p ↦ (hΦ p).choose_spec.1
  have hΦ_fix : ∀ (p : ι) (t : I) (z : ℍ),
      z ∉ interior (P.pantsCover p) → (Φ p).toContinuousMap (t, z) = z :=
    fun p ↦ (hΦ p).choose_spec.2.1
  have hΦ_fin : ∀ (p : ι) (z : ℍ), z ∈ P.pantsCover p → (Φ p).finalHomeomorph z = f z :=
    fun p ↦ (hΦ p).choose_spec.2.2
  let rep : (p : ι) → (Γ ⧸ P.pantsSubgroup p) → Γ := fun _ q ↦ Quotient.out q
  have hrep_mk : ∀ (p : ι) (q : Γ ⧸ P.pantsSubgroup p), QuotientGroup.mk (rep p q) = q :=
    fun _ q ↦ Quotient.out_eq q
  let Ψ : (p : ι) × (Γ ⧸ P.pantsSubgroup p) → TauCeti.AmbientIsotopy ℍ :=
    fun r ↦ (Φ r.1).conj (Homeomorph.smul (rep r.1 r.2 : PSL(2, ℝ)))
  have hΨ_coset : ∀ (p : ι) (γ : Γ) (t : I) (z : ℍ),
      (Ψ ⟨p, QuotientGroup.mk γ⟩).toContinuousMap (t, z) =
        (γ : PSL(2, ℝ)) • (Φ p).toContinuousMap (t, ((γ : PSL(2, ℝ)))⁻¹ • z) := by
    intro p γ t z
    dsimp only [Ψ]
    rw [TauCeti.AmbientIsotopy.conj_apply]
    simp only [Homeomorph.smul_apply, Homeomorph.smul_symm_apply]
    have hrel : (rep p (QuotientGroup.mk γ))⁻¹ * γ ∈ P.pantsSubgroup p :=
      QuotientGroup.leftRel_apply.1 (Quotient.exact (hrep_mk p (QuotientGroup.mk γ)))
    set h : P.pantsSubgroup p := ⟨(rep p (QuotientGroup.mk γ))⁻¹ * γ, hrel⟩
    have hγ_eq :
        (γ : PSL(2, ℝ)) = (rep p (QuotientGroup.mk γ) : PSL(2, ℝ)) * (h.1 : PSL(2, ℝ)) := by
      have : γ = rep p (QuotientGroup.mk γ) * h.1 := by dsimp only [h]; group
      exact_mod_cast this
    rw [hγ_eq, mul_inv_rev, mul_smul, mul_smul, ← hΦ_eq p t h, smul_inv_smul]
  have hΨ_fix : ∀ (r : (p : ι) × (Γ ⧸ P.pantsSubgroup p)) (t : I) (z : ℍ),
      z ∉ interior (P.pantsRegion r) → (Ψ r).toContinuousMap (t, z) = z := by
    rintro ⟨p, q⟩ t z hz
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
    rw [hΨ_coset]
    have hz' : ((γ : PSL(2, ℝ)))⁻¹ • z ∉ interior (P.pantsCover p) := by
      intro hmem
      apply hz
      rw [pantsRegion_mk, ← smul_interior_eq]
      exact ⟨((γ : PSL(2, ℝ)))⁻¹ • z, hmem, by simp⟩
    rw [hΦ_fix p t _ hz', smul_inv_smul]
  let H : TauCeti.AmbientIsotopy ℍ :=
    locallyFiniteClosedInteriorAmbientIsotopy P.locallyFinite_pantsRegion
      P.pairwise_disjoint_interior_pantsRegion Ψ hΨ_fix
  rw [isEquivariantlyIsotopicToId_def]
  refine ⟨H, ?_, ?_⟩
  · rw [isEquivariantAmbientIsotopy_def]
    intro t δ z
    change H.toContinuousMap (t, (δ : PSL(2, ℝ)) • z) =
      (δ : PSL(2, ℝ)) • H.toContinuousMap (t, z)
    by_cases hz : ∃ r : (p : ι) × (Γ ⧸ P.pantsSubgroup p), z ∈ interior (P.pantsRegion r)
    · obtain ⟨⟨p, q⟩, hzq⟩ := hz
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
      have hδz : (δ : PSL(2, ℝ)) • z ∈
          interior (P.pantsRegion ⟨p, QuotientGroup.mk (δ * γ)⟩) := by
        rw [pantsRegion_mk] at hzq ⊢
        rw [Subgroup.coe_mul, mul_smul, ← smul_interior_eq]
        exact ⟨z, hzq, rfl⟩
      dsimp only [H]
      rw [locallyFiniteClosedInteriorAmbientIsotopy_apply_of_mem _ _ _ _ t hδz,
        locallyFiniteClosedInteriorAmbientIsotopy_apply_of_mem _ _ _ _ t hzq,
        hΨ_coset, hΨ_coset, Subgroup.coe_mul, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
    · have hz' : z ∉ ⋃ r, interior (P.pantsRegion r) := fun h ↦ hz (Set.mem_iUnion.mp h)
      have hδz' : (δ : PSL(2, ℝ)) • z ∉ ⋃ r, interior (P.pantsRegion r) := by
        rw [Set.mem_iUnion]
        rintro ⟨⟨p, q⟩, hmem⟩
        obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
        rw [pantsRegion_mk] at hmem
        have hz_in : z ∈ interior (P.pantsRegion ⟨p, QuotientGroup.mk (δ⁻¹ * γ)⟩) := by
          rw [pantsRegion_mk, Subgroup.coe_mul, mul_smul, ← smul_interior_eq]
          exact ⟨(δ : PSL(2, ℝ)) • z, hmem, by simp⟩
        exact hz ⟨⟨p, QuotientGroup.mk (δ⁻¹ * γ)⟩, hz_in⟩
      dsimp only [H]
      rw [locallyFiniteClosedInteriorAmbientIsotopy_apply_of_not_mem _ _ _ _ t hδz',
        locallyFiniteClosedInteriorAmbientIsotopy_apply_of_not_mem _ _ _ _ t hz']
  · refine Homeomorph.ext fun z ↦ ?_
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    by_cases hz : ∃ r : (p : ι) × (Γ ⧸ P.pantsSubgroup p), z ∈ interior (P.pantsRegion r)
    · obtain ⟨⟨p, q⟩, hzq⟩ := hz
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
      dsimp only [H]
      rw [locallyFiniteClosedInteriorAmbientIsotopy_apply_of_mem _ _ _ _ 1 hzq, hΨ_coset]
      have hz_cov : ((γ : PSL(2, ℝ)))⁻¹ • z ∈ P.pantsCover p := by
        have hmem := interior_subset hzq
        rw [pantsRegion_mk] at hmem
        obtain ⟨w, hw, rfl⟩ := hmem; simpa using hw
      have hfin := hΦ_fin p _ hz_cov
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply] at hfin
      rw [hfin, ← hf_eq γ, smul_inv_smul]
    · have hz' : z ∉ ⋃ r, interior (P.pantsRegion r) := fun h ↦ hz (Set.mem_iUnion.mp h)
      dsimp only [H]
      rw [locallyFiniteClosedInteriorAmbientIsotopy_apply_of_not_mem _ _ _ _ 1 hz']
      have hcov : z ∈ ⋃ r, P.pantsRegion r := by rw [P.iUnion_pantsRegion]; trivial
      obtain ⟨⟨p, q⟩, hmem⟩ := Set.mem_iUnion.1 hcov
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
      have hz_fr : z ∈ frontier (P.pantsRegion ⟨p, QuotientGroup.mk γ⟩) :=
        ⟨subset_closure hmem, fun hi ↦ hz ⟨_, hi⟩⟩
      rw [pantsRegion_mk, ← smul_frontier_eq] at hz_fr
      obtain ⟨w, hw, rfl⟩ := hz_fr
      have hw_cuff : (γ : PSL(2, ℝ)) • w ∈ P.allCuffAxes := by
        have hwA := P.frontier_pantsCover_subset_allCuffAxes p hw
        rw [allCuffAxes_def] at hwA ⊢
        rcases Set.mem_iUnion.1 hwA with ⟨g, h1⟩
        rcases Set.mem_iUnion₂.1 h1 with ⟨r, s, h2⟩
        refine Set.mem_iUnion.2 ⟨γ * g, Set.mem_iUnion₂.2 ⟨r, s, ?_⟩⟩
        rw [Subgroup.coe_mul, mul_smul]; exact Set.smul_mem_smul_set h2
      exact (hf_cuff _ hw_cuff).symm

/-! ### 3. Octagon Fundamental Domain and Pairwise-Disjoint Seam Segments -/

/-- The right-angled hyperbolic octagon fundamental domain `H⁺_p ∪ H⁻_p` of `P.pantsCover p`. -/
def pantsOctagon (P : PantsDecomposition Γ ι) (p : ι) : Set ℍ :=
  P.tileCarrier p false ∪ P.tileCarrier p true

/-- Unfolding lemma for `PantsDecomposition.pantsOctagon`. -/
theorem pantsOctagon_def (P : PantsDecomposition Γ ι) (p : ι) :
    P.pantsOctagon p = P.tileCarrier p false ∪ P.tileCarrier p true := by rfl

/-- `P.pantsOctagon p` is compact. -/
theorem isCompact_pantsOctagon (P : PantsDecomposition Γ ι) (p : ι) :
    IsCompact (P.pantsOctagon p) :=
  (P.isCompact_tileCarrier p false).union (P.isCompact_tileCarrier p true)

/-- The `P.pantsSubgroup p`-translates of `P.pantsOctagon p` tile `P.pantsCover p`. -/
theorem pantsCover_eq_iUnion_pantsOctagon (P : PantsDecomposition Γ ι) (p : ι) :
    P.pantsCover p = ⋃ g : P.pantsSubgroup p, (g.1 : PSL(2, ℝ)) • P.pantsOctagon p := by
  ext z
  simp only [pantsCover_def, pantsOctagon_def, Set.smul_set_union, Set.mem_iUnion, Set.mem_union,
    Bool.exists_bool]

/-- Distinct `P.pantsSubgroup p`-translates of `interior (P.pantsOctagon p)` are disjoint. -/
theorem disjoint_smul_interior_pantsOctagon (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {g₁ g₂ : P.pantsSubgroup p} (hne : g₁ ≠ g₂) :
    Disjoint ((g₁.1 : PSL(2, ℝ)) • interior (P.pantsOctagon p))
      ((g₂.1 : PSL(2, ℝ)) • interior (P.pantsOctagon p)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨w₁, hw₁, rfl⟩ := hz₁
  obtain ⟨w₂, hw₂, h12⟩ := hz₂
  have hw₁_tile : ∃ (b₁ : Bool) (x₁ : (P.hex p).carrier), P.sourceMap ⟨1, p, b₁, x₁⟩ = w₁ := by
    rcases interior_subset hw₁ with hF | hT
    · obtain ⟨x₁, hx₁⟩ := (P.mem_smul_tileCarrier_iff 1 p false w₁).1 (by simpa using hF)
      exact ⟨false, x₁, hx₁⟩
    · obtain ⟨x₁, hx₁⟩ := (P.mem_smul_tileCarrier_iff 1 p true w₁).1 (by simpa using hT)
      exact ⟨true, x₁, hx₁⟩
  obtain ⟨b₁, x₁, hx₁⟩ := hw₁_tile
  have hw₂_tile : ∃ (b₂ : Bool) (x₂ : (P.hex p).carrier), P.sourceMap ⟨1, p, b₂, x₂⟩ = w₂ := by
    rcases interior_subset hw₂ with hF | hT
    · obtain ⟨x₂, hx₂⟩ := (P.mem_smul_tileCarrier_iff 1 p false w₂).1 (by simpa using hF)
      exact ⟨false, x₂, hx₂⟩
    · obtain ⟨x₂, hx₂⟩ := (P.mem_smul_tileCarrier_iff 1 p true w₂).1 (by simpa using hT)
      exact ⟨true, x₂, hx₂⟩
  obtain ⟨b₂, x₂, hx₂⟩ := hw₂_tile
  have hsm₁ : P.sourceMap ⟨g₁.1, p, b₁, x₁⟩ = (g₁.1 : PSL(2, ℝ)) • w₁ := by
    rw [← hx₁, ← P.sourceMap_mul_left, mul_one]
  have hsm₂ : P.sourceMap ⟨g₂.1, p, b₂, x₂⟩ = (g₁.1 : PSL(2, ℝ)) • w₁ := by
    dsimp only at h12
    rw [← h12, ← hx₂, ← P.sourceMap_mul_left, mul_one]
  have hstar_sub : P.starTiles ⟨1, p, b₁, x₁⟩ ⊆ {(1, p, false), (1, p, true)} := by
    rintro ⟨γ, q, b⟩ hmem
    by_contra hnot
    have hnot' : (γ, q, b) ∉ ({(1, p, false), (1, p, true)} : Set (Γ × ι × Bool)) := hnot
    obtain ⟨x_q, hx_q⟩ := (P.mem_starTiles_iff _ _).1 hmem
    have hsm_q : P.sourceMap ⟨γ, q, b, x_q⟩ = w₁ :=
      ((P.sourceMap_eq_iff_mkGlued_eq).2 hx_q).trans hx₁
    have hcl_hex : closure (interior (P.hex q).carrier) = (P.hex q).carrier := by
      simpa [CompactConvexPolygon.carrier_toConvexPolygon] using
        (P.hex q).toConvexPolygon.closure_interior_carrier
    let h_iso : ℍ ≃ₜ ℍ :=
      (if b then (geodesicReflection (P.seam q)).toHomeomorph else Homeomorph.refl ℍ).trans
        (Homeomorph.smul (γ : PSL(2, ℝ)))
    have hw₁_cl : w₁ ∈ closure (h_iso '' interior (P.hex q).carrier) := by
      rw [← h_iso.image_closure, hcl_hex, ← hsm_q]
      refine ⟨x_q.1, x_q.2, ?_⟩
      cases b <;> simp [h_iso, P.sourceMap_false, P.sourceMap_true]
    obtain ⟨y, hy_oct, hy_int⟩ :=
      mem_closure_iff_nhds.1 hw₁_cl (P.pantsOctagon p) (mem_interior_iff_mem_nhds.1 hw₁)
    obtain ⟨v, hv_int, rfl⟩ := hy_int
    have hy_sm : P.sourceMap ⟨γ, q, b, ⟨v, interior_subset hv_int⟩⟩ = h_iso v := by
      cases b <;> simp [h_iso, P.sourceMap_false, P.sourceMap_true]
    rcases hy_oct with hF | hT
    · obtain ⟨u, hu⟩ := (P.mem_smul_tileCarrier_iff 1 p false _).1 (by simpa using hF)
      have hidx := P.tileIdx_mem_starTiles_of_sourceMap_eq (hu.trans hy_sm.symm)
      rw [(P.starTiles_interior γ q b ⟨v, interior_subset hv_int⟩ hv_int).1] at hidx
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hidx
      obtain ⟨h1, h2, h3⟩ := hidx
      exact hnot' (Or.inl (by rw [← h1, ← h2, ← h3]))
    · obtain ⟨u, hu⟩ := (P.mem_smul_tileCarrier_iff 1 p true _).1 (by simpa using hT)
      have hidx := P.tileIdx_mem_starTiles_of_sourceMap_eq (hu.trans hy_sm.symm)
      rw [(P.starTiles_interior γ q b ⟨v, interior_subset hv_int⟩ hv_int).1] at hidx
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hidx
      obtain ⟨h1, h2, h3⟩ := hidx
      exact hnot' (Or.inr (by rw [← h1, ← h2, ← h3]; rfl))
  have hrel : P.sourceMap ⟨g₁.1⁻¹ * g₂.1, p, b₂, x₂⟩ = P.sourceMap ⟨1, p, b₁, x₁⟩ := by
    rw [P.sourceMap_mul_left, hsm₂,
      show ((g₁.1⁻¹ : Γ) : PSL(2, ℝ)) = ((g₁.1 : PSL(2, ℝ)))⁻¹ from rfl, inv_smul_smul, hx₁]
  have hmem := hstar_sub (P.tileIdx_mem_starTiles_of_sourceMap_eq hrel)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have h1 : g₁.1⁻¹ * g₂.1 = 1 := by rcases hmem with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  exact hne (Subtype.ext (eq_of_inv_mul_eq_one h1))

/-- The `k`-th orthogeodesic seam segment of the reference hexagon `P.hex p`. -/
def seamSegment (P : PantsDecomposition Γ ι) (p : ι) (k : Fin 3) : Set ℍ :=
  (P.hex p).side (seamSide k)

/-- Unfolding lemma for `PantsDecomposition.seamSegment`. -/
theorem seamSegment_def (P : PantsDecomposition Γ ι) (p : ι) (k : Fin 3) :
    P.seamSegment p k = (P.hex p).side (seamSide k) := by rfl

/-- Every seam segment is compact. -/
theorem isCompact_seamSegment (P : PantsDecomposition Γ ι) (p : ι) (k : Fin 3) :
    IsCompact (P.seamSegment p k) := by
  rw [seamSegment_def]
  exact ((P.hex p).isCompact_carrier).of_isClosed_subset
    (by simpa [CompactConvexPolygon.side_toConvexPolygon] using
      (P.hex p).toConvexPolygon.isClosed_side (seamSide k))
    ((P.hex p).side_subset_carrier (seamSide k))

/-- Every seam segment is contained in `P.pantsCover p`. -/
theorem seamSegment_subset_pantsCover (P : PantsDecomposition Γ ι) (p : ι) (k : Fin 3) :
    P.seamSegment p k ⊆ P.pantsCover p :=
  ((P.hex p).side_subset_carrier (seamSide k)).trans (P.hex_subset_pantsCover p)

private lemma not_mem_cuffStarSide_partner_of_mem_pantsSubgroup (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) (s : Fin 3) {g₁ g : P.pantsSubgroup p} {u' : ℝ}
    {x : (P.hex p).carrier}
    (hsm : P.sourceMap ⟨g.1, p, false, x⟩ =
      ((g₁.1 * P.glueElt p s : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) u') :
    (g.1, p, false) ∉
      P.cuffStarSide (g₁.1 * P.glueElt p s) (P.partner p s) (P.partnerSlot p s) u' := by
  intro hR
  obtain ⟨hp, ⟨m, hm⟩, _⟩ := P.cuffStarSide_mem_form hR hsm
  have hglue : g₁.1⁻¹ * g.1 =
      P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ m := by
    rw [hm]; simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one]
    group
  have hgen_mem : P.gen (P.partner p s) (P.partnerSlot p s) ∈ P.pantsSubgroup p := by
    rw [← hp]; exact P.gen_mem_pantsSubgroup p (P.partnerSlot p s)
  have hglue_mem : P.glueElt p s ∈ P.pantsSubgroup p := by
    have h1 : P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ m ∈
        P.pantsSubgroup p := hglue ▸ mul_mem (inv_mem g₁.2) g.2
    simpa using mul_mem h1 (inv_mem (zpow_mem hgen_mem m))
  have hne : (interior (P.hex (P.partner p s)).carrier).Nonempty := by
    simpa [CompactConvexPolygon.carrier_toConvexPolygon] using
      (P.hex (P.partner p s)).toConvexPolygon.nonempty_interior_carrier
  obtain ⟨w, hw⟩ := hne
  have hw_L : w ∈ leftHalfPlane (P.axis (P.partner p s) (P.partnerSlot p s)) := by
    have hcl : w ∈ closure (leftHalfPlane (P.axis (P.partner p s) (P.partnerSlot p s))) :=
      P.hex_subset_closure_leftHalfPlane _ _ (interior_subset hw)
    rw [closure_leftHalfPlane] at hcl
    exact hcl.resolve_right fun hrg ↦
      P.tileInterior_disjoint_cuffAxis 1 (P.partner p s) false ⟨w, interior_subset hw⟩ hw
        1 (P.partner p s) (P.partnerSlot p s) (by simpa [P.sourceMap_false] using hrg)
  have hgw_R : (P.glueElt p s : PSL(2, ℝ)) • w ∈ rightHalfPlane (P.axis p s) := by
    rw [← leftHalfPlane_mul_pslS, ← leftHalfPlane_mul_dilation _ (-(P.cuffGlueShift p s)),
      ← P.glueElt_mul_axis_partner, ← smul_leftHalfPlane]
    exact Set.smul_mem_smul_set hw_L
  have hgw_L : (P.glueElt p s : PSL(2, ℝ)) • w ∈ closure (leftHalfPlane (P.axis p s)) := by
    have hw_car : w ∈ P.tileCarrier p false := by
      rw [hp, tileCarrier_def]; exact interior_subset hw
    exact P.pantsTiles_subset_closure_leftHalfPlane p s (P.glueElt p s) hglue_mem false
      (Set.smul_mem_smul_set hw_car)
  exact Set.disjoint_left.1 (disjoint_rightHalfPlane_closure_leftHalfPlane _) hgw_R hgw_L

private lemma tile_false_eq_of_sourceMap_eq_in_pantsSubgroup (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) {g₁ g₂ : P.pantsSubgroup p} {x₁ x₂ : (P.hex p).carrier}
    (h : P.sourceMap ⟨g₁.1, p, false, x₁⟩ = P.sourceMap ⟨g₂.1, p, false, x₂⟩) :
    g₁ = g₂ ∧ x₁ = x₂ := by
  have hstar := P.tileIdx_mem_starTiles_of_sourceMap_eq h.symm
  by_cases hc : ∃ s : Fin 3, (x₁ : ℍ) ∈ (P.hex p).side (cuffSide s)
  · obtain ⟨s, hs⟩ := hc
    obtain ⟨u₀, _, hz_R, hst⟩ := P.starTiles_cuff_union g₁.1 p false x₁ s hs
    have hg₀ : g₁.1 * P.cuffBase p s false = g₁.1 := by simp [cuffBase_def]
    rw [hg₀] at hz_R hst
    have hself := P.tileIdx_mem_starTiles ⟨g₁.1, p, false, x₁⟩
    rw [P.tileIdx_mk] at hself
    rw [hst] at hstar hself
    have hselfL : (g₁.1, p, false) ∈ P.cuffStarSide g₁.1 p s u₀ :=
      hself.resolve_right (P.not_mem_cuffStarSide_partner_of_mem_pantsSubgroup p s hz_R)
    have hstarL : (g₂.1, p, false) ∈ P.cuffStarSide g₁.1 p s u₀ :=
      hstar.resolve_right
        (P.not_mem_cuffStarSide_partner_of_mem_pantsSubgroup p s (h.symm.trans hz_R))
    have hg : g₁ = g₂ := by
      rcases P.cuffStarSide_dichotomy g₁.1 p s u₀ with
        ⟨_, _, _, hstL, _, _, _⟩ | ⟨nF, _, _, _, _, hstL, _, _, _, _⟩
      · rw [hstL] at hselfL hstarL
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hselfL hstarL
        exact Subtype.ext (hselfL.1.trans hstarL.1.symm)
      · rw [hstL] at hselfL hstarL
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hselfL hstarL
        have h1 : g₁.1 = g₁.1 * (P.gen p s) ^ nF :=
          hselfL.elim (fun ha ↦ ha.1) (fun hb ↦ absurd hb.2.2 Bool.false_ne_true)
        have h2 : g₂.1 = g₁.1 * (P.gen p s) ^ nF :=
          hstarL.elim (fun ha ↦ ha.1) (fun hb ↦ absurd hb.2.2 Bool.false_ne_true)
        exact Subtype.ext (h1.trans h2.symm)
    subst hg
    exact ⟨rfl, P.sourceMap_injective_on_tile g₁.1 p false h⟩
  · rcases mem_carrier_six_trichotomy (P.hex p) x₁.2 with hint | hc' | ⟨k, hss⟩
    · rw [(P.starTiles_interior g₁.1 p false x₁ hint).1] at hstar
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hstar
      have hg : g₁ = g₂ := Subtype.ext hstar.1.symm
      subst hg
      exact ⟨rfl, P.sourceMap_injective_on_tile g₁.1 p false h⟩
    · exact (hc hc').elim
    · rw [(P.starTiles_seam_only g₁.1 p false x₁ k hss hc).1] at hstar
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hstar
      have hg : g₁ = g₂ := Subtype.ext (by
        rcases hstar with ⟨h1, _, _⟩ | ⟨_, _, hfalse⟩
        · exact h1.symm
        · exact absurd hfalse Bool.false_ne_true)
      subst hg
      exact ⟨rfl, P.sourceMap_injective_on_tile g₁.1 p false h⟩

/-- Distinct `P.pantsSubgroup p`-translates of a seam segment `P.seamSegment p k` are pairwise
disjoint. -/
theorem disjoint_smul_seamSegment (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) (k : Fin 3) {g₁ g₂ : P.pantsSubgroup p} (hne : g₁ ≠ g₂) :
    Disjoint ((g₁.1 : PSL(2, ℝ)) • P.seamSegment p k)
      ((g₂.1 : PSL(2, ℝ)) • P.seamSegment p k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h12⟩
  have hsm : P.sourceMap ⟨g₁.1, p, false, ⟨w₁, (P.hex p).side_subset_carrier _ hw₁⟩⟩ =
      P.sourceMap ⟨g₂.1, p, false, ⟨w₂, (P.hex p).side_subset_carrier _ hw₂⟩⟩ := by
    simp only [P.sourceMap_false, h12]
  exact hne (P.tile_false_eq_of_sourceMap_eq_in_pantsSubgroup p hsm).1

/-- Any `P.pantsSubgroup p`-translates of distinct seam segments `k₁ ≠ k₂` are disjoint. -/
theorem disjoint_smul_seamSegment_of_ne (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂) (g₁ g₂ : P.pantsSubgroup p) :
    Disjoint ((g₁.1 : PSL(2, ℝ)) • P.seamSegment p k₁)
      ((g₂.1 : PSL(2, ℝ)) • P.seamSegment p k₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h12⟩
  have hsm : P.sourceMap ⟨g₁.1, p, false, ⟨w₁, (P.hex p).side_subset_carrier _ hw₁⟩⟩ =
      P.sourceMap ⟨g₂.1, p, false, ⟨w₂, (P.hex p).side_subset_carrier _ hw₂⟩⟩ := by
    simp only [P.sourceMap_false, h12]
  obtain ⟨_, hx⟩ := P.tile_false_eq_of_sourceMap_eq_in_pantsSubgroup p hsm
  have hw : w₁ = w₂ := congrArg Subtype.val hx
  exact Set.disjoint_left.1 (disjoint_seamSide (P.hex p) hne) hw₁ (hw ▸ hw₂)

end PantsDecomposition

end TauCeti.UpperHalfPlane
