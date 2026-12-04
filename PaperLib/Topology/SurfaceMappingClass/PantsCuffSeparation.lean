module

public import PaperLib.Topology.SurfaceMappingClass.HexagonRealization
public import PaperLib.Topology.SurfaceMappingClass.KleinDisk
public import PaperLib.Topology.SurfaceMappingClass.PantsCuffStar

import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.LocallyFinite

/-!
# Cuff Axis Separation, Exact Stabilizers, and Locally-Finite Hexagonal Tiling

Given a discrete subgroup `Γ ≤ PSL(2, ℝ)` and a hyperbolic pants decomposition
`P : PantsDecomposition Γ ι` (`[Fintype ι] [Nonempty ι]`), this module uses the global
homeomorphism `P.sourceHomeomorph : P.GluedSpace ≃ₜ ℍ` from `HexagonRealization` to establish:

1. **Klein-disk half-plane convexity**:
   - `convex_klein_leftHalfPlane`, `isPreconnected_iInter_leftHalfPlane`.
2. **Tile carriers and local finiteness**:
   - `PantsDecomposition.tileCarrier`, `mem_smul_tileCarrier_iff`, `isCompact_tileCarrier`,
     `sourceMap_eq_iff_mkGlued_eq`, `surjective_sourceMap`, `sourceMap_mul_left`,
     `tileIdx_mem_starTiles_of_sourceMap_eq`, `locallyFinite_tiles`, `isClosed_tileUnion`,
     `mem_interior_tileUnion_of_starTiles_subset`.
3. **Cuff orbit separation and exact stabilizers**:
   - `cuffStarSide_mem_form`, `cuff_axis_inter_dichotomy`, `cuff_axis_eq_of_inter`,
     `mem_zpowers_gen_iff_smul_axis_and_leftHalfPlane`,
     `cuff_axis_stabilizer_eq_zpowers`, and uniform positive separation
     `exists_pos_dist_distinct_cuff_axes`.
-/

public section

noncomputable section

open Metric Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-- Left hyperbolic half-planes map to convex sets in the Klein disk. -/
theorem convex_klein_leftHalfPlane (g : PSL(2, ℝ)) :
    Convex ℝ ((fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' leftHalfPlane g) := by
  rw [image_kleinHomeomorph_leftHalfPlane]
  have hball : Convex ℝ (Metric.ball (0 : ℂ) 1) := convex_ball 0 1
  set v : ℂ := (cayleyBoundary (g • (OnePoint.infty : OnePoint ℝ)) : ℂ) -
    (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
  set a : ℂ := (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
  have hhalf : Convex ℝ {u : ℂ | 0 < TauCeti.cross2 v (u - a)} := by
    intro u₁ hu₁ u₂ hu₂ t₁ t₂ ht₁ ht₂ hsum
    change 0 < TauCeti.cross2 v ((t₁ • u₁ + t₂ • u₂) - a)
    have hlin : (t₁ • u₁ + t₂ • u₂) - a = t₁ • (u₁ - a) + t₂ • (u₂ - a) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul]
    rw [hlin]
    have hcross : TauCeti.cross2 v (t₁ • (u₁ - a) + t₂ • (u₂ - a)) =
        t₁ * TauCeti.cross2 v (u₁ - a) + t₂ * TauCeti.cross2 v (u₂ - a) := by
      simp only [TauCeti.cross2_def, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hcross]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
    · have ht₂' : t₂ = 1 := by linarith
      subst ht₂'; simpa using hu₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ht₁' hu₁) (mul_nonneg ht₂ (le_of_lt hu₂))
  exact hball.inter hhalf

/-- Any intersection of open hyperbolic left half-planes is preconnected. -/
theorem isPreconnected_iInter_leftHalfPlane {α : Type*} (g : α → PSL(2, ℝ)) :
    IsPreconnected (⋂ i : α, leftHalfPlane (g i)) := by
  let k : ℍ → ℂ := fun z ↦ (kleinHomeomorph z : ℂ)
  have hinj : Function.Injective k := Subtype.val_injective.comp kleinHomeomorph.injective
  have hconv : Convex ℝ (k '' ⋂ i : α, leftHalfPlane (g i)) := by
    by_cases hne : Nonempty α
    · have heq : k '' ⋂ i : α, leftHalfPlane (g i) = ⋂ i : α, k '' leftHalfPlane (g i) := by
        ext u
        simp only [Set.mem_image, Set.mem_iInter]
        constructor
        · rintro ⟨z, hz, rfl⟩ i; exact ⟨z, hz i, rfl⟩
        · intro h
          obtain ⟨i₀⟩ := hne
          obtain ⟨z, _, rfl⟩ := h i₀
          exact ⟨z, fun i ↦ by obtain ⟨z', hz', hzz⟩ := h i; exact hinj hzz ▸ hz', rfl⟩
      rw [heq]; exact convex_iInter fun i ↦ convex_klein_leftHalfPlane (g i)
    · have huniv : (⋂ i : α, leftHalfPlane (g i)) = Set.univ := by
        ext z; simp [not_nonempty_iff.1 hne]
      rw [huniv]
      have hball : k '' Set.univ = Metric.ball (0 : ℂ) 1 := by
        ext u
        simp only [Set.mem_image, Set.mem_univ, true_and, k]
        exact ⟨by rintro ⟨z, rfl⟩; exact (kleinHomeomorph z).2,
          fun hu ↦ ⟨kleinHomeomorph.symm ⟨u, hu⟩,
            congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu⟩)⟩⟩
      rw [hball]; exact convex_ball 0 1
  have hconn_k : IsPreconnected (k '' ⋂ i : α, leftHalfPlane (g i)) := hconv.isPreconnected
  have hconn_ball : IsPreconnected (kleinHomeomorph '' ⋂ i : α, leftHalfPlane (g i)) := by
    intro U V hU hV hsub hneU hneV
    rw [isOpen_induced_iff] at hU hV
    obtain ⟨U', hU', rfl⟩ := hU
    obtain ⟨V', hV', rfl⟩ := hV
    have hsub' : k '' (⋂ i : α, leftHalfPlane (g i)) ⊆ U' ∪ V' := by
      rintro _ ⟨z, hz, rfl⟩
      exact hsub ⟨z, hz, rfl⟩
    have hneU' : (k '' (⋂ i : α, leftHalfPlane (g i)) ∩ U').Nonempty := by
      obtain ⟨_, ⟨z, hz, rfl⟩, hu⟩ := hneU; exact ⟨k z, ⟨z, hz, rfl⟩, hu⟩
    have hneV' : (k '' (⋂ i : α, leftHalfPlane (g i)) ∩ V').Nonempty := by
      obtain ⟨_, ⟨z, hz, rfl⟩, hv⟩ := hneV; exact ⟨k z, ⟨z, hz, rfl⟩, hv⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hu, hv⟩ := hconn_k U' V' hU' hV' hsub' hneU' hneV'
    exact ⟨kleinHomeomorph z, ⟨z, hz, rfl⟩, hu, hv⟩
  have himg := hconn_ball.image kleinHomeomorph.symm kleinHomeomorph.symm.continuous.continuousOn
  rwa [← Set.image_comp, show ⇑kleinHomeomorph.symm ∘ ⇑kleinHomeomorph = id from
    funext kleinHomeomorph.symm_apply_apply, Set.image_id] at himg

/-! ### 1. Tile Carriers, Source Homeomorphism Transfer, and Local Finiteness -/

namespace PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Reference hyperbolic tile carrier in `ℍ` for pants `p` and reflection bit `b`:
`(P.hex p).carrier` for `b = false`, and its reflection across `P.seam p` for `b = true`. -/
def tileCarrier (P : PantsDecomposition Γ ι) (p : ι) (b : Bool) : Set ℍ :=
  if b then geodesicReflection (P.seam p) '' (P.hex p).carrier else (P.hex p).carrier

/-- Unfolding lemma for `PantsDecomposition.tileCarrier`. -/
theorem tileCarrier_def (P : PantsDecomposition Γ ι) (p : ι) (b : Bool) :
    P.tileCarrier p b =
      if b then geodesicReflection (P.seam p) '' (P.hex p).carrier else (P.hex p).carrier := by
  rfl

/-- Left-multiplication equivariance of `P.sourceMap` on explicit tile tuples. -/
theorem sourceMap_mul_left (P : PantsDecomposition Γ ι) (γ g : Γ) (p : ι) (b : Bool)
    (x : (P.hex p).carrier) :
    P.sourceMap ⟨γ * g, p, b, x⟩ = (γ : PSL(2, ℝ)) • P.sourceMap ⟨g, p, b, x⟩ := by
  simpa [P.tileSmul_def] using P.sourceMap_tileSmul γ ⟨g, p, b, x⟩

/-- Membership in a translated tile carrier is equivalent to lying in the image of `P.sourceMap`
on that tile. -/
theorem mem_smul_tileCarrier_iff (P : PantsDecomposition Γ ι) (γ : Γ) (p : ι) (b : Bool) (z : ℍ) :
    z ∈ (γ : PSL(2, ℝ)) • P.tileCarrier p b ↔
      ∃ x : (P.hex p).carrier, P.sourceMap ⟨γ, p, b, x⟩ = z := by
  cases b
  · simp only [tileCarrier_def, Bool.false_eq_true, ↓reduceIte, Set.mem_smul_set]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, P.sourceMap_false γ p ⟨w, hw⟩⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, (P.sourceMap_false γ p x).symm⟩
  · simp only [tileCarrier_def, ↓reduceIte, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨⟨w, hw⟩, P.sourceMap_true γ p ⟨w, hw⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨geodesicReflection (P.seam p) x.1, ⟨x.1, x.2, rfl⟩, (P.sourceMap_true γ p x).symm⟩

/-- Every reference tile carrier is compact. -/
theorem isCompact_tileCarrier (P : PantsDecomposition Γ ι) (p : ι) (b : Bool) :
    IsCompact (P.tileCarrier p b) := by
  rw [tileCarrier_def]
  cases b
  · exact (P.hex p).isCompact_carrier
  · exact (P.hex p).isCompact_carrier.image (geodesicReflection (P.seam p)).continuous

/-- Two tiles map to the same point in `ℍ` under `P.sourceMap` iff they represent the same point
of `P.GluedSpace`. -/
theorem sourceMap_eq_iff_mkGlued_eq (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    {t₁ t₂ : P.Tile} : P.sourceMap t₁ = P.sourceMap t₂ ↔ P.mkGlued t₁ = P.mkGlued t₂ := by
  rw [← P.sourceHomeomorph_mkGlued t₁, ← P.sourceHomeomorph_mkGlued t₂]
  exact P.sourceHomeomorph.injective.eq_iff

/-- `P.sourceMap : P.Tile → ℍ` is surjective. -/
theorem surjective_sourceMap (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] :
    Function.Surjective P.sourceMap := fun z ↦ by
  obtain ⟨t, ht⟩ := Quot.exists_rep (P.sourceHomeomorph.symm z)
  refine ⟨t, ?_⟩
  rw [← P.sourceHomeomorph_mkGlued, P.mkGlued_def, ht, Homeomorph.apply_symm_apply]

/-- If `P.sourceMap ⟨γ, p, b, x⟩ = P.sourceMap t`, then `(γ, p, b) ∈ P.starTiles t`. -/
theorem tileIdx_mem_starTiles_of_sourceMap_eq (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    {t : P.Tile} {γ : Γ} {p : ι} {b : Bool} {x : (P.hex p).carrier}
    (h : P.sourceMap ⟨γ, p, b, x⟩ = P.sourceMap t) : (γ, p, b) ∈ P.starTiles t :=
  (P.mem_starTiles_iff t (γ, p, b)).2 ⟨x, (P.sourceMap_eq_iff_mkGlued_eq).1 h⟩

/-- The full family of hexagonal tiles `idx ↦ (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2`
is locally finite in `ℍ`. -/
theorem locallyFinite_tiles (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] :
    LocallyFinite
      (fun idx : Γ × ι × Bool ↦ (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2) := by
  have hcomp : IsCompact (⋃ pb : ι × Bool, P.tileCarrier pb.1 pb.2) :=
    isCompact_iUnion fun pb ↦ P.isCompact_tileCarrier pb.1 pb.2
  have hloc : LocallyFinite
      (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • ⋃ pb : ι × Bool, P.tileCarrier pb.1 pb.2) :=
    locallyFinite_smul_of_isCompact hcomp
  intro z
  obtain ⟨V, hV, hfin⟩ := hloc z
  refine ⟨V, hV, (hfin.prod (Set.finite_univ (α := ι × Bool))).subset ?_⟩
  rintro ⟨γ, p, b⟩ ⟨w, hw, hwV⟩
  exact ⟨⟨w, Set.smul_set_mono
    (Set.subset_iUnion (fun pb : ι × Bool ↦ P.tileCarrier pb.1 pb.2) (p, b)) hw, hwV⟩, trivial⟩

/-- Any union of hexagonal tiles indexed by a subset `S : Set (Γ × ι × Bool)` is closed in `ℍ`. -/
theorem isClosed_tileUnion (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (S : Set (Γ × ι × Bool)) :
    IsClosed (⋃ idx ∈ S, (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2) := by
  rw [Set.biUnion_eq_iUnion]
  exact (P.locallyFinite_tiles.comp_injective Subtype.val_injective).isClosed_iUnion fun idx ↦
    ((P.isCompact_tileCarrier idx.1.2.1 idx.1.2.2).image
      (continuous_const_smul (idx.1.1 : PSL(2, ℝ)))).isClosed

/-- If `P.sourceMap t = z` and every tile index in `P.starTiles t` belongs to `S`, then `z` lies in
the interior of the union of tiles indexed by `S`. -/
theorem mem_interior_tileUnion_of_starTiles_subset (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    {S : Set (Γ × ι × Bool)} {t : P.Tile} (hsub : P.starTiles t ⊆ S) :
    P.sourceMap t ∈ interior (⋃ idx ∈ S, (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2) := by
  let E_compl : Set ℍ := ⋃ idx ∈ Sᶜ, (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2
  have hopen : IsOpen E_complᶜ := (P.isClosed_tileUnion Sᶜ).isOpen_compl
  have hmem : P.sourceMap t ∈ E_complᶜ := by
    intro h
    rcases Set.mem_iUnion₂.1 h with ⟨⟨γ, p, b⟩, hnotS, hz⟩
    obtain ⟨x, hx⟩ := (P.mem_smul_tileCarrier_iff γ p b _).1 hz
    exact hnotS (hsub (P.tileIdx_mem_starTiles_of_sourceMap_eq hx))
  have hsubE : E_complᶜ ⊆ ⋃ idx ∈ S, (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2 := by
    intro w hw
    obtain ⟨⟨γ, p, b, x⟩, rfl⟩ := P.surjective_sourceMap w
    by_cases hS : (γ, p, b) ∈ S
    · exact Set.mem_iUnion₂.2 ⟨(γ, p, b), hS, (P.mem_smul_tileCarrier_iff γ p b _).2 ⟨x, rfl⟩⟩
    · exact (hw (Set.mem_iUnion₂.2
        ⟨(γ, p, b), hS, (P.mem_smul_tileCarrier_iff γ p b _).2 ⟨x, rfl⟩⟩)).elim
  exact mem_interior.2 ⟨E_complᶜ, hsubE, hopen, hmem⟩

/-! ### 2. Cuff Orbit Separation and Exact Stabilizers -/

/-- Any tile `(γ, p, b)` in `P.cuffStarSide g_ref q sq w₀` mapping `x` to
`g_ref • geodesicLine (P.axis q sq) w₀` has `p = q`, `γ = g_ref * gen^n * (cuffBase)⁻¹`,
and `x ∈ (P.hex p).side (cuffSide sq)`. -/
theorem cuffStarSide_mem_form (P : PantsDecomposition Γ ι)
    {g_ref : Γ} {q : ι} {sq : Fin 3} {w₀ : ℝ} {γ : Γ} {p : ι} {b : Bool}
    {x : (P.hex p).carrier}
    (hmem : (γ, p, b) ∈ P.cuffStarSide g_ref q sq w₀)
    (hsm : P.sourceMap ⟨γ, p, b, x⟩ = (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) :
    p = q ∧ (∃ n : ℤ, γ = g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹) ∧
      (x : ℍ) ∈ (P.hex p).side (cuffSide sq) := by
  rcases P.cuffStarSide_dichotomy g_ref q sq w₀ with
    ⟨n, b₀, x₀, hstar, hx₀_cuff, _, hx₀_sm⟩ |
    ⟨nF, nT, k, x₀, hshift, hstar, hx₀_cuff, hx₀_seam, _, hx₀_sm⟩
  · rw [hstar] at hmem
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨hγ, hp, hb⟩ := hmem
    subst hp; subst hb; subst hγ
    have hx : x = x₀ := P.sourceMap_injective_on_tile _ p b (hsm.trans hx₀_sm.symm)
    exact ⟨rfl, ⟨n, rfl⟩, hx ▸ hx₀_cuff⟩
  · rw [hstar] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hγ, hp, hb⟩ | ⟨hγ, hp, hb⟩
    · subst hp; subst hb; subst hγ
      have hx : x = x₀ := P.sourceMap_injective_on_tile _ p false (hsm.trans hx₀_sm.symm)
      refine ⟨rfl, ⟨nF, ?_⟩, hx ▸ hx₀_cuff⟩
      simp [cuffBase_def]
    · subst hp; subst hb; subst hγ
      have hx₀_smT : P.sourceMap ⟨g_ref * (P.gen p sq) ^ nF * P.seamShift p k, p, true, x₀⟩ =
          (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis p sq) w₀ := by
        rw [← P.sourceMap_eq_of_tileStep (P.tileStep_seam _ p k x₀ hx₀_seam)]; exact hx₀_sm
      have hx : x = x₀ := P.sourceMap_injective_on_tile _ p true (hsm.trans hx₀_smT.symm)
      exact ⟨rfl, ⟨nT, hshift⟩, hx ▸ hx₀_cuff⟩

private lemma gen_zpow_mul_glueElt (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3) (n : ℤ) :
    (P.gen p s) ^ n * P.glueElt p s =
      P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ (-n) := by
  have hpow : P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ (-n) *
      (P.glueElt p s)⁻¹ = (P.gen p s) ^ n := by
    rw [← conj_zpow]
    simpa [inv_zpow'] using congrArg (· ^ (-n)) (P.glueElt_conj_gen p s)
  calc (P.gen p s) ^ n * P.glueElt p s
      = (P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ (-n) *
          (P.glueElt p s)⁻¹) * P.glueElt p s := by rw [hpow]
    _ = P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ (-n) := by group

/-- **Cuff axis intersection dichotomy**: if two translates of cuff axes intersect at even one
point, then either they come from the same cuff slot with relative group element in
`Subgroup.zpowers (P.gen p₁ s₁)`, or they come from partner cuff slots with relative group element
in `P.glueElt p₁ s₁ * Subgroup.zpowers (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁))`. -/
theorem cuff_axis_inter_dichotomy (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    {γ₁ γ₂ : Γ} {p₁ p₂ : ι} {s₁ s₂ : Fin 3}
    (h : (((γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁))) ∩
          ((γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)))).Nonempty) :
    (p₂ = p₁ ∧ s₂ = s₁ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (P.gen p₁ s₁)) ∨
    (p₂ = P.partner p₁ s₁ ∧ s₂ = P.partnerSlot p₁ s₁ ∧
      (γ₁ * P.glueElt p₁ s₁)⁻¹ * γ₂ ∈
        Subgroup.zpowers (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁))) := by
  obtain ⟨z, ⟨_, ⟨u₁, rfl⟩, hz₁⟩, ⟨_, ⟨u₂, rfl⟩, hz₂⟩⟩ := h
  obtain ⟨n₁, b₁, x₁, hx₁, hsm₁⟩ := P.exists_cuff_cover p₁ s₁ u₁
  obtain ⟨n₂, b₂, x₂, hx₂, hsm₂⟩ := P.exists_cuff_cover p₂ s₂ u₂
  let g₁ : Γ := γ₁ * ((P.gen p₁ s₁) ^ n₁ * (P.cuffBase p₁ s₁ b₁)⁻¹)
  let g₂ : Γ := γ₂ * ((P.gen p₂ s₂) ^ n₂ * (P.cuffBase p₂ s₂ b₂)⁻¹)
  have h1 : P.sourceMap ⟨g₁, p₁, b₁, x₁⟩ = z := by
    dsimp only [g₁]; rw [P.sourceMap_mul_left, hsm₁]; exact hz₁
  have h2 : P.sourceMap ⟨g₂, p₂, b₂, x₂⟩ = z := by
    dsimp only [g₂]; rw [P.sourceMap_mul_left, hsm₂]; exact hz₂
  have hstar_mem : (g₂, p₂, b₂) ∈ P.starTiles ⟨g₁, p₁, b₁, x₁⟩ :=
    P.tileIdx_mem_starTiles_of_sourceMap_eq (h2.trans h1.symm)
  obtain ⟨u₀, hz_L, hz_R, hstar_eq⟩ := P.starTiles_cuff_union g₁ p₁ b₁ x₁ s₁ hx₁
  rw [hstar_eq] at hstar_mem
  have hg₀ : g₁ * P.cuffBase p₁ s₁ b₁ = γ₁ * (P.gen p₁ s₁) ^ n₁ := by
    dsimp only [g₁]; group
  rcases hstar_mem with hL | hR
  · obtain ⟨hp, ⟨m, hg₂_eq⟩, hx₂_s₁⟩ :=
      P.cuffStarSide_mem_form hL (h2.trans (h1.symm.trans hz_L))
    subst hp
    have hs : s₂ = s₁ := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex p₂) hne) hx₂ hx₂_s₁
    subst hs
    left
    refine ⟨rfl, rfl, Subgroup.mem_zpowers_iff.2 ⟨n₁ + m - n₂, ?_⟩⟩
    have hmul : g₂ * P.cuffBase p₂ s₂ b₂ = g₁ * P.cuffBase p₂ s₂ b₁ * (P.gen p₂ s₂) ^ m := by
      rw [hg₂_eq]; group
    have hmul' : γ₂ * (P.gen p₂ s₂) ^ n₂ = γ₁ * (P.gen p₂ s₂) ^ n₁ * (P.gen p₂ s₂) ^ m := by
      rw [← hg₀, ← hmul]; dsimp only [g₂]; group
    calc (P.gen p₂ s₂) ^ (n₁ + m - n₂)
        = (P.gen p₂ s₂) ^ n₁ * (P.gen p₂ s₂) ^ m * ((P.gen p₂ s₂) ^ n₂)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg]
      _ = γ₁⁻¹ * (γ₁ * (P.gen p₂ s₂) ^ n₁ * (P.gen p₂ s₂) ^ m) * ((P.gen p₂ s₂) ^ n₂)⁻¹ := by
          group
      _ = γ₁⁻¹ * (γ₂ * (P.gen p₂ s₂) ^ n₂) * ((P.gen p₂ s₂) ^ n₂)⁻¹ := by rw [hmul']
      _ = γ₁⁻¹ * γ₂ := by group
  · obtain ⟨hp, ⟨m, hg₂_eq⟩, hx₂_s'⟩ :=
      P.cuffStarSide_mem_form hR (h2.trans (h1.symm.trans hz_R))
    subst hp
    have hs : s₂ = P.partnerSlot p₁ s₁ := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex (P.partner p₁ s₁)) hne) hx₂ hx₂_s'
    subst hs
    right
    refine ⟨rfl, rfl, Subgroup.mem_zpowers_iff.2 ⟨-n₁ + m - n₂, ?_⟩⟩
    have hmul : g₂ * P.cuffBase (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) b₂ =
        g₁ * P.cuffBase p₁ s₁ b₁ * P.glueElt p₁ s₁ *
          (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m := by
      rw [hg₂_eq]; group
    have hmul' : γ₂ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ n₂ =
        γ₁ * P.glueElt p₁ s₁ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-n₁) *
          (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m := by
      calc γ₂ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ n₂
          = g₂ * P.cuffBase (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) b₂ := by dsimp only [g₂]; group
        _ = γ₁ * (P.gen p₁ s₁) ^ n₁ * P.glueElt p₁ s₁ *
              (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m := by rw [hmul, hg₀]
        _ = γ₁ * ((P.gen p₁ s₁) ^ n₁ * P.glueElt p₁ s₁) *
              (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m := by group
        _ = γ₁ * P.glueElt p₁ s₁ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-n₁) *
              (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m := by
            rw [P.gen_zpow_mul_glueElt p₁ s₁ n₁]; group
    calc (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-n₁ + m - n₂)
        = (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-n₁) *
            (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m *
            ((P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ n₂)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg _ n₂]
      _ = (γ₁ * P.glueElt p₁ s₁)⁻¹ *
            (γ₁ * P.glueElt p₁ s₁ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-n₁) *
              (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ m) *
            ((P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ n₂)⁻¹ := by group
      _ = (γ₁ * P.glueElt p₁ s₁)⁻¹ *
            (γ₂ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ n₂) *
            ((P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ n₂)⁻¹ := by rw [hmul']
      _ = (γ₁ * P.glueElt p₁ s₁)⁻¹ * γ₂ := by group

/-- Powers of `P.gen p s` preserve the cuff axis `Set.range (geodesicLine (P.axis p s))`. -/
theorem gen_zpow_smul_range_axis (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3) (k : ℤ) :
    (((P.gen p s) ^ k : Γ) : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) =
      Set.range (geodesicLine (P.axis p s)) := by
  ext z
  simp only [Set.mem_smul_set, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u + k * translationLength (P.isHyperbolic p s),
      (P.gen_zpow_smul_geodesicLine_axis p s k u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨geodesicLine (P.axis p s) (u - k * translationLength (P.isHyperbolic p s)),
      ⟨_, rfl⟩, ?_⟩
    rw [P.gen_zpow_smul_geodesicLine_axis p s k, sub_add_cancel]

/-- Two translates of cuff axes that intersect at any point are equal. -/
theorem cuff_axis_eq_of_inter (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    {γ₁ γ₂ : Γ} {p₁ p₂ : ι} {s₁ s₂ : Fin 3}
    (h : (((γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁))) ∩
          ((γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)))).Nonempty) :
    (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)) =
      (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)) := by
  rcases P.cuff_axis_inter_dichotomy h with ⟨rfl, rfl, hk⟩ | ⟨rfl, rfl, hk⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
    have hγ₂ : γ₂ = γ₁ * (P.gen p₂ s₂) ^ k := by rw [hk]; group
    rw [hγ₂, Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_range_axis]
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
    have hγ₂ : γ₂ = γ₁ * P.glueElt p₁ s₁ *
        (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ k := by
      rw [hk]; group
    rw [hγ₂, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, P.gen_zpow_smul_range_axis]
    have hrg : (P.glueElt p₁ s₁ : PSL(2, ℝ)) •
          Set.range (geodesicLine (P.axis (P.partner p₁ s₁) (P.partnerSlot p₁ s₁))) =
        Set.range (geodesicLine (P.axis p₁ s₁)) := by
      rw [← (P.glueElt_smul_axis_range p₁ s₁).1]
      ext z; simp
    rw [hrg]

/-- An element `γ : Γ` belongs to `Subgroup.zpowers (P.gen p s)` iff it preserves both the cuff
axis `P.axis p s` and its left half-plane `leftHalfPlane (P.axis p s)`. -/
theorem mem_zpowers_gen_iff_smul_axis_and_leftHalfPlane (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) (s : Fin 3) (γ : Γ) :
    γ ∈ Subgroup.zpowers (P.gen p s) ↔
      (γ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) =
        Set.range (geodesicLine (P.axis p s)) ∧
      (γ : PSL(2, ℝ)) • leftHalfPlane (P.axis p s) = leftHalfPlane (P.axis p s) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    exact ⟨P.gen_zpow_smul_range_axis p s k, P.gen_zpow_smul_leftHalfPlane p s k⟩
  · rintro ⟨hax, hlhp⟩
    have hinter : (((1 : Γ) : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) ∩
        ((γ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)))).Nonempty := by
      rw [Subgroup.coe_one, one_smul, hax, Set.inter_self]
      exact Set.range_nonempty _
    rcases P.cuff_axis_inter_dichotomy hinter with ⟨_, _, hk⟩ | ⟨hp, hs, hk⟩
    · simpa using hk
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hγ : γ = P.glueElt p s * (P.gen (P.partner p s) (P.partnerSlot p s)) ^ k := by
        rw [hk]; group
      have hR : (γ : PSL(2, ℝ)) • leftHalfPlane (P.axis p s) = rightHalfPlane (P.axis p s) := by
        have hl1 : leftHalfPlane (P.axis p s) =
            leftHalfPlane (P.axis (P.partner p s) (P.partnerSlot p s)) := by
          rw [← hp, ← hs]
        rw [hl1, hγ, Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_leftHalfPlane,
          smul_leftHalfPlane, P.glueElt_mul_axis_partner, leftHalfPlane_mul_dilation,
          leftHalfPlane_mul_pslS]
      exact (rightHalfPlane_ne_leftHalfPlane (P.axis p s) (hR.symm.trans hlhp)).elim

/-- **Exact cuff-axis stabilizer**: if no cuff is self-glued to the same slot
(`∀ p s, (P.partner p s, P.partnerSlot p s) ≠ (p, s)`), then the full stabilizer in `Γ` of the
geodesic `P.axis p s` is `Subgroup.zpowers (P.gen p s)`. -/
theorem cuff_axis_stabilizer_eq_zpowers (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (hnoSelf : ∀ p s, (P.partner p s, P.partnerSlot p s) ≠ (p, s))
    (p : ι) (s : Fin 3) (γ : Γ) :
    (γ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) =
      Set.range (geodesicLine (P.axis p s)) ↔ γ ∈ Subgroup.zpowers (P.gen p s) := by
  constructor
  · intro hax
    have hinter : (((1 : Γ) : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) ∩
        ((γ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)))).Nonempty := by
      rw [Subgroup.coe_one, one_smul, hax, Set.inter_self]
      exact Set.range_nonempty _
    rcases P.cuff_axis_inter_dichotomy hinter with ⟨_, _, hk⟩ | ⟨hp, hs, _⟩
    · simpa using hk
    · exact (hnoSelf p s (Prod.ext hp.symm hs.symm)).elim
  · intro h
    exact ((P.mem_zpowers_gen_iff_smul_axis_and_leftHalfPlane p s γ).1 h).1

private def cuffStripTiles (P : PantsDecomposition Γ ι) (g₀ : Γ) (p : ι) (s : Fin 3) :
    Set (Γ × ι × Bool) :=
  {idx | (∃ (n : ℤ) (b : Bool),
      idx = (g₀ * (P.gen p s) ^ n * (P.cuffBase p s b)⁻¹, p, b)) ∨
    (∃ (n : ℤ) (b : Bool),
      idx = (g₀ * P.glueElt p s *
        (P.gen (P.partner p s) (P.partnerSlot p s)) ^ n *
        (P.cuffBase (P.partner p s) (P.partnerSlot p s) b)⁻¹,
        P.partner p s, b))}

private lemma seamShift_cuff_compat (P : PantsDecomposition Γ ι) (q : ι) (sq k : Fin 3)
    (hne : oppCuff k ≠ sq) (n : ℤ) :
    ∃ n' : ℤ, (P.gen q sq) ^ n * P.seamShift q k =
      (P.gen q sq) ^ n' * (P.cuffBase q sq true)⁻¹ := by
  have hmul : P.gen q 2 * P.gen q 1 * P.gen q 0 = 1 := P.mul_eq_one q
  fin_cases k <;> fin_cases sq <;> dsimp only at hne ⊢
  · exact ⟨n, by simp [seamShift_def, cuffBase_def]⟩
  · exact ⟨n, by simp [seamShift_def, cuffBase_def]⟩
  · exact (hne (by simp [oppCuff_def])).elim
  · exact (hne (by simp [oppCuff_def])).elim
  · exact ⟨n + 1, by simp [seamShift_def, cuffBase_def, zpow_add_one]⟩
  · refine ⟨n - 1, ?_⟩
    have hg1 : P.gen q 1 = (P.gen q 2)⁻¹ * (P.gen q 0)⁻¹ := by
      calc P.gen q 1
          = (P.gen q 2)⁻¹ * (P.gen q 2 * P.gen q 1 * P.gen q 0) * (P.gen q 0)⁻¹ := by group
        _ = (P.gen q 2)⁻¹ * 1 * (P.gen q 0)⁻¹ := by rw [hmul]
        _ = (P.gen q 2)⁻¹ * (P.gen q 0)⁻¹ := by group
    simp only [seamShift_def, cuffBase_def]
    change (P.gen q 2) ^ n * P.gen q 1 = (P.gen q 2) ^ (n - 1) * (P.gen q 0)⁻¹
    rw [hg1, sub_eq_add_neg, zpow_add, zpow_neg_one]; group
  · refine ⟨n - 1, ?_⟩
    simp only [seamShift_def, cuffBase_def]
    change (P.gen q 0) ^ n * (P.gen q 0)⁻¹ = (P.gen q 0) ^ (n - 1) * (1 : Γ)⁻¹
    rw [inv_one, mul_one, sub_eq_add_neg, zpow_add, zpow_neg_one]
  · exact (hne (by simp [oppCuff_def])).elim
  · exact ⟨n, by simp [seamShift_def, cuffBase_def]⟩

private lemma seamShift_cuff_compat_inv (P : PantsDecomposition Γ ι) (q : ι) (sq k : Fin 3)
    (hne : oppCuff k ≠ sq) (n : ℤ) :
    ∃ n' : ℤ, (P.gen q sq) ^ n * (P.cuffBase q sq true)⁻¹ * (P.seamShift q k)⁻¹ =
      (P.gen q sq) ^ n' := by
  have hmul : P.gen q 2 * P.gen q 1 * P.gen q 0 = 1 := P.mul_eq_one q
  fin_cases k <;> fin_cases sq <;> dsimp only at hne ⊢
  · exact ⟨n, by simp [seamShift_def, cuffBase_def]⟩
  · exact ⟨n, by simp [seamShift_def, cuffBase_def]⟩
  · exact (hne (by simp [oppCuff_def])).elim
  · exact (hne (by simp [oppCuff_def])).elim
  · exact ⟨n - 1, by simp [seamShift_def, cuffBase_def, sub_eq_add_neg, zpow_add]⟩
  · refine ⟨n + 1, ?_⟩
    have hg01 : (P.gen q 0)⁻¹ * (P.gen q 1)⁻¹ = P.gen q 2 := by
      calc (P.gen q 0)⁻¹ * (P.gen q 1)⁻¹
          = (P.gen q 2 * P.gen q 1 * P.gen q 0)⁻¹ * P.gen q 2 := by group
        _ = (1 : Γ)⁻¹ * P.gen q 2 := by rw [hmul]
        _ = P.gen q 2 := by group
    simp only [seamShift_def, cuffBase_def]
    change (P.gen q 2) ^ n * (P.gen q 0)⁻¹ * (P.gen q 1)⁻¹ = (P.gen q 2) ^ (n + 1)
    rw [mul_assoc, hg01, zpow_add_one]
  · exact ⟨n + 1, by simp [seamShift_def, cuffBase_def, zpow_add_one]⟩
  · exact (hne (by simp [oppCuff_def])).elim
  · exact ⟨n, by simp [seamShift_def, cuffBase_def]⟩

private lemma infDist_sourceMap_cuffStrip (P : PantsDecomposition Γ ι) (g_ref : Γ) (q : ι)
    (sq : Fin 3) (n : ℤ) (b : Bool) (x : (P.hex q).carrier) :
    Metric.infDist
        (P.sourceMap ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩)
        ((g_ref : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis q sq))) =
      Metric.infDist (x : ℍ) (Set.range (geodesicLine (P.axis q sq))) := by
  have hL : (g_ref : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis q sq)) =
      ((g_ref * (P.gen q sq) ^ n : Γ) : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis q sq)) := by
    rw [Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_range_axis]
  rw [hL]
  have hiso : ∀ (h : PSL(2, ℝ)) (z : ℍ) (S : Set ℍ),
      Metric.infDist (h • z) (h • S) = Metric.infDist z S := fun h z S ↦ by
    have hsm : h • S = (fun y : ℍ ↦ h • y) '' S := rfl
    rw [hsm]
    exact Metric.infDist_image (isometry_smul ℍ h)
  cases b
  · rw [P.sourceMap_false]
    simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one]
    exact hiso _ (x : ℍ) (Set.range (geodesicLine (P.axis q sq)))
  · rw [P.sourceMap_true, Subgroup.coe_mul, mul_smul,
      hiso _ _ (Set.range (geodesicLine (P.axis q sq)))]
    have hcb : (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) =
        ((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
    rw [hcb]
    have hiso2 := hiso (P.cuffBase q sq true : PSL(2, ℝ))
      (((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ • geodesicReflection (P.seam q) (x : ℍ))
      (Set.range (geodesicLine (P.axis q sq)))
    rw [← hiso2, smul_inv_smul]
    have hrange : (P.cuffBase q sq true : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis q sq)) =
        Set.range (geodesicLine ((P.cuffBase q sq true : PSL(2, ℝ)) * P.axis q sq)) := by
      ext y; simp
    rw [hrange, P.infDist_geodesicReflection_cuffBase_axis q sq (x : ℍ)]

private lemma starTiles_subset_cuffStrip_of_infDist_lt (P : PantsDecomposition Γ ι)
    {w : ℝ} (hw : P.IsCollarWidth w)
    (g₀ : Γ) (p : ι) (s : Fin 3) {γ : Γ} {q : ι} {b : Bool} {x : (P.hex q).carrier}
    (ht : (γ, q, b) ∈ P.cuffStripTiles g₀ p s)
    (hdist : Metric.infDist (P.sourceMap ⟨γ, q, b, x⟩)
        ((g₀ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) < 2 * w) :
    P.starTiles ⟨γ, q, b, x⟩ ⊆ P.cuffStripTiles g₀ p s ∧
      (∀ (s' : Fin 3), (x : ℍ) ∈ (P.hex q).side (cuffSide s') →
        P.sourceMap ⟨γ, q, b, x⟩ ∈ (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) := by
  obtain ⟨_, hw_cuff, hw_seam⟩ := (P.isCollarWidth_def w).1 hw
  have hside_aux : ∀ (g_ref : Γ) (n : ℤ) (sq : Fin 3)
      (hA : (g_ref : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis q sq)) =
        (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)))
      (hγ : γ = g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹)
      (hSideSub : ∀ (m : ℤ) (b' : Bool),
        (g_ref * (P.gen q sq) ^ m * (P.cuffBase q sq b')⁻¹, q, b') ∈ P.cuffStripTiles g₀ p s)
      (hOppSub : ∀ (m : ℤ) (b' : Bool),
        (g_ref * P.glueElt q sq * (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ m *
          (P.cuffBase (P.partner q sq) (P.partnerSlot q sq) b')⁻¹,
          P.partner q sq, b') ∈ P.cuffStripTiles g₀ p s),
      P.starTiles ⟨γ, q, b, x⟩ ⊆ P.cuffStripTiles g₀ p s ∧
        (∀ s' : Fin 3, (x : ℍ) ∈ (P.hex q).side (cuffSide s') →
          P.sourceMap ⟨γ, q, b, x⟩ ∈
            (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) := by
    intro g_ref n sq hA hγ hSideSub hOppSub
    subst hγ
    have hinf_x : Metric.infDist (x : ℍ) (Set.range (geodesicLine (P.axis q sq))) < 2 * w := by
      rw [← hA, P.infDist_sourceMap_cuffStrip g_ref q sq n b x] at hdist
      exact hdist
    have hno_other_cuff : ∀ s' : Fin 3, s' ≠ sq → (x : ℍ) ∉ (P.hex q).side (cuffSide s') := by
      intro s' hne hx'
      have hx_ax : (x : ℍ) ∈ Set.range (geodesicLine (P.axis q s')) := by
        rw [P.side_cuffSide_eq_image q s'] at hx'
        obtain ⟨u, _, hu⟩ := hx'; exact ⟨u, hu⟩
      have hle : 2 * w ≤ Metric.infDist (x : ℍ) (Set.range (geodesicLine (P.axis q sq))) :=
        (Metric.le_infDist (Set.range_nonempty _)).2 fun y hy ↦ hw_cuff q s' sq hne _ hx_ax y hy
      linarith
    have hno_opp_seam : ∀ k : Fin 3, oppCuff k = sq → (x : ℍ) ∉ (P.hex q).side (seamSide k) := by
      intro k hk hxk
      have hle := hw_seam q k (x : ℍ) hxk
      rw [hk] at hle; linarith
    constructor
    · by_cases hcs : (x : ℍ) ∈ (P.hex q).side (cuffSide sq)
      · obtain ⟨u₀, _, _, hstar⟩ := P.starTiles_cuff_union
          (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹) q b x sq hcs
        rw [hstar]
        have hg_base : g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹ * P.cuffBase q sq b =
            g_ref * (P.gen q sq) ^ n := by group
        rw [hg_base]
        rintro ⟨γu, pu, bu⟩ (hL | hR)
        · rcases P.cuffStarSide_dichotomy (g_ref * (P.gen q sq) ^ n) q sq u₀ with
            ⟨m, b', _, hst, _, _, _⟩ | ⟨nF, nT, k, _, hsh, hst, _, _, _, _⟩
          · rw [hst] at hL; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hL
            obtain ⟨h1, h2, h3⟩ := hL
            rw [h1, h2, h3]
            have heq : g_ref * (P.gen q sq) ^ n * (P.gen q sq) ^ m * (P.cuffBase q sq b')⁻¹ =
                g_ref * (P.gen q sq) ^ (n + m) * (P.cuffBase q sq b')⁻¹ := by
              rw [zpow_add]; group
            rw [heq]; exact hSideSub (n + m) b'
          · rw [hst] at hL
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hL
            rcases hL with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rw [h1, h2, h3]
              have heq : g_ref * (P.gen q sq) ^ n * (P.gen q sq) ^ nF =
                  g_ref * (P.gen q sq) ^ (n + nF) * (P.cuffBase q sq false)⁻¹ := by
                simp [cuffBase_def, zpow_add, mul_assoc]
              rw [heq]; exact hSideSub (n + nF) false
            · rw [h1, h2, h3, hsh]
              have heq : g_ref * (P.gen q sq) ^ n * (P.gen q sq) ^ nT * (P.cuffBase q sq true)⁻¹ =
                  g_ref * (P.gen q sq) ^ (n + nT) * (P.cuffBase q sq true)⁻¹ := by
                rw [zpow_add]; group
              rw [heq]; exact hSideSub (n + nT) true
        · rcases P.cuffStarSide_dichotomy (g_ref * (P.gen q sq) ^ n * P.glueElt q sq)
            (P.partner q sq) (P.partnerSlot q sq) (P.cuffGlueShift q sq - u₀) with
            ⟨m, b', _, hst, _, _, _⟩ | ⟨nF, nT, k, _, hsh, hst, _, _, _, _⟩
          · rw [hst] at hR; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hR
            obtain ⟨h1, h2, h3⟩ := hR
            rw [h1, h2, h3]
            have heq : g_ref * (P.gen q sq) ^ n * P.glueElt q sq *
                (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ m *
                (P.cuffBase (P.partner q sq) (P.partnerSlot q sq) b')⁻¹ =
                g_ref * P.glueElt q sq *
                (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ (-n + m) *
                (P.cuffBase (P.partner q sq) (P.partnerSlot q sq) b')⁻¹ := by
              rw [zpow_add, mul_assoc g_ref ((P.gen q sq) ^ n), P.gen_zpow_mul_glueElt q sq n]
              group
            rw [heq]; exact hOppSub (-n + m) b'
          · rw [hst] at hR
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hR
            rcases hR with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rw [h1, h2, h3]
              have heq : g_ref * (P.gen q sq) ^ n * P.glueElt q sq *
                  (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ nF =
                  g_ref * P.glueElt q sq *
                  (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ (-n + nF) *
                  (P.cuffBase (P.partner q sq) (P.partnerSlot q sq) false)⁻¹ := by
                simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one,
                  mul_one]
                rw [zpow_add, mul_assoc g_ref ((P.gen q sq) ^ n), P.gen_zpow_mul_glueElt q sq n]
                group
              rw [heq]; exact hOppSub (-n + nF) false
            · rw [h1, h2, h3, hsh]
              have heq : g_ref * (P.gen q sq) ^ n * P.glueElt q sq *
                  (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ nT *
                  (P.cuffBase (P.partner q sq) (P.partnerSlot q sq) true)⁻¹ =
                  g_ref * P.glueElt q sq *
                  (P.gen (P.partner q sq) (P.partnerSlot q sq)) ^ (-n + nT) *
                  (P.cuffBase (P.partner q sq) (P.partnerSlot q sq) true)⁻¹ := by
                rw [zpow_add, mul_assoc g_ref ((P.gen q sq) ^ n), P.gen_zpow_mul_glueElt q sq n]
                group
              rw [heq]; exact hOppSub (-n + nT) true
      · have hnocuff : ¬ ∃ s' : Fin 3, (x : ℍ) ∈ (P.hex q).side (cuffSide s') := by
          rintro ⟨s', hs'⟩
          by_cases hsq : s' = sq
          · exact hcs (hsq ▸ hs')
          · exact hno_other_cuff s' hsq hs'
        rcases mem_carrier_six_trichotomy (P.hex q) x.2 with hint | hc | ⟨k, hss⟩
        · rw [(P.starTiles_interior _ q b x hint).1]
          rintro idx hidx; rw [Set.mem_singleton_iff.1 hidx]; exact hSideSub n b
        · exact (hnocuff hc).elim
        · have hne : oppCuff k ≠ sq := fun h ↦ hno_opp_seam k h hss
          rw [(P.starTiles_seam_only _ q b x k hss hnocuff).1]
          rintro idx (h1 | h2)
          · rw [h1]
            cases b
            · simpa using hSideSub n false
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨n', hn'⟩ := P.seamShift_cuff_compat_inv q sq k hne n
              have heq : g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq true)⁻¹ *
                  (P.seamShift q k)⁻¹ =
                  g_ref * (P.gen q sq) ^ n' * (P.cuffBase q sq false)⁻¹ := by
                have hcf : P.cuffBase q sq false = 1 := by simp [cuffBase_def]
                rw [hcf, inv_one, mul_one, mul_assoc g_ref, mul_assoc g_ref, hn']
              rw [heq]; exact hSideSub n' false
          · rw [Set.mem_singleton_iff.1 h2]
            cases b
            · simp only [↓reduceIte, cuffBase_def, Bool.false_eq_true, and_false, inv_one, mul_one]
              obtain ⟨n', hn'⟩ := P.seamShift_cuff_compat q sq k hne n
              rw [mul_assoc, hn', ← mul_assoc]; exact hSideSub n' true
            · simp only [Bool.true_eq_false, ↓reduceIte, inv_mul_cancel_right]
              exact hSideSub n true
    · intro s' hs'
      have hsq : s' = sq := by
        by_contra hne; exact hno_other_cuff s' hne hs'
      subst hsq
      rw [← hA]
      rw [P.side_cuffSide_eq_image q s'] at hs'
      obtain ⟨v, _, hv⟩ := hs'
      cases b
      · rw [P.sourceMap_false]
        simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
          Subgroup.coe_mul, mul_smul, ← hv, P.gen_zpow_smul_geodesicLine_axis]
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rw [P.sourceMap_true, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, ← hv]
        have hcb : (((P.cuffBase q s' true)⁻¹ : Γ) : PSL(2, ℝ)) =
            ((P.cuffBase q s' true : PSL(2, ℝ)))⁻¹ := rfl
        rw [hcb, P.sourceMap_cuffSide_true q s' v, P.gen_zpow_smul_geodesicLine_axis]
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
  rcases ht with ⟨n, b', hidx⟩ | ⟨n, b', hidx⟩
  · simp only [Prod.mk.injEq] at hidx
    obtain ⟨hγ, hq, hb⟩ := hidx
    subst hq; subst hb
    exact hside_aux g₀ n s rfl hγ
      (fun m b'' ↦ Or.inl ⟨m, b'', rfl⟩)
      (fun m b'' ↦ Or.inr ⟨m, b'', rfl⟩)
  · simp only [Prod.mk.injEq] at hidx
    obtain ⟨hγ, hq, hb⟩ := hidx
    subst hq; subst hb
    have hA : ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) •
          Set.range (geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s))) =
        (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) := by
      rw [Subgroup.coe_mul, mul_smul]
      have hrg : (P.glueElt p s : PSL(2, ℝ)) •
            Set.range (geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s))) =
          Set.range (geodesicLine (P.axis p s)) := by
        rw [← (P.glueElt_smul_axis_range p s).1]
        ext z; simp
      rw [hrg]
    refine hside_aux (g₀ * P.glueElt p s) n (P.partnerSlot p s) hA hγ
      (fun m b'' ↦ Or.inr ⟨m, b'', rfl⟩) (fun m b'' ↦ Or.inl ⟨m, b'', ?_⟩)
    rw [P.partner_partner, P.partnerSlot_partner, P.glueElt_partner, mul_inv_cancel_right]

/-- **Uniform positive separation between distinct cuff translates**: there exists `δ > 0` such that
any two translates of cuff axes are either equal or separated by distance at least `δ`. -/
theorem exists_pos_dist_distinct_cuff_axes (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p₁ p₂ : ι) (s₁ s₂ : Fin 3) (γ₁ γ₂ : Γ),
        (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)) =
            (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)) ∨
          ∀ x ∈ (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)),
          ∀ y ∈ (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)),
            δ ≤ dist x y := by
  obtain ⟨w, hw⟩ := P.exists_uniform_collarWidth
  obtain ⟨hw_pos, _, _⟩ := (P.isCollarWidth_def w).1 hw
  refine ⟨2 * w, by linarith, fun p₁ p₂ s₁ s₂ γ₁ γ₂ ↦ ?_⟩
  set A₁ := (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁))
  set A₂ := (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂))
  by_cases heq : A₁ = A₂
  · exact Or.inl heq
  · right
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    let S₁ := P.cuffStripTiles γ₁ p₁ s₁
    let U₁ : Set ℍ := ⋃ idx ∈ S₁, (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2
    have hU₁_closed : IsClosed U₁ := P.isClosed_tileUnion S₁
    have hA₁_sub : A₁ ⊆ U₁ := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨n, b, x₀, _, hsm⟩ := P.exists_cuff_cover p₁ s₁ u
      refine Set.mem_iUnion₂.2 ⟨(γ₁ * (P.gen p₁ s₁) ^ n * (P.cuffBase p₁ s₁ b)⁻¹, p₁, b),
        Or.inl ⟨n, b, rfl⟩, (P.mem_smul_tileCarrier_iff _ p₁ b _).2 ⟨x₀, ?_⟩⟩
      change P.sourceMap ⟨γ₁ * (P.gen p₁ s₁) ^ n * (P.cuffBase p₁ s₁ b)⁻¹, p₁, b, x₀⟩ =
        (γ₁ : PSL(2, ℝ)) • geodesicLine (P.axis p₁ s₁) u
      rw [mul_assoc, P.sourceMap_mul_left, hsm]
    have hopen_collar : ∀ z ∈ U₁, Metric.infDist z A₁ < 2 * w → z ∈ interior U₁ := by
      intro z hz hzlt
      rcases Set.mem_iUnion₂.1 hz with ⟨⟨γ, q, b⟩, hidx, hzt⟩
      obtain ⟨x_q, rfl⟩ := (P.mem_smul_tileCarrier_iff γ q b z).1 hzt
      exact P.mem_interior_tileUnion_of_starTiles_subset
        (P.starTiles_subset_cuffStrip_of_infDist_lt hw γ₁ p₁ s₁ hidx hzlt).1
    have hy_mem : y ∈ U₁ := by
      let σ : ℝ → ℍ := geodesicLine (geodesicBetween x y)
      let Iset : Set ℝ := {t : ℝ | σ t ∈ U₁}
      have hsub_open : Set.Icc (0 : ℝ) (dist x y) ∩ Iset ⊆
          Set.Icc (0 : ℝ) (dist x y) ∩ (σ ⁻¹' interior U₁) := by
        rintro t ⟨⟨ht0, htd⟩, htU⟩
        refine ⟨⟨ht0, htd⟩, hopen_collar (σ t) htU ?_⟩
        have hd : dist (σ t) x = t := by
          have h0 : σ 0 = x := geodesicLine_geodesicBetween_zero x y
          rw [← h0, (isometry_geodesicLine _).dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact (Metric.infDist_le_dist_of_mem hx).trans_lt (by linarith)
      have hclopen : Set.Icc (0 : ℝ) (dist x y) ⊆ Iset := by
        by_contra hnot
        have hne1 : (Set.Icc (0 : ℝ) (dist x y) ∩ (σ ⁻¹' interior U₁)).Nonempty :=
          ⟨0, hsub_open ⟨⟨le_rfl, dist_nonneg⟩,
            by simpa [Iset, σ, geodesicLine_geodesicBetween_zero] using hA₁_sub hx⟩⟩
        have hne2 : (Set.Icc (0 : ℝ) (dist x y) ∩ (σ ⁻¹' U₁ᶜ)).Nonempty := by
          obtain ⟨t, ht, hnt⟩ := Set.not_subset.1 hnot
          exact ⟨t, ht, hnt⟩
        have hcov : Set.Icc (0 : ℝ) (dist x y) ⊆ (σ ⁻¹' interior U₁) ∪ (σ ⁻¹' U₁ᶜ) := by
          intro t ht
          by_cases hU : σ t ∈ U₁
          · exact Or.inl (hsub_open ⟨ht, hU⟩).2
          · exact Or.inr hU
        have hinter := isPreconnected_Icc (a := (0 : ℝ)) (b := dist x y)
          (σ ⁻¹' interior U₁) (σ ⁻¹' U₁ᶜ)
          (isOpen_interior.preimage (isometry_geodesicLine _).continuous)
          (hU₁_closed.isOpen_compl.preimage (isometry_geodesicLine _).continuous)
          hcov hne1 hne2
        obtain ⟨t, _, ht1, ht2⟩ := hinter
        exact ht2 (interior_subset ht1)
      have hdist_mem : dist x y ∈ Iset := hclopen ⟨dist_nonneg, le_rfl⟩
      simpa [Iset, σ, geodesicLine_geodesicBetween_dist] using hdist_mem
    have hy_inf : Metric.infDist y A₁ < 2 * w :=
      (Metric.infDist_le_dist_of_mem hx).trans_lt (by rwa [dist_comm])
    rcases Set.mem_iUnion₂.1 hy_mem with ⟨⟨γ, q, b⟩, hidx, hyt⟩
    obtain ⟨x_q, hx_q⟩ := (P.mem_smul_tileCarrier_iff γ q b y).1 hyt
    obtain ⟨_, ⟨u₂, rfl⟩, hy₂⟩ := hy
    obtain ⟨n₂, b₂, x₂, hx₂_side, hsm₂⟩ := P.exists_cuff_cover p₂ s₂ u₂
    let g₂ : Γ := γ₂ * ((P.gen p₂ s₂) ^ n₂ * (P.cuffBase p₂ s₂ b₂)⁻¹)
    have hu_sm : P.sourceMap ⟨g₂, p₂, b₂, x₂⟩ = y := by
      dsimp only [g₂]; rw [P.sourceMap_mul_left, hsm₂]; exact hy₂
    have hu_star : (g₂, p₂, b₂) ∈ P.starTiles ⟨γ, q, b, x_q⟩ :=
      P.tileIdx_mem_starTiles_of_sourceMap_eq (hu_sm.trans hx_q.symm)
    have hstar_info := P.starTiles_subset_cuffStrip_of_infDist_lt hw γ₁ p₁ s₁ hidx
      (hx_q.symm ▸ hy_inf)
    have hu_in_S₁ : (g₂, p₂, b₂) ∈ S₁ := hstar_info.1 hu_star
    have hy_in_A₁ : y ∈ A₁ := by
      have h := (P.starTiles_subset_cuffStrip_of_infDist_lt hw γ₁ p₁ s₁ hu_in_S₁
        (hu_sm.symm ▸ hy_inf)).2 s₂ hx₂_side
      rwa [hu_sm] at h
    exact heq (P.cuff_axis_eq_of_inter ⟨y, hy_in_A₁, ⟨_, ⟨u₂, rfl⟩, hy₂⟩⟩)

end PantsDecomposition

end TauCeti.UpperHalfPlane
