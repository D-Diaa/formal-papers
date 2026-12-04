module

public import PaperLib.Topology.SurfaceMappingClass.GeodesicChord
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface

import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Geometry
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Tessellation

/-!
# Hyperbolic Kneser Finiteness Bound via Regular Polygon Chords

Establishes the explicit Kneser finiteness bound on pairwise disjoint simple closed geodesics on
`HyperbolicSurface g hg` (`g ≥ 2`):

1. `TopologicalSpace.IsSimpleClosedGeodesic`: predicate characterizing simple closed geodesics on
   `HyperbolicSurface g hg`.
2. `TopologicalSpace.card_le_of_pairwise_disjoint_isSimpleClosedGeodesic`: any finite family `S`
   of pairwise disjoint simple closed geodesics on `HyperbolicSurface g hg` satisfies
   `S.card ≤ 1 + 2 * (4 * g) ^ 2`.

The proof projects `S` to chords of the regular hyperbolic `4g`-gon `hyperbolicCommPolygon g hg`
in Beltrami–Klein coordinates: at most one curve hits the unique vertex orbit, and among the
remaining curves every curve must contribute an extreme (min or max) chord in one of the
`(4 * g) ^ 2` ordered side-pair buckets; otherwise two adjacent lifted geodesics track each other
through the same infinite bi-directional sequence of polygon tiles, staying at bounded hyperbolic
distance and hence coinciding.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 3: Hyperbolic Kneser Finiteness Bound -/

section KneserBound

/-- A subset `G ⊆ HyperbolicSurface g hg` is a *simple closed geodesic* if it is the projection
`closedGeodesicSet hg γ hγ hne` of a nontrivial deck element `γ ∈ hyperbolicSurfaceGroup g hg`
whose invariant axis is disjoint from every non-stabilizer deck translate. -/
def IsSimpleClosedGeodesic {g : ℕ} (hg : 2 ≤ g) (G : Set (HyperbolicSurface g hg)) : Prop :=
  ∃ (γ : PSL(2, ℝ)) (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1),
    (∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) ∧
    G = closedGeodesicSet hg γ hγ hne

private lemma hyperbolicCommSideMap_mem_group {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) :
    hyperbolicCommSideMap g i ∈ hyperbolicSurfaceGroup g hg := by
  rw [hyperbolicSurfaceGroup_def]
  exact Subgroup.subset_closure ⟨i, hyperbolicCommPairing_map g hg i⟩

private lemma proj_hyperbolicCommVertex_eq_zero {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (k : Fin (4 * g)) :
    hyperbolicSurfaceProj g hg (hyperbolicCommVertex g k) =
      hyperbolicSurfaceProj g hg (hyperbolicCommVertex g 0) := by
  set sp := hyperbolicCommPairing g hg
  have hmem : k ∈ sp.cycle 0 := by
    rw [hyperbolicCommPairing_cycle_eq_univ g hg 0]; exact Finset.mem_univ k
  obtain ⟨m, hm⟩ := (ConvexPolygon.SidePairing.mem_cycle_iff sp 0 k).mp hmem
  rw [← hm]; clear hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set j := sp.next^[m] 0
    have hnext := sp.map_smul_vertex_eq_next j
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex,
      Sum.smul_inl, Sum.inl.injEq] at hnext
    have hmap_mem : sp.map j ∈ hyperbolicSurfaceGroup g hg := by
      rw [hyperbolicSurfaceGroup_def]
      exact Subgroup.subset_closure (Set.mem_range_self j)
    have hproj := hyperbolicSurfaceProj_smul g hg ⟨sp.map j, hmap_mem⟩
      (hyperbolicCommVertex g j)
    change hyperbolicSurfaceProj g hg (sp.map j • hyperbolicCommVertex g j) =
      hyperbolicSurfaceProj g hg (hyperbolicCommVertex g j) at hproj
    rw [hnext] at hproj
    exact hproj.trans ih

private lemma proj_image_carrier_eq_univ {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    hyperbolicSurfaceProj g hg '' (hyperbolicCommPolygon g hg).carrier = Set.univ := by
  set sp := hyperbolicCommPairing g hg
  have hmap : ∀ i, sp.map i ∈ hyperbolicSurfaceGroup g hg := fun i ↦ by
    rw [hyperbolicSurfaceGroup_def]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  have hcover := sp.iUnion_smul_carrier_eq_univ hmap (hyperbolicSurfaceGroup_locallyFinite g hg)
  ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨z, rfl⟩ := hyperbolicSurfaceProj_surjective g hg x
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ z)
  obtain ⟨w, hw, hzw⟩ := Set.mem_smul_set.mp hγ
  rw [CompactConvexPolygon.carrier_toConvexPolygon] at hw
  exact ⟨w, hw, by rw [← hzw]; exact (hyperbolicSurfaceProj_smul g hg γ w).symm⟩

private lemma zpow_smul_hyperbolicAxis' {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) :
    (γ ^ n) • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, mul_smul, smul_hyperbolicAxis_self, ih]
  | pred k ih =>
    have hinv : γ⁻¹ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne :=
      inv_smul_eq_iff.mpr (smul_hyperbolicAxis_self g hg γ hγ hne).symm
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]

private lemma finite_smul_hyperbolicAxis_inter_carrier {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    ({L : Set ℍ | (∃ δ : hyperbolicSurfaceGroup g hg,
        L = (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne) ∧
      (L ∩ (hyperbolicCommPolygon g hg).carrier).Nonempty}).Finite := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  let K : Set ℍ := geodesicLine h '' Set.Icc 0 ℓ
  have hK : IsCompact K := isCompact_Icc.image (isometry_geodesicLine h).continuous
  let F : Set (hyperbolicSurfaceGroup g hg) :=
    {η | (η • K ∩ (hyperbolicCommPolygon g hg).carrier).Nonempty}
  have hF : F.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK
      (hyperbolicCommPolygon g hg).isCompact_carrier
  refine (hF.image fun η : hyperbolicSurfaceGroup g hg ↦
    (η : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne).subset ?_
  rintro L ⟨⟨δ, rfl⟩, ⟨z, ⟨_, ⟨s, rfl⟩, hδs⟩, hzP⟩⟩
  set n : ℤ := ⌊s / ℓ⌋; set u : ℝ := s - (n : ℝ) * ℓ
  have hu : u ∈ Set.Icc 0 ℓ := by
    have h1 : (n : ℝ) * ℓ ≤ s := (le_div_iff₀ hℓ).mp (Int.floor_le (s / ℓ))
    have h2 : s < ((n : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (s / ℓ))
    exact ⟨by linarith, by linarith⟩
  let η : hyperbolicSurfaceGroup g hg := δ * (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ n
  have hη_mem : η ∈ F := by
    refine ⟨z, ⟨geodesicLine h u, ⟨u, hu, rfl⟩, ?_⟩, hzP⟩
    change ((δ : PSL(2, ℝ)) * (γ ^ n)) • geodesicLine h u = z
    rw [mul_smul, zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne n u,
      show u + (n : ℝ) * ℓ = s by dsimp [u]; ring]
    exact hδs
  refine ⟨η, hη_mem, ?_⟩
  change ((δ : PSL(2, ℝ)) * (γ ^ n)) • hyperbolicAxis g hg γ hγ hne =
    (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne
  rw [mul_smul, zpow_smul_hyperbolicAxis' hg hγ hne n]

/-- **Hyperbolic Kneser finiteness bound**: any finite family of pairwise disjoint simple closed
geodesics on `HyperbolicSurface g hg` (`g ≥ 2`) has cardinality at most `1 + 2 * (4 * g) ^ 2`. -/
theorem card_le_of_pairwise_disjoint_isSimpleClosedGeodesic {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (Set (HyperbolicSurface g hg)))
    (hS : ∀ G ∈ S, IsSimpleClosedGeodesic hg G)
    (hdisj : (S : Set (Set (HyperbolicSurface g hg))).PairwiseDisjoint id) :
    S.card ≤ 1 + 2 * (4 * g) ^ 2 := by
  classical
  let _ : NeZero g := ⟨by omega⟩
  set P := hyperbolicCommPolygon g hg
  set sp := hyperbolicCommPairing g hg
  have hside_sub : ∀ (i : Fin (4 * g)) {z : ℍ}, z ∈ P.side i → z ∈ P.carrier :=
    fun i z hz ↦ by
      rw [← CompactConvexPolygon.carrier_toConvexPolygon P]
      exact P.toConvexPolygon.side_subset_carrier i
        (CompactConvexPolygon.side_toConvexPolygon P i ▸ hz)
  set x₀ : HyperbolicSurface g hg := hyperbolicSurfaceProj g hg (hyperbolicCommVertex g 0)
  let S' : Finset (Set (HyperbolicSurface g hg)) := S.filter (fun G ↦ x₀ ∉ G)
  have hS_le : S.card ≤ 1 + S'.card := by
    let S₀ : Finset (Set (HyperbolicSurface g hg)) := S.filter (fun G ↦ x₀ ∈ G)
    have hcard : S₀.card + S'.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun G ↦ x₀ ∈ G)
    have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun G₁ hG₁ G₂ hG₂ ↦ by
      rw [Finset.mem_filter] at hG₁ hG₂
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hG₁.1 hG₂.1 hne) hG₁.2 hG₂.2
    omega
  suffices hS'_le : S'.card ≤ 2 * (4 * g) ^ 2 by omega
  -- Choose one deck element witness per geodesic in `S'`
  have hwit : ∀ G : S',
      ∃ (γ : PSL(2, ℝ)) (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1),
      (∀ δ ∈ hyperbolicSurfaceGroup g hg,
        δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
          Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) ∧
      G.1 = closedGeodesicSet hg γ hγ hne :=
    fun G ↦ hS G.1 (Finset.mem_filter.mp G.2).1
  choose γw hγw hnew hdisjw hGw using hwit
  -- The `Γ`-invariant family `ℒ` of all lifted axes of geodesics in `S'`
  let ℒ : Set (Set ℍ) :=
    {L | ∃ (G : S') (δ : hyperbolicSurfaceGroup g hg),
      L = (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γw G) (hγw G) (hnew G)}
  have hℒ_smul : ∀ (η : hyperbolicSurfaceGroup g hg) {L : Set ℍ}, L ∈ ℒ →
      (η : PSL(2, ℝ)) • L ∈ ℒ := by
    rintro η L ⟨G, δ, rfl⟩
    exact ⟨G, η * δ, by simp [mul_smul]⟩
  have hℒ_frame :
      ∀ {L : Set ℍ}, L ∈ ℒ → ∃ h : PSL(2, ℝ), L = Set.range (geodesicLine h) := by
    rintro L ⟨G, δ, rfl⟩
    refine ⟨(δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γw G) (hγw G) (hnew G), ?_⟩
    rw [hyperbolicAxis_def, smul_range_geodesicLine]
  have hℒ_proj : ∀ {L : Set ℍ}, L ∈ ℒ → hyperbolicSurfaceProj g hg '' L ∈ S' := by
    rintro L ⟨G, δ, rfl⟩
    have himg : hyperbolicSurfaceProj g hg ''
        ((δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γw G) (hγw G) (hnew G)) = G.1 := by
      rw [hGw G, closedGeodesicSet_eq_image_hyperbolicAxis]
      ext x; simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (hyperbolicSurfaceProj_smul g hg δ z).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(δ : PSL(2, ℝ)) • z, ⟨z, hz, rfl⟩, hyperbolicSurfaceProj_smul g hg δ z⟩
    rw [himg]; exact G.2
  have hℒ_proj_smul : ∀ (η : hyperbolicSurfaceGroup g hg) (L : Set ℍ),
      hyperbolicSurfaceProj g hg '' ((η : PSL(2, ℝ)) • L) =
        hyperbolicSurfaceProj g hg '' L := by
    intro η L; ext x; simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (hyperbolicSurfaceProj_smul g hg η z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(η : PSL(2, ℝ)) • z, ⟨z, hz, rfl⟩, hyperbolicSurfaceProj_smul g hg η z⟩
  have hℒ_miss :
      ∀ {L : Set ℍ}, L ∈ ℒ → ∀ k : Fin (4 * g), hyperbolicCommVertex g k ∉ L := by
    intro L hL k hk
    have hx₀ : x₀ ∈ hyperbolicSurfaceProj g hg '' L :=
      ⟨hyperbolicCommVertex g k, hk, proj_hyperbolicCommVertex_eq_zero hg k⟩
    exact (Finset.mem_filter.mp (hℒ_proj hL)).2 hx₀
  have hℒ_disj :
      ∀ {L₁ L₂ : Set ℍ}, L₁ ∈ ℒ → L₂ ∈ ℒ → L₁ ≠ L₂ →
      Disjoint L₁ L₂ := by
    rintro L₁ L₂ ⟨G₁, δ₁, rfl⟩ ⟨G₂, δ₂, rfl⟩ hne
    by_cases hG : G₁ = G₂
    · subst hG
      have hcase := hdisjw G₁ ((δ₂⁻¹ * δ₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
        (δ₂⁻¹ * δ₁).2
      rcases hcase with heq | hd
      · exfalso; apply hne
        have h1 := congrArg ((δ₂ : PSL(2, ℝ)) • ·) heq
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using h1
      · rw [Set.disjoint_left]
        intro z hz₁ hz₂
        have hz₁' : (δ₂ : PSL(2, ℝ))⁻¹ • z ∈
            (((δ₂⁻¹ * δ₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
              hyperbolicAxis g hg (γw G₁) (hγw G₁) (hnew G₁)) := by
          obtain ⟨u, hu, rfl⟩ := hz₁
          exact ⟨u, hu, by simp [mul_smul]⟩
        have hz₂' : (δ₂ : PSL(2, ℝ))⁻¹ • z ∈
            hyperbolicAxis g hg (γw G₁) (hγw G₁) (hnew G₁) :=
          Set.mem_smul_set_iff_inv_smul_mem.mp hz₂
        exact Set.disjoint_left.mp hd hz₁' hz₂'
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      have hGne : G₁.1 ≠ G₂.1 := fun heq ↦ hG (Subtype.ext heq)
      have h1 : hyperbolicSurfaceProj g hg z ∈ G₁.1 := by
        obtain ⟨u, hu, rfl⟩ := hz₁
        rw [hGw G₁, closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg δ₁ u).symm⟩
      have h2 : hyperbolicSurfaceProj g hg z ∈ G₂.1 := by
        obtain ⟨u, hu, rfl⟩ := hz₂
        rw [hGw G₂, closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg δ₂ u).symm⟩
      exact Set.disjoint_left.mp (hdisj (Finset.mem_filter.mp G₁.2).1
        (Finset.mem_filter.mp G₂.2).1 hGne) h1 h2
  -- Finiteness of `ℒ_P := {L ∈ ℒ | (L ∩ P.carrier).Nonempty}`
  let ℒP : Set (Set ℍ) := {L ∈ ℒ | (L ∩ P.carrier).Nonempty}
  have hℒP_fin : ℒP.Finite := by
    have hsub : ℒP ⊆ ⋃ G : S',
        {L : Set ℍ | (∃ δ : hyperbolicSurfaceGroup g hg,
            L = (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γw G) (hγw G) (hnew G)) ∧
          (L ∩ P.carrier).Nonempty} := by
      rintro L ⟨⟨G, δ, rfl⟩, hhit⟩
      exact Set.mem_iUnion.mpr ⟨G, ⟨δ, rfl⟩, hhit⟩
    exact (Set.finite_iUnion fun G : S' ↦
      finite_smul_hyperbolicAxis_inter_carrier hg (hγw G) (hnew G)).subset hsub
  -- Parameter of a chord on side `i` (when it hits `P.side i`)
  have hparam_ex : ∀ (i : Fin (4 * g)) (L : Set ℍ),
      L ∈ ℒ → (L ∩ P.side i).Nonempty →
      ∃ t : I, ∃ z ∈ L ∩ P.side i,
        (kleinHomeomorph z : ℂ) =
          (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t := by
    intro i L _ ⟨z, hzL, hzS⟩
    obtain ⟨t, ht⟩ := exists_klein_regularPolyParam_of_mem_side hg i hzS
    exact ⟨t, z, ⟨hzL, hzS⟩, ht⟩
  let sideParam (i : Fin (4 * g)) (L : Set ℍ) : ℝ :=
    if h : L ∈ ℒ ∧ (L ∩ P.side i).Nonempty then
      ((hparam_ex i L h.1 h.2).choose : ℝ)
    else 0
  have hsideParam_spec : ∀ {i : Fin (4 * g)} {L : Set ℍ} (hL : L ∈ ℒ)
      (hhit : (L ∩ P.side i).Nonempty),
      ∃ t : I, (t : ℝ) = sideParam i L ∧ ∃ z ∈ L ∩ P.side i,
        (kleinHomeomorph z : ℂ) =
          (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t := by
    intro i L hL hhit
    have hcond : L ∈ ℒ ∧ (L ∩ P.side i).Nonempty := ⟨hL, hhit⟩
    refine ⟨(hparam_ex i L hL hhit).choose, ?_, (hparam_ex i L hL hhit).choose_spec⟩
    simp only [sideParam, hcond, and_self, ↓reduceDIte]
  have hsideParam_unique : ∀ {i : Fin (4 * g)} {L : Set ℍ} (hL : L ∈ ℒ)
      {t : I} {z : ℍ}, z ∈ L ∩ P.side i →
      (kleinHomeomorph z : ℂ) =
        (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t →
      (t : ℝ) = sideParam i L := by
    intro i L hL t z hz ht
    obtain ⟨t₀, ht₀eq, z₀, hz₀, ht₀⟩ := hsideParam_spec hL ⟨z, hz⟩
    obtain ⟨h, rfl⟩ := hℒ_frame hL
    have hzz : z = z₀ := geodesicLine_inter_side_subsingleton hg (hℒ_miss hL) i hz hz₀
    have htt : t = t₀ := klein_regularPolyParam_injective hg i (ht.symm.trans (hzz ▸ ht₀))
    rw [htt, ht₀eq]
  have hsideParam_inj : ∀ {i : Fin (4 * g)} {L₁ L₂ : Set ℍ},
      L₁ ∈ ℒ → L₂ ∈ ℒ → (L₁ ∩ P.side i).Nonempty →
      (L₂ ∩ P.side i).Nonempty →
      sideParam i L₁ = sideParam i L₂ → L₁ = L₂ := by
    intro i L₁ L₂ hL₁ hL₂ h1 h2 heq
    obtain ⟨t₁, ht₁eq, z₁, hz₁, hz₁K⟩ := hsideParam_spec hL₁ h1
    obtain ⟨t₂, ht₂eq, z₂, hz₂, hz₂K⟩ := hsideParam_spec hL₂ h2
    have htt : t₁ = t₂ := Subtype.ext (ht₁eq.trans (heq.trans ht₂eq.symm))
    have hzz : z₁ = z₂ :=
      kleinHomeomorph.injective (Subtype.ext (hz₁K.trans (htt ▸ hz₂K.symm)))
    by_contra hne
    exact Set.disjoint_left.mp (hℒ_disj hL₁ hL₂ hne) hz₁.1 (hzz ▸ hz₂.1)
  have hsideParam_map : ∀ (i : Fin (4 * g)) {L : Set ℍ} (hL : L ∈ ℒ)
      (hhit : (L ∩ P.side i).Nonempty),
      (((hyperbolicCommSideMap g i : PSL(2, ℝ)) • L) ∩ P.side (commPair g i)).Nonempty ∧
      sideParam (commPair g i) ((hyperbolicCommSideMap g i : PSL(2, ℝ)) • L) =
        1 - sideParam i L := by
    intro i L hL hhit
    obtain ⟨t, hteq, z, ⟨hzL, hzS⟩, hzK⟩ := hsideParam_spec hL hhit
    have hm_mem : hyperbolicCommSideMap g i ∈ hyperbolicSurfaceGroup g hg :=
      hyperbolicCommSideMap_mem_group hg i
    have hmL : (hyperbolicCommSideMap g i : PSL(2, ℝ)) • L ∈ ℒ :=
      hℒ_smul ⟨hyperbolicCommSideMap g i, hm_mem⟩ hL
    have hwS : hyperbolicCommSideMap g i • z ∈ P.side (commPair g i) := by
      have h1 := sp.map_smul_side i
      rw [hyperbolicCommPairing_map, hyperbolicCommPairing_pair,
        CompactConvexPolygon.side_toConvexPolygon, CompactConvexPolygon.side_toConvexPolygon] at h1
      rw [← h1]; exact Set.smul_mem_smul_set hzS
    have hwL :
        hyperbolicCommSideMap g i • z ∈ (hyperbolicCommSideMap g i : PSL(2, ℝ)) • L :=
      Set.smul_mem_smul_set hzL
    have hwK := coe_kleinHomeomorph_hyperbolicCommSideMap_param g hg i t hzK
    refine ⟨⟨_, hwL, hwS⟩, ?_⟩
    have hu := hsideParam_unique hmL ⟨hwL, hwS⟩ hwK
    rw [← hu, unitInterval.coe_symm_eq, hteq]
  -- Bucket `B i j` of chords in `ℒP` hitting both `side i` and `side j`
  let B (i j : Fin (4 * g)) : Finset (Set ℍ) :=
    hℒP_fin.toFinset.filter fun L ↦ (L ∩ P.side i).Nonempty ∧ (L ∩ P.side j).Nonempty
  have hmem_B : ∀ {i j : Fin (4 * g)} {L : Set ℍ},
      L ∈ B i j ↔ L ∈ ℒ ∧ (L ∩ P.side i).Nonempty ∧ (L ∩ P.side j).Nonempty := by
    intro i j L; simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset, ℒP, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hL, _⟩, h1, h2⟩; exact ⟨hL, h1, h2⟩
    · rintro ⟨hL, h1, h2⟩
      obtain ⟨z, hzL, hzS⟩ := h1
      exact ⟨⟨hL, ⟨z, hzL, hside_sub i hzS⟩⟩, ⟨z, hzL, hzS⟩, h2⟩
  -- Extreme (min and max) chords per ordered pair `(i, j)`
  let extGeod (p : (Fin (4 * g) × Fin (4 * g)) × Bool) : Option (Set (HyperbolicSurface g hg)) :=
    if h : (B p.1.1 p.1.2).Nonempty then
      if p.2 then
        some (hyperbolicSurfaceProj g hg ''
          ((B p.1.1 p.1.2).exists_min_image (sideParam p.1.1) h).choose)
      else
        some (hyperbolicSurfaceProj g hg ''
          ((B p.1.1 p.1.2).exists_max_image (sideParam p.1.1) h).choose)
    else none
  let E : Finset (Set (HyperbolicSurface g hg)) :=
    (Finset.univ : Finset ((Fin (4 * g) × Fin (4 * g)) × Bool)).biUnion fun p ↦
      (extGeod p).toFinset
  have hE_card : E.card ≤ 2 * (4 * g) ^ 2 := by
    calc E.card
        ≤ ∑ p : (Fin (4 * g) × Fin (4 * g)) × Bool, (extGeod p).toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p : (Fin (4 * g) × Fin (4 * g)) × Bool, 1 := Finset.sum_le_sum fun p _ ↦ by
          cases extGeod p <;> simp
      _ = 2 * (4 * g) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_bool]
          ring
  -- If `S'.card > 2 * (4 * g) ^ 2`, pick `G ∈ S' \ E` and derive a contradiction
  by_contra hgt; push Not at hgt
  have hlt : E.card < S'.card := lt_of_le_of_lt hE_card hgt
  obtain ⟨G, hGS', hGnE⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  -- Key property of `G`: NO lift `L ∈ B i j` of `G` can be min or max of `B i j` on `side i`
  have hG_not_min : ∀ {i j : Fin (4 * g)} {L : Set ℍ}, L ∈ B i j →
      hyperbolicSurfaceProj g hg '' L = G →
      ∃ L_lo ∈ B i j, sideParam i L_lo < sideParam i L := by
    intro i j L hLB hLG
    have hne : (B i j).Nonempty := ⟨L, hLB⟩
    set L_min := ((B i j).exists_min_image (sideParam i) hne).choose
    have hmin_spec := ((B i j).exists_min_image (sideParam i) hne).choose_spec
    have hmin_mem : L_min ∈ B i j := hmin_spec.1
    have hmin_le : sideParam i L_min ≤ sideParam i L := hmin_spec.2 L hLB
    have hmin_ne : L_min ≠ L := by
      rintro rfl
      apply hGnE
      refine Finset.mem_biUnion.mpr ⟨((i, j), true), Finset.mem_univ _, ?_⟩
      simp only [extGeod, hne, ↓reduceDIte, ↓reduceIte, Option.toFinset_some,
        Finset.mem_singleton]
      exact hLG.symm
    have hne_p : sideParam i L_min ≠ sideParam i L := fun heq ↦
      hmin_ne (hsideParam_inj (hmem_B.mp hmin_mem).1 (hmem_B.mp hLB).1
        (hmem_B.mp hmin_mem).2.1 (hmem_B.mp hLB).2.1 heq)
    exact ⟨L_min, hmin_mem, lt_of_le_of_ne hmin_le hne_p⟩
  have hG_not_max : ∀ {i j : Fin (4 * g)} {L : Set ℍ}, L ∈ B i j →
      hyperbolicSurfaceProj g hg '' L = G →
      ∃ L_hi ∈ B i j, sideParam i L < sideParam i L_hi := by
    intro i j L hLB hLG
    have hne : (B i j).Nonempty := ⟨L, hLB⟩
    set L_max := ((B i j).exists_max_image (sideParam i) hne).choose
    have hmax_spec := ((B i j).exists_max_image (sideParam i) hne).choose_spec
    have hmax_mem : L_max ∈ B i j := hmax_spec.1
    have hmax_ge : sideParam i L ≤ sideParam i L_max := hmax_spec.2 L hLB
    have hmax_ne : L_max ≠ L := by
      rintro rfl
      apply hGnE
      refine Finset.mem_biUnion.mpr ⟨((i, j), false), Finset.mem_univ _, ?_⟩
      simp only [extGeod, hne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        Option.toFinset_some, Finset.mem_singleton]
      exact hLG.symm
    have hne_p : sideParam i L ≠ sideParam i L_max := fun heq ↦
      hmax_ne (hsideParam_inj (hmem_B.mp hLB).1 (hmem_B.mp hmax_mem).1
        (hmem_B.mp hLB).2.1 (hmem_B.mp hmax_mem).2.1 heq).symm
    exact ⟨L_max, hmax_mem, lt_of_le_of_ne hmax_ge hne_p⟩
  -- Adjacency predicate on side `i`
  let AdjOn (i : Fin (4 * g)) (L₁ L₂ : Set ℍ) : Prop :=
    L₁ ∈ ℒ ∧ L₂ ∈ ℒ ∧ L₁ ≠ L₂ ∧ (L₁ ∩ P.side i).Nonempty ∧
    (L₂ ∩ P.side i).Nonempty ∧
    ∀ L₃ ∈ ℒ, (L₃ ∩ P.side i).Nonempty →
      ¬ (min (sideParam i L₁) (sideParam i L₂) < sideParam i L₃ ∧
        sideParam i L₃ < max (sideParam i L₁) (sideParam i L₂))
  -- Core propagation lemma: if `L₁` (projecting to `G`) and `L₂` are adjacent on `side i`,
  -- and `L₁` hits `side j` (`i ≠ j`), then `L₂` also hits `side j` and stays adjacent!
  have hadj_across : ∀ {i j : Fin (4 * g)} {L₁ L₂ : Set ℍ},
      i ≠ j → AdjOn i L₁ L₂ →
      hyperbolicSurfaceProj g hg '' L₁ = G →
      (L₁ ∩ P.side j).Nonempty →
      (L₂ ∩ P.side j).Nonempty ∧ AdjOn j L₁ L₂ := by
    intro i j L₁ L₂ hij ⟨hL₁, hL₂, hne12, h1i, h2i, hno_i⟩ hL₁G h1j
    have h1B : L₁ ∈ B i j := hmem_B.mpr ⟨hL₁, h1i, h1j⟩
    have h2j : (L₂ ∩ P.side j).Nonempty := by
      have hne_p : sideParam i L₁ ≠ sideParam i L₂ := fun heq ↦
        hne12 (hsideParam_inj hL₁ hL₂ h1i h2i heq)
      rcases lt_or_gt_of_ne hne_p with hlt | hgt
      · obtain ⟨L_hi, hhiB, hhi_gt⟩ := hG_not_max h1B hL₁G
        obtain ⟨hL_hi, hhi_i, hhi_j⟩ := hmem_B.mp hhiB
        have hle : sideParam i L₂ ≤ sideParam i L_hi := by
          by_contra hlt'; push Not at hlt'
          exact hno_i L_hi hL_hi hhi_i ⟨by rw [min_eq_left hlt.le]; exact hhi_gt,
            by rw [max_eq_right hlt.le]; exact hlt'⟩
        rcases eq_or_lt_of_le hle with heq | hlt2
        · exact (hsideParam_inj hL₂ hL_hi h2i hhi_i heq) ▸ hhi_j
        · obtain ⟨h₁, rfl⟩ := hℒ_frame hL₁
          obtain ⟨h_hi, rfl⟩ := hℒ_frame hL_hi
          obtain ⟨h₂, rfl⟩ := hℒ_frame hL₂
          obtain ⟨t₁, ht₁, z₁, hz₁, hz₁K⟩ := hsideParam_spec hL₁ h1i
          obtain ⟨t_hi, ht_hi, z_hi, hz_hi, hz_hiK⟩ := hsideParam_spec hL_hi hhi_i
          obtain ⟨t₂, ht₂, z₂, hz₂, hz₂K⟩ := hsideParam_spec hL₂ h2i
          obtain ⟨s₁, _, w₁, hw₁, hw₁K⟩ := hsideParam_spec hL₁ h1j
          obtain ⟨s_hi, _, w_hi, hw_hi, hw_hiK⟩ := hsideParam_spec hL_hi hhi_j
          have hne_hi :
              Set.range (geodesicLine h_hi) ≠ Set.range (geodesicLine h₂) := fun heq ↦
            hlt2.ne (congrArg (sideParam i) heq).symm
          obtain ⟨_, w₂, hw₂L, hw₂S, _, _, _⟩ := chord_separation_hyperbolicCommPolygon hg
            (hℒ_disj hL₁ hL₂ hne12) (hℒ_disj hL_hi hL₂ hne_hi)
            hz₁.1 hz_hi.1 hz₂.1 hw₁.1 hw_hi.1 hz₁K hz_hiK hz₂K hw₁K hw_hiK
            ⟨by rw [ht₁, ht_hi, ht₂, min_eq_left hhi_gt.le]; exact hlt,
             by rw [ht₁, ht_hi, ht₂, max_eq_right hhi_gt.le]; exact hlt2⟩
          exact ⟨w₂, hw₂L, hw₂S⟩
      · obtain ⟨L_lo, hloB, hlo_lt⟩ := hG_not_min h1B hL₁G
        obtain ⟨hL_lo, hlo_i, hlo_j⟩ := hmem_B.mp hloB
        have hge : sideParam i L_lo ≤ sideParam i L₂ := by
          by_contra hlt'; push Not at hlt'
          exact hno_i L_lo hL_lo hlo_i ⟨by rw [min_eq_right hgt.le]; exact hlt',
            by rw [max_eq_left hgt.le]; exact hlo_lt⟩
        rcases eq_or_lt_of_le hge with heq | hlt2
        · exact (hsideParam_inj hL_lo hL₂ hlo_i h2i heq) ▸ hlo_j
        · obtain ⟨h₁, rfl⟩ := hℒ_frame hL₁
          obtain ⟨h_lo, rfl⟩ := hℒ_frame hL_lo
          obtain ⟨h₂, rfl⟩ := hℒ_frame hL₂
          obtain ⟨t₁, ht₁, z₁, hz₁, hz₁K⟩ := hsideParam_spec hL₁ h1i
          obtain ⟨t_lo, ht_lo, z_lo, hz_lo, hz_loK⟩ := hsideParam_spec hL_lo hlo_i
          obtain ⟨t₂, ht₂, z₂, hz₂, hz₂K⟩ := hsideParam_spec hL₂ h2i
          obtain ⟨s₁, _, w₁, hw₁, hw₁K⟩ := hsideParam_spec hL₁ h1j
          obtain ⟨s_lo, _, w_lo, hw_lo, hw_loK⟩ := hsideParam_spec hL_lo hlo_j
          have hne_lo :
              Set.range (geodesicLine h_lo) ≠ Set.range (geodesicLine h₂) := fun heq ↦
            hlt2.ne (congrArg (sideParam i) heq)
          obtain ⟨_, w₂, hw₂L, hw₂S, _, _, _⟩ := chord_separation_hyperbolicCommPolygon hg
            (hℒ_disj hL₁ hL₂ hne12) (hℒ_disj hL_lo hL₂ hne_lo)
            hz₁.1 hz_lo.1 hz₂.1 hw₁.1 hw_lo.1 hz₁K hz_loK hz₂K hw₁K hw_loK
            ⟨by rw [ht₁, ht_lo, ht₂, min_eq_right hlo_lt.le]; exact hlt2,
             by rw [ht₁, ht_lo, ht₂, max_eq_left hlo_lt.le]; exact hgt⟩
          exact ⟨w₂, hw₂L, hw₂S⟩
    refine ⟨h2j, hL₁, hL₂, hne12, h1j, h2j, fun L₃ hL₃ h3j hbet ↦ ?_⟩
    have hne13 : L₁ ≠ L₃ := fun heq ↦ by
      rw [heq] at hbet
      rcases le_total (sideParam j L₃) (sideParam j L₂) with hle | hle
      · rw [min_eq_left hle] at hbet; exact lt_irrefl _ hbet.1
      · rw [max_eq_left hle] at hbet; exact lt_irrefl _ hbet.2
    have hne23 : L₂ ≠ L₃ := fun heq ↦ by
      rw [heq] at hbet
      rcases le_total (sideParam j L₁) (sideParam j L₃) with hle | hle
      · rw [max_eq_right hle] at hbet; exact lt_irrefl _ hbet.2
      · rw [min_eq_right hle] at hbet; exact lt_irrefl _ hbet.1
    obtain ⟨h₁, rfl⟩ := hℒ_frame hL₁
    obtain ⟨h₂, rfl⟩ := hℒ_frame hL₂
    obtain ⟨h₃, rfl⟩ := hℒ_frame hL₃
    obtain ⟨s₁, hs₁, w₁, hw₁, hw₁K⟩ := hsideParam_spec hL₁ h1j
    obtain ⟨s₂, hs₂, w₂, hw₂, hw₂K⟩ := hsideParam_spec hL₂ h2j
    obtain ⟨s₃, hs₃, w₃, hw₃, hw₃K⟩ := hsideParam_spec hL₃ h3j
    obtain ⟨t₁, ht₁, z₁, hz₁, hz₁K⟩ := hsideParam_spec hL₁ h1i
    obtain ⟨t₂, ht₂, z₂, hz₂, hz₂K⟩ := hsideParam_spec hL₂ h2i
    obtain ⟨t₃, z₃, hz₃L, hz₃S, hz₃K, hmin, hmax⟩ :=
      chord_separation_hyperbolicCommPolygon hg
        (hℒ_disj hL₁ hL₃ hne13) (hℒ_disj hL₂ hL₃ hne23)
        hw₁.1 hw₂.1 hw₃.1 hz₁.1 hz₂.1 hw₁K hw₂K hw₃K hz₁K hz₂K
        ⟨by rw [hs₁, hs₂, hs₃]; exact hbet.1, by rw [hs₁, hs₂, hs₃]; exact hbet.2⟩
    have ht₃ := hsideParam_unique hL₃ ⟨hz₃L, hz₃S⟩ hz₃K
    exact hno_i _ hL₃ ⟨z₃, hz₃L, hz₃S⟩
      ⟨by rw [← ht₁, ← ht₂, ← ht₃]; exact hmin,
        by rw [← ht₁, ← ht₂, ← ht₃]; exact hmax⟩
  -- Adjacency is preserved under `hyperbolicCommSideMap g j`
  have hadj_map : ∀ {j : Fin (4 * g)} {L₁ L₂ : Set ℍ},
      AdjOn j L₁ L₂ →
      AdjOn (commPair g j) ((hyperbolicCommSideMap g j : PSL(2, ℝ)) • L₁)
        ((hyperbolicCommSideMap g j : PSL(2, ℝ)) • L₂) := by
    intro j L₁ L₂ ⟨hL₁, hL₂, hne12, h1j, h2j, hno_j⟩
    have hm_mem : hyperbolicCommSideMap g j ∈ hyperbolicSurfaceGroup g hg :=
      hyperbolicCommSideMap_mem_group hg j
    have hm1 := hsideParam_map j hL₁ h1j
    have hm2 := hsideParam_map j hL₂ h2j
    refine ⟨hℒ_smul ⟨_, hm_mem⟩ hL₁, hℒ_smul ⟨_, hm_mem⟩ hL₂,
      fun heq ↦ hne12 ?_,
      hm1.1, hm2.1, fun L₃ hL₃ h3p hbet ↦ ?_⟩
    · have := congrArg ((hyperbolicCommSideMap g j)⁻¹ • ·) heq
      simpa [inv_smul_smul] using this
    set L₃' := (hyperbolicCommSideMap g (commPair g j) : PSL(2, ℝ)) • L₃
    have hm'_mem : hyperbolicCommSideMap g (commPair g j) ∈ hyperbolicSurfaceGroup g hg :=
      hyperbolicCommSideMap_mem_group hg (commPair g j)
    have hm3 := hsideParam_map (commPair g j) hL₃ h3p
    rw [commPair_commPair] at hm3
    refine hno_j L₃' (hℒ_smul ⟨_, hm'_mem⟩ hL₃) hm3.1 ?_
    rw [hm1.2, hm2.2] at hbet
    rw [hm3.2]
    rcases le_total (sideParam j L₁) (sideParam j L₂) with hle | hle
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hbet
      rw [min_eq_left hle, max_eq_right hle]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hbet
      rw [min_eq_right hle, max_eq_left hle]
      exact ⟨by linarith, by linarith⟩
  -- Pick a lift `L₀ ∈ ℒP` of `G` and an adjacent chord `L' ∈ ℒP`
  have hex_L₀ : ∃ L₀ ∈ ℒP, hyperbolicSurfaceProj g hg '' L₀ = G := by
    have hGeq : G = closedGeodesicSet hg (γw ⟨G, hGS'⟩)
        (hγw ⟨G, hGS'⟩) (hnew ⟨G, hGS'⟩) := hGw ⟨G, hGS'⟩
    have hGne : G.Nonempty := by
      rw [hGeq, closedGeodesicSet_eq_image_hyperbolicAxis]
      exact (Set.range_nonempty _).image _
    obtain ⟨x, hxG⟩ := hGne
    obtain ⟨z, hzP, rfl⟩ : x ∈ hyperbolicSurfaceProj g hg '' P.carrier := by
      rw [proj_image_carrier_eq_univ hg]; trivial
    rw [hGeq, closedGeodesicSet_eq_image_hyperbolicAxis] at hxG
    obtain ⟨w, hwAx, hwp⟩ := hxG
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hwp.symm
    refine ⟨(δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γw ⟨G, hGS'⟩) (hγw ⟨G, hGS'⟩)
        (hnew ⟨G, hGS'⟩),
      ⟨⟨⟨G, hGS'⟩, δ, rfl⟩, ⟨z, ⟨w, hwAx, hδ⟩, hzP⟩⟩, ?_⟩
    rw [hℒ_proj_smul, ← closedGeodesicSet_eq_image_hyperbolicAxis, ← hGeq]
  obtain ⟨L₀, ⟨hL₀, hL₀hit⟩, hL₀G⟩ := hex_L₀
  obtain ⟨h₀, rfl⟩ := hℒ_frame hL₀
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀, hall₀⟩ :=
    exists_two_sides_of_geodesicLine_inter_carrier hg (hℒ_miss hL₀) hL₀hit
  -- Find an immediately adjacent chord `L'` on `side a₀`
  obtain ⟨L_hi, hhiB, hhi_gt⟩ := hG_not_max (hmem_B.mpr ⟨hL₀, ha₀, hb₀⟩) hL₀G
  let Above : Finset (Set ℍ) :=
    hℒP_fin.toFinset.filter fun L ↦
      (L ∩ P.side a₀).Nonempty ∧
      sideParam a₀ (Set.range (geodesicLine h₀)) < sideParam a₀ L
  have hAbove_ne : Above.Nonempty := ⟨L_hi, Finset.mem_filter.mpr
    ⟨hℒP_fin.mem_toFinset.mpr ⟨(hmem_B.mp hhiB).1, by
        obtain ⟨z, hzL, hzS⟩ := (hmem_B.mp hhiB).2.1
        exact ⟨z, hzL, hside_sub a₀ hzS⟩⟩,
      (hmem_B.mp hhiB).2.1, hhi_gt⟩⟩
  obtain ⟨L', hL'mem, hL'min⟩ := Above.exists_min_image (sideParam a₀) hAbove_ne
  have hL'_spec := Finset.mem_filter.mp hL'mem
  have hL' : L' ∈ ℒ := (hℒP_fin.mem_toFinset.mp hL'_spec.1).1
  have hL'a₀ : (L' ∩ P.side a₀).Nonempty := hL'_spec.2.1
  have hL'gt : sideParam a₀ (Set.range (geodesicLine h₀)) < sideParam a₀ L' := hL'_spec.2.2
  have hL₀_ne_L' : Set.range (geodesicLine h₀) ≠ L' := fun heq ↦
    hL'gt.ne (congrArg (sideParam a₀) heq)
  have hadj₀ : AdjOn a₀ (Set.range (geodesicLine h₀)) L' := by
    refine ⟨hL₀, hL', hL₀_ne_L', ha₀, hL'a₀, fun L₃ hL₃ h3a hbet ↦ ?_⟩
    rw [min_eq_left hL'gt.le, max_eq_right hL'gt.le] at hbet
    have hL₃A : L₃ ∈ Above := Finset.mem_filter.mpr
      ⟨hℒP_fin.mem_toFinset.mpr ⟨hL₃, by
          obtain ⟨z, hzL, hzS⟩ := h3a
          exact ⟨z, hzL, hside_sub a₀ hzS⟩⟩,
        h3a, hbet.1⟩
    linarith [hL'min L₃ hL₃A]
  -- Core forward ray-tracking lemma: for ANY oriented frame `h` with `L := range (geodesicLine h)`
  -- projecting to `G`, starting at `s_start < s_next` crossing `P` from `side a` to `side b`
  -- with `AdjOn a L L'`, every `s ≥ s_start` stays within `M` of `L'`.
  set M : ℝ := Metric.diam P.carrier
  have hM0 : 0 ≤ M := Metric.diam_nonneg
  have hforward : ∀ (h : PSL(2, ℝ)) (L_adj : Set ℍ) (a b : Fin (4 * g)) (s₀ s₁ : ℝ),
      a ≠ b → s₀ < s₁ →
      Set.range (geodesicLine h) ∈ ℒ →
      hyperbolicSurfaceProj g hg '' Set.range (geodesicLine h) = G →
      AdjOn a (Set.range (geodesicLine h)) L_adj →
      geodesicLine h s₀ ∈ P.side a →
      geodesicLine h s₁ ∈ P.side b →
      ∀ s : ℝ, s₀ ≤ s → ∃ w ∈ L_adj, dist (geodesicLine h s) w ≤ M := by
    intro h L_adj a b s₀ s₁ hab hs01 hLh hLG hadj_init hs₀S hs₁S
    -- Define tile-stepping state
    let StepState : Type :=
      {st : hyperbolicSurfaceGroup g hg × Fin (4 * g) × Fin (4 * g) × ℝ × ℝ //
        st.2.1 ≠ st.2.2.1 ∧ st.2.2.2.1 < st.2.2.2.2 ∧
        AdjOn st.2.1 ((st.1⁻¹ : hyperbolicSurfaceGroup g hg) • Set.range (geodesicLine h))
          ((st.1⁻¹ : hyperbolicSurfaceGroup g hg) • L_adj) ∧
        (st.1⁻¹ : hyperbolicSurfaceGroup g hg) • geodesicLine h st.2.2.2.1 ∈
          P.side st.2.1 ∧
        (st.1⁻¹ : hyperbolicSurfaceGroup g hg) • geodesicLine h st.2.2.2.2 ∈ P.side st.2.2.1}
    have hstep : ∀ st : StepState, ∃ st' : StepState, st'.1.2.2.2.1 = st.1.2.2.2.2 := by
      rintro ⟨⟨δ, a', b', t₀, t₁⟩, hab', ht01, hadj_a, ht₀S, ht₁S⟩
      let δi : PSL(2, ℝ) := (δ⁻¹ : hyperbolicSurfaceGroup g hg)
      have hLδ : δi • Set.range (geodesicLine h) ∈ ℒ :=
        hℒ_smul δ⁻¹ hLh
      have hLδG : hyperbolicSurfaceProj g hg '' (δi • Set.range (geodesicLine h)) = G := by
        rw [hℒ_proj_smul, hLG]
      have hadj_b : AdjOn b' (δi • Set.range (geodesicLine h)) (δi • L_adj) :=
        (hadj_across hab' hadj_a hLδG ⟨_, Set.smul_mem_smul_set ⟨t₁, rfl⟩, ht₁S⟩).2
      have hm_mem : hyperbolicCommSideMap g b' ∈ hyperbolicSurfaceGroup g hg :=
        hyperbolicCommSideMap_mem_group hg b'
      let m : hyperbolicSurfaceGroup g hg := ⟨hyperbolicCommSideMap g b', hm_mem⟩
      let δ' : hyperbolicSurfaceGroup g hg := δ * m⁻¹
      let δ'i : PSL(2, ℝ) := (δ'⁻¹ : hyperbolicSurfaceGroup g hg)
      have hδ'_inv : (δ'⁻¹ : hyperbolicSurfaceGroup g hg) = m * δ⁻¹ := by
        dsimp only [δ']; group
      let a'' : Fin (4 * g) := commPair g b'
      have hadj_a'' : AdjOn a'' (δ'i • Set.range (geodesicLine h)) (δ'i • L_adj) := by
        dsimp only [δ'i]
        rw [hδ'_inv, Subgroup.coe_mul, mul_smul, mul_smul]
        exact hadj_map hadj_b
      have ht₁S' : δ'i • geodesicLine h t₁ ∈ P.side a'' := by
        dsimp only [δ'i]
        rw [hδ'_inv, Subgroup.coe_mul, mul_smul]
        have hms := sp.map_smul_side b'
        rw [hyperbolicCommPairing_map, hyperbolicCommPairing_pair,
          CompactConvexPolygon.side_toConvexPolygon,
          CompactConvexPolygon.side_toConvexPolygon] at hms
        rw [← hms]; exact Set.smul_mem_smul_set ht₁S
      have hLδ'_rg : δ'i • Set.range (geodesicLine h) = Set.range (geodesicLine (δ'i * h)) :=
        smul_range_geodesicLine _ h
      have hLδ' : Set.range (geodesicLine (δ'i * h)) ∈ ℒ :=
        hLδ'_rg ▸ hℒ_smul δ'⁻¹ hLh
      have hLδ'_hit : (Set.range (geodesicLine (δ'i * h)) ∩ P.carrier).Nonempty :=
        ⟨_, ⟨t₁, (smul_geodesicLine _ h t₁).symm⟩, hside_sub a'' ht₁S'⟩
      obtain ⟨j₁, j₂, hj12, hj1, hj2, hjall⟩ :=
        exists_two_sides_of_geodesicLine_inter_carrier hg (hℒ_miss hLδ') hLδ'_hit
      have ha''_mem : a'' = j₁ ∨ a'' = j₂ :=
        hjall a'' ⟨_, ⟨t₁, (smul_geodesicLine _ h t₁).symm⟩, ht₁S'⟩
      have hex_other : ∃ b'' : Fin (4 * g), a'' ≠ b'' ∧
          (Set.range (geodesicLine (δ'i * h)) ∩ P.side b'').Nonempty := by
        rcases ha''_mem with rfl | rfl
        · exact ⟨j₂, hj12, hj2⟩
        · exact ⟨j₁, hj12.symm, hj1⟩
      obtain ⟨b'', hab'', ⟨w'', ⟨t₂, ht₂⟩, hw''S⟩⟩ := hex_other
      have ht₂S' : δ'i • geodesicLine h t₂ ∈ P.side b'' := by
        rw [smul_geodesicLine, ht₂]; exact hw''S
      have ht12_ne : t₁ ≠ t₂ := fun heq ↦ by
        have hzp : P.toConvexPolygon.vertex a'' ≠ .inl (geodesicLine (δ'i * h) t₁) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
          intro hveq; exact hℒ_miss hLδ' a'' ((Sum.inl.inj hveq).symm ▸ ⟨t₁, rfl⟩)
        have hzq : P.toConvexPolygon.vertex (a'' + 1) ≠ .inl (geodesicLine (δ'i * h) t₁) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
          intro hveq; exact hℒ_miss hLδ' (a'' + 1) ((Sum.inl.inj hveq).symm ▸ ⟨t₁, rfl⟩)
        have hl := P.toConvexPolygon.mem_leftHalfPlane_of_mem_side
          (CompactConvexPolygon.side_toConvexPolygon _ a'' ▸
            (smul_geodesicLine _ h t₁ ▸ ht₁S'))
          hzp hzq hab''.symm
        exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) hl
          (P.toConvexPolygon.side_subset_range_sideGeodesic b''
            (CompactConvexPolygon.side_toConvexPolygon _ b'' ▸
              (heq ▸ (smul_geodesicLine _ h t₂ ▸ ht₂S'))))
      -- Show `t₁ < t₂` using `sp.mem_interior_union_smul_carrier_of_mem_side`
      have ht12 : t₁ < t₂ := by
        set z₁ := δi • geodesicLine h t₁
        have hz₁_in : z₁ ∈ interior (P.toConvexPolygon.carrier ∪
            (sp.map a'' • P.toConvexPolygon.carrier)) := by
          have hp_eq : sp.pair a'' = b' := by
            rw [hyperbolicCommPairing_pair]; exact commPair_commPair g b'
          have hzp : P.toConvexPolygon.vertex (sp.pair a'') ≠ .inl z₁ := by
            rw [hp_eq, CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
            intro heq
            exact hℒ_miss hLδ b'
              ((Sum.inl.inj heq).symm ▸ Set.smul_mem_smul_set ⟨t₁, rfl⟩)
          have hzq : P.toConvexPolygon.vertex (sp.pair a'' + 1) ≠ .inl z₁ := by
            rw [hp_eq, CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
            intro heq
            exact hℒ_miss hLδ (b' + 1)
              ((Sum.inl.inj heq).symm ▸ Set.smul_mem_smul_set ⟨t₁, rfl⟩)
          exact sp.mem_interior_union_smul_carrier_of_mem_side a''
            (by rw [hp_eq, CompactConvexPolygon.side_toConvexPolygon]; exact ht₁S) hzp hzq
        have hcont : Continuous (fun s : ℝ ↦ δi • geodesicLine h s) :=
          (continuous_const_smul _).comp (isometry_geodesicLine h).continuous
        have hev : ∀ᶠ s in 𝓝 t₁, δi • geodesicLine h s ∈
            P.toConvexPolygon.carrier ∪ (sp.map a'' • P.toConvexPolygon.carrier) :=
          hcont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hz₁_in)
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
        set s_eps : ℝ := t₁ + ε / 2
        have hs_mem := hball (y := s_eps) (by
          rw [Real.dist_eq, show s_eps - t₁ = ε / 2 by dsimp [s_eps]; ring,
            abs_of_pos (half_pos hε)]; linarith)
        have hnotP : δi • geodesicLine h s_eps ∉ P.carrier := by
          intro hmem
          have hIcc := geodesicLine_inter_carrier_eq_image_Icc hg (h := δi * h)
            (hℒ_miss (smul_range_geodesicLine _ h ▸ hLδ)) hab' ht01
            (by rw [← smul_geodesicLine]; exact ht₀S)
            (by rw [← smul_geodesicLine]; exact ht₁S)
          have hmem' : geodesicLine (δi * h) s_eps ∈
              geodesicLine (δi * h) '' Set.Icc t₀ t₁ := by
            rw [← hIcc]
            exact ⟨⟨s_eps, rfl⟩, by rw [← smul_geodesicLine]; exact hmem⟩
          obtain ⟨u, hu, hueq⟩ := hmem'
          have hsu := geodesicLine_injective _ hueq
          dsimp only [s_eps] at hsu; linarith [hu.2, hε]
        have hin_smul : δi • geodesicLine h s_eps ∈ sp.map a'' • P.carrier := by
          rw [CompactConvexPolygon.carrier_toConvexPolygon] at hs_mem
          exact hs_mem.resolve_left hnotP
        have hm_inv : (sp.map a'')⁻¹ = hyperbolicCommSideMap g b' := by
          rw [hyperbolicCommPairing_map, hyperbolicCommSideMap_pair, inv_inv]
        have hin_P' : δ'i • geodesicLine h s_eps ∈ P.carrier := by
          dsimp only [δ'i]
          rw [hδ'_inv, Subgroup.coe_mul, mul_smul]
          have h1 := Set.mem_smul_set_iff_inv_smul_mem.mp hin_smul
          rwa [hm_inv] at h1
        by_contra hnotlt; push Not at hnotlt
        have ht21 : t₂ < t₁ := lt_of_le_of_ne hnotlt ht12_ne.symm
        have hIcc' := geodesicLine_inter_carrier_eq_image_Icc hg (h := δ'i * h)
          (hℒ_miss hLδ') hab''.symm ht21
          (by rw [← smul_geodesicLine]; exact ht₂S')
          (by rw [← smul_geodesicLine]; exact ht₁S')
        have hmem' : geodesicLine (δ'i * h) s_eps ∈
            geodesicLine (δ'i * h) '' Set.Icc t₂ t₁ := by
          rw [← hIcc']
          exact ⟨⟨s_eps, rfl⟩, by rw [← smul_geodesicLine]; exact hin_P'⟩
        obtain ⟨u, hu, hueq⟩ := hmem'
        have hsu := geodesicLine_injective _ hueq
        dsimp only [s_eps] at hsu; linarith [hu.2, hε]
      exact ⟨⟨⟨δ', a'', b'', t₁, t₂⟩, hab'', ht12, hadj_a'', ht₁S', ht₂S'⟩,
        rfl⟩
    choose next hnext using hstep
    let st₀ : StepState := ⟨⟨1, a, b, s₀, s₁⟩, hab, hs01, by simpa using hadj_init,
      by simpa using hs₀S, by simpa using hs₁S⟩
    let seq : ℕ → StepState := fun n ↦ next^[n] st₀
    have hseq_t : ∀ n : ℕ, (seq (n + 1)).1.2.2.2.1 = (seq n).1.2.2.2.2 := fun n ↦ by
      simp only [seq, Function.iterate_succ_apply']; exact hnext _
    have hseq_lt : ∀ n : ℕ, (seq n).1.2.2.2.1 < (seq (n + 1)).1.2.2.2.1 := fun n ↦ by
      rw [hseq_t n]; exact (seq n).2.2.1
    have hseq_strict : StrictMono (fun n : ℕ ↦ (seq n).1.2.2.2.1) :=
      strictMono_nat_of_lt_succ hseq_lt
    -- Show `t_n → ∞` (unbounded above) using `ProperlyDiscontinuousSMul`
    have hunb : ∀ s : ℝ, ∃ n : ℕ, s < (seq n).1.2.2.2.1 := by
      intro s; by_contra hbd; push Not at hbd
      let Ks : Set ℍ := geodesicLine h '' Set.Icc s₀ s
      have hKs : IsCompact Ks := isCompact_Icc.image (isometry_geodesicLine h).continuous
      let F : Set (hyperbolicSurfaceGroup g hg) := {δ | (δ • P.carrier ∩ Ks).Nonempty}
      have hF : F.Finite :=
        ProperlyDiscontinuousSMul.finite_disjoint_inter_image P.isCompact_carrier hKs
      have hmemF : ∀ n : ℕ, (seq n).1.1 ∈ F := fun n ↦ by
        refine ⟨geodesicLine h (seq n).1.2.2.2.1, ?_,
          ⟨(seq n).1.2.2.2.1, ⟨hseq_strict.monotone (Nat.zero_le n), hbd n⟩, rfl⟩⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem]
        exact hside_sub _ (seq n).2.2.2.2.1
      have hinj_δ : Function.Injective (fun n : ℕ ↦ (seq n).1.1) := by
        intro n₁ n₂ heq
        dsimp only at heq
        by_contra hne
        have hIcc : ∀ n : ℕ,
            Set.range (geodesicLine h) ∩ (((seq n).1.1 : PSL(2, ℝ)) • P.carrier) =
              geodesicLine h '' Set.Icc (seq n).1.2.2.2.1 (seq n).1.2.2.2.2 := fun n ↦ by
          let gn : PSL(2, ℝ) := ((seq n).1.1⁻¹ : hyperbolicSurfaceGroup g hg)
          have h1 := geodesicLine_inter_carrier_eq_image_Icc hg (h := gn * h)
            (hℒ_miss (smul_range_geodesicLine _ h ▸ hℒ_smul (seq n).1.1⁻¹ hLh))
            (seq n).2.1 (seq n).2.2.1
            (by rw [← smul_geodesicLine]; exact (seq n).2.2.2.2.1)
            (by rw [← smul_geodesicLine]; exact (seq n).2.2.2.2.2)
          ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
          constructor
          · rintro ⟨⟨r, rfl⟩, hz⟩
            have hmem1 : geodesicLine (gn * h) r ∈
                Set.range (geodesicLine (gn * h)) ∩ P.carrier :=
              ⟨⟨r, rfl⟩, by
                rw [← smul_geodesicLine]
                exact Set.mem_smul_set_iff_inv_smul_mem.mp hz⟩
            rw [h1] at hmem1
            obtain ⟨u, hu, hueq⟩ := hmem1
            exact ⟨u, hu, congrArg (geodesicLine h) (geodesicLine_injective _ hueq)⟩
          · rintro ⟨u, hu, rfl⟩
            refine ⟨⟨u, rfl⟩, Set.mem_smul_set_iff_inv_smul_mem.mpr ?_⟩
            have hmem0 : geodesicLine (gn * h) u ∈
                Set.range (geodesicLine (gn * h)) ∩ P.carrier := by
              rw [h1]; exact ⟨u, hu, rfl⟩
            have hmem1 : geodesicLine (gn * h) u ∈ P.carrier := hmem0.2
            rwa [← smul_geodesicLine] at hmem1
        have heqI : geodesicLine h '' Set.Icc (seq n₁).1.2.2.2.1 (seq n₁).1.2.2.2.2 =
            geodesicLine h '' Set.Icc (seq n₂).1.2.2.2.1 (seq n₂).1.2.2.2.2 := by
          rw [← hIcc n₁, ← hIcc n₂, heq]
        have hIcc_eq : Set.Icc (seq n₁).1.2.2.2.1 (seq n₁).1.2.2.2.2 =
            Set.Icc (seq n₂).1.2.2.2.1 (seq n₂).1.2.2.2.2 :=
          (geodesicLine_injective h).image_injective heqI
        have hlo : (seq n₁).1.2.2.2.1 = (seq n₂).1.2.2.2.1 := by
          have h1 : (seq n₁).1.2.2.2.1 ∈ Set.Icc (seq n₂).1.2.2.2.1 (seq n₂).1.2.2.2.2 :=
            hIcc_eq ▸ Set.left_mem_Icc.mpr (seq n₁).2.2.1.le
          have h2 : (seq n₂).1.2.2.2.1 ∈ Set.Icc (seq n₁).1.2.2.2.1 (seq n₁).1.2.2.2.2 :=
            hIcc_eq.symm ▸ Set.left_mem_Icc.mpr (seq n₂).2.2.1.le
          exact le_antisymm h2.1 h1.1
        exact hne (hseq_strict.injective hlo)
      have hfin_univ : (Set.univ : Set ℕ).Finite := by
        have h1 := (hF.subset (Set.range_subset_iff.mpr hmemF)).preimage hinj_δ.injOn
        rwa [Set.preimage_range] at h1
      exact Set.infinite_univ hfin_univ
    intro s hs
    have hex_n : ∃ n : ℕ, (seq n).1.2.2.2.1 ≤ s ∧ s ≤ (seq n).1.2.2.2.2 := by
      obtain ⟨N, hN⟩ := hunb s
      induction N with
      | zero => exact absurd hs (not_le.mpr hN)
      | succ k ih =>
        by_cases hk : s < (seq k).1.2.2.2.1
        · exact ih hk
        · push Not at hk
          exact ⟨k, hk, by rw [← hseq_t k]; exact hN.le⟩
    obtain ⟨n, hn1, hn2⟩ := hex_n
    set δn := (seq n).1.1
    let δni : PSL(2, ℝ) := (δn⁻¹ : hyperbolicSurfaceGroup g hg)
    have hsP : δni • geodesicLine h s ∈ P.carrier := by
      have h1 := geodesicLine_inter_carrier_eq_image_Icc hg (h := δni * h)
        (hℒ_miss (smul_range_geodesicLine _ h ▸ hℒ_smul δn⁻¹ hLh))
        (seq n).2.1 (seq n).2.2.1
        (by rw [← smul_geodesicLine]; exact (seq n).2.2.2.2.1)
        (by rw [← smul_geodesicLine]; exact (seq n).2.2.2.2.2)
      have hmem0 : geodesicLine (δni * h) s ∈
          Set.range (geodesicLine (δni * h)) ∩ P.carrier := by
        rw [h1]; exact ⟨s, ⟨hn1, hn2⟩, rfl⟩
      have hmem : geodesicLine (δni * h) s ∈ P.carrier := hmem0.2
      rwa [← smul_geodesicLine] at hmem
    obtain ⟨w₀, hw₀L, hw₀S⟩ := (seq n).2.2.2.1.2.2.2.2.1
    have hw₀P : w₀ ∈ P.carrier := hside_sub _ hw₀S
    refine ⟨(δn : PSL(2, ℝ)) • w₀, ?_, ?_⟩
    · obtain ⟨u, hu, huw⟩ := hw₀L
      have : (δn : PSL(2, ℝ)) • w₀ = u := by
        rw [← huw]; change (δn : PSL(2, ℝ)) • ((δn : PSL(2, ℝ))⁻¹ • u) = u
        exact smul_inv_smul _ _
      rwa [this]
    · have hd := dist_smul (δn : PSL(2, ℝ)) (δni • geodesicLine h s) w₀
      have heq : (δn : PSL(2, ℝ)) • (δni • geodesicLine h s) = geodesicLine h s := by
        change (δn : PSL(2, ℝ)) • ((δn : PSL(2, ℝ))⁻¹ • geodesicLine h s) =
          geodesicLine h s
        exact smul_inv_smul _ _
      rw [heq] at hd
      rw [hd]
      exact Metric.dist_le_diam_of_mem P.isCompact_carrier.isBounded hsP hw₀P
  -- Combine forward and backward rays for `L₀ = range (geodesicLine h₀)` and `L'`
  have hadj_b₀ : AdjOn b₀ (Set.range (geodesicLine h₀)) L' :=
    (hadj_across hab₀ hadj₀ hL₀G hb₀).2
  obtain ⟨z_a, ⟨s_a, hs_a⟩, hz_aS⟩ := ha₀
  obtain ⟨z_b, ⟨s_b, hs_b⟩, hz_bS⟩ := hb₀
  have hs_ne : s_a ≠ s_b := fun heq ↦ by
    have hz : z_a = z_b := hs_a.symm.trans (heq ▸ hs_b)
    have hzp : P.toConvexPolygon.vertex a₀ ≠ .inl z_a := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
      intro hveq; exact hℒ_miss hL₀ a₀ ((Sum.inl.inj hveq).symm ▸ ⟨s_a, hs_a⟩)
    have hzq : P.toConvexPolygon.vertex (a₀ + 1) ≠ .inl z_a := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
      intro hveq; exact hℒ_miss hL₀ (a₀ + 1) ((Sum.inl.inj hveq).symm ▸ ⟨s_a, hs_a⟩)
    exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _)
      (P.toConvexPolygon.mem_leftHalfPlane_of_mem_side
        (CompactConvexPolygon.side_toConvexPolygon _ a₀ ▸ hz_aS) hzp hzq hab₀.symm)
      (P.toConvexPolygon.side_subset_range_sideGeodesic b₀
        (CompactConvexPolygon.side_toConvexPolygon _ b₀ ▸ (hz ▸ hz_bS)))
  have hbdd_all : ∀ s : ℝ, ∃ w ∈ L', dist (geodesicLine h₀ s) w ≤ M := by
    intro s
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · by_cases hs : s_a ≤ s
      · exact hforward h₀ L' a₀ b₀ s_a s_b hab₀ hlt hL₀ hL₀G hadj₀
          (hs_a ▸ hz_aS) (hs_b ▸ hz_bS) s hs
      · push Not at hs
        have h1 := hforward (h₀ * TauCeti.pslS) L' b₀ a₀ (-s_b) (-s_a)
          hab₀.symm (by linarith)
          (range_geodesicLine_mul_pslS h₀ ▸ hL₀) (range_geodesicLine_mul_pslS h₀ ▸ hL₀G)
          (range_geodesicLine_mul_pslS h₀ ▸ hadj_b₀)
          (by rw [geodesicLine_mul_pslS, neg_neg]; exact hs_b ▸ hz_bS)
          (by rw [geodesicLine_mul_pslS, neg_neg]; exact hs_a ▸ hz_aS) (-s) (by linarith)
        simpa [geodesicLine_mul_pslS] using h1
    · by_cases hs : s_b ≤ s
      · exact hforward h₀ L' b₀ a₀ s_b s_a hab₀.symm hgt hL₀ hL₀G hadj_b₀
          (hs_b ▸ hz_bS) (hs_a ▸ hz_aS) s hs
      · push Not at hs
        have h1 := hforward (h₀ * TauCeti.pslS) L' a₀ b₀ (-s_a) (-s_b) hab₀ (by linarith)
          (range_geodesicLine_mul_pslS h₀ ▸ hL₀) (range_geodesicLine_mul_pslS h₀ ▸ hL₀G)
          (range_geodesicLine_mul_pslS h₀ ▸ hadj₀)
          (by rw [geodesicLine_mul_pslS, neg_neg]; exact hs_a ▸ hz_aS)
          (by rw [geodesicLine_mul_pslS, neg_neg]; exact hs_b ▸ hz_bS) (-s) (by linarith)
        simpa [geodesicLine_mul_pslS] using h1
  obtain ⟨h', rfl⟩ := hℒ_frame hL'
  have hsame : Set.range (geodesicLine h₀) = Set.range (geodesicLine h') :=
    range_geodesicLine_eq_of_bounded_dist hM0 fun s ↦ by
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hbdd_all s; exact ⟨t, ht⟩
  exact hL₀_ne_L' hsame

end KneserBound

end TopologicalSpace
