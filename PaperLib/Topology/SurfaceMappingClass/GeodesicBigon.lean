module

public import PaperLib.Topology.SurfaceMappingClass.GeodesicTaming

/-!
# Upper-Half-Plane Bigon Geometry and Bigon Existence

This module provides the planar/hyperbolic bigon geometry and bigon existence on
`HyperbolicSurface g hg` (`2 ≤ g`) used by `InnermostBigon.lean` and `GeodesicIsotopy.lean`:

1. **Upper-half-plane Jordan disks**:
   - `filledHull_subset_upperHalfPlane`, `isCompact_preimage_filledHull`,
     `isConnected_preimage_jordanInside`, `smul_jordan_upperHalfPlane`: `PSL(2, ℝ)` equivariance
     of Jordan interiors and filled hulls in `ℍ`.
   - `jordanSubdisk_of_subset_filledHull`: point-set chord subdisk inclusion.
   - `isJordanCurve_union_Icc_uIcc`, `isJordanCurve_bigon`: bigon Jordan curves and half-plane
     containment.
   - `exists_chord_in_jordanInside`: extracting a chord of a curve meeting `jordanInside`.
2. **Bigon existence** (`exists_bigon_of_inter_nonempty`):
   every transversely lifted essential simple closed curve meeting `closedGeodesicSet hg γ`
   forms a bigon with some deck translate `δ • hyperbolicAxis`.
3. **Compactness and escape helpers** (`finite_compact_inter_preimage_finite`,
   `exists_escape_compact_equivariant`): finiteness of crossings in compact sets and escape of
   equivariant lifts from compact sets in `ℍ`.
-/

@[expose] public section

open scoped Real Topology UpperHalfPlane unitInterval MatrixGroups Pointwise OnePoint
open Set Filter Metric UpperHalfPlane TauCeti TauCeti.UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (mk_smul_zero_eq_infty_iff mk_smul_infty_eq_infty_iff
  mk_smul_zero_eq_coe_iff mk_smul_infty_eq_coe_iff)

namespace TopologicalSpace

/-! ### Section 1: Upper-Half-Plane Jordan Disks and Bigon Geometry -/

section BigonGeometry

/-- Any Jordan curve in `ℍ` has its entire filled hull inside `{z : ℂ | 0 < z.im}`. -/
theorem filledHull_subset_upperHalfPlane {J : Set ℍ}
    (hJ : IsJordanCurve (UpperHalfPlane.coe '' J)) :
    filledHull (UpperHalfPlane.coe '' J) ⊆ UpperHalfPlane.coe '' (Set.univ : Set ℍ) := by
  obtain ⟨z₀, hz₀J, hmin⟩ :=
    hJ.isCompact.exists_isMinOn hJ.nonempty Complex.continuous_im.continuousOn
  obtain ⟨w₀, _, rfl⟩ := hz₀J
  have hy₀ : 0 < w₀.im := w₀.im_pos
  let H : Set ℂ := {z : ℂ | z.im < w₀.im}
  have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
    simp only [H, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hH_conn : IsConnected H := ⟨⟨0, by simp [H, hy₀]⟩, hH_conv.isPreconnected⟩
  have hH_disj : Disjoint H (UpperHalfPlane.coe '' J) := by
    rw [Set.disjoint_left]; intro z hzH hzJ
    have hle : w₀.im ≤ z.im := hmin hzJ
    simp only [H, Set.mem_ofPred_eq] at hzH; linarith
  have hH_unb : ¬ Bornology.IsBounded H := fun hb ↦ by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    let n : ℕ := Nat.floor (max R 0) + 1
    have hn : R < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left R 0) (by exact_mod_cast Nat.lt_floor_add_one (max R 0))
    have hmem : (-((n : ℝ) : ℂ) * Complex.I) ∈ H := by
      simp only [H, Set.mem_ofPred_eq, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_re,
        mul_zero, add_zero]
      linarith
    have hle := mem_closedBall_zero_iff.mp (hR hmem)
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
    linarith
  have hH_out : H ⊆ jordanOutside (UpperHalfPlane.coe '' J) := by
    rcases hJ.subset_jordanInside_or_jordanOutside hH_conn.isPreconnected hH_disj with hin | hout
    · exact absurd (hJ.isBounded_jordanInside.subset hin) hH_unb
    · exact hout
  intro z hz
  have him : w₀.im ≤ z.im := by
    by_contra hlt; push Not at hlt
    exact (mem_jordanOutside_iff.mp (hH_out hlt)) hz
  exact ⟨UpperHalfPlane.mk z (hy₀.trans_le him), Set.mem_univ _, rfl⟩

/-- The `ℍ`-preimage of `filledHull (UpperHalfPlane.coe '' J)` is compact in `ℍ`. -/
theorem isCompact_preimage_filledHull {J : Set ℍ}
    (hJ : IsJordanCurve (UpperHalfPlane.coe '' J)) :
    IsCompact (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J)) := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr ?_
  have heq : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J)) =
      filledHull (UpperHalfPlane.coe '' J) := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, he⟩ ↦ he ▸ hw, fun hz ↦ by
      obtain ⟨w, _, rfl⟩ := filledHull_subset_upperHalfPlane hJ hz; exact ⟨w, hz, rfl⟩⟩
  rw [heq]; exact hJ.isCompact_filledHull

/-- The `ℍ`-preimage of `jordanInside (UpperHalfPlane.coe '' J)` is connected in `ℍ`. -/
theorem isConnected_preimage_jordanInside {J : Set ℍ}
    (hJ : IsJordanCurve (UpperHalfPlane.coe '' J)) :
    IsConnected (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J)) := by
  let I_ℍ : Set ℍ := UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J)
  have heq : UpperHalfPlane.coe '' I_ℍ = jordanInside (UpperHalfPlane.coe '' J) := by
    ext z; simp only [I_ℍ, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, he⟩ ↦ he ▸ hw, fun hz ↦ by
      obtain ⟨w, _, rfl⟩ :=
        filledHull_subset_upperHalfPlane hJ (jordanInside_subset_filledHull _ hz)
      exact ⟨w, hz, rfl⟩⟩
  have he : IsConnected (UpperHalfPlane.coe '' I_ℍ) := heq.symm ▸ hJ.isConnected_jordanInside
  refine ⟨let ⟨_, ⟨w, hw, _⟩⟩ := he.nonempty; ⟨w, hw⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  obtain ⟨z, ⟨w, hw, rfl⟩, ⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩ :=
    he.isPreconnected _ _ (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU₁)
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU₂)
      (by rintro _ ⟨p, hp, rfl⟩; rcases hcov hp with h1 | h2
          · exact Or.inl ⟨p, h1, rfl⟩
          · exact Or.inr ⟨p, h2, rfl⟩)
      (let ⟨p, hpI, hp1⟩ := hne₁; ⟨(p : ℂ), ⟨p, hpI, rfl⟩, ⟨p, hp1, rfl⟩⟩)
      (let ⟨p, hpI, hp2⟩ := hne₂; ⟨(p : ℂ), ⟨p, hpI, rfl⟩, ⟨p, hp2, rfl⟩⟩)
  exact ⟨w, hw, UpperHalfPlane.coe_injective hu_eq ▸ hu, UpperHalfPlane.coe_injective hv_eq ▸ hv⟩

/-- `PSL(2, ℝ)` preserves `IsJordanCurve`, `jordanInside`, and `filledHull` in `ℍ`. -/
theorem smul_jordan_upperHalfPlane (k : PSL(2, ℝ)) {J : Set ℍ}
    (hJ : IsJordanCurve (UpperHalfPlane.coe '' J)) :
    IsJordanCurve (UpperHalfPlane.coe '' (k • J)) ∧
    UpperHalfPlane.coe '' (k • (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J))) =
      jordanInside (UpperHalfPlane.coe '' (k • J)) ∧
    UpperHalfPlane.coe '' (k • (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J))) =
      filledHull (UpperHalfPlane.coe '' (k • J)) := by
  have hisJ : ∀ (g : PSL(2, ℝ)) {S : Set ℍ}, IsJordanCurve (UpperHalfPlane.coe '' S) →
      IsJordanCurve (UpperHalfPlane.coe '' (g • S)) := by
    intro g S hS
    obtain ⟨e⟩ := isJordanCurve_iff.mp hS
    let e_smul : (UpperHalfPlane.coe '' (g • S) : Set ℂ) ≃ₜ (UpperHalfPlane.coe '' S : Set ℂ) :=
      { toFun := fun z ↦ ⟨(g⁻¹ • UpperHalfPlane.mk z.1 (by
            obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.im_pos) : ℍ), by
          obtain ⟨_, ⟨w, hwS, rfl⟩, hw_eq⟩ := z.2
          refine ⟨w, hwS, ?_⟩; congr 1
          have hmk : UpperHalfPlane.mk z.1
              (by obtain ⟨w', _, hw'⟩ := z.2; exact hw' ▸ w'.im_pos) = g • w :=
            UpperHalfPlane.coe_injective hw_eq.symm
          rw [hmk, inv_smul_smul]⟩
        invFun := fun z ↦ ⟨(g • UpperHalfPlane.mk z.1 (by
            obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.im_pos) : ℍ), by
          obtain ⟨w, hwS, hw_eq⟩ := z.2
          refine ⟨g • w, ⟨w, hwS, rfl⟩, ?_⟩; congr 2
          exact UpperHalfPlane.coe_injective hw_eq⟩
        left_inv := fun z ↦ by
          apply Subtype.ext; dsimp only
          have hmk : UpperHalfPlane.mk ((g⁻¹ • UpperHalfPlane.mk z.1 (by
              obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.im_pos) : ℍ) : ℂ) _ =
              g⁻¹ • UpperHalfPlane.mk z.1 (by obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.im_pos) := rfl
          rw [hmk, smul_inv_smul]
        right_inv := fun z ↦ by
          apply Subtype.ext; dsimp only
          have hmk : UpperHalfPlane.mk ((g • UpperHalfPlane.mk z.1 (by
              obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.im_pos) : ℍ) : ℂ) _ =
              g • UpperHalfPlane.mk z.1 (by obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.im_pos) := rfl
          rw [hmk, inv_smul_smul]
        continuous_toFun := continuous_induced_rng.mpr
          (UpperHalfPlane.continuous_coe.comp ((continuous_const_smul g⁻¹).comp
            (continuous_induced_rng.mpr continuous_subtype_val)))
        continuous_invFun := continuous_induced_rng.mpr
          (UpperHalfPlane.continuous_coe.comp ((continuous_const_smul g).comp
            (continuous_induced_rng.mpr continuous_subtype_val))) }
    exact isJordanCurve_iff.mpr ⟨e_smul.trans e⟩
  have hsub : ∀ (g : PSL(2, ℝ)) {S : Set ℍ} (hS : IsJordanCurve (UpperHalfPlane.coe '' S)),
      UpperHalfPlane.coe '' (g • (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' S))) ⊆
        jordanInside (UpperHalfPlane.coe '' (g • S)) := by
    intro g S hS
    have hSg : IsJordanCurve (UpperHalfPlane.coe '' (g • S)) := hisJ g hS
    let I_ℍ : Set ℍ := UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' S)
    let F_ℍ : Set ℍ := UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' S)
    let V : Set ℂ := UpperHalfPlane.coe '' (g • I_ℍ)
    let K : Set ℂ := UpperHalfPlane.coe '' (g • F_ℍ)
    have hK_comp : IsCompact K :=
      ((isCompact_preimage_filledHull hS).image (continuous_const_smul g)).image
        UpperHalfPlane.continuous_coe
    have hV_open : IsOpen V :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
        ((hS.isOpen_jordanInside.preimage UpperHalfPlane.continuous_coe).smul g)
    have hV_conn : IsConnected V :=
      ((isConnected_preimage_jordanInside hS).image _
        (continuous_const_smul g).continuousOn).image _
        UpperHalfPlane.continuous_coe.continuousOn
    have hV_disj : Disjoint V (UpperHalfPlane.coe '' (g • S)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩ ⟨_, ⟨w₂, hw₂, rfl⟩, heq⟩
      have h12 : w₁ = w₂ := MulAction.injective g (UpperHalfPlane.coe_injective heq.symm)
      exact (mem_jordanInside_iff.mp hw₁).2 ⟨w₂, hw₂, by rw [h12]⟩
    have hK_eq : K = V ∪ UpperHalfPlane.coe '' (g • S) := by
      ext z
      simp only [K, V, F_ℍ, I_ℍ, Set.mem_union, Set.mem_image, Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨w, hwF, rfl⟩, rfl⟩
        rw [← jordanInside_union_self] at hwF
        rcases hwF with hwI | ⟨w', hw'S, hw'eq⟩
        · exact Or.inl ⟨g • w, ⟨w, hwI, rfl⟩, rfl⟩
        · exact Or.inr ⟨g • w, ⟨w, UpperHalfPlane.coe_injective hw'eq ▸ hw'S, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨w, hwI, rfl⟩, rfl⟩ | ⟨_, ⟨w, hwS, rfl⟩, rfl⟩)
        · exact ⟨g • w, ⟨w, jordanInside_subset_filledHull _ hwI, rfl⟩, rfl⟩
        · exact ⟨g • w, ⟨w, subset_filledHull ⟨w, hwS, rfl⟩, rfl⟩, rfl⟩
    have hV_sub_K : V ⊆ K := hK_eq ▸ Set.subset_union_left
    rcases hSg.subset_jordanInside_or_jordanOutside hV_conn.isPreconnected hV_disj with hin | hout
    · exact hin
    · exfalso
      have hcl_sub : closure V ⊆ K := closure_minimal hV_sub_K hK_comp.isClosed
      have hV_eq_out : jordanOutside (UpperHalfPlane.coe '' (g • S)) ⊆ V := by
        intro z hz; by_contra hzV
        have hcov : jordanOutside (UpperHalfPlane.coe '' (g • S)) ⊆ V ∪ (closure V)ᶜ := by
          intro x hx; by_cases hxcl : x ∈ closure V
          · left; exact (hK_eq ▸ hcl_sub hxcl).resolve_right
              (fun hs ↦ (mem_jordanOutside_iff.mp hx) (subset_filledHull hs))
          · exact Or.inr hxcl
        obtain ⟨x, _, hxV, hxC⟩ := hSg.isConnected_jordanOutside.isPreconnected V (closure V)ᶜ
          hV_open isClosed_closure.isOpen_compl hcov
          (let ⟨v, hv⟩ := hV_conn.nonempty; ⟨v, hout hv, hv⟩)
          ⟨z, hz, fun hcl ↦ (hK_eq ▸ hcl_sub hcl).elim hzV
            (fun hs ↦ (mem_jordanOutside_iff.mp hz) (subset_filledHull hs))⟩
        exact hxC (subset_closure hxV)
      exact hSg.not_isBounded_jordanOutside (hK_comp.isBounded.subset (hV_eq_out.trans hV_sub_K))
  have hJk : IsJordanCurve (UpperHalfPlane.coe '' (k • J)) := hisJ k hJ
  have hI_eq :
      UpperHalfPlane.coe '' (k • (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J))) =
      jordanInside (UpperHalfPlane.coe '' (k • J)) := by
    refine Subset.antisymm (hsub k hJ) fun z hz ↦ ?_
    obtain ⟨w, _, rfl⟩ := filledHull_subset_upperHalfPlane hJk (jordanInside_subset_filledHull _ hz)
    have hinv : (k⁻¹ • w : ℍ) ∈ UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J) := by
      have hmem := hsub k⁻¹ hJk ⟨k⁻¹ • w, ⟨w, hz, rfl⟩, rfl⟩
      rwa [inv_smul_smul] at hmem
    exact ⟨w, ⟨k⁻¹ • w, hinv, smul_inv_smul k w⟩, rfl⟩
  have hF_eq :
      UpperHalfPlane.coe '' (k • (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J))) =
      filledHull (UpperHalfPlane.coe '' (k • J)) := by
    rw [← jordanInside_union_self (UpperHalfPlane.coe '' (k • J)), ← hI_eq]
    ext z; simp only [Set.mem_union, Set.mem_image, Set.mem_smul_set, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨w, hwF, rfl⟩, rfl⟩
      rw [← jordanInside_union_self] at hwF
      rcases hwF with hwI | ⟨w', hw'J, hweq⟩
      · exact Or.inl ⟨k • w, ⟨w, hwI, rfl⟩, rfl⟩
      · exact Or.inr ⟨k • w, ⟨w, UpperHalfPlane.coe_injective hweq ▸ hw'J, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨w, hwI, rfl⟩, rfl⟩ | ⟨_, ⟨w, hwJ, rfl⟩, rfl⟩)
      · exact ⟨k • w, ⟨w, jordanInside_subset_filledHull _ hwI, rfl⟩, rfl⟩
      · exact ⟨k • w, ⟨w, subset_filledHull ⟨w, hwJ, rfl⟩, rfl⟩, rfl⟩
  exact ⟨hJk, hI_eq, hF_eq⟩

/-- Point-set subdisk inclusion: if a Jordan curve `J₁` lies in `filledHull J`, then
`filledHull J₁ ⊆ filledHull J`, `jordanInside J₁ ⊆ jordanInside J`, and points of `J \ J₁` lie
outside `filledHull J₁`. -/
theorem jordanSubdisk_of_subset_filledHull {J J₁ : Set ℂ}
    (hJ : IsJordanCurve J) (hJ₁ : IsJordanCurve J₁) (hsub : J₁ ⊆ filledHull J) :
    filledHull J₁ ⊆ filledHull J ∧
    jordanInside J₁ ⊆ jordanInside J ∧
    ∀ w ∈ J, w ∉ J₁ → w ∉ filledHull J₁ := by
  have hfill : filledHull J₁ ⊆ filledHull J := subset_filledHull_iff.mp hsub
  have hout : jordanOutside J ⊆ jordanOutside J₁ := fun z hz ↦
    mem_jordanOutside_iff.mpr fun h ↦ (mem_jordanOutside_iff.mp hz) (hfill h)
  have hin : jordanInside J₁ ⊆ jordanInside J := by
    intro z hz
    have hzF := hfill (jordanInside_subset_filledHull J₁ hz)
    rw [← jordanInside_union_self] at hzF
    rcases hzF with hzI | hzJ
    · exact hzI
    · exfalso
      have hfr : z ∈ frontier (jordanOutside J) := hJ.frontier_jordanOutside.symm ▸ hzJ
      obtain ⟨w, hwI, hwO⟩ :=
        _root_.mem_closure_iff.mp hfr.1 (jordanInside J₁) hJ₁.isOpen_jordanInside hz
      exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J₁) hwI (hout hwO)
  refine ⟨hfill, hin, fun w hwJ hwJ₁ hwF ↦ ?_⟩
  rw [← jordanInside_union_self] at hwF
  exact hwF.elim (fun h2 ↦ (mem_jordanInside_iff.mp (hin h2)).2 hwJ) hwJ₁

/-- Gluing an injective curve arc `c '' Icc t₁ t₂` and an injective arc `φ '' uIcc s₁ s₂` meeting
only at their common endpoints gives a Jordan curve in `ℂ`. -/
theorem isJordanCurve_union_Icc_uIcc {c φ : C(ℝ, ℍ)}
    (hc_inj : Function.Injective c) (hφ_inj : Function.Injective φ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂) (hs₁ : c t₁ = φ s₁) (hs₂ : c t₂ = φ s₂)
    (hinter : (c '' Set.Icc t₁ t₂) ∩ (φ '' Set.uIcc s₁ s₂) = {c t₁, c t₂}) :
    IsJordanCurve (UpperHalfPlane.coe '' (c '' Set.Icc t₁ t₂ ∪ φ '' Set.uIcc s₁ s₂)) := by
  have hs_ne : s₁ ≠ s₂ := fun h ↦ ht.ne (hc_inj (by rw [hs₁, hs₂, h]))
  let γ_c : Path (c t₁ : ℂ) (c t₂ : ℂ) :=
    { toFun := fun u ↦ (c (t₁ + (u : ℝ) * (t₂ - t₁)) : ℂ)
      continuous_toFun := UpperHalfPlane.continuous_coe.comp (c.continuous.comp (by fun_prop))
      source' := by simp
      target' := by simp }
  let γ_φ : Path (c t₁ : ℂ) (c t₂ : ℂ) :=
    { toFun := fun u ↦ (φ (s₁ + (u : ℝ) * (s₂ - s₁)) : ℂ)
      continuous_toFun := UpperHalfPlane.continuous_coe.comp (φ.continuous.comp (by fun_prop))
      source' := by simp [hs₁]
      target' := by simp [hs₂] }
  have hγc_inj : Function.Injective γ_c := fun u₁ u₂ heq ↦ Subtype.ext
    (mul_right_cancel₀ (sub_ne_zero.mpr ht.ne')
      (add_left_cancel (hc_inj (UpperHalfPlane.coe_injective heq))))
  have hγφ_inj : Function.Injective γ_φ := fun u₁ u₂ heq ↦ Subtype.ext
    (mul_right_cancel₀ (sub_ne_zero.mpr hs_ne.symm)
      (add_left_cancel (hφ_inj (UpperHalfPlane.coe_injective heq))))
  have hγc_rg : Set.range γ_c = UpperHalfPlane.coe '' (c '' Set.Icc t₁ t₂) := by
    ext z; simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨c (t₁ + (u : ℝ) * (t₂ - t₁)),
        ⟨t₁ + (u : ℝ) * (t₂ - t₁), ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨⟨(t - t₁) / (t₂ - t₁), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      change (c (t₁ + (t - t₁) / (t₂ - t₁) * (t₂ - t₁)) : ℂ) = _
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne'), add_sub_cancel]
  have hγφ_rg : Set.range γ_φ = UpperHalfPlane.coe '' (φ '' Set.uIcc s₁ s₂) := by
    ext z; simp only [Set.mem_range, Set.mem_image, Set.mem_uIcc]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨φ (s₁ + (u : ℝ) * (s₂ - s₁)), ⟨s₁ + (u : ℝ) * (s₂ - s₁), ?_, rfl⟩, rfl⟩
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · left; exact ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
      · right; exact ⟨by nlinarith [u.2.2], by nlinarith [u.2.1]⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hu01 : (s - s₁) / (s₂ - s₁) ∈ Set.Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hpos : 0 < s₂ - s₁ := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hs_ne.symm).symm
          exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
        · have hs21 : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs_ne.symm
          have hs12 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs_ne
          have hpos : 0 < s₁ - s₂ := lt_of_le_of_ne (by linarith) hs12.symm
          have hrew : (s - s₁) / (s₂ - s₁) = (s₁ - s) / (s₁ - s₂) := by
            field_simp [hs21, hs12]; ring
          rw [hrew]
          exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      refine ⟨⟨(s - s₁) / (s₂ - s₁), hu01⟩, ?_⟩
      change (φ (s₁ + (s - s₁) / (s₂ - s₁) * (s₂ - s₁)) : ℂ) = _
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs_ne.symm), add_sub_cancel]
  have hmeet : Set.range γ_c ∩ Set.range γ_φ = {(c t₁ : ℂ), (c t₂ : ℂ)} := by
    rw [hγc_rg, hγφ_rg, ← Set.image_inter UpperHalfPlane.coe_injective, hinter, Set.image_pair]
  rw [Set.image_union, ← hγc_rg, ← hγφ_rg]
  exact isJordanCurve_range_union_range_of_inter_eq_pair hγc_inj hγφ_inj hmeet

/-- A curve arc `c '' [t₁, t₂]` and a geodesic arc `geodesicLine g '' uIcc s₁ s₂` meeting only at
their two distinct endpoints form a Jordan curve whose open interior lies entirely in one open
half-plane of `geodesicLine g`. -/
theorem isJordanCurve_bigon {c : C(ℝ, ℍ)} (hc_inj : Function.Injective c)
    {g : PSL(2, ℝ)} {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂)
    (hs₁ : c t₁ = geodesicLine g s₁) (hs₂ : c t₂ = geodesicLine g s₂)
    (hopen : ∀ t ∈ Set.Ioo t₁ t₂, c t ∉ Set.range (geodesicLine g)) :
    let J_ℍ : Set ℍ := c '' Set.Icc t₁ t₂ ∪ geodesicLine g '' Set.uIcc s₁ s₂
    IsJordanCurve (UpperHalfPlane.coe '' J_ℍ) ∧
    ((UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J_ℍ) ⊆ leftHalfPlane g ∧
      c '' Set.Ioo t₁ t₂ ⊆ leftHalfPlane g) ∨
     (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J_ℍ) ⊆ rightHalfPlane g ∧
      c '' Set.Ioo t₁ t₂ ⊆ rightHalfPlane g)) := by
  intro J_ℍ
  let φg : C(ℝ, ℍ) := ⟨geodesicLine g, (isometry_geodesicLine g).continuous⟩
  have hinter : (c '' Set.Icc t₁ t₂) ∩ (φg '' Set.uIcc s₁ s₂) = {c t₁, c t₂} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩, ⟨s, _, heq⟩⟩
      rcases eq_or_lt_of_le ht1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht2 with rfl | h2
        · exact Or.inr rfl
        · exact absurd ⟨s, heq⟩ (hopen t ⟨h1, h2⟩)
    · rintro (rfl | rfl)
      · exact ⟨⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩, ⟨s₁, Set.left_mem_uIcc, hs₁.symm⟩⟩
      · exact ⟨⟨t₂, ⟨ht.le, le_rfl⟩, rfl⟩, ⟨s₂, Set.right_mem_uIcc, hs₂.symm⟩⟩
  have hJ : IsJordanCurve (UpperHalfPlane.coe '' J_ℍ) :=
    isJordanCurve_union_Icc_uIcc hc_inj (isometry_geodesicLine g).injective ht hs₁ hs₂ hinter
  refine ⟨hJ, ?_⟩
  obtain ⟨hJg, hIg, _⟩ := smul_jordan_upperHalfPlane g⁻¹ hJ
  have hconn_arc : IsPreconnected (c '' Set.Ioo t₁ t₂) :=
    isPreconnected_Ioo.image c c.continuous.continuousOn
  have hcov_arc : c '' Set.Ioo t₁ t₂ ⊆ leftHalfPlane g ∪ rightHalfPlane g := by
    rintro _ ⟨t, ht', rfl⟩
    have hne0 : (g⁻¹ • c t).re ≠ 0 := fun h0 ↦
      hopen t ht' ((mem_range_geodesicLine_iff g (c t)).mpr h0)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact Or.inl ((mem_leftHalfPlane_iff g (c t)).mpr hlt)
    · exact Or.inr ((mem_rightHalfPlane_iff g (c t)).mpr hgt)
  have hside_arc :
      c '' Set.Ioo t₁ t₂ ⊆ leftHalfPlane g ∨ c '' Set.Ioo t₁ t₂ ⊆ rightHalfPlane g := by
    by_contra hboth; push Not at hboth
    obtain ⟨z₁, hz₁, hz₁nL⟩ := Set.not_subset.mp hboth.1
    obtain ⟨z₂, hz₂, hz₂nR⟩ := Set.not_subset.mp hboth.2
    obtain ⟨w, _, hwL, hwR⟩ := hconn_arc _ _ (isOpen_leftHalfPlane g) (isOpen_rightHalfPlane g)
      hcov_arc ⟨z₂, hz₂, (hcov_arc hz₂).resolve_right hz₂nR⟩
      ⟨z₁, hz₁, (hcov_arc hz₁).resolve_left hz₁nL⟩
    exact absurd ((mem_leftHalfPlane_iff g w).mp hwL)
      (not_lt.mpr ((mem_rightHalfPlane_iff g w).mp hwR).le)
  have hhalf_out : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 →
      (∀ z ∈ UpperHalfPlane.coe '' (g⁻¹ • J_ℍ), 0 ≤ sg * z.re) →
      ∀ z ∈ jordanInside (UpperHalfPlane.coe '' (g⁻¹ • J_ℍ)), 0 < sg * z.re := by
    intro sg hsg hJ_ge
    let H : Set ℂ := {z : ℂ | sg * z.re < 0}
    have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
      simp only [H, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      have : sg * (a * x.re + b * y.re) = a * (sg * x.re) + b * (sg * y.re) := by ring
      rw [this]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    have hH_conn : IsConnected H := ⟨⟨(-sg : ℝ), by
      simp only [H, Set.mem_ofPred_eq, Complex.ofReal_re]
      rcases hsg with rfl | rfl <;> norm_num⟩, hH_conv.isPreconnected⟩
    have hH_disj : Disjoint H (UpperHalfPlane.coe '' (g⁻¹ • J_ℍ)) := by
      rw [Set.disjoint_left]; intro z hzH hzJ; have := hJ_ge z hzJ
      simp only [H, Set.mem_ofPred_eq] at hzH; linarith
    have hH_unb : ¬ Bornology.IsBounded H := fun hb ↦ by
      obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
      let n : ℕ := Nat.floor (max R 0) + 1
      have hn : R < (n : ℝ) :=
        lt_of_le_of_lt (le_max_left R 0) (by exact_mod_cast Nat.lt_floor_add_one (max R 0))
      have hmem : (((-(n : ℝ) * sg : ℝ) : ℂ)) ∈ H := by
        simp only [H, Set.mem_ofPred_eq, Complex.ofReal_re]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (Nat.floor (max R 0)))
        rcases hsg with rfl | rfl <;> nlinarith
      have hle := mem_closedBall_zero_iff.mp (hR hmem)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)] at hle
      rcases hsg with rfl | rfl <;> simp at hle <;> linarith
    have hH_out : H ⊆ jordanOutside (UpperHalfPlane.coe '' (g⁻¹ • J_ℍ)) := by
      rcases hJg.subset_jordanInside_or_jordanOutside hH_conn.isPreconnected hH_disj with hin | hout
      · exact absurd (hJg.isBounded_jordanInside.subset hin) hH_unb
      · exact hout
    intro z hzI; by_contra hle; push Not at hle
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hJg.isOpen_jordanInside z hzI
    let z' : ℂ := z + (((-sg * (ρ / 2) : ℝ) : ℂ))
    have hz'_ball : z' ∈ Metric.ball z ρ := by
      rcases hsg with rfl | rfl <;>
        simp only [z', Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, one_mul, neg_mul, neg_neg, abs_neg,
          abs_of_pos (by linarith : 0 < ρ / 2)] <;> linarith
    have hz'_H : z' ∈ H := by
      simp only [H, z', Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]
      rcases hsg with rfl | rfl <;> nlinarith
    exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
      (hball hz'_ball) (hH_out hz'_H)
  have hge0 : ∀ s : ℝ, (g⁻¹ • geodesicLine g s).re = 0 := fun s ↦
    (mem_range_geodesicLine_iff g (geodesicLine g s)).mp ⟨s, rfl⟩
  rcases hside_arc with hL | hR
  · left; refine ⟨fun z hz ↦ ?_, hL⟩
    have hz' : ((g⁻¹ • z : ℍ) : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' (g⁻¹ • J_ℍ)) := by
      rw [← hIg]; exact ⟨g⁻¹ • z, ⟨z, hz, rfl⟩, rfl⟩
    have hJ_le : ∀ w ∈ UpperHalfPlane.coe '' (g⁻¹ • J_ℍ), 0 ≤ (-1 : ℝ) * w.re := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rcases hu with ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨s, _, rfl⟩
      · rcases eq_or_lt_of_le ht1 with h1eq | h1
        · change 0 ≤ (-1 : ℝ) * (g⁻¹ • c t).re; rw [← h1eq, hs₁, hge0]; norm_num
        · rcases eq_or_lt_of_le ht2 with h2eq | h2
          · change 0 ≤ (-1 : ℝ) * (g⁻¹ • c t).re; rw [h2eq, hs₂, hge0]; norm_num
          · change 0 ≤ (-1 : ℝ) * (g⁻¹ • c t).re
            have := (mem_leftHalfPlane_iff g (c t)).mp (hL ⟨t, ⟨h1, h2⟩, rfl⟩); linarith
      · change 0 ≤ (-1 : ℝ) * (g⁻¹ • geodesicLine g s).re; rw [hge0]; norm_num
    have hpos : 0 < (-1 : ℝ) * (g⁻¹ • z).re := hhalf_out (-1) (Or.inr rfl) hJ_le _ hz'
    exact (mem_leftHalfPlane_iff g z).mpr (by linarith)
  · right; refine ⟨fun z hz ↦ ?_, hR⟩
    have hz' : ((g⁻¹ • z : ℍ) : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' (g⁻¹ • J_ℍ)) := by
      rw [← hIg]; exact ⟨g⁻¹ • z, ⟨z, hz, rfl⟩, rfl⟩
    have hJ_ge : ∀ w ∈ UpperHalfPlane.coe '' (g⁻¹ • J_ℍ), 0 ≤ (1 : ℝ) * w.re := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rcases hu with ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨s, _, rfl⟩
      · rcases eq_or_lt_of_le ht1 with h1eq | h1
        · change 0 ≤ (1 : ℝ) * (g⁻¹ • c t).re; rw [← h1eq, hs₁, hge0]; norm_num
        · rcases eq_or_lt_of_le ht2 with h2eq | h2
          · change 0 ≤ (1 : ℝ) * (g⁻¹ • c t).re; rw [h2eq, hs₂, hge0]; norm_num
          · change 0 ≤ (1 : ℝ) * (g⁻¹ • c t).re
            have := (mem_rightHalfPlane_iff g (c t)).mp (hR ⟨t, ⟨h1, h2⟩, rfl⟩); linarith
      · change 0 ≤ (1 : ℝ) * (g⁻¹ • geodesicLine g s).re; rw [hge0]; norm_num
    have hpos : 0 < (1 : ℝ) * (g⁻¹ • z).re := hhalf_out 1 (Or.inl rfl) hJ_ge _ hz'
    exact (mem_rightHalfPlane_iff g z).mpr (by linarith)

/-- A continuous path `φ : C(ℝ, ℍ)` starting in `UpperHalfPlane.coe ⁻¹' jordanInside J` and
escaping `UpperHalfPlane.coe ⁻¹' filledHull J` in both directions produces a chord inside
`jordanInside J` with endpoints on `J`. -/
theorem exists_chord_in_jordanInside {J : Set ℍ}
    (hJ : IsJordanCurve (UpperHalfPlane.coe '' J))
    {φ : C(ℝ, ℍ)} {r₀ R_lo R_hi : ℝ}
    (hr₀ : (φ r₀ : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J))
    (hR_lo_lt : R_lo < r₀) (hR_hi_gt : r₀ < R_hi)
    (hR_lo : (φ R_lo : ℂ) ∉ filledHull (UpperHalfPlane.coe '' J))
    (hR_hi : (φ R_hi : ℂ) ∉ filledHull (UpperHalfPlane.coe '' J)) :
    ∃ r₁ r₂ : ℝ, R_lo ≤ r₁ ∧ r₁ < r₀ ∧ r₀ < r₂ ∧ r₂ ≤ R_hi ∧
      (∀ r ∈ Set.Ioo r₁ r₂, (φ r : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J)) ∧
      φ r₁ ∈ J ∧ φ r₂ ∈ J := by
  let U : Set ℍ := UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J)
  have hφU_open : IsOpen (φ ⁻¹' U) :=
    (hJ.isOpen_jordanInside.preimage UpperHalfPlane.continuous_coe).preimage φ.continuous
  let S_hi : Set ℝ := Set.Icc r₀ R_hi ∩ (φ ⁻¹' U)ᶜ
  obtain ⟨r₂, ⟨⟨hr₀₂, hr₂R⟩, hr₂_notU⟩, hr₂_min⟩ :=
    (isCompact_Icc.inter_right hφU_open.isClosed_compl).exists_isMinOn
      ⟨R_hi, ⟨hR_hi_gt.le, le_rfl⟩, fun h ↦ hR_hi (jordanInside_subset_filledHull _ h)⟩
      continuous_id.continuousOn
  have hr₀_lt₂ : r₀ < r₂ := lt_of_le_of_ne hr₀₂ fun h ↦ hr₂_notU (h ▸ hr₀)
  let S_lo : Set ℝ := Set.Icc R_lo r₀ ∩ (φ ⁻¹' U)ᶜ
  obtain ⟨r₁, ⟨⟨hrR₁, hr₁₀⟩, hr₁_notU⟩, hr₁_max⟩ :=
    (isCompact_Icc.inter_right hφU_open.isClosed_compl).exists_isMaxOn
      ⟨R_lo, ⟨le_rfl, hR_lo_lt.le⟩, fun h ↦ hR_lo (jordanInside_subset_filledHull _ h)⟩
      continuous_id.continuousOn
  have hr₁_lt₀ : r₁ < r₀ := lt_of_le_of_ne hr₁₀ fun h ↦ hr₁_notU (h ▸ hr₀)
  have hIoo_U : ∀ r ∈ Set.Ioo r₁ r₂, (φ r : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J) := by
    intro r ⟨h1, h2⟩; by_contra hnot
    rcases le_or_gt r r₀ with hle | hgt
    · have : r ≤ r₁ := hr₁_max ⟨⟨by linarith, hle⟩, hnot⟩; linarith
    · have : r₂ ≤ r := hr₂_min ⟨⟨hgt.le, by linarith⟩, hnot⟩; linarith
  have hmem_J : ∀ r : ℝ, (φ r : ℂ) ∉ jordanInside (UpperHalfPlane.coe '' J) →
      (φ r : ℂ) ∈ closure (jordanInside (UpperHalfPlane.coe '' J)) → φ r ∈ J := by
    intro r hnot hcl
    have hfr : (φ r : ℂ) ∈ frontier (jordanInside (UpperHalfPlane.coe '' J)) :=
      ⟨hcl, fun hi ↦ hnot (interior_subset hi)⟩
    rw [hJ.frontier_jordanInside] at hfr
    obtain ⟨w, hwJ, hweq⟩ := hfr; exact UpperHalfPlane.coe_injective hweq ▸ hwJ
  have hr₁_cl : (φ r₁ : ℂ) ∈ closure (jordanInside (UpperHalfPlane.coe '' J)) := by
    rw [_root_.mem_closure_iff]; intro V hV hφV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      ((hV.preimage UpperHalfPlane.continuous_coe).preimage φ.continuous) r₁ hφV
    let r' := min ((r₁ + r₂) / 2) (r₁ + ε / 2)
    have hr'_Ioo : r' ∈ Set.Ioo r₁ r₂ :=
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    have hr'_ball : r' ∈ Metric.ball r₁ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr'_Ioo.1], by linarith [min_le_right ((r₁ + r₂) / 2) (r₁ + ε / 2)]⟩
    exact ⟨(φ r' : ℂ), hball hr'_ball, hIoo_U r' hr'_Ioo⟩
  have hr₂_cl : (φ r₂ : ℂ) ∈ closure (jordanInside (UpperHalfPlane.coe '' J)) := by
    rw [_root_.mem_closure_iff]; intro V hV hφV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      ((hV.preimage UpperHalfPlane.continuous_coe).preimage φ.continuous) r₂ hφV
    let r' := max ((r₁ + r₂) / 2) (r₂ - ε / 2)
    have hr'_Ioo : r' ∈ Set.Ioo r₁ r₂ :=
      ⟨(le_max_left _ _).trans_lt' (by linarith), max_lt (by linarith) (by linarith)⟩
    have hr'_ball : r' ∈ Metric.ball r₂ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right ((r₁ + r₂) / 2) (r₂ - ε / 2)], by linarith [hr'_Ioo.2]⟩
    exact ⟨(φ r' : ℂ), hball hr'_ball, hIoo_U r' hr'_Ioo⟩
  exact ⟨r₁, r₂, hrR₁, hr₁_lt₀, hr₀_lt₂, hr₂R, hIoo_U,
    hmem_J r₁ hr₁_notU hr₁_cl, hmem_J r₂ hr₂_notU hr₂_cl⟩

end BigonGeometry

/-! ### Section 2: Bigon Existence -/

section BigonExistence

/-- **Bigon existence**: if a transversely lifted essential simple closed curve `c` intersects
`closedGeodesicSet hg γ`, then some deck translate `δ • hyperbolicAxis` forms a bigon with `c`. -/
theorem exists_bigon_of_inter_nonempty {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (htrans : IsTransverseToGeodesicLifts hg γ.2 hne c)
    (hne_int : (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Nonempty) :
    ∃ (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ : ℝ),
      t₁ < t₂ ∧
      c t₁ ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne ∧
      c t₂ ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne ∧
      ∀ t ∈ Set.Ioo t₁ t₂, c t ∉ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  set L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  obtain ⟨x, ⟨u, rfl⟩, hxG⟩ := hne_int
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set t₀ : ℝ := θ / (2 * Real.pi)
  have ht₀_proj : hyperbolicSurfaceProj g hg (c t₀) = f (Circle.exp θ) := by
    rw [hproj t₀]; congr 2; dsimp only [t₀]; field_simp [h2pi]
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxG
  obtain ⟨w₀, hw₀L, hw₀_eq⟩ := hxG
  obtain ⟨δ₀, hδ₀⟩ := (hyperbolicSurfaceProj_eq_iff g hg (c t₀) w₀).mp (ht₀_proj.trans hw₀_eq.symm)
  have hc_mem : c t₀ ∈ (δ₀ : PSL(2, ℝ)) • L := ⟨w₀, hw₀L, hδ₀⟩
  obtain ⟨ε₀, hε₀, hcross⟩ :=
    exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hc_mem
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  by_cases hδL : (δ₀ : PSL(2, ℝ)) • L = L
  · have hc_mem1 : c (t₀ + 1) ∈ (δ₀ : PSL(2, ℝ)) • L := by
      rw [hδL, hper t₀]
      have hct₀L : c t₀ ∈ L := hδL ▸ hc_mem
      change ((γ : PSL(2, ℝ)) • c t₀) ∈ hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
      rw [← smul_hyperbolicAxis_self g hg (γ : PSL(2, ℝ)) γ.2 hne]
      exact Set.smul_mem_smul_set hct₀L
    set ε₁ : ℝ := min (ε₀ / 2) (1 / 2)
    have hε₁ : 0 < ε₁ := lt_min (by linarith) (by norm_num)
    have hnot_near : ∀ t ∈ Set.Ioo t₀ (t₀ + ε₀), c t ∉ (δ₀ : PSL(2, ℝ)) • L := by
      intro t ht; rw [smul_hyperbolicAxis_eq_range_geodesicLine]
      rcases hcross with ⟨_, hR⟩ | ⟨_, hL⟩
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine _) (hR t ht)
      · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL t ht)
    have hre_cont : Continuous (fun t ↦ (((δ₀ : PSL(2, ℝ)) * h)⁻¹ • c t).re) :=
      Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul _).comp c.continuous))
    let S : Set ℝ := Set.Icc (t₀ + ε₁) (t₀ + 1) ∩
      (fun t ↦ (((δ₀ : PSL(2, ℝ)) * h)⁻¹ • c t).re) ⁻¹' {0}
    have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hre_cont)
    have hS_ne : S.Nonempty :=
      ⟨t₀ + 1, ⟨by linarith [min_le_right (ε₀ / 2) (1 / 2)], le_rfl⟩,
        (mem_range_geodesicLine_iff _ _).mp (by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine])⟩
    obtain ⟨t₂, ⟨⟨ht₂_lo, ht₂_hi⟩, ht₂_re⟩, ht₂_min⟩ :=
      hS_comp.exists_isMinOn hS_ne continuous_id.continuousOn
    refine ⟨δ₀, t₀, t₂, by linarith, hc_mem, ?_, fun t ⟨h1, h2⟩ hmem ↦ ?_⟩
    · rw [smul_hyperbolicAxis_eq_range_geodesicLine]
      exact (mem_range_geodesicLine_iff _ _).mpr ht₂_re
    · by_cases hlt : t < t₀ + ε₁
      · exact hnot_near t ⟨h1, by linarith [min_le_left (ε₀ / 2) (1 / 2)]⟩ hmem
      · push Not at hlt
        have hle : t₂ ≤ t := ht₂_min ⟨⟨hlt, by linarith⟩,
          (mem_range_geodesicLine_iff _ _).mp
            (by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine])⟩
        linarith
  · have hdisj_L : Disjoint ((δ₀ : PSL(2, ℝ)) • L) L := (hax_disj δ₀ δ₀.2).resolve_left hδL
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)
    have hend_disj := disjoint_endpoints_of_disjoint_axis_translates hg γ.2 hne hax_disj
      (δ₁ := δ₀) (δ₂ := 1) (by simpa [L] using hδL)
    have hA_end : ∀ ξ ∈ ({((0 : ℝ) : OnePoint ℝ), (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)),
        (A : PSL(2, ℝ)) • ξ ∉ ({((0 : ℝ) : OnePoint ℝ), (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
      intro ξ hξ hmem
      have h1 : ((δ₀ : PSL(2, ℝ)) * h) • ξ = (((1 : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) •
          ((A : PSL(2, ℝ)) • ξ) := by
        rw [Subgroup.coe_one, one_mul, ← mul_smul, hA]
        congr 1; group
      have h2 : ((δ₀ : PSL(2, ℝ)) * h) • ξ ∈
          ({((δ₀ : PSL(2, ℝ)) * h) • ((0 : ℝ) : OnePoint ℝ),
            ((δ₀ : PSL(2, ℝ)) * h) • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
        rcases hξ with rfl | rfl <;> simp
      have h3 : (((1 : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) • ((A : PSL(2, ℝ)) • ξ) ∈
          ({(((1 : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) • ((0 : ℝ) : OnePoint ℝ),
            (((1 : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) • (∞ : OnePoint ℝ)} :
              Set (OnePoint ℝ)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with h0 | hi
        · left; rw [h0]
        · right; rw [hi]
      exact Set.disjoint_left.mp hend_disj h2 (h1 ▸ h3)
    have hA10 : A 1 0 ≠ 0 := fun h0 ↦ hA_end ∞ (Or.inr rfl)
      (Or.inr ((mk_smul_infty_eq_infty_iff A).mpr h0))
    have hA11 : A 1 1 ≠ 0 := fun h0 ↦ hA_end ((0 : ℝ) : OnePoint ℝ) (Or.inl rfl)
      (Or.inr ((mk_smul_zero_eq_infty_iff A).mpr h0))
    have hA00 : A 0 0 ≠ 0 := fun h0 ↦ hA_end ∞ (Or.inr rfl)
      (Or.inl ((mk_smul_infty_eq_coe_iff (A := A) (e := 0)).mpr ⟨hA10, by simp [h0]⟩))
    have hA01 : A 0 1 ≠ 0 := fun h0 ↦ hA_end ((0 : ℝ) : OnePoint ℝ) (Or.inl rfl)
      (Or.inl ((mk_smul_zero_eq_coe_iff (A := A) (e := 0)).mpr ⟨hA11, by simp [h0]⟩))
    have hprod_pos : 0 < (A 0 0 * A 0 1) * (A 1 0 * A 1 1) := by
      have hne0 : (A 0 0 * A 0 1) * (A 1 0 * A 1 1) ≠ 0 := by positivity
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exfalso
        have hq_pos : 0 < -(A 0 0 * A 0 1) / (A 1 0 * A 1 1) := by
          rw [div_pos_iff]; rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨by linarith, h2⟩
          · left; exact ⟨by linarith, h2⟩
        let y : ℝ := Real.sqrt (-(A 0 0 * A 0 1) / (A 1 0 * A 1 1))
        have hy_pos : 0 < y := Real.sqrt_pos.mpr hq_pos
        let z : ℍ := UpperHalfPlane.mk ⟨0, y⟩ hy_pos
        have hzL : h • z ∈ L := by
          dsimp only [L]; rw [hyperbolicAxis_def]
          refine ⟨Real.log y, ?_⟩
          rw [← mul_one (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne), ← smul_geodesicLine]
          congr 1
          apply UpperHalfPlane.coe_injective
          rw [geodesicLine_one_apply, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk,
            Real.exp_log hy_pos]
        have hside0 : sideForm (A : PSL(2, ℝ)) (z : ℂ) = 0 := by
          rw [sideForm_mk]
          have hns : Complex.normSq (z : ℂ) = y ^ 2 := by
            simp [z, Complex.normSq_apply, sq]
          have hre : (z : ℂ).re = 0 := by simp [z]
          rw [hns, hre, Real.sq_sqrt hq_pos.le, mul_zero, add_zero]
          have hcd : A 1 0 * A 1 1 ≠ 0 := mul_ne_zero hA10 hA11
          field_simp [hcd]; ring
        have hz_δL : h • z ∈ (δ₀ : PSL(2, ℝ)) • L := by
          rw [smul_hyperbolicAxis_eq_range_geodesicLine]
          obtain ⟨s, hs⟩ := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mpr hside0
          refine ⟨s, ?_⟩
          rw [show (δ₀ : PSL(2, ℝ)) * h = h * (A : PSL(2, ℝ)) by rw [hA]; group,
            ← smul_geodesicLine, hs]
        exact Set.disjoint_left.mp hdisj_L hz_δL hzL
      · exact hgt
    let ψ : ℝ → ℝ := fun t ↦ -(A 1 0 * A 1 1) * sideForm (A : PSL(2, ℝ)) (h⁻¹ • c t : ℍ)
    have hψ_cont : Continuous ψ := by
      have hc' : Continuous (fun t : ℝ ↦ ((h⁻¹ • c t : ℍ) : ℂ)) :=
        UpperHalfPlane.continuous_coe.comp ((continuous_const_smul h⁻¹).comp c.continuous)
      have hsf : Continuous (fun t : ℝ ↦ sideForm (A : PSL(2, ℝ)) (h⁻¹ • c t : ℍ)) := by
        simp only [sideForm_mk]; fun_prop
      exact continuous_const.mul hsf
    have hψ_zero_iff : ∀ t : ℝ, ψ t = 0 ↔ c t ∈ (δ₀ : PSL(2, ℝ)) • L := fun t ↦ by
      have hcd : -(A 1 0 * A 1 1) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hA10 hA11)
      rw [show ψ t = 0 ↔ sideForm (A : PSL(2, ℝ)) (h⁻¹ • c t : ℍ) = 0 from
          ⟨fun h0 ↦ (mul_eq_zero.mp h0).resolve_left hcd, fun h0 ↦ by simp [ψ, h0]⟩,
        ← mem_range_geodesicLine_iff_sideForm_eq_zero, smul_hyperbolicAxis_eq_range_geodesicLine,
        show (δ₀ : PSL(2, ℝ)) * h = h * (A : PSL(2, ℝ)) by rw [hA]; group]
      constructor
      · rintro ⟨s, hs⟩; exact ⟨s, by rw [← smul_geodesicLine, hs, smul_inv_smul]⟩
      · rintro ⟨s, hs⟩
        exact ⟨s, by rw [eq_comm, inv_smul_eq_iff, smul_geodesicLine]; exact hs.symm⟩
    have hψ_shift : ∀ m : ℤ,
        let w : ℍ := h⁻¹ • c t₀
        let E : ℝ := Real.exp ((m : ℝ) * ℓ)
        ψ (t₀ + (m : ℝ)) =
          (A 1 0 * A 1 1) ^ 2 * Complex.normSq (w : ℂ) * E ^ 2 -
          (A 1 0 * A 1 1) * (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (w : ℂ).re * E +
          (A 0 0 * A 0 1) * (A 1 0 * A 1 1) := by
      intro m w E
      have hw_eq : ((h⁻¹ • c (t₀ + (m : ℝ)) : ℍ) : ℂ) = (E : ℂ) * (w : ℂ) := by
        have h1 : h⁻¹ • c (t₀ + (m : ℝ)) = (h⁻¹ * (γ : PSL(2, ℝ)) ^ m * h) • w := by
          rw [eq_zpow_smul_of_add_one hper m t₀]
          change h⁻¹ • ((γ : PSL(2, ℝ)) ^ m • c t₀) = _
          rw [← mul_smul, ← mul_smul]; congr 1; group
        rw [h1]; exact coe_conj_zpow_smul_hyperbolicAxisFrame hg γ.2 hne m w
      dsimp only [ψ]; rw [sideForm_mk, hw_eq, map_mul, Complex.normSq_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    set w₀' : ℍ := h⁻¹ • c t₀
    set c₂ : ℝ := (A 1 0 * A 1 1) ^ 2 * Complex.normSq (w₀' : ℂ)
    set c₁ : ℝ := (A 1 0 * A 1 1) * (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (w₀' : ℂ).re
    set c₀ : ℝ := (A 0 0 * A 0 1) * (A 1 0 * A 1 1)
    have hc₂_pos : 0 < c₂ := mul_pos (sq_pos_of_ne_zero (mul_ne_zero hA10 hA11))
      (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero w₀'))
    have hψ_pos_right : ∃ R_hi : ℝ, t₀ + ε₀ / 2 < R_hi ∧ 0 < ψ R_hi := by
      let M : ℝ := max ((|c₁| + 1) / c₂) 1
      let n : ℕ := max (Nat.floor (max (Real.log M / ℓ) (ε₀ / 2)) + 1) 1
      have hflt : max (Real.log M / ℓ) (ε₀ / 2) < (n : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_floor_add_one _)
          (by exact_mod_cast le_max_left _ 1)
      refine ⟨t₀ + (n : ℝ), by linarith [le_max_right (Real.log M / ℓ) (ε₀ / 2)], ?_⟩
      have hsh := hψ_shift (n : ℤ); norm_cast at hsh; rw [hsh]
      set E := Real.exp ((n : ℝ) * ℓ)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hE_gt : M < E := by
        rw [← Real.exp_log hM_pos]
        exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hℓ).mp (lt_of_le_of_lt (le_max_left _ _) hflt))
      have hM_ge : (|c₁| + 1) / c₂ ≤ M := le_max_left _ _
      have h1 : |c₁| + 1 < E * c₂ := (div_lt_iff₀ hc₂_pos).mp (lt_of_le_of_lt hM_ge hE_gt)
      nlinarith [Real.exp_pos ((n : ℝ) * ℓ), le_abs_self c₁]
    have hψ_pos_left : ∃ R_lo : ℝ, R_lo < t₀ - ε₀ / 2 ∧ 0 < ψ R_lo := by
      let M : ℝ := max ((|c₁| + 1) / c₀) 1
      let n : ℕ := max (Nat.floor (max (Real.log M / ℓ) (ε₀ / 2)) + 1) 1
      have hflt : max (Real.log M / ℓ) (ε₀ / 2) < (n : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_floor_add_one _)
          (by exact_mod_cast le_max_left _ 1)
      refine ⟨t₀ + (((-(n : ℤ)) : ℤ) : ℝ),
        by push_cast; linarith [le_max_right (Real.log M / ℓ) (ε₀ / 2)], ?_⟩
      have hsh := hψ_shift (-(n : ℤ)); rw [hsh]
      set E := Real.exp (((-(n : ℤ) : ℤ) : ℝ) * ℓ)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hE_inv : M < Real.exp ((n : ℝ) * ℓ) := by
        rw [← Real.exp_log hM_pos]
        exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hℓ).mp (lt_of_le_of_lt (le_max_left _ _) hflt))
      have hE_eq : E = (Real.exp ((n : ℝ) * ℓ))⁻¹ := by
        dsimp only [E]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.exp_neg]
      have hM_ge : (|c₁| + 1) / c₀ ≤ M := le_max_left _ _
      have hE_lt : E < c₀ / (|c₁| + 1) := by
        rw [hE_eq, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        exact lt_of_le_of_lt hM_ge hE_inv
      have h1 : (|c₁| + 1) * E < c₀ := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |c₁| + 1)).mp hE_lt; linarith
      nlinarith [Real.exp_pos (((-(n : ℤ) : ℤ) : ℝ) * ℓ), le_abs_self c₁, sq_nonneg E]
    have hside_opp : ψ (t₀ + ε₀ / 2) < 0 ∨ ψ (t₀ - ε₀ / 2) < 0 := by
      have hsf_iff : ∀ t : ℝ,
          (sideForm (A : PSL(2, ℝ)) (h⁻¹ • c t : ℍ) < 0 ↔
            c t ∈ leftHalfPlane ((δ₀ : PSL(2, ℝ)) * h)) ∧
          (0 < sideForm (A : PSL(2, ℝ)) (h⁻¹ • c t : ℍ) ↔
            c t ∈ rightHalfPlane ((δ₀ : PSL(2, ℝ)) * h)) := by
        intro t
        have hL_eq : h⁻¹ • c t ∈ leftHalfPlane (A : PSL(2, ℝ)) ↔
            c t ∈ leftHalfPlane ((δ₀ : PSL(2, ℝ)) * h) := by
          rw [show (δ₀ : PSL(2, ℝ)) * h = h * (A : PSL(2, ℝ)) by rw [hA]; group,
            ← smul_leftHalfPlane]; exact Set.mem_smul_set_iff_inv_smul_mem.symm
        have hR_eq : h⁻¹ • c t ∈ rightHalfPlane (A : PSL(2, ℝ)) ↔
            c t ∈ rightHalfPlane ((δ₀ : PSL(2, ℝ)) * h) := by
          rw [show (δ₀ : PSL(2, ℝ)) * h = h * (A : PSL(2, ℝ)) by rw [hA]; group,
            ← smul_rightHalfPlane]; exact Set.mem_smul_set_iff_inv_smul_mem.symm
        exact ⟨(mem_leftHalfPlane_iff_sideForm_neg _ _).symm.trans hL_eq,
          (mem_rightHalfPlane_iff_sideForm_pos _ _).symm.trans hR_eq⟩
      rcases hcross with ⟨hL, hR⟩ | ⟨hR, hL⟩ <;>
        rcases lt_or_gt_of_ne (mul_ne_zero hA10 hA11) with hcd_n | hcd_p
      · exact Or.inr (mul_neg_of_pos_of_neg (by linarith)
          ((hsf_iff _).1.mpr (hL _ ⟨by linarith, by linarith⟩)))
      · exact Or.inl (mul_neg_of_neg_of_pos (by linarith)
          ((hsf_iff _).2.mpr (hR _ ⟨by linarith, by linarith⟩)))
      · exact Or.inl (mul_neg_of_pos_of_neg (by linarith)
          ((hsf_iff _).1.mpr (hL _ ⟨by linarith, by linarith⟩)))
      · exact Or.inr (mul_neg_of_neg_of_pos (by linarith)
          ((hsf_iff _).2.mpr (hR _ ⟨by linarith, by linarith⟩)))
    have hnot_near : ∀ t ∈ Set.Ioo (t₀ - ε₀) t₀ ∪ Set.Ioo t₀ (t₀ + ε₀),
        c t ∉ (δ₀ : PSL(2, ℝ)) • L := by
      intro t ht; rw [smul_hyperbolicAxis_eq_range_geodesicLine]
      rcases hcross with ⟨hL, hR⟩ | ⟨hR, hL⟩ <;> rcases ht with h1 | h2
      · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL t h1)
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine _) (hR t h2)
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine _) (hR t h1)
      · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL t h2)
    rcases hside_opp with hnegR | hnegL
    · obtain ⟨R_hi, hR_hi_gt, hψR_hi⟩ := hψ_pos_right
      obtain ⟨r, hr, hr0⟩ :=
        intermediate_value_Icc hR_hi_gt.le hψ_cont.continuousOn ⟨hnegR.le, hψR_hi.le⟩
      obtain ⟨t₂, ⟨⟨ht₂_lo, ht₂_hi⟩, ht₂_0⟩, ht₂_min⟩ :=
        (isCompact_Icc.inter_right (isClosed_singleton.preimage hψ_cont)).exists_isMinOn
          ⟨r, hr, hr0⟩ continuous_id.continuousOn
      refine ⟨δ₀, t₀, t₂, by linarith, hc_mem, (hψ_zero_iff t₂).mp ht₂_0, fun t ⟨h1, h2⟩ hmem ↦ ?_⟩
      by_cases hlt : t < t₀ + ε₀ / 2
      · exact hnot_near t (Or.inr ⟨h1, by linarith⟩) hmem
      · push Not at hlt
        have hle : t₂ ≤ t := ht₂_min ⟨⟨hlt, by linarith⟩, (hψ_zero_iff t).mpr hmem⟩
        linarith
    · obtain ⟨R_lo, hR_lo_lt, hψR_lo⟩ := hψ_pos_left
      obtain ⟨r, hr, hr0⟩ :=
        intermediate_value_Icc' hR_lo_lt.le hψ_cont.continuousOn ⟨hnegL.le, hψR_lo.le⟩
      obtain ⟨t₁, ⟨⟨ht₁_lo, ht₁_hi⟩, ht₁_0⟩, ht₁_max⟩ :=
        (isCompact_Icc.inter_right (isClosed_singleton.preimage hψ_cont)).exists_isMaxOn
          ⟨r, hr, hr0⟩ continuous_id.continuousOn
      refine ⟨δ₀, t₁, t₀, by linarith, (hψ_zero_iff t₁).mp ht₁_0, hc_mem, fun t ⟨h1, h2⟩ hmem ↦ ?_⟩
      by_cases hgt : t₀ - ε₀ / 2 < t
      · exact hnot_near t (Or.inl ⟨by linarith, h2⟩) hmem
      · push Not at hgt
        have hle : t ≤ t₁ := ht₁_max ⟨⟨by linarith, hgt⟩, (hψ_zero_iff t).mpr hmem⟩
        linarith

end BigonExistence

/-! ### Section 3: Compactness and Escape Helpers -/

section BigonHelpers

/-- For any compact `K ⊆ ℍ` and finite `F ⊆ HyperbolicSurface g hg`, `K ∩ p⁻¹'(F)` is finite. -/
theorem finite_compact_inter_preimage_finite {g : ℕ} (hg : 2 ≤ g)
    {K : Set ℍ} (hK : IsCompact K) {F : Set (HyperbolicSurface g hg)} (hF : F.Finite) :
    (K ∩ hyperbolicSurfaceProj g hg ⁻¹' F).Finite := by
  have hsingle : ∀ x : HyperbolicSurface g hg,
      (K ∩ hyperbolicSurfaceProj g hg ⁻¹' {x}).Finite := by
    intro x
    by_cases hne : (K ∩ hyperbolicSurfaceProj g hg ⁻¹' {x}).Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hne
      have hfin_G : ({δ : hyperbolicSurfaceGroup g hg |
          (δ • ({z₀} : Set ℍ) ∩ K).Nonempty}).Finite :=
        (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
          (Γ := hyperbolicSurfaceGroup g hg) isCompact_singleton hK).subset fun δ hδ ↦ by
            simpa [Set.nonempty_iff_ne_empty] using hδ
      refine (hfin_G.image (fun δ : hyperbolicSurfaceGroup g hg ↦ δ • z₀)).subset
        fun z ⟨hzK, hzx⟩ ↦ ?_
      obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z z₀).mp
        ((Set.mem_singleton_iff.mp hzx).trans (Set.mem_singleton_iff.mp hz₀).symm)
      exact ⟨δ, ⟨z, ⟨z₀, rfl, hδ⟩, hzK⟩, hδ⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  have hrew : K ∩ hyperbolicSurfaceProj g hg ⁻¹' F =
      ⋃ x ∈ F, K ∩ hyperbolicSurfaceProj g hg ⁻¹' {x} := by ext z; simp
  rw [hrew]; exact hF.biUnion fun x _ ↦ hsingle x

/-- An equivariant lift `η • c` with nontrivial `γ ≠ 1` escapes every compact `K ⊆ ℍ` in both
directions. -/
theorem exists_escape_compact_equivariant {g : ℕ} (hg : 2 ≤ g)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) (η : hyperbolicSurfaceGroup g hg)
    {K : Set ℍ} (hK : IsCompact K) (r₀ : ℝ) :
    ∃ R_lo R_hi : ℝ, R_lo < r₀ ∧ r₀ < R_hi ∧
      (η : PSL(2, ℝ)) • c R_lo ∉ K ∧ (η : PSL(2, ℝ)) • c R_hi ∉ K := by
  have hK' : IsCompact ((η : PSL(2, ℝ))⁻¹ • K) := hK.image (continuous_const_smul _)
  have hfin_G : ({δ : hyperbolicSurfaceGroup g hg |
      ((δ • ({c r₀} : Set ℍ)) ∩ ((η : PSL(2, ℝ))⁻¹ • K)).Nonempty}).Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := hyperbolicSurfaceGroup g hg) isCompact_singleton hK').subset fun δ hδ ↦ by
        simpa [Set.nonempty_iff_ne_empty] using hδ
  have hpow_inj : Function.Injective (fun m : ℤ ↦ γ ^ m) := fun a b hab ↦ by
    by_contra hne_ab
    dsimp only at hab
    have h1 : (γ : PSL(2, ℝ)) ^ (a - b) = 1 := by
      have : γ ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
      simpa using congrArg Subtype.val this
    exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg γ.2 hne (sub_ne_zero.mpr hne_ab) h1
  have hfin_Z : ({m : ℤ | (η : PSL(2, ℝ)) • c (r₀ + (m : ℝ)) ∈ K}).Finite := by
    refine (hfin_G.preimage hpow_inj.injOn).subset fun m hm ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨c (r₀ + (m : ℝ)), ⟨c r₀, rfl, (eq_zpow_smul_of_add_one hper m r₀).symm⟩,
      ⟨(η : PSL(2, ℝ)) • c (r₀ + (m : ℝ)), hm, inv_smul_smul _ _⟩⟩
  obtain ⟨m_hi, hm_hi_pos, hm_hi_not⟩ :=
    ((Set.Ioi (0 : ℤ)).infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ by
      have : max M 0 + 1 ≤ M := hM (show max M 0 + 1 ∈ Set.Ioi (0 : ℤ) by simp)
      omega).sdiff hfin_Z |>.nonempty
  obtain ⟨m_lo, hm_lo_neg, hm_lo_not⟩ :=
    ((Set.Iio (0 : ℤ)).infinite_of_not_bddBelow fun ⟨M, hM⟩ ↦ by
      have : M ≤ min M 0 - 1 := hM (show min M 0 - 1 ∈ Set.Iio (0 : ℤ) by simp)
      omega).sdiff hfin_Z |>.nonempty
  exact ⟨r₀ + (m_lo : ℝ), r₀ + (m_hi : ℝ),
    by linarith [show (m_lo : ℝ) < 0 by exact_mod_cast Set.mem_Iio.mp hm_lo_neg],
    by linarith [show (0 : ℝ) < (m_hi : ℝ) by exact_mod_cast Set.mem_Ioi.mp hm_hi_pos],
    hm_lo_not, hm_hi_not⟩

end BigonHelpers

end TopologicalSpace
