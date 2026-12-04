module

public import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
public import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.GeodesicTamingFixing
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollar

import PaperLib.Topology.SurfaceMappingClass.GeodesicChord
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover

/-!
# Simultaneous Geodesic Straightening and Pointwise Fixing of Disjoint Curves

Establishes simultaneous geodesic straightening and pointwise geodesic fixing for finite families
of pairwise disjoint essential simple closed curves on `HyperbolicSurface g hg` (`2 ≤ g`):

1. **Relative annulus push**
   (`TopologicalSpace.exists_ambientIsotopy_to_closedGeodesic_of_disjoint_fixing`): any essential
   simple closed curve with `γ`-equivariant lift disjoint from `closedGeodesicSet hg γ` and from a
   closed union `K_fix` of closed geodesics is carried onto `closedGeodesicSet hg γ` by an ambient
   isotopy fixing `K_fix` pointwise at all times.
2. **Single-step relative straightening**
   (`TopologicalSpace.exists_ambientIsotopy_straighten_curve_fixing`): combines relative brick-wall
   taming, relative bigon elimination, and the relative annulus push to straighten a single
   essential curve onto its canonical geodesic while fixing `K_fix` pointwise.
3. **Simultaneous straightening and setwise/pointwise geodesic fixing**:
   - `TopologicalSpace.exists_ambientIsotopy_straighten_disjoint_curves`
   - `TopologicalSpace.exists_ambientIsotopy_fix_geodesic_setwise_family`
   - `TopologicalSpace.exists_ambientIsotopy_fix_geodesic_pointwise_of_setwise_and_orient`

## Main declarations

- `TopologicalSpace.exists_ambientIsotopy_to_closedGeodesic_of_disjoint_fixing`
- `TopologicalSpace.exists_ambientIsotopy_straighten_curve_fixing`
- `TopologicalSpace.exists_ambientIsotopy_straighten_disjoint_curves`
- `TopologicalSpace.exists_ambientIsotopy_fix_geodesic_setwise_family`
- `TopologicalSpace.exists_ambientIsotopy_fix_geodesic_pointwise_of_setwise_and_orient`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Real Set
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Relative Zero-Intersection Annulus Push -/

section RelativeDisjointAnnulus

private lemma dist_to_hyperbolicAxis_le_of_ratio_le {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {z : ℍ} {M : ℝ}
    (hM : |((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • z).re /
      ((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • z).im| ≤ M) :
    ∃ t : ℝ, dist z (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) t) ≤
      2 * Real.arsinh (M / 2) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set w := h⁻¹ • z
  refine ⟨Real.log w.im, ?_⟩
  have hact : geodesicLine h (Real.log w.im) = h • geodesicLine 1 (Real.log w.im) := by
    rw [smul_geodesicLine, mul_one]
  rw [hact, show z = h • w from (smul_inv_smul h z).symm, dist_smul, UpperHalfPlane.dist_eq]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply Real.arsinh_le_arsinh.mpr
  have hcdist : dist (w : ℂ) (geodesicLine 1 (Real.log w.im) : ℂ) = |w.re| := by
    rw [Complex.dist_eq, geodesicLine_one_apply, UpperHalfPlane.coe_mk]
    have hsub : (w : ℂ) - ⟨0, Real.exp (Real.log w.im)⟩ = (w.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [Real.exp_log w.im_pos]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have him : (geodesicLine 1 (Real.log w.im)).im = w.im := by
    rw [geodesicLine_one_apply, UpperHalfPlane.im, UpperHalfPlane.coe_mk]
    simp [Real.exp_log w.im_pos]
  rw [hcdist, him, Real.sqrt_mul_self w.im_pos.le]
  have hdiv : |w.re| / (2 * w.im) = |w.re / w.im| / 2 := by
    rw [abs_div, abs_of_pos w.im_pos]; ring
  rw [hdiv]; exact div_le_div_of_nonneg_right hM two_pos.le

private lemma isPreconnected_univ_upperHalfPlane : IsPreconnected (Set.univ : Set ℍ) := by
  have himg : UpperHalfPlane.coe '' (Set.univ : Set ℍ) = {z : ℂ | 0 < z.im} := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.im_pos, fun hz ↦ ⟨UpperHalfPlane.mk z hz, rfl⟩⟩
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hpre : IsPreconnected (UpperHalfPlane.coe '' (Set.univ : Set ℍ)) :=
    himg ▸ hconv.isPreconnected
  intro U V hU hV hcov hneU hneV
  have hUo : IsOpen (UpperHalfPlane.coe '' U) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hVo : IsOpen (UpperHalfPlane.coe '' V) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV
  obtain ⟨z, ⟨w, _, rfl⟩, ⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩ := hpre _ _ hUo hVo
    (by rintro _ ⟨p, _, rfl⟩; rcases hcov (Set.mem_univ p) with h1 | h2
        · exact Or.inl ⟨p, h1, rfl⟩
        · exact Or.inr ⟨p, h2, rfl⟩)
    (let ⟨p, _, hp⟩ := hneU; ⟨(p : ℂ), ⟨p, Set.mem_univ p, rfl⟩, ⟨p, hp, rfl⟩⟩)
    (let ⟨p, _, hp⟩ := hneV; ⟨(p : ℂ), ⟨p, Set.mem_univ p, rfl⟩, ⟨p, hp, rfl⟩⟩)
  exact ⟨w, Set.mem_univ w, UpperHalfPlane.coe_injective hu_eq ▸ hu,
    UpperHalfPlane.coe_injective hv_eq ▸ hv⟩

private lemma subset_of_inter_open_closed_disjoint_bdry {O S B X : Set ℍ}
    (hO_open : IsOpen O) (hS_cl : IsClosed S) (hS_eq : S = O ∪ B)
    (hX_conn : IsConnected X) (hX_bdry : Disjoint X B) (hne : (X ∩ S).Nonempty) :
    X ⊆ S := by
  obtain ⟨z₀, hz₀X, hz₀S⟩ := hne
  have hz₀O : z₀ ∈ O := (hS_eq ▸ hz₀S).resolve_right (Set.disjoint_left.mp hX_bdry hz₀X)
  have hcov : X ⊆ O ∪ Sᶜ := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact Or.inl ((hS_eq ▸ hzS).resolve_right (Set.disjoint_left.mp hX_bdry hz))
    · exact Or.inr hzS
  have hdisjO : Disjoint O Sᶜ := disjoint_compl_right.mono_left (hS_eq ▸ Set.subset_union_left)
  intro z hz
  by_contra hnotS
  obtain ⟨w, _, hwO, hwC⟩ := hX_conn.isPreconnected O Sᶜ hO_open hS_cl.isOpen_compl hcov
    ⟨z₀, hz₀X, hz₀O⟩ ⟨z, hz, hnotS⟩
  exact Set.disjoint_left.mp hdisjO hwO hwC

private lemma injOn_annularCoverProj_of_nested_annulus {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (hdisj : Disjoint (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne))
    {J₁ J₂ : Set ℂ}
    (hJ_union : J₁ ∪ J₂ = ((fun z : ℍ ↦
      (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
        (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne z) : ℂ)) '' Set.range c) ∪
      Metric.sphere (0 : ℂ) 1)
    (hJ₁ : IsJordanCurve J₁) (hJ₂ : IsJordanCurve J₂)
    (h0_1 : (0 : ℂ) ∈ jordanInside J₁) (hEnc : JordanStrictlyEncloses J₁ J₂) :
    let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
    let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
    let K_ℂ := closure (jordanAnnulus J₁ J₂)
    let K_A := e.symm '' (Subtype.val ⁻¹' K_ℂ)
    IsCompact K_A ∧ Set.InjOn pA K_A ∧
      (∀ {γ' : PSL(2, ℝ)} (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg) (hne' : γ' ≠ 1),
        Disjoint (closedGeodesicSet hg γ' hγ' hne') (Set.range f) →
        Disjoint (closedGeodesicSet hg γ' hγ' hne')
          (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) →
        Disjoint (pA '' K_A) (closedGeodesicSet hg γ' hγ' hne')) := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  let ψ : ℍ → ℂ := fun z ↦ (e (q z) : ℂ)
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (e.continuous.comp continuous_quot_mk)
  let ΓC : Set ℂ := ψ '' Set.range c
  let ΓG : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hΓG_eq : ψ '' L = ΓG := annularCoverToComplZero_image_axis hg γ.2 hne
  let K_ℂ : Set ℂ := closure (jordanAnnulus J₁ J₂)
  have hKℂ_eq : K_ℂ = filledHull J₂ \ jordanInside J₁ := hEnc.closure_jordanAnnulus hJ₁ hJ₂
  have hKℂ_comp : IsCompact K_ℂ := hKℂ_eq ▸ hJ₂.isCompact_filledHull.diff hJ₁.isOpen_jordanInside
  have h0_notK : (0 : ℂ) ∉ K_ℂ := fun h0K ↦ (hKℂ_eq ▸ h0K).2 h0_1
  have hJ₁_K : J₁ ⊆ K_ℂ := by
    rw [hKℂ_eq]; intro z hz
    exact ⟨jordanInside_subset_filledHull J₂ ((jordanStrictlyEncloses_def J₁ J₂).mp hEnc hz),
      fun hI ↦ (mem_jordanInside_iff.mp hI).2 hz⟩
  obtain ⟨z_min, hz_minK, hmin_le⟩ :=
    hKℂ_comp.exists_isMinOn (hJ₁.nonempty.mono hJ₁_K) continuous_norm.continuousOn
  set r_min : ℝ := ‖z_min‖
  have hr_min : 0 < r_min := norm_pos_iff.mpr fun h0 ↦ h0_notK (h0 ▸ hz_minK)
  obtain ⟨r_max, hr_max⟩ := hKℂ_comp.isBounded.subset_closedBall (0 : ℂ)
  set M₀ : ℝ := max (|Real.log r_min|) (|Real.log (max r_max 1)|)
  have hratio_le : ∀ z : ℍ, ψ z ∈ K_ℂ → |(h⁻¹ • z).re / (h⁻¹ • z).im| ≤ M₀ := by
    intro z hzK
    have hlo : r_min ≤ ‖ψ z‖ := hmin_le hzK
    have hhi : ‖ψ z‖ ≤ max r_max 1 :=
      (mem_closedBall_zero_iff.mp (hr_max hzK)).trans (le_max_left _ _)
    rw [norm_annularCoverToComplZero_quot hg γ.2 hne z] at hlo hhi
    have h1 : Real.log r_min ≤ (h⁻¹ • z).re / (h⁻¹ • z).im := by
      rw [← Real.log_exp ((h⁻¹ • z).re / (h⁻¹ • z).im)]; exact Real.log_le_log hr_min hlo
    have h2 : (h⁻¹ • z).re / (h⁻¹ • z).im ≤ Real.log (max r_max 1) := by
      rw [← Real.log_exp ((h⁻¹ • z).re / (h⁻¹ • z).im)]; exact Real.log_le_log (Real.exp_pos _) hhi
    have hm1 : |Real.log r_min| ≤ M₀ := le_max_left _ _
    have hm2 : |Real.log (max r_max 1)| ≤ M₀ := le_max_right _ _
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log r_min)],
      by linarith [le_abs_self (Real.log (max r_max 1))]⟩
  let S_ℍ : Set ℍ := ψ ⁻¹' K_ℂ
  let O_ℍ : Set ℍ := ψ ⁻¹' jordanAnnulus J₁ J₂
  have hO_open : IsOpen O_ℍ := (hJ₁.isOpen_jordanAnnulus hJ₂).preimage hψ_cont
  have hS_cl : IsClosed S_ℍ := isClosed_closure.preimage hψ_cont
  have hψ_pre_ΓC : ψ ⁻¹' ΓC = Set.range c := by
    ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_range, ΓC]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, hzeq⟩
      obtain ⟨⟨η, hη⟩, hηeq⟩ := Quotient.exact (e.injective (Subtype.ext hzeq))
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hη
      have hzc : z = (γ ^ (-m)) • c t := by
        have h2 : (γ ^ m) • z = c t := hm ▸ hηeq
        rw [← h2, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      exact ⟨t + (-m : ℤ), by rw [eq_zpow_smul_of_add_one hper (-m) t, ← hzc]⟩
    · rintro ⟨t, rfl⟩; exact ⟨c t, ⟨t, rfl⟩, rfl⟩
  have hψ_pre_ΓG : ψ ⁻¹' ΓG = L := by
    rw [← hΓG_eq]; ext z; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨w, hwL, hweq⟩
      obtain ⟨⟨η, hη⟩, hηeq⟩ := Quotient.exact (e.injective (Subtype.ext hweq))
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hη
      have hzw : z = ((γ : PSL(2, ℝ)) ^ (-m)) • w := by
        have h1 : ((γ : PSL(2, ℝ)) ^ m) • z = w := by
          have hm' : (η : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) ^ m := by rw [← hm]; simp
          rw [← hm']; exact hηeq
        rw [← h1, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      dsimp only [L] at hwL ⊢
      rw [hzw, ← zpow_smul_hyperbolicAxis hg γ.2 hne (-m)]; exact Set.smul_mem_smul_set hwL
    · intro hzL; exact ⟨z, hzL, rfl⟩
  have hS_eq : S_ℍ = O_ℍ ∪ (Set.range c ∪ L) := by
    have hK_un : K_ℂ = jordanAnnulus J₁ J₂ ∪ (ΓC ∪ ΓG) := by
      rw [← hJ_union, ← hEnc.frontier_jordanAnnulus hJ₁ hJ₂,
        (hJ₁.isOpen_jordanAnnulus hJ₂).frontier_eq]
      exact (Set.union_sdiff_cancel subset_closure).symm
    rw [show S_ℍ = ψ ⁻¹' K_ℂ from rfl, hK_un, Set.preimage_union, Set.preimage_union,
      hψ_pre_ΓC, hψ_pre_ΓG]
  have hO_disj_bdry : Disjoint O_ℍ (Set.range c ∪ L) := by
    rw [← hψ_pre_ΓC, ← hψ_pre_ΓG, ← Set.preimage_union, ← hJ_union,
      ← hEnc.frontier_jordanAnnulus hJ₁ hJ₂, (hJ₁.isOpen_jordanAnnulus hJ₂).frontier_eq]
    exact Set.disjoint_left.mpr fun z hzO hzF ↦ hzF.2 hzO
  have hbdry_disj : ∀ δ : hyperbolicSurfaceGroup g hg,
      (δ : PSL(2, ℝ)) • L ≠ L → Disjoint ((δ : PSL(2, ℝ)) • (Set.range c ∪ L)) S_ℍ := by
    intro δ hδne
    have hδ_not_zpow : (δ : PSL(2, ℝ)) ∉ Subgroup.zpowers (γ : PSL(2, ℝ)) := fun hzpow ↦ by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hzpow
      exact hδne (hm ▸ zpow_smul_hyperbolicAxis hg γ.2 hne m)
    have hδL_disj_L : Disjoint ((δ : PSL(2, ℝ)) • L) L := (hax_disj δ δ.2).resolve_left hδne
    have hδc_disj_c : Disjoint ((δ : PSL(2, ℝ)) • Set.range c) (Set.range c) := by
      rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
      exact hδ_not_zpow (mem_zpowers_of_smul_range_inter_nonempty hg hf_inj hproj hper
        (Set.nonempty_iff_ne_empty.mpr hne_i))
    have hδL_disj_c : Disjoint ((δ : PSL(2, ℝ)) • L) (Set.range c) := by
      rw [Set.disjoint_left]; rintro _ ⟨w, hwL, rfl⟩ ⟨t, htc⟩
      have hp : hyperbolicSurfaceProj g hg w = f (Circle.exp (2 * Real.pi * t)) := by
        rw [← hproj t, htc]; exact (hyperbolicSurfaceProj_smul g hg δ w).symm
      exact Set.disjoint_left.mp hdisj ⟨_, hp.symm⟩
        (by dsimp only [G]
            rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨w, hwL, rfl⟩)
    have hδc_disj_L : Disjoint ((δ : PSL(2, ℝ)) • Set.range c) L := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hwL
      have hp : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • c t) =
          f (Circle.exp (2 * Real.pi * t)) := by
        rw [← hproj t]; exact hyperbolicSurfaceProj_smul g hg δ (c t)
      exact Set.disjoint_left.mp hdisj ⟨_, hp.symm⟩
        (by dsimp only [G]
            rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨_, hwL, rfl⟩)
    rw [Set.smul_set_union, Set.disjoint_union_left]
    constructor
    · rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
      have hsub : (δ : PSL(2, ℝ)) • Set.range c ⊆ S_ℍ :=
        subset_of_inter_open_closed_disjoint_bdry hO_open hS_cl hS_eq
          ((isConnected_range c.continuous).image _ (continuous_const_smul _).continuousOn)
          (Set.disjoint_union_right.mpr ⟨hδc_disj_c, hδc_disj_L⟩)
          (Set.nonempty_iff_ne_empty.mpr hne_i)
      obtain ⟨Mc, hMc0, hMc⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne hper
      have hℓ : 0 < hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne :=
        hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
      have hbdd : ∀ s : ℝ, ∃ t : ℝ,
          dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) (geodesicLine h t) ≤
            Mc + 2 * Real.arsinh (M₀ / 2) := fun s ↦ by
        set u := s / hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
        have h1 : dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) ((δ : PSL(2, ℝ)) • c u) ≤ Mc := by
          rw [← smul_geodesicLine, dist_smul, dist_comm]
          simpa [u, div_mul_cancel₀ s hℓ.ne'] using hMc u
        obtain ⟨t, ht⟩ :=
          dist_to_hyperbolicAxis_le_of_ratio_le hg γ.2 hne (hratio_le _ (hsub ⟨c u, ⟨u, rfl⟩, rfl⟩))
        exact ⟨t, (dist_triangle _ _ _).trans (add_le_add h1 ht)⟩
      exact hδne (eq_axis_of_bounded_dist_axis hg γ.2 hne hax_disj
        (add_nonneg hMc0 (mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (by positivity)))) hbdd)
    · rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
      have hL_conn : IsConnected L := by
        dsimp only [L]; rw [hyperbolicAxis_def]
        exact isConnected_range (isometry_geodesicLine h).continuous
      have hsub : (δ : PSL(2, ℝ)) • L ⊆ S_ℍ :=
        subset_of_inter_open_closed_disjoint_bdry hO_open hS_cl hS_eq
          (hL_conn.image _ (continuous_const_smul _).continuousOn)
          (Set.disjoint_union_right.mpr ⟨hδL_disj_c, hδL_disj_L⟩)
          (Set.nonempty_iff_ne_empty.mpr hne_i)
      have hbdd : ∀ s : ℝ, ∃ t : ℝ,
          dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) (geodesicLine h t) ≤
            2 * Real.arsinh (M₀ / 2) := fun s ↦
        dist_to_hyperbolicAxis_le_of_ratio_le hg γ.2 hne (hratio_le _ (hsub (by
          dsimp only [L]; rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s, rfl⟩)))
      exact hδne (eq_axis_of_bounded_dist_axis hg γ.2 hne hax_disj
        (mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (by positivity))) hbdd)
  let K_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := e.symm '' (Subtype.val ⁻¹' K_ℂ)
  have hKA_comp : IsCompact K_A := by
    have hpre : IsCompact (Subtype.val ⁻¹' K_ℂ : Set {z : ℂ | z ≠ 0}) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : (Subtype.val : {z : ℂ | z ≠ 0} → ℂ) '' (Subtype.val ⁻¹' K_ℂ) = K_ℂ := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fun h0 ↦ h0_notK (h0 ▸ hz), hz⟩⟩
      rwa [himg]
    exact hpre.image e.symm.continuous
  have hKA_mem_S : ∀ z : ℍ, q z ∈ K_A → z ∈ S_ℍ := fun z hz ↦ by
    obtain ⟨w, hwK, hweq⟩ := hz
    have he1 : e (q z) = w := by rw [← hweq, e.apply_symm_apply]
    change (e (q z) : ℂ) ∈ K_ℂ; rw [he1]; exact hwK
  have hKA_inj : Set.InjOn pA K_A := by
    intro a₁ ha₁ a₂ ha₂ hp
    obtain ⟨z₁, rfl⟩ := Quotient.exists_rep a₁
    obtain ⟨z₂, rfl⟩ := Quotient.exists_rep a₂
    have hz₁S : z₁ ∈ S_ℍ := hKA_mem_S z₁ ha₁
    have hz₂S : z₂ ∈ S_ℍ := hKA_mem_S z₂ ha₂
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z₁ z₂).mp hp
    by_cases hδL : (δ : PSL(2, ℝ)) • L = L
    · obtain ⟨γ₀, hγ₀prim, hγ₀gen, _⟩ := exists_primitive_generator_axisStabilizer hg γ.2 hne
      have hprim := isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
      have hγ₀_mem : γ₀ ∈ axisStabilizer g hg (γ : PSL(2, ℝ)) γ.2 hne := by
        rw [hγ₀gen]; exact Subgroup.mem_zpowers γ₀
      have hγ₀_ax := (hyperbolicAxis_eq_of_smul_eq hg hγ₀prim.1 hγ₀prim.2.1 hγ₀_mem.2).symm
      have hγ_eq := eq_or_eq_inv_of_isPrimitiveHyp_of_axis_eq hg hγ₀prim hprim hγ₀_ax
      have hδ_pow : (δ : PSL(2, ℝ)) ∈ Subgroup.zpowers (γ : PSL(2, ℝ)) := by
        have hstab : (δ : PSL(2, ℝ)) ∈ axisStabilizer g hg (γ : PSL(2, ℝ)) γ.2 hne := ⟨δ.2, hδL⟩
        rw [hγ₀gen] at hstab
        rcases hγ_eq with h1 | h1
        · exact h1 ▸ hstab
        · rw [h1, Subgroup.zpowers_inv]; exact hstab
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hδ_pow
      have hδ_sub : δ ∈ Subgroup.zpowers γ :=
        Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa using hm)⟩
      change q z₁ = q z₂
      exact Quotient.sound (show (MulAction.orbitRel (Subgroup.zpowers γ) ℍ).r z₁ z₂ from
        ⟨⟨δ, hδ_sub⟩, hδ⟩)
    · exfalso
      have hδinvL : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L ≠ L := fun h1 ↦ hδL <| by
        have := congrArg ((δ : PSL(2, ℝ)) • ·) h1
        simpa only [Subgroup.coe_inv, smul_inv_smul] using this.symm
      have hz₁_notB : z₁ ∉ Set.range c ∪ L := fun hzB ↦
        Set.disjoint_left.mp (hbdry_disj δ⁻¹ hδinvL) ⟨z₁, hzB, rfl⟩ (by
          have h1 : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₁ = z₂ := by
            rw [← hδ]; change (δ : PSL(2, ℝ))⁻¹ • ((δ : PSL(2, ℝ)) • z₂) = z₂
            exact inv_smul_smul _ _
          change ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₁ ∈ S_ℍ
          rw [h1]; exact hz₂S)
      have hz₂_notB : z₂ ∉ Set.range c ∪ L := fun hzB ↦
        Set.disjoint_left.mp (hbdry_disj δ hδL) ⟨z₂, hzB, rfl⟩ (by
          change δ • z₂ ∈ S_ℍ; rw [hδ]; exact hz₁S)
      have hz₁O : z₁ ∈ O_ℍ := (hS_eq ▸ hz₁S).resolve_right hz₁_notB
      have hz₂O : z₂ ∈ O_ℍ := (hS_eq ▸ hz₂S).resolve_right hz₂_notB
      let U : Set ℍ := connectedComponentIn O_ℍ z₁
      have hU_open : IsOpen U := hO_open.connectedComponentIn
      have hU_conn : IsConnected U := ⟨⟨z₁, mem_connectedComponentIn hz₁O⟩,
        isPreconnected_connectedComponentIn⟩
      have hU_subO : U ⊆ O_ℍ := connectedComponentIn_subset O_ℍ z₁
      have hU_subS : U ⊆ S_ℍ := hU_subO.trans (hS_eq ▸ Set.subset_union_left)
      have hδO_open : IsOpen ((δ : PSL(2, ℝ)) • O_ℍ) := hO_open.smul (δ : PSL(2, ℝ))
      have hδS_cl : IsClosed ((δ : PSL(2, ℝ)) • S_ℍ) := hS_cl.smul (δ : PSL(2, ℝ))
      have hU_sub_δS : U ⊆ (δ : PSL(2, ℝ)) • S_ℍ := by
        intro z hzU; by_contra hnot
        have hU_cov : U ⊆ (δ : PSL(2, ℝ)) • O_ℍ ∪ ((δ : PSL(2, ℝ)) • S_ℍ)ᶜ := fun w hwU ↦ by
          by_cases hw : w ∈ (δ : PSL(2, ℝ)) • S_ℍ
          · left; rw [hS_eq, Set.smul_set_union] at hw
            exact hw.resolve_right fun hwB ↦
              Set.disjoint_left.mp (hbdry_disj δ hδL) hwB (hU_subS hwU)
          · exact Or.inr hw
        obtain ⟨w, _, hwO, hwC⟩ := hU_conn.isPreconnected _ _ hδO_open hδS_cl.isOpen_compl
          hU_cov ⟨z₁, mem_connectedComponentIn hz₁O, ⟨z₂, hz₂O, hδ⟩⟩ ⟨z, hzU, hnot⟩
        exact hwC (Set.smul_set_mono (hS_eq ▸ Set.subset_union_left) hwO)
      have hclU_sub : closure U ⊆ (δ : PSL(2, ℝ)) • S_ℍ := closure_minimal hU_sub_δS hδS_cl
      have hfr_ne : (frontier U).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hU_cl : IsClosed U := closure_subset_iff_isClosed.mp fun x hx ↦ by
          by_contra hnot
          exact (Set.eq_empty_iff_forall_notMem.mp hemp x) ⟨hx, hU_open.interior_eq.symm ▸ hnot⟩
        have hg0_notU : geodesicLine h 0 ∉ U := fun hmem ↦
          Set.disjoint_left.mp hO_disj_bdry (hU_subO hmem)
            (Or.inr (by dsimp only [L]; rw [hyperbolicAxis_def]; exact ⟨0, rfl⟩))
        obtain ⟨w, _, hwU, hwUc⟩ := isPreconnected_univ_upperHalfPlane U Uᶜ hU_open
          hU_cl.isOpen_compl
          (fun z _ ↦ by by_cases hz : z ∈ U <;> [exact Or.inl hz; exact Or.inr hz])
          ⟨z₁, Set.mem_univ _, mem_connectedComponentIn hz₁O⟩
          ⟨geodesicLine h 0, Set.mem_univ _, hg0_notU⟩
        exact hwUc hwU
      obtain ⟨w, hw_cl, hw_notI⟩ := hfr_ne
      have hw_notO : w ∉ O_ℍ := fun hwO ↦ by
        obtain ⟨v, hvC, hvU⟩ := _root_.mem_closure_iff.mp hw_cl _ hO_open.connectedComponentIn
          (mem_connectedComponentIn hwO)
        have heqC : connectedComponentIn O_ℍ w = U :=
          (connectedComponentIn_eq hvC).trans (connectedComponentIn_eq (hvU : v ∈ U)).symm
        exact hw_notI (hU_open.interior_eq.symm ▸ (heqC ▸ mem_connectedComponentIn hwO))
      have hw_bdry : w ∈ Set.range c ∪ L :=
        (hS_eq ▸ closure_minimal hU_subS hS_cl hw_cl).resolve_left hw_notO
      obtain ⟨u, huS, hu_eq⟩ := hclU_sub hw_cl
      exact Set.disjoint_left.mp (hbdry_disj δ⁻¹ hδinvL) ⟨w, hw_bdry, rfl⟩ (by
        change ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • w ∈ S_ℍ
        rw [show ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • w = u by
          rw [← hu_eq]; exact inv_smul_smul (δ : PSL(2, ℝ)) u]
        exact huS)
  refine ⟨hKA_comp, hKA_inj, ?_⟩
  intro γ' hγ' hne' hdisj_f' hdisj_G'
  rw [Set.disjoint_left]
  rintro _ ⟨a, haK, rfl⟩ hxH
  obtain ⟨z, rfl⟩ := Quotient.exists_rep a
  have hzS : z ∈ S_ℍ := hKA_mem_S z haK
  have hxH' : hyperbolicSurfaceProj g hg z ∈ closedGeodesicSet hg γ' hγ' hne' := hxH
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxH'
  obtain ⟨w, hwL', hweq⟩ := hxH'
  obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hweq.symm
  set h' := hyperbolicAxisFrame g hg γ' hγ' hne'
  set L' : Set ℍ := (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ' hγ' hne'
  have hL'_conn : IsConnected L' :=
    (isConnected_range (isometry_geodesicLine h').continuous).image _
      (continuous_const_smul _).continuousOn
  have hL'_disj : Disjoint L' (Set.range c ∪ L) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hmem
    have hH : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • u) ∈
        closedGeodesicSet hg γ' hγ' hne' := by
      rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨u, hu, rfl⟩
    rcases hmem with ⟨t, ht⟩ | huL
    · exact Set.disjoint_left.mp hdisj_f' hH ⟨Circle.exp (2 * Real.pi * t), by rw [← hproj t, ht]⟩
    · exact Set.disjoint_left.mp hdisj_G' hH
        (by dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨_, huL, rfl⟩)
  have hL'_sub : L' ⊆ S_ℍ :=
    subset_of_inter_open_closed_disjoint_bdry hO_open hS_cl hS_eq hL'_conn hL'_disj
      ⟨z, ⟨w, hwL', hδ⟩, hzS⟩
  have hL'_eq : L' = Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h')) := by
    dsimp only [L']; rw [hyperbolicAxis_def]
    ext u; simp only [Set.mem_smul_set, Set.mem_range]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, hu⟩ ↦ ⟨t, by rw [← hu, smul_geodesicLine]⟩,
      fun ⟨t, ht⟩ ↦ ⟨geodesicLine h' t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
  have hreq : Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h')) = Set.range (geodesicLine h) :=
    range_geodesicLine_eq_of_bounded_dist
      (mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (by positivity))) fun s ↦
        dist_to_hyperbolicAxis_le_of_ratio_le hg γ.2 hne
          (hratio_le _ (hL'_sub (hL'_eq ▸ ⟨s, rfl⟩)))
  have hzG : hyperbolicSurfaceProj g hg z ∈ G := by
    dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def, ← hreq,
      ← hL'_eq]
    exact ⟨z, ⟨w, hwL', hδ⟩, rfl⟩
  have hzH : hyperbolicSurfaceProj g hg z ∈ closedGeodesicSet hg γ' hγ' hne' := by
    rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨w, hwL', hweq⟩
  exact Set.disjoint_left.mp hdisj_G' hzH hzG

/-- **Relative zero-intersection base case**: if an essential simple closed curve `Set.range f`
with `γ`-equivariant lift `c` (`γ ≠ 1`) is disjoint from `closedGeodesicSet hg γ`, and `K_fix` is
a closed union of closed geodesics disjoint from `Set.range f` and `closedGeodesicSet hg γ`, then
there exists an ambient isotopy `Φ` fixing `K_fix` pointwise at all times with
`Φ.finalHomeomorph '' Set.range f = closedGeodesicSet hg γ`. -/
theorem exists_ambientIsotopy_to_closedGeodesic_of_disjoint_fixing {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (hdisj : Disjoint (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne))
    {K_fix : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K_fix)
    (hK_geod : ∀ x ∈ K_fix, ∃ (γ' : PSL(2, ℝ)) (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg)
      (hne' : γ' ≠ 1), x ∈ closedGeodesicSet hg γ' hγ' hne' ∧
        closedGeodesicSet hg γ' hγ' hne' ⊆ K_fix)
    (hK_disj_f : Disjoint K_fix (Set.range f))
    (hK_disj_G : Disjoint K_fix (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne)) :
    ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
      (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
      Φ.finalHomeomorph '' Set.range f = closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne := by
  classical
  set L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  let ψ : ℍ → ℂ := fun z ↦ (e (q z) : ℂ)
  let ΓC : Set ℂ := ψ '' Set.range c
  let ΓG : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hΓG_eq : ψ '' L = ΓG := annularCoverToComplZero_image_axis hg γ.2 hne
  have ⟨hΓC_J, h0_C⟩ := isJordanCurve_and_zero_mem_jordanInside_of_equivariant_lift hg hf_inj hne
    hproj hper
  have hΓG_J : IsJordanCurve ΓG := isJordanCurve_sphere 0 zero_lt_one
  have h0_G : (0 : ℂ) ∈ jordanInside ΓG := zero_mem_jordanInside_unitSphere
  have hΓ_disj : Disjoint ΓC ΓG := by
    rw [← hΓG_eq, Set.disjoint_left]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨w, hwL, hweq⟩
    have hp_eq : hyperbolicSurfaceProj g hg w = hyperbolicSurfaceProj g hg (c t) :=
      congrArg pA (e.injective (Subtype.ext hweq))
    exact Set.disjoint_left.mp hdisj ⟨_, (hproj t).symm⟩ (by
      rw [← hp_eq]; dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨w, hwL, rfl⟩)
  have hnest : JordanStrictlyEncloses ΓC ΓG ∨ JordanStrictlyEncloses ΓG ΓC := by
    rcases hΓC_J.disjoint_trichotomy hΓG_J hΓ_disj with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (jordanInside_subset_filledHull ΓG h0_G)
        (Set.disjoint_left.mp h3 (jordanInside_subset_filledHull ΓC h0_C))
  have hcore : ∀ {J₁ J₂ : Set ℂ},
      (J₁ = ΓC ∧ J₂ = ΓG) ∨ (J₁ = ΓG ∧ J₂ = ΓC) →
      IsJordanCurve J₁ → IsJordanCurve J₂ →
      (0 : ℂ) ∈ jordanInside J₁ → JordanStrictlyEncloses J₁ J₂ →
      ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
        (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
        Φ.finalHomeomorph '' Set.range f = G := by
    intro J₁ J₂ hpair hJ₁ hJ₂ h0_1 hEnc
    have hJ_union : J₁ ∪ J₂ = ΓC ∪ ΓG := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.union_comm _ _
    let K_ℂ : Set ℂ := closure (jordanAnnulus J₁ J₂)
    have hKℂ_eq : K_ℂ = filledHull J₂ \ jordanInside J₁ := hEnc.closure_jordanAnnulus hJ₁ hJ₂
    have h0_notK : (0 : ℂ) ∉ K_ℂ := fun h0K ↦ (hKℂ_eq ▸ h0K).2 h0_1
    have hJ₁_K : J₁ ⊆ K_ℂ := by
      rw [hKℂ_eq]; intro z hz
      exact ⟨jordanInside_subset_filledHull J₂ ((jordanStrictlyEncloses_def J₁ J₂).mp hEnc hz),
        fun hI ↦ (mem_jordanInside_iff.mp hI).2 hz⟩
    let K_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := e.symm '' (Subtype.val ⁻¹' K_ℂ)
    obtain ⟨hKA_comp, hKA_inj, hKA_disj_geod⟩ :=
      injOn_annularCoverProj_of_nested_annulus hg hf_inj hne hproj hper hdisj hJ_union
        hJ₁ hJ₂ h0_1 hEnc
    have hKA_disj_Kfix : Disjoint (pA '' K_A) K_fix := by
      rw [Set.disjoint_left]; intro x hxA hxK
      obtain ⟨γ', hγ', hne', hxH, hH_sub⟩ := hK_geod x hxK
      exact Set.disjoint_left.mp
        (hKA_disj_geod hγ' hne' (hK_disj_f.mono_left hH_sub) (hK_disj_G.mono_left hH_sub))
        hxA hxH
    obtain ⟨W₀, hW₀_open, hKA_sub₀, hW₀_inj⟩ :=
      exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
        (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph hKA_comp hKA_inj
    let W_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := W₀ ∩ pA ⁻¹' K_fixᶜ
    have hW_open : IsOpen W_A :=
      hW₀_open.inter (hK_closed.isOpen_compl.preimage
        (isCoveringMap_annularCoverProj hg γ.2 hne).continuous)
    have hKA_sub : K_A ⊆ W_A := fun a ha ↦
      ⟨hKA_sub₀ ha, fun hxK ↦ Set.disjoint_left.mp hKA_disj_Kfix ⟨a, ha, rfl⟩ hxK⟩
    have hW_inj : Set.InjOn pA W_A := hW₀_inj.mono Set.inter_subset_left
    let U_ℂ : Set ℂ := Subtype.val '' (e '' W_A)
    have hU_open : IsOpen U_ℂ :=
      (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ hW_open)
    have hK_U : K_ℂ ⊆ U_ℂ := fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ h0_notK (h0 ▸ hz)
      refine ⟨⟨z, hz0⟩, ⟨e.symm ⟨z, hz0⟩, hKA_sub ⟨⟨z, hz0⟩, hz, rfl⟩, e.apply_symm_apply _⟩, rfl⟩
    obtain ⟨K', Φ_ℂ, hK'_comp, hK'_sub, hΦℂ_out, hΦℂ_img⟩ :=
      exists_ambientIsotopy_complex_nested_jordan hU_open hJ₁ hJ₂ hEnc hK_U
    obtain ⟨Φ_S, hΦS_fix_out, hact, _⟩ :=
      exists_surface_ambientIsotopy_of_annularCover_complex_fixing hg hne hW_open hW_inj
        hK'_comp hK'_sub Φ_ℂ hΦℂ_out
    have hΦS_fix_K : ∀ (t : I) (x : HyperbolicSurface g hg),
        x ∈ K_fix → Φ_S.toContinuousMap (t, x) = x := fun t x hxK ↦
      hΦS_fix_out t x fun ⟨a, haW, hax⟩ ↦ haW.2 (by dsimp only [pA]; rwa [hax])
    have himg_eq : ∀ {A_ℂ : Set ℂ} {A_S : Set (HyperbolicSurface g hg)},
        A_ℂ ⊆ K_ℂ → (A_S = pA '' (e.symm '' (Subtype.val ⁻¹' A_ℂ))) →
        Φ_S.finalHomeomorph '' A_S =
          pA '' (e.symm '' (Subtype.val ⁻¹' (Φ_ℂ.finalHomeomorph '' A_ℂ))) := by
      intro A_ℂ A_S hAK hAS
      rw [hAS]; ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨a, ⟨w, hwA, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨ha0, heq⟩ := hact 1 (e.symm w) (hKA_sub ⟨w, hAK hwA, rfl⟩)
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, heq]
        refine ⟨e.symm ⟨Φ_ℂ.toContinuousMap (1, (e (e.symm w) : ℂ)), ha0⟩,
          ⟨⟨Φ_ℂ.toContinuousMap (1, (e (e.symm w) : ℂ)), ha0⟩, ⟨w.1, hwA, ?_⟩, rfl⟩, rfl⟩
        change Φ_ℂ.finalHomeomorph w.1 = Φ_ℂ.toContinuousMap (1, (e (e.symm w) : ℂ))
        rw [e.apply_symm_apply, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      · rintro ⟨_, ⟨w, ⟨z, hzA, hzeq⟩, rfl⟩, rfl⟩
        have hz0 : z ≠ 0 := fun h0 ↦ h0_notK (h0 ▸ hAK hzA)
        obtain ⟨ha0, heq⟩ := hact 1 (e.symm ⟨z, hz0⟩) (hKA_sub ⟨⟨z, hz0⟩, hAK hzA, rfl⟩)
        refine ⟨pA (e.symm ⟨z, hz0⟩), ⟨e.symm ⟨z, hz0⟩, ⟨⟨z, hz0⟩, hzA, rfl⟩, rfl⟩, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, heq]
        congr 2; apply Subtype.ext
        change Φ_ℂ.toContinuousMap (1, (e (e.symm ⟨z, hz0⟩) : ℂ)) = w.1
        rw [e.apply_symm_apply, ← AmbientIsotopy.final_apply,
          ← AmbientIsotopy.finalHomeomorph_apply]
        exact hzeq
    have hC_as_img : Set.range f = pA '' (e.symm '' (Subtype.val ⁻¹' ΓC)) := by
      ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_preimage, ΓC]
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        set t := θ / (2 * Real.pi)
        refine ⟨q (c t), ⟨e (q (c t)), ⟨c t, ⟨t, rfl⟩, rfl⟩, e.symm_apply_apply _⟩, ?_⟩
        change hyperbolicSurfaceProj g hg (c t) = f (Circle.exp θ)
        rw [hproj t, show 2 * Real.pi * t = θ by dsimp [t]; field_simp [h2pi]]
      · rintro ⟨_, ⟨w, ⟨_, ⟨t, rfl⟩, hweq⟩, rfl⟩, rfl⟩
        rw [show w = e (q (c t)) from Subtype.ext hweq.symm, e.symm_apply_apply]
        exact ⟨Circle.exp (2 * Real.pi * t), (hproj t).symm⟩
    have hG_as_img : G = pA '' (e.symm '' (Subtype.val ⁻¹' ΓG)) := by
      rw [← hΓG_eq]; dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hzL, rfl⟩
        exact ⟨q z, ⟨e (q z), ⟨z, hzL, rfl⟩, e.symm_apply_apply _⟩, rfl⟩
      · rintro ⟨_, ⟨w, ⟨z, hzL, hweq⟩, rfl⟩, rfl⟩
        rw [show w = e (q z) from Subtype.ext hweq.symm, e.symm_apply_apply]
        exact ⟨z, hzL, rfl⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Φ_S, hΦS_fix_K, ?_⟩
      rw [himg_eq hJ₁_K hC_as_img, hΦℂ_img, ← hG_as_img]
    · refine ⟨Φ_S.symm, fun t x hxK ↦ ?_, ?_⟩
      · have h1 := hΦS_fix_K t x hxK
        conv_lhs => rw [← h1]
        exact AmbientIsotopy.symm_apply_apply_slice Φ_S t x
      · have himgG : Φ_S.finalHomeomorph '' G = Set.range f := by
          rw [himg_eq hJ₁_K hG_as_img, hΦℂ_img, ← hC_as_img]
        rw [AmbientIsotopy.finalHomeomorph_symm, ← himgG]
        exact Φ_S.finalHomeomorph.toEquiv.symm_image_image G
  rcases hnest with h1 | h2
  · exact hcore (Or.inl ⟨rfl, rfl⟩) hΓC_J hΓG_J h0_C h1
  · exact hcore (Or.inr ⟨rfl, rfl⟩) hΓG_J hΓC_J h0_G h2

end RelativeDisjointAnnulus

/-! ### Section 2: Single-Step Relative Geodesic Straightening -/

section SingleStepRelativeStraightening

private lemma exists_injective_equivariant_lift_of_ambientIsotopy_closedGeodesic {g : ℕ}
    (hg : 2 ≤ g) {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hprim : IsPrimitiveHyp g hg γ)
    (haxis_disj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne))
    {S : Set (HyperbolicSurface g hg)}
    (Φ : AmbientIsotopy (HyperbolicSurface g hg))
    (hΦ : Φ.finalHomeomorph '' closedGeodesicSet hg γ hγ hne = S) :
    ∃ (f : C(Circle, HyperbolicSurface g hg)) (c : C(ℝ, ℍ)),
      Function.Injective f ∧ Set.range f = S ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c t) := by
  let gmap : C(Circle, HyperbolicSurface g hg) := closedGeodesicMap hg γ hγ hne
  let c₀ : C(ℝ, ℍ) :=
    ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t * hyperbolicTranslationLength g hg γ hγ hne),
      (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩
  have hc₀_proj : ∀ t : ℝ,
      hyperbolicSurfaceProj g hg (c₀ t) = gmap (Circle.exp (2 * Real.pi * t)) := fun t ↦
    (closedGeodesicMap_apply_exp hg hγ hne t).symm
  have hc₀_per : ∀ t : ℝ, c₀ (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c₀ t := fun t ↦ by
    change geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        ((t + 1) * hyperbolicTranslationLength g hg γ hγ hne) =
      γ • geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t * hyperbolicTranslationLength g hg γ hγ hne)
    rw [add_mul, one_mul, smul_geodesicLine_hyperbolicAxisFrame]
  let H_surf : C(I × Circle, HyperbolicSurface g hg) :=
    ⟨fun p ↦ Φ.toContinuousMap (p.1, gmap p.2),
      Φ.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (gmap.continuous.comp continuous_snd))⟩
  have hz0 : hyperbolicSurfaceProj g hg (c₀ 0) = H_surf (0, 1) := by
    change hyperbolicSurfaceProj g hg (c₀ 0) = Φ.toContinuousMap (0, gmap 1)
    rw [Φ.map_zero_left]; simpa [mul_zero] using hc₀_proj 0
  obtain ⟨Ht, γ_H, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg H_surf hz0
  have hHt0 : ∀ t : ℝ, Ht (0, t) = c₀ t := fun t ↦ by
    have hcomp : hyperbolicSurfaceProj g hg ∘ (fun s ↦ Ht (0, s)) =
        hyperbolicSurfaceProj g hg ∘ c₀ := by
      ext s; simp only [Function.comp_apply, hHp, hc₀_proj]
      change Φ.toContinuousMap (0, gmap _) = _; exact Φ.map_zero_left _
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c₀.continuous hcomp 0 hH0) t
  have hγ_H : γ_H = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) := by
    have h1 : γ_H • c₀ 0 = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c₀ 0 := by
      rw [← hc₀_per 0, zero_add, ← hHt0 1, ← hHt0 0, ← hHper 0 0, zero_add]
    have h2 : ((⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * γ_H) • c₀ 0 = c₀ 0 := by
      rw [mul_smul, h1, inv_smul_smul]
    have h3 : (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * γ_H = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp
        (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c₀ 0)) _ h2
    exact (inv_mul_eq_one.mp h3).symm
  let c : C(ℝ, ℍ) := ⟨fun t ↦ Ht (1, t), Ht.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f : C(Circle, HyperbolicSurface g hg) := Φ.final.comp gmap
  have hf_inj : Function.Injective f := by
    have h1 : (f : Circle → HyperbolicSurface g hg) = Φ.finalHomeomorph ∘ gmap := by
      ext u; simp [f, AmbientIsotopy.finalHomeomorph_apply]
    rw [h1]
    exact Φ.finalHomeomorph.injective.comp
      (closedGeodesicMap_injective_of_axis_disjoint hg hγ hne hprim haxis_disj)
  have hrg_f : Set.range f = S := by
    rw [← hΦ]; ext x
    simp only [f, Set.mem_range, ContinuousMap.comp_apply, AmbientIsotopy.finalHomeomorph_apply,
      Set.mem_image, closedGeodesicSet_eq_range, gmap]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨closedGeodesicMap hg γ hγ hne u, ⟨u, rfl⟩, hu⟩,
      fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  exact ⟨f, c, hf_inj, hrg_f,
    fun t ↦ (hHp 1 t).trans (by simp [H_surf, f, AmbientIsotopy.final_apply]),
    fun t ↦ by simpa [c, hγ_H] using hHper 1 t⟩

private lemma disjoint_image_of_fix_left {X : Type*} [TopologicalSpace X]
    {Φ : AmbientIsotopy X} {K S : Set X}
    (hfix : ∀ (t : I) (x : X), x ∈ K → Φ.toContinuousMap (t, x) = x)
    (hdisj : Disjoint K S) :
    Disjoint K (Φ.finalHomeomorph '' S) := by
  rw [Set.disjoint_left]
  rintro x hxK ⟨y, hyS, hyx⟩
  have hxfix : Φ.finalHomeomorph x = x := by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact hfix 1 x hxK
  have hxy : y = x := Φ.finalHomeomorph.injective (hyx.trans hxfix.symm)
  exact Set.disjoint_left.mp hdisj hxK (hxy ▸ hyS)

/-- **Single-step relative geodesic straightening**: given an essential simple closed curve `C` on
`HyperbolicSurface g hg` (`2 ≤ g`) and a closed union `K_fix` of closed geodesics disjoint from
both `C` and `geodesicSet hg (EssentialCurveClass.mk C hC)`, there exists an ambient isotopy `Φ`
fixing `K_fix` pointwise at all times with
`Φ.finalHomeomorph '' C = geodesicSet hg (EssentialCurveClass.mk C hC)`. -/
theorem exists_ambientIsotopy_straighten_curve_fixing {g : ℕ} (hg : 2 ≤ g)
    {C : Set (HyperbolicSurface g hg)} (hC : IsEssentialSimpleClosedCurve C)
    {K_fix : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K_fix)
    (hK_geod : ∀ x ∈ K_fix, ∃ (γ' : PSL(2, ℝ)) (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg)
      (hne' : γ' ≠ 1), x ∈ closedGeodesicSet hg γ' hγ' hne' ∧
        closedGeodesicSet hg γ' hγ' hne' ⊆ K_fix)
    (hK_disj_C : Disjoint K_fix C)
    (hK_disj_G : Disjoint K_fix (geodesicSet hg (EssentialCurveClass.mk C hC))) :
    ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
      (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
      Φ.finalHomeomorph '' C = geodesicSet hg (EssentialCurveClass.mk C hC) := by
  set α := EssentialCurveClass.mk C hC
  set r := geodesicRep hg α
  set γ : hyperbolicSurfaceGroup g hg := ⟨r.γ, r.mem⟩
  have hne : (γ : PSL(2, ℝ)) ≠ 1 := r.ne_one
  have hiso : IsAmbientlyIsotopicSet (geodesicSet hg α) C :=
    EssentialCurveClass.mk_eq_mk_iff.mp (mk_geodesicSet hg α)
  obtain ⟨Ψ₀, hΨ₀⟩ := hiso
  obtain ⟨f₀, c₀, hf₀_inj, hrg₀, hproj₀, hper₀⟩ :=
    exists_injective_equivariant_lift_of_ambientIsotopy_closedGeodesic hg r.mem r.ne_one
      r.prim r.axis_disj Ψ₀ hΨ₀
  -- Step 1: Relative transverse taming avoiding `K_fix`.
  obtain ⟨Φ₁, c₁, hΦ₁_fix, hc₁_proj, hc₁_per, htrans₁, hfin₁⟩ :=
    exists_ambientIsotopy_transverse_to_closedGeodesic_fixing hg hf₀_inj hne hproj₀ hper₀
      hK_closed (hrg₀.symm ▸ hK_disj_C)
  let f₁ : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ Φ₁.finalHomeomorph (f₀ u), Φ₁.finalHomeomorph.continuous.comp f₀.continuous⟩
  have hf₁_inj : Function.Injective f₁ := Φ₁.finalHomeomorph.injective.comp hf₀_inj
  have hrg₁ : Set.range f₁ = Φ₁.finalHomeomorph '' Set.range f₀ := by ext x; simp [f₁]
  have hK_disj_f₁ : Disjoint K_fix (Set.range f₁) :=
    hrg₁.symm ▸ disjoint_image_of_fix_left hΦ₁_fix (hrg₀.symm ▸ hK_disj_C)
  -- Step 2: Relative bigon elimination avoiding `K_fix`.
  obtain ⟨Φ₂, c₂, hΦ₂_fix, hc₂_proj, hc₂_per, hdisj₂⟩ :=
    exists_ambientIsotopy_disjoint_closedGeodesic_fixing hg hf₁_inj hne hc₁_proj hc₁_per
      htrans₁ (hrg₁.symm ▸ hfin₁) hK_closed hK_geod hK_disj_f₁ hK_disj_G
  let f₂ : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ Φ₂.finalHomeomorph (f₁ u), Φ₂.finalHomeomorph.continuous.comp f₁.continuous⟩
  have hf₂_inj : Function.Injective f₂ := Φ₂.finalHomeomorph.injective.comp hf₁_inj
  have hrg₂ : Set.range f₂ = Φ₂.finalHomeomorph '' Set.range f₁ := by ext x; simp [f₂]
  have hK_disj_f₂ : Disjoint K_fix (Set.range f₂) :=
    hrg₂.symm ▸ disjoint_image_of_fix_left hΦ₂_fix hK_disj_f₁
  -- Step 3: Relative annulus push avoiding `K_fix`.
  obtain ⟨Φ₃, hΦ₃_fix, hΦ₃_img⟩ :=
    exists_ambientIsotopy_to_closedGeodesic_of_disjoint_fixing hg hf₂_inj hne hc₂_proj hc₂_per
      (hrg₂.symm ▸ hdisj₂) hK_closed hK_geod hK_disj_f₂ hK_disj_G
  refine ⟨(Φ₁.trans Φ₂).trans Φ₃, fun t x hxK ↦ ?_, ?_⟩
  · simp only [AmbientIsotopy.trans_apply]
    rw [hΦ₁_fix t x hxK, hΦ₂_fix t x hxK, hΦ₃_fix t x hxK]
  · rw [AmbientIsotopy.finalHomeomorph_trans, AmbientIsotopy.finalHomeomorph_trans, ← hrg₀]
    change (Φ₃.finalHomeomorph ∘ (Φ₂.finalHomeomorph ∘ Φ₁.finalHomeomorph)) '' Set.range f₀ = _
    rw [Set.image_comp, Set.image_comp, ← hrg₁, ← hrg₂, hΦ₃_img]; rfl

end SingleStepRelativeStraightening

/-! ### Section 3: Simultaneous Geodesic Straightening and Setwise Fixing -/

section SimultaneousStraightening

private lemma isClosed_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsClosed (geodesicSet hg α) := by
  rw [geodesicSet_def, closedGeodesicSet_eq_range]
  exact (isCompact_range (closedGeodesicMap hg (geodesicRep hg α).γ (geodesicRep hg α).mem
    (geodesicRep hg α).ne_one).continuous).isClosed

/-- **Simultaneous geodesic straightening**: any finite family of pairwise disjoint essential simple
closed curves on `HyperbolicSurface g hg` (`2 ≤ g`) representing distinct essential curve classes
is carried simultaneously onto its canonical geodesic representatives by an ambient isotopy. -/
theorem exists_ambientIsotopy_straighten_disjoint_curves {g : ℕ} (hg : 2 ≤ g) (n : ℕ)
    (C : Fin n → Set (HyperbolicSurface g hg))
    (hC_ess : ∀ i, IsEssentialSimpleClosedCurve (C i))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_inj : Function.Injective (fun i ↦ EssentialCurveClass.mk (C i) (hC_ess i))) :
    ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
      ∀ i : Fin n,
        Φ.finalHomeomorph '' C i = geodesicSet hg (EssentialCurveClass.mk (C i) (hC_ess i)) := by
  set α : Fin n → EssentialCurveClass (HyperbolicSurface g hg) :=
    fun i ↦ EssentialCurveClass.mk (C i) (hC_ess i)
  have hα_disj : Pairwise fun i j ↦ Disjoint (geodesicSet hg (α i)) (geodesicSet hg (α j)) := by
    intro i j hij
    have hiso_i : IsAmbientlyIsotopicSet (C i) (geodesicSet hg (α i)) :=
      EssentialCurveClass.mk_eq_mk_iff.mp (mk_geodesicSet hg (α i)).symm
    have hiso_j : IsAmbientlyIsotopicSet (C j) (geodesicSet hg (α j)) :=
      EssentialCurveClass.mk_eq_mk_iff.mp (mk_geodesicSet hg (α j)).symm
    rcases closedGeodesicSet_eq_or_disjoint_of_disjoint_curves hg (hC_disj hij)
        (geodesicRep hg (α i)).mem (geodesicRep hg (α i)).ne_one
        (geodesicRep hg (α j)).mem (geodesicRep hg (α j)).ne_one hiso_i hiso_j with heq | hdg
    · exact absurd (hC_inj ((geodesicSet_eq_iff hg).mp heq)) hij
    · exact hdg
  suffices hstep : ∀ m : ℕ, m ≤ n →
      ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
        ∀ i : Fin n, i.val < m → Φ.finalHomeomorph '' C i = geodesicSet hg (α i) by
    obtain ⟨Φ, hΦ⟩ := hstep n le_rfl
    exact ⟨Φ, fun i ↦ hΦ i i.isLt⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨AmbientIsotopy.refl _, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ m ih =>
    intro hm
    obtain ⟨Φ₁, hΦ₁⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin n := ⟨m, hm⟩
    let C' : Set (HyperbolicSurface g hg) := Φ₁.finalHomeomorph '' C i₀
    have hC'_ess : IsEssentialSimpleClosedCurve C' := (hC_ess i₀).image Φ₁.finalHomeomorph
    have hC'_mk : EssentialCurveClass.mk C' hC'_ess = α i₀ :=
      EssentialCurveClass.mk_eq_mk_iff.mpr (IsAmbientlyIsotopicSet.symm ⟨Φ₁, rfl⟩)
    let K : Set (HyperbolicSurface g hg) :=
      ⋃ (j : Fin n) (_ : j.val < m), geodesicSet hg (α j)
    have hK_closed : IsClosed K :=
      isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_geodesicSet hg _
    have hK_geod : ∀ x ∈ K, ∃ (γ' : PSL(2, ℝ)) (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg)
        (hne' : γ' ≠ 1), x ∈ closedGeodesicSet hg γ' hγ' hne' ∧
          closedGeodesicSet hg γ' hγ' hne' ⊆ K := by
      intro x hxK
      obtain ⟨j, hj, hxG⟩ := Set.mem_iUnion₂.mp hxK
      exact ⟨(geodesicRep hg (α j)).γ, (geodesicRep hg (α j)).mem, (geodesicRep hg (α j)).ne_one,
        hxG, Set.subset_iUnion₂_of_subset j hj (Subset.refl _)⟩
    have hK_disj_C' : Disjoint K C' := by
      rw [Set.disjoint_iUnion₂_left]
      intro j hj
      rw [← hΦ₁ j hj]
      have hne : j ≠ i₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hj
      exact Set.disjoint_left.mpr fun _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩ ↦
        Set.disjoint_left.mp (hC_disj hne) hx
          (Φ₁.finalHomeomorph.injective (hyz.trans hxz.symm) ▸ hy)
    have hK_disj_G : Disjoint K (geodesicSet hg (EssentialCurveClass.mk C' hC'_ess)) := by
      rw [hC'_mk, Set.disjoint_iUnion₂_left]
      intro j hj
      exact hα_disj fun heq ↦ by subst heq; exact Nat.lt_irrefl m hj
    obtain ⟨Φ₂, hΦ₂_fix, hΦ₂_img⟩ :=
      exists_ambientIsotopy_straighten_curve_fixing hg hC'_ess hK_closed hK_geod
        hK_disj_C' hK_disj_G
    refine ⟨Φ₁.trans Φ₂, fun i hi ↦ ?_⟩
    rw [AmbientIsotopy.finalHomeomorph_trans]
    change (Φ₂.finalHomeomorph ∘ Φ₁.finalHomeomorph) '' C i = geodesicSet hg (α i)
    rw [Set.image_comp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [hΦ₁ i hlt]
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyK : y ∈ K := Set.mem_iUnion₂.mpr ⟨i, hlt, hy⟩
        have hfix : Φ₂.finalHomeomorph y = y := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact hΦ₂_fix 1 y hyK
        rwa [hfix]
      · intro hx
        have hxK : x ∈ K := Set.mem_iUnion₂.mpr ⟨i, hlt, hx⟩
        refine ⟨x, hx, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact hΦ₂_fix 1 x hxK
    · have hi₀ : i = i₀ := Fin.ext heq
      subst hi₀
      exact hΦ₂_img.trans (by rw [hC'_mk])

/-- **Simultaneous setwise geodesic fixing**: if a self-homeomorphism `f` of
`HyperbolicSurface g hg` (`2 ≤ g`) preserves the isotopy classes of a finite pairwise disjoint
family of canonical geodesics `geodesicSet hg (α i)`, then there exists an ambient isotopy `Φ`
such that `f.trans Φ.finalHomeomorph` maps each `geodesicSet hg (α i)` setwise onto itself. -/
theorem exists_ambientIsotopy_fix_geodesic_setwise_family {g : ℕ} (hg : 2 ≤ g) (n : ℕ)
    (α : Fin n → EssentialCurveClass (HyperbolicSurface g hg))
    (hα_disj : Pairwise fun i j ↦ Disjoint (geodesicSet hg (α i)) (geodesicSet hg (α j)))
    (f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg)
    (hfix : ∀ i : Fin n, Homeomorph.MappingClassGroup.mk f • α i = α i) :
    ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
      ∀ i : Fin n,
        (f.trans Φ.finalHomeomorph) '' geodesicSet hg (α i) = geodesicSet hg (α i) := by
  let C : Fin n → Set (HyperbolicSurface g hg) := fun i ↦ f '' geodesicSet hg (α i)
  have hC_ess : ∀ i, IsEssentialSimpleClosedCurve (C i) :=
    fun i ↦ (geodesicSet_isEssential hg (α i)).image f
  have hC_mk : ∀ i, EssentialCurveClass.mk (C i) (hC_ess i) = α i := fun i ↦ by
    have hsmul : Homeomorph.MappingClassGroup.mk f • α i =
        EssentialCurveClass.mk (C i) (hC_ess i) := by
      conv_lhs => rw [← mk_geodesicSet hg (α i)]
      exact EssentialCurveClass.smul_mk f (geodesicSet hg (α i)) (geodesicSet_isEssential hg (α i))
    exact hsmul.symm.trans (hfix i)
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩ ↦
      Set.disjoint_left.mp (hα_disj hij) hx (f.injective (hyz.trans hxz.symm) ▸ hy)
  have hC_inj : Function.Injective (fun i ↦ EssentialCurveClass.mk (C i) (hC_ess i)) := by
    intro i j hij
    dsimp only at hij
    rw [hC_mk i, hC_mk j] at hij
    by_contra hne
    have hdj : Disjoint (geodesicSet hg (α i)) (geodesicSet hg (α j)) := hα_disj hne
    rw [hij] at hdj
    exact Set.not_nonempty_empty ((disjoint_self.mp hdj) ▸
      (geodesicSet_isEssential hg (α j)).1.nonempty)
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_straighten_disjoint_curves hg n C hC_ess hC_disj hC_inj
  refine ⟨Φ, fun i ↦ ?_⟩
  change (Φ.finalHomeomorph ∘ f) '' geodesicSet hg (α i) = geodesicSet hg (α i)
  rw [Set.image_comp]
  exact (hΦ i).trans (by rw [hC_mk i])

end SimultaneousStraightening

/-! ### Section 4: Simultaneous Pointwise Geodesic Fixing -/

section SimultaneousPointwiseFixing

private def collarMulI (s t : I) : I :=
  ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.2.1 t.2.1,
    (mul_le_mul_of_nonneg_right s.2.2 t.2.1).trans (by simpa using t.2.2)⟩

private def collarTaperBump {δ : ℝ} (r : ℝ) : I :=
  ⟨max 0 (min 1 (1 - 2 * |r| / δ)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private lemma collarTaperBump_zero {δ : ℝ} :
    collarTaperBump (δ := δ) 0 = 1 :=
  Subtype.ext (by simp [collarTaperBump])

private lemma collarTaperBump_eq_zero_of_abs_ge {δ r : ℝ} (hδ : 0 < δ) (hr : δ / 2 ≤ |r|) :
    collarTaperBump (δ := δ) r = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (1 - 2 * |r| / δ)) = 0
  have h1 : 1 ≤ 2 * |r| / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : min 1 (1 - 2 * |r| / δ) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact max_eq_left h2

private def taperedCircleCollarIsotopy {δ : ℝ} (Φ_C : AmbientIsotopy Circle) :
    AmbientIsotopy (Circle × ℝ) := by
  have hmul_cont : Continuous (fun p : I × I ↦ collarMulI p.1 p.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _
  have hbump_cont : Continuous (collarTaperBump (δ := δ)) :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_const.mul continuous_abs).div_const δ)))) _
  have hs_cont : Continuous
      (fun q : I × (Circle × ℝ) ↦ collarMulI q.1 (collarTaperBump (δ := δ) q.2.2)) :=
    hmul_cont.comp (continuous_fst.prodMk (hbump_cont.comp (continuous_snd.comp continuous_snd)))
  let H_tot : (I × (Circle × ℝ)) ≃ₜ (I × (Circle × ℝ)) :=
    { toFun := fun q ↦
        (q.1, (Φ_C.toContinuousMap (collarMulI q.1 (collarTaperBump (δ := δ) q.2.2), q.2.1), q.2.2))
      invFun := fun q ↦
        (q.1, ((Φ_C.totalHomeomorph.symm
          (collarMulI q.1 (collarTaperBump (δ := δ) q.2.2), q.2.1)).2, q.2.2))
      left_inv := fun ⟨t, u, r⟩ ↦ Prod.ext rfl (Prod.ext (by
        have := congrArg Prod.snd (Φ_C.totalHomeomorph.symm_apply_apply
          (collarMulI t (collarTaperBump (δ := δ) r), u))
        simpa [AmbientIsotopy.totalHomeomorph_apply] using this) rfl)
      right_inv := fun ⟨t, u, r⟩ ↦ Prod.ext rfl (Prod.ext (by
        set s := collarMulI t (collarTaperBump (δ := δ) r)
        have hs := Φ_C.totalHomeomorph_symm_fst (s, u)
        have hv := congrArg Prod.snd (Φ_C.totalHomeomorph.apply_symm_apply (s, u))
        rw [AmbientIsotopy.totalHomeomorph_apply] at hv; dsimp only at hv
        rw [← Prod.mk.eta (p := Φ_C.totalHomeomorph.symm (s, u)), hs] at hv
        exact hv) rfl)
      continuous_toFun := continuous_fst.prodMk
        ((Φ_C.toContinuousMap.continuous.comp
          (hs_cont.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        ((continuous_snd.comp (Φ_C.totalHomeomorph.symm.continuous.comp
          (hs_cont.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd)) }
  exact
    { toContinuousMap :=
        ⟨fun q ↦ (Φ_C.toContinuousMap
            (collarMulI q.1 (collarTaperBump (δ := δ) q.2.2), q.2.1), q.2.2),
          (Φ_C.toContinuousMap.continuous.comp
            (hs_cont.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)⟩
      isHomeomorph_total' := H_tot.isHomeomorph
      map_zero_left' := fun ⟨u, r⟩ ↦ Prod.ext (by
        have h0 : collarMulI 0 (collarTaperBump (δ := δ) r) = 0 :=
          Subtype.ext (by simp [collarMulI])
        dsimp only; rw [h0]; exact Φ_C.map_zero_left u) rfl }

private lemma exists_ambientIsotopy_fix_geodesic_pointwise_single {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg))
    {K : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K)
    (hdisj : Disjoint (geodesicSet hg α) K)
    (f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg)
    (himg : f '' geodesicSet hg α = geodesicSet hg α)
    (horient : ∀ e : Circle ≃ₜ geodesicSet hg α,
      Homeomorph.circleOrientationHom
        ((e.trans ((f.image (geodesicSet hg α)).trans (Homeomorph.setCongr himg))).trans e.symm) =
        1) :
    ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
      (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K → Φ.toContinuousMap (t, x) = x) ∧
      (∀ x ∈ geodesicSet hg α, Φ.finalHomeomorph (f x) = x) := by
  set r := geodesicRep hg α
  set eA := annularCoverHomeo hg r.γ r.mem r.ne_one
  set pA := annularCoverProj hg r.γ r.mem r.ne_one
  obtain ⟨δ, hδ, hφ_oe, hφ_disj, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α hK_closed hdisj
  let p : Circle × ℝ → HyperbolicSurface g hg := fun q ↦ pA (eA.symm q)
  let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg := fun q ↦ pA (eA.symm (q.1, q.2.1))
  let z0 : Set.Ioo (-δ) δ := ⟨(0 : ℝ), by linarith, by linarith⟩
  have hcore_mem : ∀ u : Circle, φ (u, z0) ∈ geodesicSet hg α := fun u ↦
    hφ_core ▸ ⟨(u, z0), ⟨trivial, rfl⟩, rfl⟩
  let coreMap : Circle → geodesicSet hg α := fun u ↦ ⟨φ (u, z0), hcore_mem u⟩
  have hcore_cont : Continuous coreMap :=
    Continuous.subtype_mk (hφ_oe.continuous.comp (continuous_id.prodMk continuous_const)) _
  have hcore_inj : Function.Injective coreMap := fun u₁ u₂ hu ↦
    congrArg Prod.fst (hφ_oe.injective (congrArg Subtype.val hu))
  have hcore_surj : Function.Surjective coreMap := fun ⟨x, hx⟩ ↦ by
    obtain ⟨⟨u, s⟩, ⟨_, hs⟩, hux⟩ := hφ_core.symm ▸ hx
    rw [Set.mem_singleton_iff] at hs; subst hs
    exact ⟨u, Subtype.ext hux⟩
  let e : Circle ≃ₜ geodesicSet hg α :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective coreMap ⟨hcore_inj, hcore_surj⟩)
      hcore_cont
  have he_coe : ∀ u : Circle, (e u : HyperbolicSurface g hg) = p (u, 0) := fun u ↦ rfl
  let τ : Circle ≃ₜ Circle :=
    (e.trans ((f.image (geodesicSet hg α)).trans (Homeomorph.setCongr himg))).trans e.symm
  have hτ_orient : Homeomorph.circleOrientationHom τ = 1 := horient e
  have hτ_symm_orient : Homeomorph.circleOrientationHom τ.symm = 1 := by
    rw [show τ.symm = τ⁻¹ from rfl, map_inv, hτ_orient, inv_one]
  obtain ⟨Φ_C, hΦC⟩ :=
    Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one τ.symm hτ_symm_orient
  let Φ_cyl : AmbientIsotopy (Circle × ℝ) := taperedCircleCollarIsotopy (δ := δ) Φ_C
  let U_cyl : Set (Circle × ℝ) := Set.univ ×ˢ Set.Ioo (-δ) δ
  have hU_open : IsOpen U_cyl := isOpen_univ.prod isOpen_Ioo
  let eU : U_cyl ≃ₜ Circle × Set.Ioo (-δ) δ :=
    { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2.2⟩)
      invFun := fun q ↦ ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
      continuous_invFun := Continuous.subtype_mk
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _ }
  have hp_oe : Topology.IsOpenEmbedding (U_cyl.domRestrict p) := by
    have hcomp : U_cyl.domRestrict p = φ ∘ eU := rfl
    rw [hcomp]; exact hφ_oe.comp eU.isOpenEmbedding
  let K_cyl : Set (Circle × ℝ) := Set.univ ×ˢ Set.Icc (-(δ / 2)) (δ / 2)
  have hK_comp : IsCompact K_cyl := isCompact_univ.prod isCompact_Icc
  have hK_sub : K_cyl ⊆ U_cyl := fun ⟨_, r'⟩ ⟨_, hr'⟩ ↦
    ⟨trivial, by linarith [hr'.1], by linarith [hr'.2]⟩
  have hsupp : ∀ (t : I) (q : Circle × ℝ), q ∉ K_cyl → Φ_cyl.toContinuousMap (t, q) = q := by
    rintro t ⟨u, r'⟩ hq
    have hr_abs : δ / 2 ≤ |r'| := by
      by_contra hlt; push Not at hlt
      exact hq ⟨trivial, (abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    have hb0 : collarTaperBump (δ := δ) r' = 0 := collarTaperBump_eq_zero_of_abs_ge hδ hr_abs
    have hm0 : collarMulI t (collarTaperBump (δ := δ) r') = 0 :=
      Subtype.ext (by simp [collarMulI, hb0])
    change (Φ_C.toContinuousMap (collarMulI t (collarTaperBump (δ := δ) r'), u), r') = (u, r')
    rw [hm0, Φ_C.map_zero_left]
  let Φ : AmbientIsotopy (HyperbolicSurface g hg) :=
    pushAmbientIsotopyOn hU_open hp_oe hK_comp hK_sub Φ_cyl hsupp
  refine ⟨Φ, fun t x hxK ↦ ?_, fun x hxG ↦ ?_⟩
  · refine pushAmbientIsotopyOn_apply_of_notMem hU_open hp_oe hK_comp hK_sub Φ_cyl hsupp t ?_
    rintro ⟨q, hqK, rfl⟩
    have hqU := hK_sub hqK
    exact Set.disjoint_left.mp hφ_disj ⟨(q.1, ⟨q.2, hqU.2⟩), rfl⟩ hxK
  · let u : Circle := e.symm ⟨x, hxG⟩
    have heu : (e u : HyperbolicSurface g hg) = x := congrArg Subtype.val (e.apply_symm_apply _)
    have hfx : f x = p (τ u, 0) := by
      rw [← he_coe (τ u)]
      have h1 : e (τ u) = (Homeomorph.setCongr himg) ((f.image (geodesicSet hg α)) (e u)) := by
        dsimp only [τ]; rw [Homeomorph.trans_apply, e.apply_symm_apply, Homeomorph.trans_apply,
          Homeomorph.trans_apply]
      have h2 : (e (τ u) : HyperbolicSurface g hg) = f (e u : HyperbolicSurface g hg) :=
        congrArg Subtype.val h1
      rw [heu] at h2; exact h2.symm
    have hmemU : (τ u, (0 : ℝ)) ∈ U_cyl := ⟨trivial, by linarith, by linarith⟩
    rw [hfx, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    rw [pushAmbientIsotopyOn_apply_of_mem hU_open hp_oe hK_comp hK_sub Φ_cyl hsupp 1 hmemU]
    change p (Φ_C.toContinuousMap (collarMulI 1 (collarTaperBump (δ := δ) 0), τ u), 0) = x
    have hm1 : collarMulI 1 (collarTaperBump (δ := δ) 0) = 1 :=
      Subtype.ext (by simp [collarMulI, collarTaperBump_zero])
    rw [hm1, ← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦC,
      τ.symm_apply_apply, ← he_coe u, heu]

/-- **Simultaneous pointwise geodesic fixing**: if a self-homeomorphism `f` of
`HyperbolicSurface g hg` (`2 ≤ g`) maps each canonical geodesic `geodesicSet hg (α i)` of a finite
pairwise disjoint family setwise onto itself while preserving the orientation of every circle
parametrization `e : Circle ≃ₜ geodesicSet hg (α i)`, then there exists an ambient isotopy `Φ`
such that `Φ.finalHomeomorph (f x) = x` for every `i : Fin n` and every
`x ∈ geodesicSet hg (α i)`. -/
theorem exists_ambientIsotopy_fix_geodesic_pointwise_of_setwise_and_orient {g : ℕ} (hg : 2 ≤ g)
    (n : ℕ) (α : Fin n → EssentialCurveClass (HyperbolicSurface g hg))
    (hα_disj : Pairwise fun i j ↦ Disjoint (geodesicSet hg (α i)) (geodesicSet hg (α j)))
    (f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg)
    (himg : ∀ i : Fin n, f '' geodesicSet hg (α i) = geodesicSet hg (α i))
    (horient : ∀ (i : Fin n) (e : Circle ≃ₜ geodesicSet hg (α i)),
      Homeomorph.circleOrientationHom
        ((e.trans ((f.image (geodesicSet hg (α i))).trans (Homeomorph.setCongr (himg i)))).trans
          e.symm) = 1) :
    ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
      ∀ i : Fin n, ∀ x ∈ geodesicSet hg (α i), Φ.finalHomeomorph (f x) = x := by
  suffices hstep : ∀ m : ℕ, m ≤ n →
      ∃ Φ : AmbientIsotopy (HyperbolicSurface g hg),
        (∀ i : Fin n, i.val < m → ∀ x ∈ geodesicSet hg (α i), Φ.finalHomeomorph (f x) = x) ∧
        (∀ i : Fin n, m ≤ i.val → ∀ x ∈ geodesicSet hg (α i), Φ.finalHomeomorph x = x) by
    obtain ⟨Φ, hΦ, _⟩ := hstep n le_rfl
    exact ⟨Φ, fun i ↦ hΦ i i.isLt⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨AmbientIsotopy.refl _, fun i hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ _ _ _ ↦ by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨Φ₁, hΦ₁_lt, hΦ₁_ge⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin n := ⟨m, hm⟩
    let K : Set (HyperbolicSurface g hg) :=
      ⋃ (j : Fin n) (_ : j ≠ i₀), geodesicSet hg (α j)
    have hK_closed : IsClosed K :=
      isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_geodesicSet hg _
    have hdisj_i₀ : Disjoint (geodesicSet hg (α i₀)) K := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hα_disj hj.symm
    obtain ⟨Φ_step, hstep_fixK, hstep_fix_i₀⟩ :=
      exists_ambientIsotopy_fix_geodesic_pointwise_single hg (α i₀) hK_closed hdisj_i₀ f
        (himg i₀) (horient i₀)
    have hstep_fix_other : ∀ j : Fin n, j ≠ i₀ → ∀ x ∈ geodesicSet hg (α j),
        Φ_step.finalHomeomorph x = x := fun j hj x hx ↦ by
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact hstep_fixK 1 x (Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩)
    refine ⟨Φ₁.trans Φ_step, fun i hi x hx ↦ ?_, fun i hi x hx ↦ ?_⟩
    · rw [AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hlt
        rw [hΦ₁_lt i hlt x hx, hstep_fix_other i hne x hx]
      · have hi₀ : i = i₀ := Fin.ext heq
        subst hi₀
        have hfx_mem : f x ∈ geodesicSet hg (α i₀) := himg i₀ ▸ ⟨x, hx, rfl⟩
        rw [hΦ₁_ge i₀ le_rfl (f x) hfx_mem, hstep_fix_i₀ x hx]
    · rw [AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply]
      have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.not_succ_le_self m hi
      rw [hΦ₁_ge i (Nat.le_of_succ_le hi) x hx, hstep_fix_other i hne x hx]

end SimultaneousPointwiseFixing

end TopologicalSpace
