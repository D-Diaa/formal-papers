module

public import PaperLib.Topology.SurfaceMappingClass.DnbInnermostBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Hyperbolic Cuff Bigon-Elimination Engine

This module proves the hyperbolic bigon-elimination theorem for transverse periodic curves on
closed hyperbolic surfaces `Γ \ ℍ`:

- `TauCeti.UpperHalfPlane.exists_equivariant_isotopy_disjoint_geodesicLine_of_transverse`:
  given a discrete cocompact torsion-free `Γ ≤ PSL(2, ℝ)`, a uniformly separated hyperbolic axis
  `L₀ = Set.range (geodesicLine h₀)` with primitive translation `g₀ ∈ Γ`, a closed `Γ`-invariant
  union `M` of complete geodesics disjoint from `L₀`, and a `Γ`-equivariant `f : ℍ ≃ₜ ℍ` fixing
  `M` pointwise such that `f '' L₀` satisfies `IsTransversePeriodicCurve Γ g₀ h₀ (f '' L₀)`,
  constructs a `Γ`-equivariant ambient isotopy `Φ` fixing `M` pointwise such that
  `(Φ.finalHomeomorph ∘ f) '' L₀` is disjoint from every `γ • L₀`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Safe Open Neighborhood and Monotonicity Helpers -/

section SafeNeighborhood

private lemma exists_pos_dist_compact_closed {X : Type*} [MetricSpace X]
    {K S : Set X} (hK : IsCompact K) (hS : IsClosed S) (hdisj : Disjoint K S) :
    ∃ r > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ S, r ≤ dist x y := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, zero_lt_one, fun _ _ _ hy ↦ hy.elim⟩
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt S).continuousOn
  have hpos : 0 < Metric.infDist x₀ S :=
    (hS.notMem_iff_infDist_pos hSne).mp (Set.disjoint_left.mp hdisj hx₀K)
  exact ⟨Metric.infDist x₀ S, hpos, fun x hxK y hyS ↦
    (hx₀min hxK).trans (Metric.infDist_le_dist_of_mem hyS)⟩

private lemma strictMonoOn_Icc_of_injOn {φ : ℝ → ℝ} {u v : ℝ}
    (hcont : ContinuousOn φ (Icc u v)) (hinj : Set.InjOn φ (Icc u v))
    {p q : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) (hpq : p < q) (hφpq : φ p < φ q) :
    StrictMonoOn φ (Icc u v) := by
  intro x hx y hy hxy
  by_contra hge; push Not at hge
  set ψ : ℝ → ℝ := fun s ↦ φ ((1 - s) * q + s * y) - φ ((1 - s) * p + s * x)
  have hcont_ψ : ContinuousOn ψ (Icc 0 1) := by
    refine (hcont.comp (by fun_prop) fun s hs ↦ ⟨?_, ?_⟩).sub
      (hcont.comp (by fun_prop) fun s hs ↦ ⟨?_, ?_⟩)
    · nlinarith [hs.1, hs.2, hq.1, hy.1]
    · nlinarith [hs.1, hs.2, hq.2, hy.2]
    · nlinarith [hs.1, hs.2, hp.1, hx.1]
    · nlinarith [hs.1, hs.2, hp.2, hx.2]
  have hψ0 : 0 < ψ 0 := by simp [ψ]; linarith
  have hψ1 : ψ 1 ≤ 0 := by simp [ψ]; linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont_ψ ⟨hψ1, hψ0.le⟩
  have heq : (1 - s) * p + s * x = (1 - s) * q + s * y := hinj
    ⟨by nlinarith [hs.1, hs.2, hp.1, hx.1], by nlinarith [hs.1, hs.2, hp.2, hx.2]⟩
    ⟨by nlinarith [hs.1, hs.2, hq.1, hy.1], by nlinarith [hs.1, hs.2, hq.2, hy.2]⟩
    (sub_eq_zero.mp hs0).symm
  have hlt : (1 - s) * p + s * x < (1 - s) * q + s * y := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa using hpq
    · nlinarith [hs.2, hpq, hxy]
  linarith

private lemma strictAntiOn_Icc_of_injOn {φ : ℝ → ℝ} {u v : ℝ}
    (hcont : ContinuousOn φ (Icc u v)) (hinj : Set.InjOn φ (Icc u v))
    {p q : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) (hpq : p < q) (hφpq : φ q < φ p) :
    StrictAntiOn φ (Icc u v) := by
  have hm := strictMonoOn_Icc_of_injOn (φ := fun t ↦ -φ t) hcont.neg
    (fun x hx y hy h ↦ hinj hx hy (neg_inj.mp h)) hp hq hpq (neg_lt_neg hφpq)
  exact fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hm hx hy hxy)

private lemma exists_safe_open_nbhd_innermost_bigon {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {M : Set ℍ} (hM_closed : IsClosed M)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    {γ₀ : Γ} {a b δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hD_ball : bigonDisk h₀ τ₀ f (1 : Γ) a b ⊆ ball (0 : ℂ) 1)
    (hJ : TauCeti.IsJordanCurve (bigonBoundary h₀ τ₀ f (1 : Γ) a b))
    (hH_cpt : IsCompact (bigonDiskH h₀ τ₀ f (1 : Γ) a b))
    (hdisj_M : Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) M)
    (hdisj_other_L : ∀ γ : Γ, γ₀⁻¹ * γ ∉ Subgroup.zpowers g₀ →
      Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) (γ • Set.range (geodesicLine h₀)))
    (hdisj_other_C : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) (γ • (f '' Set.range (geodesicLine h₀))))
    (hdisj_out_c : ∀ t : ℝ, t ∉ Icc a b →
      f (geodesicLine h₀ (t * τ₀)) ∉ bigonDiskH h₀ τ₀ f (1 : Γ) a b)
    (hdisj_trans : ∀ γ : Γ, γ ≠ 1 →
      Disjoint (γ • bigonDiskH h₀ τ₀ f (1 : Γ) a b) (bigonDiskH h₀ τ₀ f (1 : Γ) a b)) :
    ∃ W : Set ℍ, IsOpen W ∧ bigonDiskH h₀ τ₀ f (1 : Γ) a b ⊆ W ∧
      Disjoint W M ∧
      (∀ γ : Γ, γ₀⁻¹ * γ ∉ Subgroup.zpowers g₀ →
        Disjoint W (γ • Set.range (geodesicLine h₀))) ∧
      (∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
        Disjoint W (γ • (f '' Set.range (geodesicLine h₀)))) ∧
      (∀ t : ℝ, t ∉ Ioo (a - δ₁) (b + δ₁) → f (geodesicLine h₀ (t * τ₀)) ∉ W) ∧
      (∀ γ : Γ, γ ≠ 1 → Disjoint (γ • W) W) := by
  classical
  set D := bigonDisk h₀ τ₀ f (1 : Γ) a b
  set DH := bigonDiskH h₀ τ₀ f (1 : Γ) a b
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  have hD_cpt : IsCompact D := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hJ.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
  obtain ⟨r_b, hr_b, hr_b_sub⟩ := hD_cpt.exists_thickening_subset_open isOpen_ball hD_ball
  set K_ℂ : Set ℂ := Metric.cthickening (r_b / 2) D
  have hK_ℂ_sub : K_ℂ ⊆ ball (0 : ℂ) 1 :=
    (Metric.cthickening_subset_thickening' hr_b (half_lt_self hr_b) D).trans hr_b_sub
  have hK_ℂ_cpt : IsCompact K_ℂ := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨Metric.isClosed_cthickening, isBounded_ball.subset hK_ℂ_sub⟩
  set K₀ : Set ℍ := {z : ℍ | kleinVal z ∈ K_ℂ}
  have hK₀_cpt : IsCompact K₀ := by
    have hsub : IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' K_ℂ) :=
      (isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
        (by rwa [Subtype.range_coe])).mpr hK_ℂ_cpt
    exact kleinHomeomorph.isCompact_preimage.mpr hsub
  have hDH_intK₀ : DH ⊆ interior K₀ := by
    have hkv_cont : Continuous kleinVal := continuous_subtype_val.comp kleinHomeomorph.continuous
    have hopen : IsOpen (kleinVal ⁻¹' Metric.thickening (r_b / 2) D) :=
      Metric.isOpen_thickening.preimage hkv_cont
    have hsub : kleinVal ⁻¹' Metric.thickening (r_b / 2) D ⊆ K₀ := fun z hz ↦
      Metric.thickening_subset_cthickening _ _ hz
    exact fun z hz ↦ interior_maximal hsub hopen
      (Metric.self_subset_thickening (half_pos hr_b) _ hz)
  have hF_self_fin : {γ : Γ | γ ≠ 1 ∧ (γ • K₀ ∩ K₀).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK₀_cpt hK₀_cpt).subset
      fun γ hγ ↦ by rw [mem_ofPred_eq, Set.image_smul]; exact hγ.2
  have hself_r : ∃ r_self > (0 : ℝ), ∀ γ : Γ, γ ≠ 1 → (γ • K₀ ∩ K₀).Nonempty →
      ∀ x ∈ DH, ∀ y ∈ γ • DH, 3 * r_self ≤ dist x y := by
    set S := hF_self_fin.toFinset
    by_cases hS : S.Nonempty
    · have hex : ∀ γ : {γ : Γ // γ ∈ S}, ∃ r > (0 : ℝ),
          ∀ x ∈ DH, ∀ y ∈ γ.1 • DH, r ≤ dist x y := fun γ ↦
        exists_pos_dist_compact_closed hH_cpt (hH_cpt.image (continuous_const_smul γ.1)).isClosed
          (hdisj_trans γ.1 (hF_self_fin.mem_toFinset.mp γ.2).1).symm
      choose r_fun hr_pos hr_le using hex
      have hS_att : S.attach.Nonempty := hS.attach
      set r_min := S.attach.inf' hS_att r_fun
      have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hS_att).mpr fun γ _ ↦ hr_pos γ
      refine ⟨r_min / 3, by linarith, fun γ hγ1 hne x hx y hy ↦ ?_⟩
      have hmem : γ ∈ S := hF_self_fin.mem_toFinset.mpr ⟨hγ1, hne⟩
      have hle : r_min ≤ r_fun ⟨γ, hmem⟩ := Finset.inf'_le r_fun (Finset.mem_attach S ⟨γ, hmem⟩)
      have hdist : r_fun ⟨γ, hmem⟩ ≤ dist x y := hr_le ⟨γ, hmem⟩ x hx y hy
      linarith
    · refine ⟨1, zero_lt_one, fun γ hγ1 hne ↦ ?_⟩
      exact (hS ⟨γ, hF_self_fin.mem_toFinset.mpr ⟨hγ1, hne⟩⟩).elim
  obtain ⟨r_self, hr_self, hr_self_le⟩ := hself_r
  set P_L : Set ℍ := geodesicLine h₀ '' Icc 0 τ₀
  have hPL_cpt : IsCompact P_L := isCompact_Icc.image (isometry_geodesicLine h₀).continuous
  set P_C : Set ℍ := c '' Icc 0 1
  have hPC_cpt : IsCompact P_C := isCompact_Icc.image hc_cont
  have hFL_fin : {δ : Γ | (δ • P_L ∩ K₀).Nonempty ∧ γ₀⁻¹ * δ ∉ Subgroup.zpowers g₀}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hPL_cpt hK₀_cpt).subset
      fun δ hδ ↦ by rw [mem_ofPred_eq, Set.image_smul]; exact hδ.1
  have hFC_fin : {δ : Γ | (δ • P_C ∩ K₀).Nonempty ∧ δ ∉ Subgroup.zpowers g₀}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hPC_cpt hK₀_cpt).subset
      fun δ hδ ↦ by rw [mem_ofPred_eq, Set.image_smul]; exact hδ.1
  set B_L : Set ℍ := ⋃ δ ∈ {δ : Γ | (δ • P_L ∩ K₀).Nonempty ∧ γ₀⁻¹ * δ ∉ Subgroup.zpowers g₀},
    δ • P_L
  set B_C : Set ℍ := ⋃ δ ∈ {δ : Γ | (δ • P_C ∩ K₀).Nonempty ∧ δ ∉ Subgroup.zpowers g₀},
    δ • P_C
  have hBL_cl : IsClosed B_L :=
    hFL_fin.isClosed_biUnion fun δ _ ↦ (hPL_cpt.image (continuous_const_smul δ)).isClosed
  have hBC_cl : IsClosed B_C :=
    hFC_fin.isClosed_biUnion fun δ _ ↦ (hPC_cpt.image (continuous_const_smul δ)).isClosed
  set B_out : Set ℍ := c '' (Ioo (a - δ₁) (b + δ₁))ᶜ
  have hBout_cl : IsClosed B_out := by
    have hc_emb : IsClosedEmbedding c :=
      f.isClosedEmbedding.comp ((isometry_geodesicLine h₀).isClosedEmbedding.comp
        (Homeomorph.mulRight₀ τ₀ hτ₀.ne').isClosedEmbedding)
    exact hc_emb.isClosedMap _ isOpen_Ioo.isClosed_compl
  set W : Set ℍ := interior K₀ ∩ Metric.thickening r_self DH ∩ Mᶜ ∩ B_Lᶜ ∩ B_Cᶜ ∩ B_outᶜ
  refine ⟨W, (((((isOpen_interior.inter Metric.isOpen_thickening).inter
      hM_closed.isOpen_compl).inter hBL_cl.isOpen_compl).inter hBC_cl.isOpen_compl).inter
      hBout_cl.isOpen_compl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨⟨⟨⟨⟨hDH_intK₀ hz, Metric.self_subset_thickening hr_self _ hz⟩,
      Set.disjoint_left.mp hdisj_M hz⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [B_L, mem_compl_iff, mem_iUnion]; rintro ⟨δ, ⟨-, hδ⟩, x, ⟨_, -, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hdisj_other_L δ hδ) hz ⟨_, ⟨_, rfl⟩, rfl⟩
    · simp only [B_C, mem_compl_iff, mem_iUnion]; rintro ⟨δ, ⟨-, hδ⟩, x, ⟨t, -, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hdisj_other_C δ hδ) hz ⟨c t, ⟨_, ⟨_, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact hdisj_out_c t (fun hIcc ↦ ht ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩) hz
  · exact Set.disjoint_left.mpr fun _ hz hzM ↦ hz.1.1.1.2 hzM
  · intro γ hγ; rw [Set.disjoint_left]; rintro z hz ⟨_, ⟨s, rfl⟩, rfl⟩
    set k : ℤ := ⌊s / τ₀⌋
    set r : ℝ := s - k * τ₀
    have hr : r ∈ Icc 0 τ₀ := ⟨sub_nonneg.mpr ((le_div_iff₀ hτ₀).mp (Int.floor_le (s / τ₀))),
      by have := (div_lt_iff₀ hτ₀).mp (Int.lt_floor_add_one (s / τ₀)); linarith⟩
    have hsm : γ • geodesicLine h₀ s = (γ * g₀ ^ k) • geodesicLine h₀ r := by
      rw [mul_smul, zpow_smul_geodesicLine hg₀ k r, sub_add_cancel]
    have hnot : γ₀⁻¹ * (γ * g₀ ^ k) ∉ Subgroup.zpowers g₀ := fun hmem ↦ hγ <| by
      have h1 := Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers g₀ k))
      simpa [mul_assoc] using h1
    have hmem_PL : (γ * g₀ ^ k) • geodesicLine h₀ r ∈ (γ * g₀ ^ k) • P_L :=
      ⟨geodesicLine h₀ r, ⟨r, hr, rfl⟩, rfl⟩
    have hmem_PL' : γ • geodesicLine h₀ s ∈ (γ * g₀ ^ k) • P_L := by rw [hsm]; exact hmem_PL
    exact hz.1.1.2 (mem_iUnion₂.mpr ⟨γ * g₀ ^ k,
      ⟨⟨γ • geodesicLine h₀ s, hmem_PL', interior_subset hz.1.1.1.1.1⟩, hnot⟩, hmem_PL'⟩)
  · intro γ hγ; rw [Set.disjoint_left]; rintro z hz ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
    set t := s / τ₀; set k : ℤ := ⌊t⌋; set r : ℝ := t - k
    have hr : r ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le t),
      le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t))⟩
    have hsm : γ • f (geodesicLine h₀ s) = (γ * g₀ ^ k) • c r := by
      have hs : s = (r + k) * τ₀ := by dsimp only [r, t]; field_simp [hτ₀.ne']; ring
      rw [hs, add_mul, ← zpow_smul_geodesicLine hg₀ k (r * τ₀), hf_eq, mul_smul]
    have hnot : γ * g₀ ^ k ∉ Subgroup.zpowers g₀ := fun hmem ↦ hγ <| by
      have h1 := Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers g₀ k))
      simpa [mul_assoc] using h1
    have hmem_PC : (γ * g₀ ^ k) • c r ∈ (γ * g₀ ^ k) • P_C := ⟨c r, ⟨r, hr, rfl⟩, rfl⟩
    have hmem_PC' : γ • f (geodesicLine h₀ s) ∈ (γ * g₀ ^ k) • P_C := by rw [hsm]; exact hmem_PC
    exact hz.1.2 (mem_iUnion₂.mpr ⟨γ * g₀ ^ k,
      ⟨⟨γ • f (geodesicLine h₀ s), hmem_PC', interior_subset hz.1.1.1.1.1⟩, hnot⟩, hmem_PC'⟩)
  · intro t ht hctW; exact hctW.2 ⟨t, ht, rfl⟩
  · intro γ hγ; rw [Set.disjoint_left]; rintro _ ⟨x, hxW, rfl⟩ hγxW
    have hxK : x ∈ K₀ := interior_subset hxW.1.1.1.1.1
    have hγxK : γ • x ∈ K₀ := interior_subset hγxW.1.1.1.1.1
    obtain ⟨x₀, hx₀, hdx⟩ := Metric.mem_thickening_iff.mp hxW.1.1.1.1.2
    obtain ⟨y₀, hy₀, hdy⟩ := Metric.mem_thickening_iff.mp hγxW.1.1.1.1.2
    have hge := hr_self_le γ hγ ⟨γ • x, ⟨x, hxK, rfl⟩, hγxK⟩ y₀ hy₀ (γ • x₀) ⟨x₀, hx₀, rfl⟩
    have hiso : dist (γ • x) (γ • x₀) = dist x x₀ :=
      (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq x x₀
    have htri := dist_triangle y₀ (γ • x) (γ • x₀)
    rw [dist_comm y₀ (γ • x), hiso] at htri
    linarith

end SafeNeighborhood

/-! ### 2. Single-Bigon Push via Planar Bigon-Push Theorem -/

section SingleBigonPush

private lemma mem_segment_re_eq {u v w : ℂ} (hw : w ∈ segment ℝ u v) (huv : u.re ≠ v.re) :
    w = u + ((w.re - u.re) / (v.re - u.re)) • (v - u) := by
  obtain ⟨s, -, hsEq⟩ := segment_eq_image' ℝ u v ▸ hw
  dsimp only at hsEq
  have hre : w.re = u.re + s * (v.re - u.re) := by
    rw [← hsEq]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hs : s = (w.re - u.re) / (v.re - u.re) :=
    eq_div_of_mul_eq (sub_ne_zero.mpr huv.symm) (by linarith)
  calc w = u + s • (v - u) := hsEq.symm
    _ = u + ((w.re - u.re) / (v.re - u.re)) • (v - u) := by rw [hs]

private lemma mem_segment_between_of_re {u v x y z : ℂ} {ε : ℝ} (hε : 0 < ε) (huv : u.re ≠ v.re)
    (hx : x ∈ segment ℝ u v) (hy : y ∈ segment ℝ u v) (hz : z ∈ segment ℝ u v)
    (hxre : x.re = -ε) (hyre : y.re = 0) (hzlo : -ε ≤ z.re) (hzhi : z.re ≤ 0) :
    z ∈ segment ℝ x y := by
  rw [segment_eq_image']
  refine ⟨(z.re + ε) / ε, ⟨div_nonneg (by linarith) hε.le,
    (div_le_one hε).mpr (by linarith)⟩, ?_⟩
  dsimp only
  have h1 := mem_segment_re_eq hx huv
  have h2 := mem_segment_re_eq hy huv
  have h3 := mem_segment_re_eq hz huv
  rw [hxre] at h1; rw [hyre] at h2
  have hne : ((v.re : ℂ) - u.re) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv.symm)
  have hεℂ : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  calc x + ((z.re + ε) / ε) • (y - x)
      = (u + ((-ε - u.re) / (v.re - u.re)) • (v - u)) +
          ((z.re + ε) / ε) • ((u + ((0 - u.re) / (v.re - u.re)) • (v - u)) -
            (u + ((-ε - u.re) / (v.re - u.re)) • (v - u))) := by rw [← h1, ← h2]
    _ = u + ((z.re - u.re) / (v.re - u.re)) • (v - u) := by
        simp only [Complex.real_smul]; push_cast; field_simp [hne, hεℂ]; ring
    _ = z := h3.symm

private lemma exists_local_stub_ball {γ_c : ℝ → ℂ} (hγc_cont : Continuous γ_c)
    {u v : ℂ} {U : Set ℂ} (hU : IsOpen U) {t_ep t_0 lo hi r_loc ε : ℝ}
    (hr_loc : 0 < r_loc) (hε : 0 < ε) (hdist : dist (γ_c t_ep) (γ_c t_0) < r_loc / 2)
    (hep_U : γ_c t_ep ∈ U) (hre_ep : (γ_c t_ep).re = -ε) (hre_0 : (γ_c t_0).re = 0)
    (hseg_ep : γ_c t_ep ∈ segment ℝ u v) (hseg_0 : γ_c t_0 ∈ segment ℝ u v)
    (hloc : ball (γ_c t_0) r_loc ∩ Set.range γ_c = ball (γ_c t_0) r_loc ∩ segment ℝ u v)
    {S_sub S_rest : Set ℝ} (hS_cpt : IsCompact S_rest) (hS_ne : S_rest.Nonempty)
    (hep_not_rest : γ_c t_ep ∉ γ_c '' S_rest)
    (hseg_in : ∀ t ∈ S_sub, t ∉ S_rest → γ_c t ∈ segment ℝ (γ_c t_ep) (γ_c t_0))
    (hU_out : ∀ t : ℝ, t ∉ Ioo lo hi → γ_c t ∉ U)
    (hre_out : ∀ t ∈ Ioo lo hi, t ∉ S_sub → (γ_c t).re < -ε) :
    ∃ r₁ > (0 : ℝ),
      ball (γ_c t_ep) r₁ ∩ (γ_c '' S_sub) =
        ball (γ_c t_ep) r₁ ∩ segment ℝ (γ_c t_ep) (γ_c t_0) := by
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU (γ_c t_ep) hep_U
  have hr_rest : 0 < Metric.infDist (γ_c t_ep) (γ_c '' S_rest) :=
    ((hS_cpt.image hγc_cont).isClosed.notMem_iff_infDist_pos (hS_ne.image γ_c)).mp hep_not_rest
  set r₁ := min (min (r_loc / 2) rU) (Metric.infDist (γ_c t_ep) (γ_c '' S_rest))
  refine ⟨r₁, lt_min (lt_min (half_pos hr_loc) hrU) hr_rest, ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨t, ht, rfl⟩⟩
    have hnot : t ∉ S_rest := fun htR ↦ by
      have h1 := Metric.infDist_le_dist_of_mem (x := γ_c t_ep)
        (show γ_c t ∈ γ_c '' S_rest from ⟨t, htR, rfl⟩)
      have h2 : dist (γ_c t) (γ_c t_ep) < Metric.infDist (γ_c t_ep) (γ_c '' S_rest) :=
        lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
      rw [dist_comm] at h2; linarith
    exact ⟨hwB, hseg_in t ht hnot⟩
  · rintro ⟨hwB, hwS⟩
    have hw_loc : w ∈ ball (γ_c t_0) r_loc := by
      rw [mem_ball] at hwB ⊢
      have h1 : r₁ ≤ r_loc / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [dist_triangle w (γ_c t_ep) (γ_c t_0)]
    have hw_uv : w ∈ segment ℝ u v := (convex_segment u v).segment_subset hseg_ep hseg_0 hwS
    obtain ⟨t, rfl⟩ := ((Set.ext_iff.mp hloc w).mpr ⟨hw_loc, hw_uv⟩).2
    have ht_U : t ∈ Ioo lo hi := by_contra fun hnot ↦
      hU_out t hnot (hrU_sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hwB))
    have hre_ge : -ε ≤ (γ_c t).re := by
      obtain ⟨s, hs, hsEq⟩ := segment_eq_image ℝ (γ_c t_ep) (γ_c t_0) ▸ hwS
      have hre_s : ((1 - s) • γ_c t_ep + s • γ_c t_0).re = (1 - s) * (-ε) + s * 0 := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hre_ep, hre_0]
      rw [← hsEq, hre_s]; nlinarith [hs.1, hs.2]
    have ht_sub : t ∈ S_sub := by_contra fun hnot ↦ by linarith [hre_out t ht_U hnot]
    exact ⟨hwB, t, ht_sub, rfl⟩

private lemma exists_bigon_push_of_endpoints {γ_c : ℝ → ℂ} (hγc_cont : Continuous γ_c)
    (hγc_inj : Injective γ_c) {U : Set ℂ} (hU : IsOpen U) {a b δ₁ ε a' b' r₁ r₂ : ℝ}
    (hε : 0 < ε) (ha'_gt : a - δ₁ < a') (ha'_lt : a' < a) (hab : a < b)
    (hb'_gt : b < b') (hb'_lt : b' < b + δ₁)
    (hre_a : (γ_c a).re = 0) (hre_b : (γ_c b).re = 0)
    (hre_a' : (γ_c a').re = -ε) (hre_b' : (γ_c b').re = -ε)
    (him_ne' : (γ_c a').im ≠ (γ_c b').im)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hloc₁ : ball (γ_c a') r₁ ∩ (γ_c '' Icc a' b') =
      ball (γ_c a') r₁ ∩ segment ℝ (γ_c a') (γ_c a))
    (hloc₂ : ball (γ_c b') r₂ ∩ (γ_c '' Icc a' b') =
      ball (γ_c b') r₂ ∩ segment ℝ (γ_c b') (γ_c b))
    (hBD_sub_U : TauCeti.filledHull (γ_c '' Icc a' b' ∪ segment ℝ (γ_c a') (γ_c b')) ⊆ U)
    (hre_open_ab' : ∀ t ∈ Ioo a' b', -ε < (γ_c t).re)
    (hre_out_Icc : ∀ t ∈ Ioo (a - δ₁) (b + δ₁), t ∉ Icc a' b' → (γ_c t).re < -ε)
    (hU_out : ∀ t : ℝ, t ∉ Ioo (a - δ₁) (b + δ₁) → γ_c t ∉ U) :
    ∃ (a' b' : ℝ) (J_big : Set ℂ) (_ : TauCeti.IsJordanCurve J_big)
      (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J_big)),
      a - δ₁ < a' ∧ a' < a ∧ b < b' ∧ b' < b + δ₁ ∧
      TauCeti.filledHull J_big ⊆ U ∧
      (∀ t ∈ Icc a' b', γ_c t ∈ TauCeti.filledHull J_big) ∧
      (∀ t : ℝ, t ∉ Icc a' b' → γ_c t ∉ TauCeti.filledHull J_big) ∧
      (∀ s : I, ∀ u : TauCeti.filledHull J_big, (u : ℂ) ∈ J_big →
        Φ_J.toContinuousMap (s, u) = u) ∧
      (∀ t ∈ Icc a' b', ∀ ht : γ_c t ∈ TauCeti.filledHull J_big,
        (Φ_J.finalHomeomorph ⟨γ_c t, ht⟩ : ℂ).re < 0) := by
  have hab'_lt : a' < b' := ha'_lt.trans (hab.trans hb'_gt)
  have hfinish {y₁ y₂ : ℝ} (hy : y₁ < y₂) (β : Path (⟨0 - ε, y₁⟩ : ℂ) ⟨0 - ε, y₂⟩)
      (hβi : Injective β) (hβ_rng : Set.range β = γ_c '' Icc a' b')
      (hβ_right : ∀ s ∈ Ioo (0 : I) 1, 0 - ε < (β s).re)
      (hseg_eq : segment ℝ (⟨0 - ε, y₁⟩ : ℂ) ⟨0 - ε, y₂⟩ = segment ℝ (γ_c a') (γ_c b'))
      {q₁ q₂ : ℂ} {r₁' r₂' : ℝ} (hr₁' : 0 < r₁') (hr₂' : 0 < r₂')
      (hq₁ : 0 - ε < q₁.re) (hq₂ : 0 - ε < q₂.re)
      (hl₁ : ball (⟨0 - ε, y₁⟩ : ℂ) r₁' ∩ Set.range β =
        ball (⟨0 - ε, y₁⟩ : ℂ) r₁' ∩ segment ℝ (⟨0 - ε, y₁⟩ : ℂ) q₁)
      (hl₂ : ball (⟨0 - ε, y₂⟩ : ℂ) r₂' ∩ Set.range β =
        ball (⟨0 - ε, y₂⟩ : ℂ) r₂' ∩ segment ℝ (⟨0 - ε, y₂⟩ : ℂ) q₂) :
      ∃ (a' b' : ℝ) (J_big : Set ℂ) (_ : TauCeti.IsJordanCurve J_big)
        (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J_big)),
        a - δ₁ < a' ∧ a' < a ∧ b < b' ∧ b' < b + δ₁ ∧
        TauCeti.filledHull J_big ⊆ U ∧
        (∀ t ∈ Icc a' b', γ_c t ∈ TauCeti.filledHull J_big) ∧
        (∀ t : ℝ, t ∉ Icc a' b' → γ_c t ∉ TauCeti.filledHull J_big) ∧
        (∀ s : I, ∀ u : TauCeti.filledHull J_big, (u : ℂ) ∈ J_big →
          Φ_J.toContinuousMap (s, u) = u) ∧
        (∀ t ∈ Icc a' b', ∀ ht : γ_c t ∈ TauCeti.filledHull J_big,
          (Φ_J.finalHomeomorph ⟨γ_c t, ht⟩ : ℂ).re < 0) := by
    obtain ⟨J_big, hJ_big, γ_rep, Φ_J, hJ_U, hJ_ge, -, -, hβ_in, -, -, hΦ_fix, hΦ_β, hγ_lt⟩ :=
      TauCeti.exists_ambientIsotopy_bigon_push (x₀ := 0) hε hy β hβi hβ_right hr₁' hr₂' hq₁ hq₂
        hl₁ hl₂ hU (by rw [hβ_rng, hseg_eq]; exact hBD_sub_U)
    refine ⟨a', b', J_big, hJ_big, Φ_J, ha'_gt, ha'_lt, hb'_gt, hb'_lt, hJ_U,
      fun t ht ↦ hβ_in (hβ_rng.symm ▸ ⟨t, ht, rfl⟩),
      fun t ht hmem ↦ ?_, hΦ_fix, fun t ht htJ ↦ ?_⟩
    · by_cases htU : t ∈ Ioo (a - δ₁) (b + δ₁)
      · linarith [hre_out_Icc t htU ht, hJ_ge _ hmem]
      · exact hU_out t htU (hJ_U hmem)
    · obtain ⟨s, hsEq⟩ : γ_c t ∈ Set.range β := hβ_rng.symm ▸ ⟨t, ht, rfl⟩
      have h1 := hΦ_β s (hsEq ▸ htJ)
      have hsub : (⟨γ_c t, htJ⟩ : TauCeti.filledHull J_big) = ⟨β s, hsEq ▸ htJ⟩ :=
        Subtype.ext hsEq.symm
      rw [hsub, h1]; exact (hγ_lt s).2
  have ha'_eq : (⟨0 - ε, (γ_c a').im⟩ : ℂ) = γ_c a' := Complex.ext (by simp [hre_a']) rfl
  have hb'_eq : (⟨0 - ε, (γ_c b').im⟩ : ℂ) = γ_c b' := Complex.ext (by simp [hre_b']) rfl
  rcases lt_or_gt_of_ne him_ne' with hy | hy
  · let β : Path (⟨0 - ε, (γ_c a').im⟩ : ℂ) ⟨0 - ε, (γ_c b').im⟩ :=
      { toFun := fun s ↦ γ_c ((1 - (s : ℝ)) * a' + (s : ℝ) * b')
        continuous_toFun := hγc_cont.comp (by fun_prop)
        source' := by
          simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]; exact ha'_eq.symm
        target' := by
          simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact hb'_eq.symm }
    have hβ_rng : Set.range β = γ_c '' Icc a' b' := by
      ext w; simp only [mem_range, mem_image, β, Path.coe_mk_mk]; constructor
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨(t - a') / (b' - a'), div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩, ?_⟩
        congr 1; field_simp [(sub_pos.mpr hab'_lt).ne']; ring
    exact hfinish (q₁ := γ_c a) (q₂ := γ_c b) hy β
      (fun s t hst ↦ Subtype.ext <| by have := hγc_inj hst; nlinarith [hab'_lt]) hβ_rng
      (fun s hs ↦ by
        dsimp only [β, Path.coe_mk_mk]; rw [zero_sub]
        have hs1 : (0 : ℝ) < s := hs.1
        have hs2 : (s : ℝ) < 1 := hs.2
        exact hre_open_ab' _ ⟨by nlinarith [hab'_lt], by nlinarith [hab'_lt]⟩)
      (by rw [ha'_eq, hb'_eq]) hr₁ hr₂ (by linarith [hre_a]) (by linarith [hre_b])
      (by rw [hβ_rng, ha'_eq]; exact hloc₁) (by rw [hβ_rng, hb'_eq]; exact hloc₂)
  · let β : Path (⟨0 - ε, (γ_c b').im⟩ : ℂ) ⟨0 - ε, (γ_c a').im⟩ :=
      { toFun := fun s ↦ γ_c ((1 - (s : ℝ)) * b' + (s : ℝ) * a')
        continuous_toFun := hγc_cont.comp (by fun_prop)
        source' := by
          simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]; exact hb'_eq.symm
        target' := by
          simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact ha'_eq.symm }
    have hβ_rng : Set.range β = γ_c '' Icc a' b' := by
      ext w; simp only [mem_range, mem_image, β, Path.coe_mk_mk]; constructor
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨(b' - t) / (b' - a'), div_nonneg (by linarith [ht.2]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.1])⟩, ?_⟩
        congr 1; field_simp [(sub_pos.mpr hab'_lt).ne']; ring
    exact hfinish (q₁ := γ_c b) (q₂ := γ_c a) hy β
      (fun s t hst ↦ Subtype.ext <| by have := hγc_inj hst; nlinarith [hab'_lt]) hβ_rng
      (fun s hs ↦ by
        dsimp only [β, Path.coe_mk_mk]; rw [zero_sub]
        have hs1 : (0 : ℝ) < s := hs.1
        have hs2 : (s : ℝ) < 1 := hs.2
        exact hre_open_ab' _ ⟨by nlinarith [hab'_lt], by nlinarith [hab'_lt]⟩)
      (by rw [hb'_eq, ha'_eq, segment_symm]) hr₂ hr₁ (by linarith [hre_b]) (by linarith [hre_a])
      (by rw [hβ_rng, hb'_eq]; exact hloc₂) (by rw [hβ_rng, ha'_eq]; exact hloc₁)

private lemma exists_bigon_push_in_vertical_coords {Γ : Subgroup PSL(2, ℝ)}
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (f : ℍ ≃ₜ ℍ) {γ₀ : Γ} {a b : ℝ} {flip : Bool}
    (hB : IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b)
    (hT_open : ∀ t ∈ Ioo a b,
      0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (t * τ₀))))).re)
    {u_a v_a u_b v_b : ℂ} {r_a r_b δ₁ : ℝ}
    (hr_a : 0 < r_a) (hr_b : 0 < r_b) (hδ₁ : 0 < δ₁) (hδ₁_ab : δ₁ < (b - a) / 2)
    (hu_a : u_a.re < 0) (hv_a : 0 < v_a.re) (hu_b : u_b.re < 0) (hv_b : 0 < v_b.re)
    (hloc_a : ball (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (a * τ₀))))) r_a ∩
        Set.range (fun t : ℝ ↦ chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
          (kleinVal (f (geodesicLine h₀ (t * τ₀))))) =
      ball (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (a * τ₀))))) r_a ∩ segment ℝ u_a v_a)
    (hloc_b : ball (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (b * τ₀))))) r_b ∩
        Set.range (fun t : ℝ ↦ chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
          (kleinVal (f (geodesicLine h₀ (t * τ₀))))) =
      ball (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (b * τ₀))))) r_b ∩ segment ℝ u_b v_b)
    (himg_a : ∀ t ∈ Icc (a - δ₁) (a + δ₁),
      chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip (kleinVal (f (geodesicLine h₀ (t * τ₀)))) ∈
        ball (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
          (kleinVal (f (geodesicLine h₀ (a * τ₀))))) r_a)
    (himg_b : ∀ t ∈ Icc (b - δ₁) (b + δ₁),
      chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip (kleinVal (f (geodesicLine h₀ (t * τ₀)))) ∈
        ball (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
          (kleinVal (f (geodesicLine h₀ (b * τ₀))))) r_b)
    {U : Set ℂ} (hU : IsOpen U)
    (hD_U : chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip '' bigonDisk h₀ τ₀ f (1 : Γ) a b ⊆ U)
    (hU_out : ∀ t : ℝ, t ∉ Ioo (a - δ₁) (b + δ₁) →
      chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip (kleinVal (f (geodesicLine h₀ (t * τ₀)))) ∉ U) :
    ∃ (a' b' : ℝ) (J_big : Set ℂ) (_ : TauCeti.IsJordanCurve J_big)
      (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J_big)),
      a - δ₁ < a' ∧ a' < a ∧ b < b' ∧ b' < b + δ₁ ∧
      TauCeti.filledHull J_big ⊆ U ∧
      (∀ t ∈ Icc a' b', chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (t * τ₀)))) ∈ TauCeti.filledHull J_big) ∧
      (∀ t : ℝ, t ∉ Icc a' b' → chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (t * τ₀)))) ∉ TauCeti.filledHull J_big) ∧
      (∀ s : I, ∀ u : TauCeti.filledHull J_big, (u : ℂ) ∈ J_big →
        Φ_J.toContinuousMap (s, u) = u) ∧
      (∀ t ∈ Icc a' b', ∀ ht : chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
          (kleinVal (f (geodesicLine h₀ (t * τ₀)))) ∈ TauCeti.filledHull J_big,
        (Φ_J.finalHomeomorph ⟨chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
          (kleinVal (f (geodesicLine h₀ (t * τ₀)))), ht⟩ : ℂ).re < 0) := by
  classical
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  set γ_c : ℝ → ℂ := fun t ↦ T (kleinVal (c t))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  have hγc_cont : Continuous γ_c :=
    T.continuous.comp (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont))
  have hγc_inj : Injective γ_c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective
      (kleinHomeomorph.injective (Subtype.ext (T.injective hst)))))
  obtain ⟨hJ, -, -⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases (isWeakBigon_def ..).mp hB with ⟨hab, haL, hbL, -⟩
  have hT_zero (z : ℍ) (hz : z ∈ γ₀ • Set.range (geodesicLine h₀)) : (T (kleinVal z)).re = 0 := by
    rw [chordToVertical_re]
    have h0 : TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (kleinVal z - chordStart k₀) = 0 := by
      simpa [chordStart_def, chordEnd_def, kleinVal_def] using
        (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
          (by rw [← smul_geodesicLine_range]; exact hz)
    rw [h0, mul_zero]
  have hre_a : (γ_c a).re = 0 := hT_zero (c a) (by simpa using haL)
  have hre_b : (γ_c b).re = 0 := hT_zero (c b) (by simpa using hbL)
  have him_ne : (γ_c a).im ≠ (γ_c b).im := fun h ↦
    hγc_inj.ne hab.ne (Complex.ext (hre_a.trans hre_b.symm) h)
  have hseg_a (t : ℝ) (ht : t ∈ Icc (a - δ₁) (a + δ₁)) : γ_c t ∈ segment ℝ u_a v_a :=
    ((Set.ext_iff.mp hloc_a (γ_c t)).mp ⟨himg_a t ht, ⟨t, rfl⟩⟩).2
  have hseg_b (t : ℝ) (ht : t ∈ Icc (b - δ₁) (b + δ₁)) : γ_c t ∈ segment ℝ u_b v_b :=
    ((Set.ext_iff.mp hloc_b (γ_c t)).mp ⟨himg_b t ht, ⟨t, rfl⟩⟩).2
  have hmono_a : StrictMonoOn (fun t ↦ (γ_c t).re) (Icc (a - δ₁) (a + δ₁)) :=
    strictMonoOn_Icc_of_injOn (p := a) (q := a + δ₁)
      (Complex.continuous_re.comp hγc_cont).continuousOn
      (fun x hx y hy hxy ↦ hγc_inj <| by
        rw [mem_segment_re_eq (hseg_a x hx) (ne_of_lt (hu_a.trans hv_a)),
          mem_segment_re_eq (hseg_a y hy) (ne_of_lt (hu_a.trans hv_a)), hxy])
      ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      (by rw [hre_a]; exact hT_open (a + δ₁) ⟨by linarith, by linarith⟩)
  have hanti_b : StrictAntiOn (fun t ↦ (γ_c t).re) (Icc (b - δ₁) (b + δ₁)) :=
    strictAntiOn_Icc_of_injOn (p := b - δ₁) (q := b)
      (Complex.continuous_re.comp hγc_cont).continuousOn
      (fun x hx y hy hxy ↦ hγc_inj <| by
        rw [mem_segment_re_eq (hseg_b x hx) (ne_of_lt (hu_b.trans hv_b)),
          mem_segment_re_eq (hseg_b y hy) (ne_of_lt (hu_b.trans hv_b)), hxy])
      ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      (by rw [hre_b]; exact hT_open (b - δ₁) ⟨by linarith, by linarith⟩)
  have hre_aL : (γ_c (a - δ₁)).re < 0 := hre_a ▸ hmono_a ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  have hre_bR : (γ_c (b + δ₁)).re < 0 := hre_b ▸ hanti_b ⟨by linarith, by linarith⟩
    ⟨by linarith, le_rfl⟩ (by linarith)
  set D_T : Set ℂ := T '' bigonDisk h₀ τ₀ f (1 : Γ) a b
  have hJT : TauCeti.IsJordanCurve (T '' bigonBoundary h₀ τ₀ f (1 : Γ) a b) := hJ.image_homeomorph T
  have hDT_eq : D_T = TauCeti.filledHull (T '' bigonBoundary h₀ τ₀ f (1 : Γ) a b) :=
    TauCeti.homeomorph_image_filledHull_of_jordanCurve T hJ
  obtain ⟨E, -, -, hED⟩ := hJT.exists_homeomorph_image_sphere
  obtain ⟨δρ, hδρ, hthickρ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage E.continuous) (fun z hz ↦ hD_U (hDT_eq.symm ▸ hED ▸ ⟨z, hz, rfl⟩))
  set ρ : ℝ := 1 + δρ / 2
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hEρ_sub : E '' closedBall (0 : ℂ) ρ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩; refine hthickρ (Metric.mem_thickening_iff.mpr ?_)
    by_cases h1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hδρ⟩
    · push Not at h1; set u : ℂ := (‖z‖⁻¹ : ℝ) • z
      refine ⟨u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (by linarith)]), ?_⟩
      rw [Complex.dist_eq, show z - u = (1 - ‖z‖⁻¹) • z by simp only [u, sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hzle : ‖z‖ ≤ 1 + δρ / 2 := mem_closedBall_zero_iff.mp hz
      linarith
  have hDT_cpt : IsCompact D_T :=
    (isCompact_closedBall (0 : ℂ) 1).image E.continuous |> fun h ↦ by rwa [hED, ← hDT_eq] at h
  obtain ⟨r_E, hr_E, hr_E_sub⟩ := hDT_cpt.exists_thickening_subset_open
    (E.isOpenMap _ isOpen_ball) (by
      rw [hDT_eq, ← hED]; exact image_mono (closedBall_subset_ball hρ_gt))
  have hua_pos : 0 < -u_a.re := neg_pos.mpr hu_a
  have hub_pos : 0 < -u_b.re := neg_pos.mpr hu_b
  have hka_pos : 0 < ‖u_a - γ_c a‖ / (-u_a.re) + 1 := by positivity
  have hkb_pos : 0 < ‖u_b - γ_c b‖ / (-u_b.re) + 1 := by positivity
  set r_goal : ℝ := min (min (r_a / 2) (r_b / 2))
    (min (r_E / 2) (|(γ_c a).im - (γ_c b).im| / 3))
  have hr_goal : 0 < r_goal := lt_min (lt_min (half_pos hr_a) (half_pos hr_b))
    (lt_min (half_pos hr_E) (div_pos (abs_pos.mpr (sub_ne_zero.mpr him_ne)) (by norm_num)))
  set ε : ℝ := min (min (-(γ_c (a - δ₁)).re / 2) (-(γ_c (b + δ₁)).re / 2))
    (min (r_goal / (‖u_a - γ_c a‖ / (-u_a.re) + 1)) (r_goal / (‖u_b - γ_c b‖ / (-u_b.re) + 1)))
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (div_pos hr_goal hka_pos) (div_pos hr_goal hkb_pos))
  have hε_aL : (γ_c (a - δ₁)).re < -ε := by
    have h1 : ε ≤ -(γ_c (a - δ₁)).re / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε_bR : (γ_c (b + δ₁)).re < -ε := by
    have h1 : ε ≤ -(γ_c (b + δ₁)).re / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨a', ha'I, hre_a'⟩ := intermediate_value_Icc (show a - δ₁ ≤ a by linarith)
    (Complex.continuous_re.comp hγc_cont).continuousOn
    ⟨show (Complex.re ∘ γ_c) (a - δ₁) ≤ -ε from hε_aL.le,
     show -ε ≤ (Complex.re ∘ γ_c) a from by change -ε ≤ (γ_c a).re; linarith [hre_a]⟩
  obtain ⟨b', hb'I, hre_b'⟩ := intermediate_value_Icc' (show b ≤ b + δ₁ by linarith)
    (Complex.continuous_re.comp hγc_cont).continuousOn
    ⟨show (Complex.re ∘ γ_c) (b + δ₁) ≤ -ε from hε_bR.le,
     show -ε ≤ (Complex.re ∘ γ_c) b from by change -ε ≤ (γ_c b).re; linarith [hre_b]⟩
  change (γ_c a').re = -ε at hre_a'
  change (γ_c b').re = -ε at hre_b'
  have ha'_lt : a' < a := lt_of_le_of_ne ha'I.2 fun h ↦ by rw [h] at hre_a'; linarith
  have ha'_gt : a - δ₁ < a' := lt_of_le_of_ne ha'I.1 fun h ↦ by rw [← h] at hre_a'; linarith
  have hb'_gt : b < b' := lt_of_le_of_ne hb'I.1 fun h ↦ by rw [← h] at hre_b'; linarith
  have hb'_lt : b' < b + δ₁ := lt_of_le_of_ne hb'I.2 fun h ↦ by rw [h] at hre_b'; linarith
  have hseg_sub_a : ∀ t ∈ Icc a' a, γ_c t ∈ segment ℝ (γ_c a') (γ_c a) := fun t ht ↦ by
    have hta : t ∈ Icc (a - δ₁) (a + δ₁) := ⟨ha'I.1.trans ht.1, ht.2.trans (by linarith)⟩
    have ha'a : a' ∈ Icc (a - δ₁) (a + δ₁) := ⟨ha'I.1, ha'I.2.trans (by linarith)⟩
    exact mem_segment_between_of_re hε (ne_of_lt (hu_a.trans hv_a)) (hseg_a a' ha'a)
      (hseg_a a ⟨by linarith, by linarith⟩) (hseg_a t hta) hre_a' hre_a
      (hre_a' ▸ hmono_a.monotoneOn ha'a hta ht.1)
      (hre_a ▸ hmono_a.monotoneOn hta ⟨by linarith, by linarith⟩ ht.2)
  have hseg_sub_b : ∀ t ∈ Icc b b', γ_c t ∈ segment ℝ (γ_c b') (γ_c b) := fun t ht ↦ by
    have htb : t ∈ Icc (b - δ₁) (b + δ₁) :=
      ⟨(by linarith : b - δ₁ ≤ b).trans ht.1, ht.2.trans hb'I.2⟩
    have hb'b : b' ∈ Icc (b - δ₁) (b + δ₁) :=
      ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩
    exact mem_segment_between_of_re hε (ne_of_lt (hu_b.trans hv_b)) (hseg_b b' hb'b)
      (hseg_b b ⟨by linarith, by linarith⟩) (hseg_b t htb) hre_b' hre_b
      (hre_b' ▸ hanti_b.antitoneOn htb hb'b ht.2)
      (hre_b ▸ hanti_b.antitoneOn ⟨by linarith, by linarith⟩ htb ht.1)
  have hdist_a' : dist (γ_c a') (γ_c a) < r_goal := by
    have h1 := mem_segment_re_eq (hseg_a a' ⟨ha'I.1, ha'I.2.trans (by linarith)⟩)
      (ne_of_lt (hu_a.trans hv_a))
    have h2 := mem_segment_re_eq (hseg_a a ⟨by linarith, by linarith⟩) (ne_of_lt (hu_a.trans hv_a))
    have hdiff : γ_c a' - γ_c a = (ε / (-u_a.re)) • (u_a - γ_c a) := by
      have hne : ((v_a.re : ℂ) - u_a.re) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have huℂ : (u_a.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_a.ne
      rw [h1, h2, hre_a', hre_a]; simp only [Complex.real_smul]; push_cast
      field_simp [hne, huℂ]; ring
    rw [Complex.dist_eq, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle : ε ≤ r_goal / (‖u_a - γ_c a‖ / (-u_a.re) + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul : ε * (‖u_a - γ_c a‖ / (-u_a.re) + 1) ≤ r_goal := (le_div_iff₀ hka_pos).mp hle
    have hrew : ε / (-u_a.re) * ‖u_a - γ_c a‖ = ε * (‖u_a - γ_c a‖ / (-u_a.re)) := by ring
    linarith
  have hdist_b' : dist (γ_c b') (γ_c b) < r_goal := by
    have h1 := mem_segment_re_eq
      (hseg_b b' ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩) (ne_of_lt (hu_b.trans hv_b))
    have h2 := mem_segment_re_eq (hseg_b b ⟨by linarith, by linarith⟩) (ne_of_lt (hu_b.trans hv_b))
    have hdiff : γ_c b' - γ_c b = (ε / (-u_b.re)) • (u_b - γ_c b) := by
      have hne : ((v_b.re : ℂ) - u_b.re) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have huℂ : (u_b.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_b.ne
      rw [h1, h2, hre_b', hre_b]; simp only [Complex.real_smul]; push_cast
      field_simp [hne, huℂ]; ring
    rw [Complex.dist_eq, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle : ε ≤ r_goal / (‖u_b - γ_c b‖ / (-u_b.re) + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmul : ε * (‖u_b - γ_c b‖ / (-u_b.re) + 1) ≤ r_goal := (le_div_iff₀ hkb_pos).mp hle
    have hrew : ε / (-u_b.re) * ‖u_b - γ_c b‖ = ε * (‖u_b - γ_c b‖ / (-u_b.re)) := by ring
    linarith
  have hDT_mem_c (t : ℝ) (ht : t ∈ Icc a b) : γ_c t ∈ D_T :=
    ⟨kleinVal (c t), TauCeti.subset_filledHull (by
      rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]
      exact Or.inl ⟨t, ht, by simp [c]⟩), rfl⟩
  have hDT_mem_seg : segment ℝ (γ_c a) (γ_c b) ⊆ D_T := by
    rw [← chordToVertical_image_segment]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, TauCeti.subset_filledHull (by
      rw [bigonBoundary_def]; exact Or.inr (by simpa [c] using hw)), rfl⟩
  have hBD_sub_U :
      TauCeti.filledHull (γ_c '' Icc a' b' ∪ segment ℝ (γ_c a') (γ_c b')) ⊆ U := by
    have hbd_thick : γ_c '' Icc a' b' ∪ segment ℝ (γ_c a') (γ_c b') ⊆
        Metric.thickening r_E D_T := by
      have hrE_le : r_goal ≤ r_E / 2 := (min_le_right _ _).trans (min_le_left _ _)
      refine union_subset ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        by_cases h1 : t ≤ a
        · obtain ⟨s, hs, hsEq⟩ := segment_eq_image ℝ (γ_c a') (γ_c a) ▸ hseg_sub_a t ⟨ht.1, h1⟩
          refine Metric.mem_thickening_iff.mpr ⟨γ_c a, hDT_mem_c a (left_mem_Icc.mpr hab.le), ?_⟩
          rw [← hsEq, Complex.dist_eq, show ((1 - s) • γ_c a' + s • γ_c a) - γ_c a =
              (1 - s) • (γ_c a' - γ_c a) by simp only [Complex.real_smul]; push_cast; ring,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), ← Complex.dist_eq]
          nlinarith [hs.1, hs.2, hdist_a', hrE_le]
        · by_cases h2 : b ≤ t
          · obtain ⟨s, hs, hsEq⟩ := segment_eq_image ℝ (γ_c b') (γ_c b) ▸ hseg_sub_b t ⟨h2, ht.2⟩
            refine Metric.mem_thickening_iff.mpr ⟨γ_c b, hDT_mem_c b (right_mem_Icc.mpr hab.le), ?_⟩
            rw [← hsEq, Complex.dist_eq, show ((1 - s) • γ_c b' + s • γ_c b) - γ_c b =
                (1 - s) • (γ_c b' - γ_c b) by simp only [Complex.real_smul]; push_cast; ring,
              norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), ← Complex.dist_eq]
            nlinarith [hs.1, hs.2, hdist_b', hrE_le]
          · exact Metric.self_subset_thickening hr_E _ (hDT_mem_c t ⟨by linarith, by linarith⟩)
      · rintro w hw
        obtain ⟨s, hs, rfl⟩ := segment_eq_image ℝ (γ_c a') (γ_c b') ▸ hw
        refine Metric.mem_thickening_iff.mpr
          ⟨(1 - s) • γ_c a + s • γ_c b,
            hDT_mem_seg ((segment_eq_image ℝ (γ_c a) (γ_c b)).symm ▸ ⟨s, hs, rfl⟩), ?_⟩
        rw [Complex.dist_eq, show ((1 - s) • γ_c a' + s • γ_c b') - ((1 - s) • γ_c a + s • γ_c b) =
            (1 - s) • (γ_c a' - γ_c a) + s • (γ_c b' - γ_c b) by
              simp only [Complex.real_smul]; push_cast; ring]
        have htri := norm_add_le ((1 - s) • (γ_c a' - γ_c a)) (s • (γ_c b' - γ_c b))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
          Real.norm_of_nonneg hs.1, ← Complex.dist_eq, ← Complex.dist_eq] at htri
        nlinarith [hs.1, hs.2, hdist_a', hdist_b', hrE_le]
    exact (TauCeti.filledHull_subset_image_closedBall_pos E (by linarith)
      (hbd_thick.trans (hr_E_sub.trans (image_mono ball_subset_closedBall)))).trans hEρ_sub
  have hre_open_ab' : ∀ t ∈ Ioo a' b', -ε < (γ_c t).re := fun t ht ↦ by
    by_cases h1 : t < a
    · exact hre_a' ▸ hmono_a ⟨ha'I.1, ha'I.2.trans (by linarith)⟩
        ⟨ha'I.1.trans ht.1.le, h1.le.trans (by linarith)⟩ ht.1
    · by_cases h2 : b < t
      · exact hre_b' ▸ hanti_b ⟨(by linarith : b - δ₁ ≤ b).trans h2.le, ht.2.le.trans hb'I.2⟩
          ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩ ht.2
      · rcases eq_or_lt_of_le (not_lt.mp h1) with rfl | h1'
        · linarith [hre_a]
        · rcases eq_or_lt_of_le (not_lt.mp h2) with rfl | h2'
          · linarith [hre_b]
          · linarith [hT_open t ⟨h1', h2'⟩]
  have hre_out_Icc : ∀ t : ℝ, t ∈ Ioo (a - δ₁) (b + δ₁) → t ∉ Icc a' b' →
      (γ_c t).re < -ε := fun t ht hnot ↦ by
    by_cases h1 : t < a'
    · exact hre_a' ▸ hmono_a ⟨ht.1.le, (h1.trans ha'_lt).le.trans (by linarith)⟩
        ⟨ha'I.1, ha'I.2.trans (by linarith)⟩ h1
    · have h2 : b' < t := lt_of_le_of_ne (not_le.mp fun hle ↦ hnot ⟨not_lt.mp h1, hle⟩).le
        (fun h ↦ hnot ⟨not_lt.mp h1, h.symm.le⟩)
      exact hre_b' ▸ hanti_b ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩
        ⟨(by linarith : b - δ₁ ≤ b).trans (hb'_gt.trans h2).le, ht.2.le⟩ h2
  have hab'_lt : a' < b' := ha'_lt.trans (hab.trans hb'_gt)
  obtain ⟨r₁, hr₁, hloc₁⟩ := exists_local_stub_ball
    (S_sub := Icc a' b') (S_rest := Icc a b') hγc_cont hU hr_a hε
    (hdist_a'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hBD_sub_U (TauCeti.subset_filledHull (Or.inl ⟨a', left_mem_Icc.mpr hab'_lt.le, rfl⟩)))
    hre_a' hre_a (hseg_a a' ⟨ha'I.1, ha'I.2.trans (by linarith)⟩)
    (hseg_a a ⟨by linarith, by linarith⟩) hloc_a
    isCompact_Icc ⟨a, left_mem_Icc.mpr (hab.trans hb'_gt).le⟩
    (by rintro ⟨t, ht, hEq⟩; linarith [hγc_inj hEq, ha'_lt, ht.1])
    (fun t ht hnot ↦ hseg_sub_a t ⟨ht.1, le_of_not_ge fun hge ↦ hnot ⟨hge, ht.2⟩⟩)
    hU_out hre_out_Icc
  obtain ⟨r₂, hr₂, hloc₂⟩ := exists_local_stub_ball
    (S_sub := Icc a' b') (S_rest := Icc a' b) hγc_cont hU hr_b hε
    (hdist_b'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hBD_sub_U (TauCeti.subset_filledHull (Or.inl ⟨b', right_mem_Icc.mpr hab'_lt.le, rfl⟩)))
    hre_b' hre_b (hseg_b b' ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩)
    (hseg_b b ⟨by linarith, by linarith⟩) hloc_b
    isCompact_Icc ⟨b, right_mem_Icc.mpr (ha'_lt.trans hab).le⟩
    (by rintro ⟨t, ht, hEq⟩; linarith [hγc_inj hEq, hb'_gt, ht.2])
    (fun t ht hnot ↦ hseg_sub_b t ⟨le_of_not_ge fun hle ↦ hnot ⟨ht.1, hle⟩, ht.2⟩)
    hU_out hre_out_Icc
  have him_ne' : (γ_c a').im ≠ (γ_c b').im := by
    intro hEq
    have h1 := (Complex.abs_im_le_norm (γ_c a' - γ_c a)).trans_lt (by rwa [← Complex.dist_eq])
    have h2 := (Complex.abs_im_le_norm (γ_c b' - γ_c b)).trans_lt (by rwa [← Complex.dist_eq])
    have h1' : |(γ_c a').im - (γ_c a).im| < |(γ_c a).im - (γ_c b).im| / 3 :=
      h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2' : |(γ_c b').im - (γ_c b).im| < |(γ_c a).im - (γ_c b).im| / 3 :=
      h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have htri : |(γ_c a).im - (γ_c b).im| ≤
        |(γ_c a').im - (γ_c a).im| + |(γ_c b').im - (γ_c b).im| := by
      have : (γ_c a).im - (γ_c b).im =
          ((γ_c b').im - (γ_c b).im) - ((γ_c a').im - (γ_c a).im) := by linarith
      rw [this]; linarith [abs_sub ((γ_c b').im - (γ_c b).im) ((γ_c a').im - (γ_c a).im)]
    linarith [abs_pos.mpr (sub_ne_zero.mpr him_ne)]
  exact exists_bigon_push_of_endpoints hγc_cont hγc_inj hU hε ha'_gt ha'_lt hab hb'_gt hb'_lt
    hre_a hre_b hre_a' hre_b' him_ne' hr₁ hr₂ hloc₁ hloc₂ hBD_sub_U hre_open_ab' hre_out_Icc hU_out

private lemma exists_equivariant_isotopy_reduce_crossingCount
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_closed : IsClosed M)
    (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    (hM_geod : ∀ z ∈ M, ∃ m : PSL(2, ℝ), z ∈ Set.range (geodesicLine m) ∧
      Set.range (geodesicLine m) ⊆ M ∧
      Disjoint (Set.range (geodesicLine m)) (Set.range (geodesicLine h₀)))
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hM_fix : ∀ z ∈ M, f z = z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    (hne : (curveCrossings Γ h₀ (f '' Set.range (geodesicLine h₀))).Nonempty) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      IsTransversePeriodicCurve Γ g₀ h₀
        ((f.trans Φ.finalHomeomorph) '' Set.range (geodesicLine h₀)) ∧
      crossingCount Γ g₀ h₀ ((f.trans Φ.finalHomeomorph) '' Set.range (geodesicLine h₀)) <
        crossingCount Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)) := by
  classical
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  have hc_mem (t : ℝ) : c t ∈ C := ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩
  have hrange_c : Set.range c = C := by
    ext z; simp only [mem_range, C, mem_image]
    exact ⟨by rintro ⟨t, rfl⟩; exact ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s / τ₀, by simp [c, div_mul_cancel₀ _ hτ₀.ne']⟩⟩
  obtain ⟨γ₀, a, b, flip, hB, hba_lt, hT_open, -, -, hdisj_M, hdisj_other_L,
    hdisj_other_C, hdisj_out_c, hdisj_trans⟩ :=
    exists_innermost_bigon hτ₀ hg₀ hδ hsep hM_inv hM_geod f hf_eq hM_fix hf_trans hne
  obtain ⟨hJ, hD_ball, hH_cpt⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases (isWeakBigon_def ..).mp hB with ⟨hab, haL, hbL, -⟩
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  set γ_c : ℝ → ℂ := fun t ↦ T (kleinVal (c t))
  have hγc_cont : Continuous γ_c :=
    T.continuous.comp (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont))
  have hlocal_T (t₀ : ℝ) (ht₀L : c t₀ ∈ γ₀ • Set.range (geodesicLine h₀)) :
      ∃ r > (0 : ℝ), ∃ u v : ℂ, u.re < 0 ∧ 0 < v.re ∧
        ball (γ_c t₀) r ∩ Set.range γ_c = ball (γ_c t₀) r ∩ segment ℝ u v := by
    obtain ⟨r, hr, u₀, v₀, -, -, hcr_u, hcr_v, hloc⟩ :=
      hf_trans.local_segment γ₀ (c t₀) (hc_mem t₀) ht₀L
    have hhd : 0 < ‖chordEnd k₀ - chordStart k₀‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
    have hT_im : ball (γ_c t₀) r ∩ Set.range γ_c =
        ball (γ_c t₀) r ∩ segment ℝ (T u₀) (T v₀) := by
      have h1 := congrArg (T '' ·) hloc
      rw [Set.image_inter T.injective, Set.image_inter T.injective,
        chordToVertical_image_ball, chordToVertical_image_segment, ← Set.image_comp] at h1
      have hC_rng : (T ∘ fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) '' C = Set.range γ_c := by
        rw [← hrange_c, ← Set.range_comp]; rfl
      simpa only [hC_rng, γ_c, kleinVal_def] using h1
    cases flip
    · refine ⟨r, hr, T u₀, T v₀, ?_, ?_, hT_im⟩
      · rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_neg_of_pos_of_neg hhd hcr_u
      · rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_pos hhd hcr_v
    · refine ⟨r, hr, T v₀, T u₀, ?_, ?_, by rwa [segment_symm]⟩
      · rw [chordToVertical_re]; simp only [↓reduceIte, neg_mul, neg_lt_zero]
        exact mul_pos hhd hcr_v
      · rw [chordToVertical_re]; simp only [↓reduceIte, neg_mul, neg_pos]
        exact mul_neg_of_pos_of_neg hhd hcr_u
  obtain ⟨r_a, hr_a, u_a, v_a, hu_a, hv_a, hloc_a⟩ := hlocal_T a (by simpa using haL)
  obtain ⟨r_b, hr_b, u_b, v_b, hu_b, hv_b, hloc_b⟩ := hlocal_T b (by simpa using hbL)
  obtain ⟨δ_a, hδ_a, hδ_a_ball⟩ :=
    Metric.continuousAt_iff.mp (hγc_cont.continuousAt (x := a)) r_a hr_a
  obtain ⟨δ_b, hδ_b, hδ_b_ball⟩ :=
    Metric.continuousAt_iff.mp (hγc_cont.continuousAt (x := b)) r_b hr_b
  set δ₁ : ℝ := min (min (δ_a / 2) (δ_b / 2)) (min ((b - a) / 3) ((1 - (b - a)) / 3))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hδ_a) (half_pos hδ_b))
    (lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) (div_pos (sub_pos.mpr hba_lt) (by norm_num)))
  have hδ₁_ab : δ₁ < (b - a) / 2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have himg_a : ∀ t ∈ Icc (a - δ₁) (a + δ₁), γ_c t ∈ ball (γ_c a) r_a := fun t ht ↦
    hδ_a_ball (by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ₁ ≤ δ_a / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have himg_b : ∀ t ∈ Icc (b - δ₁) (b + δ₁), γ_c t ∈ ball (γ_c b) r_b := fun t ht ↦
    hδ_b_ball (by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ₁ ≤ δ_b / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨W, hW_open, hDH_W, hW_M, hW_L, hW_C, hW_out, hW_trans⟩ :=
    exists_safe_open_nbhd_innermost_bigon hτ₀ hg₀ hM_closed f hf_eq hδ₁ hD_ball hJ hH_cpt
      hdisj_M hdisj_other_L hdisj_other_C hdisj_out_c hdisj_trans
  set U : Set ℂ := T '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' W))
  have hU_open : IsOpen U := T.isOpenMap _
    (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (kleinHomeomorph.isOpenMap _ hW_open))
  have hU_mem_iff (z : ℍ) : T (kleinVal z) ∈ U ↔ z ∈ W := by
    simp only [U, mem_image, kleinVal_def]; constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hEq⟩
      exact (kleinHomeomorph.injective (Subtype.ext (T.injective hEq))) ▸ hw
    · intro hz; exact ⟨kleinVal z, ⟨kleinHomeomorph z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hD_U : T '' bigonDisk h₀ τ₀ f (1 : Γ) a b ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    set z : ℍ := kleinHomeomorph.symm ⟨w, hD_ball hw⟩
    have hkz : kleinVal z = w := by simp [z, kleinVal_def]
    rw [← hkz, hU_mem_iff]; exact hDH_W (by rwa [mem_bigonDiskH, hkz])
  obtain ⟨a', b', J_big, hJ_big, Φ_J, ha'_gt, ha'_lt, hb'_gt, hb'_lt, hJ_U,
    hγ_in_J, hγ_out_J, hΦ_J_fix, hΦ_J_lt⟩ :=
    exists_bigon_push_in_vertical_coords hτ₀ f hB hT_open hr_a hr_b hδ₁ hδ₁_ab hu_a hv_a hu_b hv_b
      hloc_a hloc_b himg_a himg_b hU_open hD_U
      (fun t ht hmem ↦ hW_out t ht ((hU_mem_iff _).mp hmem))
  have hJ_ball (u : TauCeti.filledHull J_big) : T.symm u.1 ∈ ball (0 : ℂ) 1 := by
    obtain ⟨w, ⟨v, -, rfl⟩, hEq⟩ := hJ_U u.2
    have hv : T.symm u.1 = (v : ℂ) := by rw [← hEq, T.symm_apply_apply]
    rw [hv]; exact v.2
  have hDJ_cpt : CompactSpace (TauCeti.filledHull J_big) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ_big.isClosed.isClosed_filledHull,
       TauCeti.isBounded_filledHull.mpr hJ_big.isCompact.isBounded⟩)
  let ι : TauCeti.filledHull J_big → ℍ := fun u ↦ kleinHomeomorph.symm ⟨T.symm u.1, hJ_ball u⟩
  have hι_cont : Continuous ι := kleinHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk (T.symm.continuous.comp continuous_subtype_val) _)
  have hι_inj : Injective ι := fun u v huv ↦ Subtype.ext <| T.symm.injective <|
    congrArg Subtype.val (kleinHomeomorph.symm.injective huv)
  have hT_ι (u : TauCeti.filledHull J_big) : T (kleinVal (ι u)) = u.1 := by
    simp [ι, kleinVal_def]
  set B_J : Set (TauCeti.filledHull J_big) := {u | (u : ℂ) ∈ J_big}
  have hι_open : IsOpen (ι '' B_Jᶜ) := by
    have hEq : ι '' B_Jᶜ =
        (fun z : ℍ ↦ T (kleinVal z)) ⁻¹' (TauCeti.filledHull J_big \ J_big) := by
      ext z; simp only [mem_image, mem_compl_iff, mem_preimage, Set.mem_sdiff, B_J, mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩; rw [hT_ι]; exact ⟨u.2, hu⟩
      · rintro ⟨hz1, hz2⟩
        exact ⟨⟨T (kleinVal z), hz1⟩, hz2,
          kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))⟩
    rw [hEq]
    exact hJ_big.isClosed.isOpen_filledHull_sdiff.preimage
      (T.continuous.comp (continuous_subtype_val.comp kleinHomeomorph.continuous))
  set Φ_H : TauCeti.AmbientIsotopy ℍ :=
    extendAmbientIsotopyFromCompact ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix
  set K : Set ℍ := Set.range ι
  have hK_cpt : IsCompact K := isCompact_range hι_cont
  have hK_iff (z : ℍ) : z ∈ K ↔ T (kleinVal z) ∈ TauCeti.filledHull J_big := by
    constructor
    · rintro ⟨u, rfl⟩; rw [hT_ι]; exact u.2
    · intro hz; exact ⟨⟨T (kleinVal z), hz⟩,
        kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))⟩
  have hK_sub_W : K ⊆ W := fun z hz ↦ (hU_mem_iff z).mp (hJ_U ((hK_iff z).mp hz))
  have hK_disj_trans : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • K) K := fun γ hγ ↦
    (hW_trans γ hγ).mono (smul_set_mono hK_sub_W) hK_sub_W
  have hΦ_H_out : ∀ (t : I) (z : ℍ), z ∉ K → Φ_H.toContinuousMap (t, z) = z := fun t z hz ↦
    extendAmbientIsotopyFromCompact_apply_out ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix t hz
  set Φ_eq : TauCeti.AmbientIsotopy ℍ :=
    disjointTranslatesEquivariantIsotopy Γ hK_cpt hK_disj_trans Φ_H hΦ_H_out
  have hΦ_eq_equiv : IsEquivariantAmbientIsotopy Γ Φ_eq :=
    disjointTranslatesEquivariantIsotopy_isEquivariant Γ hK_cpt hK_disj_trans Φ_H hΦ_H_out
  have hΦ_eq_M : ∀ (t : I) (z : ℍ), z ∈ M → Φ_eq.toContinuousMap (t, z) = z := fun t z hzM ↦ by
    refine disjointTranslatesEquivariantIsotopy_apply_not_mem Γ hK_cpt hK_disj_trans Φ_H hΦ_H_out
      t ?_
    rw [mem_iUnion]; rintro ⟨γ, w, hwK, hEq⟩
    exact Set.disjoint_left.mp hW_M (hK_sub_W hwK)
      (by have h1 := hM_inv γ⁻¹ z hzM; rwa [← hEq, inv_smul_smul] at h1)
  have hfin_eq (γ : Γ) (z : ℍ) : Φ_eq.finalHomeomorph (γ • z) = γ • Φ_eq.finalHomeomorph z := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def Γ Φ_eq).mp hΦ_eq_equiv 1 γ z,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  set f' : ℍ ≃ₜ ℍ := f.trans Φ_eq.finalHomeomorph
  set C' : Set ℍ := f' '' Set.range (geodesicLine h₀)
  have hC'_eq : C' = Φ_eq.finalHomeomorph '' C := by
    change (Φ_eq.finalHomeomorph ∘ f) '' Set.range (geodesicLine h₀) = _
    rw [Set.image_comp]
  have hcross_sub : ∀ z ∈ curveCrossings Γ h₀ C',
      z ∈ curveCrossings Γ h₀ C ∧ z ∉ ⋃ δ : Γ, δ • K := by
    intro z hz
    rw [curveCrossings_def] at hz ⊢
    rcases hz with ⟨hzC', γ, hzL⟩
    rw [hC'_eq] at hzC'
    obtain ⟨x, hxC, rfl⟩ := hzC'
    obtain ⟨t, rfl⟩ := hrange_c.symm ▸ hxC
    by_cases hmem : c t ∈ ⋃ δ : Γ, δ • K
    · exfalso
      obtain ⟨δ, w, hwK, hEq⟩ := mem_iUnion.mp hmem
      have hδ_in : δ ∈ Subgroup.zpowers g₀ := by_contra fun hnot ↦ by
        have hinv_not : δ⁻¹ ∉ Subgroup.zpowers g₀ := fun h ↦
          hnot (by simpa using Subgroup.inv_mem _ h)
        exact Set.disjoint_left.mp (hW_C δ⁻¹ hinv_not) (hK_sub_W hwK)
          ⟨c t, hc_mem t, by dsimp only at hEq ⊢; rw [← hEq, inv_smul_smul]⟩
      obtain ⟨k, rfl⟩ := hδ_in
      have hct_shift : c (t - k) = w := by
        have h1 : c t = (g₀ ^ k) • c (t - k) := by
          dsimp only [c]
          have h2 := zpow_smul_geodesicLine hg₀ k ((t - k) * τ₀)
          rw [show (t - k) * τ₀ + k * τ₀ = t * τ₀ by ring] at h2
          rw [← h2, hf_eq]
        exact MulAction.injective (g₀ ^ k) (h1.symm.trans hEq.symm)
      have ht_Icc : t - k ∈ Icc a' b' := by_contra fun hnot ↦
        hγ_out_J (t - k) hnot ((hK_iff (c (t - k))).mp (hct_shift ▸ hwK))
      have hw_img : Φ_eq.finalHomeomorph (c (t - k)) =
          ι (Φ_J.finalHomeomorph ⟨γ_c (t - k), hγ_in_J (t - k) ht_Icc⟩) := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          disjointTranslatesEquivariantIsotopy_apply_mem Γ hK_cpt hK_disj_trans Φ_H hΦ_H_out
            1 (hct_shift ▸ hwK)]
        have hι_pt : ι ⟨γ_c (t - k), hγ_in_J (t - k) ht_Icc⟩ = c (t - k) :=
          kleinHomeomorph.injective (Subtype.ext (by simp [ι, γ_c, kleinVal_def]))
        conv_lhs => rw [← hι_pt]
        exact extendAmbientIsotopyFromCompact_apply_in ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix 1 _
      set y := Φ_eq.finalHomeomorph (c (t - k))
      have hy_K : y ∈ K := hw_img ▸ mem_range_self _
      have hy_re : (T (kleinVal y)).re < 0 := by
        rw [hw_img, hT_ι]; exact hΦ_J_lt (t - k) ht_Icc (hγ_in_J (t - k) ht_Icc)
      have hz_eq : Φ_eq.finalHomeomorph (c t) = (g₀ ^ k) • y := by
        rw [show c t = (g₀ ^ k) • c (t - k) from hEq.symm.trans (by rw [hct_shift]), hfin_eq]
      have hy_L : y ∈ ((g₀ ^ k)⁻¹ * γ) • Set.range (geodesicLine h₀) := by
        rw [hz_eq] at hzL
        obtain ⟨u, hu, huEq⟩ := hzL
        exact ⟨u, hu, by dsimp only at huEq ⊢; rw [mul_smul, huEq, inv_smul_smul]⟩
      by_cases hsame : γ₀⁻¹ * ((g₀ ^ k)⁻¹ * γ) ∈ Subgroup.zpowers g₀
      · obtain ⟨m, hm⟩ := hsame
        change g₀ ^ m = γ₀⁻¹ * ((g₀ ^ k)⁻¹ * γ) at hm
        have h1 : (g₀ ^ k)⁻¹ * γ = γ₀ * g₀ ^ m := by rw [hm]; group
        rw [h1, mul_smul, zpow_smul_range_geodesicLine hg₀ m] at hy_L
        have hre0 : (T (kleinVal y)).re = 0 := by
          rw [chordToVertical_re]
          have h0 : TauCeti.cross2 (chordEnd k₀ - chordStart k₀)
              (kleinVal y - chordStart k₀) = 0 := by
            simpa [chordStart_def, chordEnd_def, kleinVal_def] using
              (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ y).mp
                (by rw [← smul_geodesicLine_range]; exact hy_L)
          rw [h0, mul_zero]
        linarith
      · exact Set.disjoint_left.mp (hW_L _ hsame) (hK_sub_W hy_K) hy_L
    · have hfix : Φ_eq.finalHomeomorph (c t) = c t := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        exact disjointTranslatesEquivariantIsotopy_apply_not_mem Γ hK_cpt hK_disj_trans Φ_H
          hΦ_H_out 1 hmem
      rw [hfix] at hzL ⊢
      exact ⟨⟨hc_mem t, γ, hzL⟩, hmem⟩
  have hK_union_cl : IsClosed (⋃ δ : Γ, δ • K) := by
    have hloc : LocallyFinite (fun δ : Γ ↦ δ • K) := fun z ↦ by
      have : LocallyCompactSpace ℍ := UpperHalfPlane.isOpenEmbedding_coe.locallyCompactSpace
      obtain ⟨V, hV_cpt, hV_nhds⟩ := exists_compact_mem_nhds z
      refine ⟨V, hV_nhds,
        (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK_cpt hV_cpt).subset
          fun δ hδ ↦ ?_⟩
      simpa only [mem_ofPred_eq, Set.not_disjoint_iff_nonempty_inter, Set.image_smul] using hδ
    exact hloc.isClosed_iUnion fun δ ↦ (hK_cpt.image (continuous_const_smul δ)).isClosed
  have hf'_trans : IsTransversePeriodicCurve Γ g₀ h₀ C' := by
    refine
      { smul_eq := by
          rw [hC'_eq]; ext z; simp only [mem_smul_set, mem_image]; constructor
          · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
            exact ⟨g₀ • x, hf_trans.smul_eq ▸ ⟨x, hxC, rfl⟩, hfin_eq g₀ x⟩
          · rintro ⟨x, hxC, rfl⟩
            have h1 : g₀⁻¹ • x ∈ C := by
              rw [← hf_trans.smul_eq] at hxC; obtain ⟨u, hu, huEq⟩ := hxC
              simpa [← huEq] using hu
            exact ⟨Φ_eq.finalHomeomorph (g₀⁻¹ • x), ⟨g₀⁻¹ • x, h1, rfl⟩, by
              rw [← hfin_eq g₀, smul_inv_smul]⟩
        disjoint_coset := fun γ hγ ↦ by
          rw [hC'_eq, Set.disjoint_left]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hEq⟩
          dsimp only at hEq; rw [← hfin_eq γ x] at hEq
          exact Set.disjoint_left.mp (hf_trans.disjoint_coset γ hγ)
            ⟨x, hx, Φ_eq.finalHomeomorph.injective hEq.symm⟩ hy
        exists_param := ⟨fun t ↦ Φ_eq.finalHomeomorph (c t),
          Φ_eq.finalHomeomorph.continuous.comp hc_cont,
          Φ_eq.finalHomeomorph.injective.comp (fun s t hst ↦
            mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))),
          by rw [hC'_eq, ← hrange_c, ← Set.range_comp]; rfl,
          fun t ↦ by
            have h1 : c (t + 1) = g₀ • c t := by
              dsimp only [c]
              have h2 := zpow_smul_geodesicLine hg₀ 1 (t * τ₀)
              rw [zpow_one, Int.cast_one, one_mul] at h2
              rw [add_mul, one_mul, ← h2, hf_eq]
            simp only [h1, hfin_eq]⟩
        finite_orbits := by
          rw [crossingOrbits_def]
          exact hf_trans.finite_orbits.subset (by
            rw [crossingOrbits_def]; exact Set.image_mono fun z hz ↦ (hcross_sub z hz).1)
        local_segment := fun γ z hzC' hzL ↦ by
          have hz_sub := hcross_sub z (by rw [curveCrossings_def]; exact ⟨hzC', γ, hzL⟩)
          have hzC : z ∈ C := by rw [curveCrossings_def] at hz_sub; exact hz_sub.1.1
          have hz_out : z ∉ ⋃ δ : Γ, δ • K := hz_sub.2
          obtain ⟨r₀, hr₀, u, v, huB, hvB, hcr_u, hcr_v, hloc⟩ :=
            hf_trans.local_segment γ z hzC hzL
          have hopen_out : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
              (kleinHomeomorph '' (⋃ δ : Γ, δ • K)ᶜ)) :=
            isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
              (kleinHomeomorph.isOpenMap _ hK_union_cl.isOpen_compl)
          obtain ⟨r_out, hr_out, hball_out⟩ := Metric.isOpen_iff.mp hopen_out (kleinVal z)
            ⟨kleinHomeomorph z, ⟨z, hz_out, rfl⟩, rfl⟩
          refine ⟨min r₀ r_out, lt_min hr₀ hr_out, u, v, huB, hvB, hcr_u, hcr_v, ?_⟩
          have hfix_out (w : ℍ) (hw : w ∉ ⋃ δ : Γ, δ • K) : Φ_eq.finalHomeomorph w = w := by
            rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
            exact disjointTranslatesEquivariantIsotopy_apply_not_mem Γ hK_cpt hK_disj_trans Φ_H
              hΦ_H_out 1 hw
          have hsymm_out (w : ℍ) (hw : w ∉ ⋃ δ : Γ, δ • K) :
              Φ_eq.finalHomeomorph.symm w = w :=
            Φ_eq.finalHomeomorph.injective
              (by rw [Φ_eq.finalHomeomorph.apply_symm_apply, hfix_out w hw])
          ext w; simp only [mem_inter_iff]
          have hw_out : w ∈ ball (kleinVal z) (min r₀ r_out) →
              ∀ x : ℍ, kleinVal x = w → x ∉ ⋃ δ : Γ, δ • K := fun hwB x hxEq ↦ by
            obtain ⟨_, ⟨y, hy, rfl⟩, hEq⟩ := hball_out (ball_subset_ball (min_le_right _ _) hwB)
            exact (kleinHomeomorph.injective (Subtype.ext (hEq.trans hxEq.symm))) ▸ hy
          constructor
          · rintro ⟨hwB, x, hxC', rfl⟩
            have hx_out := hw_out hwB x rfl
            have hxC : x ∈ C := by
              rw [hC'_eq] at hxC'; obtain ⟨y, hy, rfl⟩ := hxC'
              have h1 : y = Φ_eq.finalHomeomorph.symm (Φ_eq.finalHomeomorph y) :=
                (Φ_eq.finalHomeomorph.symm_apply_apply y).symm
              rw [hsymm_out _ hx_out] at h1; exact h1 ▸ hy
            exact ⟨hwB, ((Set.ext_iff.mp hloc (kleinVal x)).mp
              ⟨ball_subset_ball (min_le_left _ _) hwB, ⟨x, hxC, rfl⟩⟩).2⟩
          · rintro ⟨hwB, hwS⟩
            obtain ⟨x, hxC, rfl⟩ := ((Set.ext_iff.mp hloc w).mpr
              ⟨ball_subset_ball (min_le_left _ _) hwB, hwS⟩).2
            have hx_out := hw_out hwB x rfl
            exact ⟨hwB, x, hC'_eq ▸ ⟨x, hxC, hfix_out x hx_out⟩, rfl⟩ }
  have hss : crossingOrbits Γ g₀ h₀ C' ⊂ crossingOrbits Γ g₀ h₀ C := by
    refine ssubset_iff_subset_ne.mpr ⟨by
      rw [crossingOrbits_def, crossingOrbits_def]
      exact Set.image_mono fun z hz ↦ (hcross_sub z hz).1, fun hEq ↦ ?_⟩
    have hca_in : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g₀) ℍ) (c a) ∈
        crossingOrbits Γ g₀ h₀ C := by
      rw [crossingOrbits_def, curveCrossings_def]
      exact ⟨c a, ⟨hc_mem a, γ₀, by simpa using haL⟩, rfl⟩
    rw [← hEq, crossingOrbits_def] at hca_in
    obtain ⟨z, hzC', hqEq⟩ := hca_in
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := Quotient.exact hqEq
    have hca_K : c a ∈ K := (hK_iff (c a)).mpr (hγ_in_J a ⟨ha'_lt.le, (hab.trans hb'_gt).le⟩)
    have hz_in : z ∈ (g₀ ^ k) • K := ⟨c a, hca_K, hk⟩
    exact (hcross_sub z hzC').2 (mem_iUnion.mpr ⟨g₀ ^ k, hz_in⟩)
  exact ⟨Φ_eq, hΦ_eq_equiv, hΦ_eq_M, hf'_trans, by
    rw [crossingCount_def, crossingCount_def]
    exact Set.ncard_lt_ncard hss hf_trans.finite_orbits⟩

end SingleBigonPush

/-! ### 3. Main Hyperbolic Bigon-Elimination Theorem -/

section MainTheorem

/-- **Hyperbolic Cuff Bigon-Elimination Theorem**: given a discrete cocompact torsion-free
`Γ ≤ PSL(2, ℝ)`, a uniformly separated hyperbolic axis `L₀ = Set.range (geodesicLine h₀)` with
primitive translation `g₀ ∈ Γ`, a closed `Γ`-invariant union `M` of complete geodesics disjoint
from `L₀`, and a `Γ`-equivariant `f : ℍ ≃ₜ ℍ` fixing `M` pointwise such that `f '' L₀` satisfies
`IsTransversePeriodicCurve Γ g₀ h₀ (f '' L₀)`, there exists a `Γ`-equivariant ambient isotopy `Φ`
fixing `M` pointwise at all times such that `(Φ.finalHomeomorph ∘ f) '' L₀` is disjoint from every
`γ • L₀`. -/
theorem exists_equivariant_isotopy_disjoint_geodesicLine_of_transverse
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_closed : IsClosed M)
    (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    (hM_geod : ∀ z ∈ M, ∃ m : PSL(2, ℝ), z ∈ Set.range (geodesicLine m) ∧
      Set.range (geodesicLine m) ⊆ M ∧
      Disjoint (Set.range (geodesicLine m)) (Set.range (geodesicLine h₀)))
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hM_fix : ∀ z ∈ M, f z = z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      ∀ γ : Γ, Disjoint ((Φ.finalHomeomorph ∘ f) '' Set.range (geodesicLine h₀))
        (γ • Set.range (geodesicLine h₀)) := by
  have hind : ∀ n : ℕ, ∀ f : ℍ ≃ₜ ℍ,
      (∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z) →
      (∀ z ∈ M, f z = z) →
      IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)) →
      crossingCount Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)) ≤ n →
      ∃ Φ : TauCeti.AmbientIsotopy ℍ,
        IsEquivariantAmbientIsotopy Γ Φ ∧
        (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
        ∀ γ : Γ, Disjoint ((Φ.finalHomeomorph ∘ f) '' Set.range (geodesicLine h₀))
          (γ • Set.range (geodesicLine h₀)) := by
    intro n
    induction n with
    | zero =>
      intro f _ _ hf_trans hle
      rw [crossingCount_def] at hle
      have hempty : crossingOrbits Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)) = ∅ :=
        (Set.ncard_eq_zero hf_trans.finite_orbits).mp (Nat.eq_zero_of_le_zero hle)
      refine ⟨TauCeti.AmbientIsotopy.refl ℍ, isEquivariantAmbientIsotopy_refl Γ,
        fun _ _ _ ↦ by simp, fun γ ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_refl] at hz1
      have hmem : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g₀) ℍ) z ∈
          crossingOrbits Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)) := by
        rw [crossingOrbits_def, curveCrossings_def]
        exact ⟨z, ⟨by simpa using hz1, γ, hz2⟩, rfl⟩
      rw [hempty] at hmem; exact hmem
    | succ k ih =>
      intro f hf_eq hM_fix hf_trans hle
      by_cases hne : (curveCrossings Γ h₀ (f '' Set.range (geodesicLine h₀))).Nonempty
      · obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_M, hf₁_trans, hlt⟩ :=
          exists_equivariant_isotopy_reduce_crossingCount hτ₀ hg₀ hδ hsep hM_closed hM_inv
            hM_geod f hf_eq hM_fix hf_trans hne
        let f₁ : ℍ ≃ₜ ℍ := f.trans Φ₁.finalHomeomorph
        have hf₁_eq : ∀ (γ : Γ) (z : ℍ), f₁ (γ • z) = γ • f₁ z := fun γ z ↦ by
          change Φ₁.finalHomeomorph (f (γ • z)) = γ • Φ₁.finalHomeomorph (f z)
          rw [hf_eq, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.final_apply,
            (isEquivariantAmbientIsotopy_def Γ Φ₁).mp hΦ₁_eq 1 γ (f z),
            ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
        have hf₁_M : ∀ z ∈ M, f₁ z = z := fun z hz ↦ by
          change Φ₁.finalHomeomorph (f z) = z
          rw [hM_fix z hz, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.final_apply, hΦ₁_M 1 z hz]
        obtain ⟨Φ₂, hΦ₂_eq, hΦ₂_M, hdisj⟩ :=
          ih f₁ hf₁_eq hf₁_M hf₁_trans (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hle))
        refine ⟨Φ₁.trans Φ₂, hΦ₁_eq.trans hΦ₂_eq, fun t z hz ↦ ?_, fun γ ↦ ?_⟩
        · rw [TauCeti.AmbientIsotopy.trans_apply, hΦ₁_M t z hz, hΦ₂_M t z hz]
        · have hcomp : (Φ₁.trans Φ₂).finalHomeomorph ∘ f = Φ₂.finalHomeomorph ∘ f₁ := by
            ext z; simp [f₁, TauCeti.AmbientIsotopy.finalHomeomorph_trans]
          rw [hcomp]; exact hdisj γ
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨TauCeti.AmbientIsotopy.refl ℍ, isEquivariantAmbientIsotopy_refl Γ,
          fun _ _ _ ↦ by simp, fun γ ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_refl] at hz1
        have hmem : z ∈ curveCrossings Γ h₀ (f '' Set.range (geodesicLine h₀)) := by
          rw [curveCrossings_def]; exact ⟨by simpa using hz1, γ, hz2⟩
        rw [hne] at hmem; exact hmem
  exact hind _ f hf_eq hM_fix hf_trans le_rfl

end MainTheorem

end TauCeti.UpperHalfPlane

end
