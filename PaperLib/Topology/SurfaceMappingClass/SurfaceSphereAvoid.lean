module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceCrosscutSplit

import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Complex.PlaneSeparation.Basic

/-!
# Jordan-Curve-Avoiding Cell Refinement on Surfaces

This module proves `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_split_avoid_chart_jordan`:
given a coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3` and a planar Jordan curve `J ⊆ ball (0 : ℂ) 3`
whose chart image `φ⁻¹(J)` avoids `P.graph.verts`, one can refine `P` (preserving `P.carrier`) so
that no single cell of `P'` contains `φ⁻¹(J)`.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

private lemma not_homeomorph_circle_Icc {a b : ℝ} (hab : a < b) :
    IsEmpty (Circle ≃ₜ Icc a b) := by
  refine ⟨fun e ↦ ?_⟩
  let m : Icc a b := ⟨(a + b) / 2, by linarith, by linarith⟩
  let c₀ : Circle := e.symm m
  -- `Circle \ {c₀}` is connected (continuous image of `Ioo (0 : ℝ) (2 * π)`).
  have hC_conn : IsConnected ((univ : Set Circle) \ {c₀}) := by
    let g : ℝ → Circle := fun θ ↦ c₀ * Circle.exp θ
    have hg_cont : Continuous g := continuous_const.mul Circle.exp.continuous
    have himg : g '' Ioo (0 : ℝ) (2 * Real.pi) = (univ : Set Circle) \ {c₀} := by
      ext z; simp only [mem_image, mem_Ioo, mem_sdiff, mem_univ, mem_singleton_iff, true_and]
      constructor
      · rintro ⟨θ, ⟨h0, h2pi⟩, rfl⟩ hEq
        have hexp : Circle.exp θ = 1 := mul_left_cancel (show c₀ * Circle.exp θ = c₀ * 1 by
          simpa [g] using hEq)
        have hcexp : Complex.exp (θ * Complex.I) = 1 := congrArg Subtype.val hexp
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcexp
        have hk_real : θ = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re,
            Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
          linarith
        have hpos : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
        have hlt1 : (k : ℝ) < (1 : ℤ) := by push_cast; nlinarith [Real.pi_pos]
        have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp hpos
        have hk0 : k < 1 := Int.cast_lt.mp hlt1
        omega
      · intro hne
        let u : Circle := c₀⁻¹ * z
        have hu_ne : u ≠ 1 := fun h1 ↦ hne (by
          have := congrArg (c₀ * ·) h1; simpa [u] using this)
        let α : ℝ := Complex.arg (u : ℂ)
        have hu_exp : Circle.exp α = u := Subtype.ext (by
          change Complex.exp (α * Complex.I) = (u : ℂ)
          have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
          have hn : ‖(u : ℂ)‖ = 1 := by simp [u]
          rwa [hn, Complex.ofReal_one, one_mul] at h)
        rcases lt_trichotomy α 0 with hlt | heq | hgt
        · refine ⟨α + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ)], by linarith⟩, ?_⟩
          have hexp : Circle.exp (α + 2 * Real.pi) = Circle.exp α := Subtype.ext (by
            change Complex.exp (((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              Complex.exp (α * Complex.I)
            rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
              Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one])
          simp [g, hexp, hu_exp, u]
        · exfalso; apply hu_ne
          rw [← hu_exp, heq]; exact Subtype.ext (by simp)
        · refine ⟨α, ⟨hgt, by linarith [Complex.arg_le_pi (u : ℂ), Real.pi_pos]⟩, ?_⟩
          simp [g, hu_exp, u]
    rw [← himg]
    exact (isConnected_Ioo (mul_pos two_pos Real.pi_pos)).image g hg_cont.continuousOn
  have hI_conn : IsConnected (e '' ((univ : Set Circle) \ {c₀})) :=
    hC_conn.image e e.continuous.continuousOn
  have hI_eq : e '' ((univ : Set Circle) \ {c₀}) = (univ : Set (Icc a b)) \ {m} := by
    ext y; simp only [mem_image, mem_sdiff, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨z, hne, rfl⟩ hEq; exact hne (e.injective (hEq.trans (e.apply_symm_apply m).symm))
    · intro hne
      exact ⟨e.symm y, fun h ↦ hne (by rw [← e.apply_symm_apply y, h, e.apply_symm_apply]),
        e.apply_symm_apply y⟩
  rw [hI_eq] at hI_conn
  let U₁ : Set (Icc a b) := {y | (y : ℝ) < (a + b) / 2}
  let U₂ : Set (Icc a b) := {y | (a + b) / 2 < (y : ℝ)}
  have hU₁ : IsOpen U₁ := isOpen_Iio.preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := isOpen_Ioi.preimage continuous_subtype_val
  have hcov : (univ : Set (Icc a b)) \ {m} ⊆ U₁ ∪ U₂ := fun y hy ↦ by
    have hne : (y : ℝ) ≠ (a + b) / 2 := fun h ↦ hy.2 (Subtype.ext h)
    exact lt_or_gt_of_ne hne
  have h1 : (((univ : Set (Icc a b)) \ {m}) ∩ U₁).Nonempty :=
    ⟨⟨a, le_rfl, hab.le⟩, ⟨⟨mem_univ _, fun h ↦ by
        have := congrArg Subtype.val h; dsimp [m] at this; linarith⟩,
      show a < (a + b) / 2 by linarith⟩⟩
  have h2 : (((univ : Set (Icc a b)) \ {m}) ∩ U₂).Nonempty :=
    ⟨⟨b, hab.le, le_rfl⟩, ⟨⟨mem_univ _, fun h ↦ by
        have := congrArg Subtype.val h; dsimp [m] at this; linarith⟩,
      show (a + b) / 2 < b by linarith⟩⟩
  obtain ⟨y, -, hy1, hy2⟩ := hI_conn.isPreconnected U₁ U₂ hU₁ hU₂ hcov h1 h2
  linarith [show (y : ℝ) < (a + b) / 2 from hy1, show (a + b) / 2 < (y : ℝ) from hy2]

/-- Given a chart `φ : V ≃ₜ ball (0 : ℂ) 3` and a planar Jordan curve `J ⊆ ball (0 : ℂ) 3` whose
chart image `K = φ⁻¹(J)` avoids `P.graph.verts`, we can refine `P` (preserving `P.carrier`) so
that no single cell of `P'` contains `K`. -/
theorem SurfaceDiskPatch.exists_split_avoid_chart_jordan {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) {V : Set S} (φ : V ≃ₜ ball (0 : ℂ) 3)
    {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J) (hJ_ball : J ⊆ ball (0 : ℂ) 3)
    (havoid : Disjoint ((fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
      {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J}) (P.graph.verts : Set S)) :
    ∃ P' : SurfaceDiskPatch S,
      P'.carrier = P.carrier ∧
      ∀ C ∈ P'.cells, ¬ ((fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J}) ⊆ C := by
  classical
  let embV : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
  have hembV_cont : Continuous embV := continuous_subtype_val.comp φ.symm.continuous
  have hembV_inj : Injective embV := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  let K : Set S := embV '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J}
  -- Build a homeomorphism `eK : Circle ≃ₜ K`.
  have hK_homeo : Nonempty (Circle ≃ₜ K) := by
    obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
    let g : Circle → K := fun c ↦
      let w : ℂ := (eJ.symm c : ℂ)
      have hw_J : w ∈ J := (eJ.symm c).2
      have hw_ball : w ∈ ball (0 : ℂ) 3 := hJ_ball hw_J
      ⟨embV ⟨w, hw_ball⟩, ⟨⟨w, hw_ball⟩, hw_J, rfl⟩⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (hembV_cont.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp eJ.symm.continuous) _)) _
    have hg_bij : Bijective g := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨x, ⟨z, hzJ, hzx⟩⟩ ↦ ?_⟩
      · have hv : (g c₁ : S) = (g c₂ : S) := congrArg Subtype.val h
        have h0 := hembV_inj hv
        have hw : (eJ.symm c₁ : ℂ) = (eJ.symm c₂ : ℂ) :=
          congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) h0
        exact eJ.symm.injective (Subtype.ext hw)
      · refine ⟨eJ ⟨z.1, hzJ⟩, Subtype.ext ?_⟩
        change embV ⟨(eJ.symm (eJ ⟨z.1, hzJ⟩) : ℂ), _⟩ = x
        have h1 : (eJ.symm (eJ ⟨z.1, hzJ⟩) : ℂ) = z.1 :=
          congrArg Subtype.val (eJ.symm_apply_apply ⟨z.1, hzJ⟩)
        simpa only [← hzx] using congrArg embV (Subtype.ext h1)
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont⟩
  obtain ⟨eK⟩ := hK_homeo
  have hK_conn : IsConnected K := by
    have himg : (fun c : Circle ↦ (eK c : S)) '' univ = K := by
      ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨c, h⟩ ↦ h ▸ (eK c).2, fun hx ↦ ⟨eK.symm ⟨x, hx⟩, congrArg Subtype.val
        (eK.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rw [← himg]
    exact isConnected_univ.image _ (continuous_subtype_val.comp eK.continuous).continuousOn
  -- Step 1: `K` cannot be contained in `P.graph.locus`.
  have hK_not_locus : ¬ K ⊆ P.graph.locus := by
    intro hsub
    obtain ⟨x₀, hx₀K⟩ := hK_conn.nonempty
    obtain ⟨ed, hed, hx₀e⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hsub hx₀K)
    let rest : Set S := ⋃ e' ∈ P.graph.edges.erase ed, e'
    have hrest_cl : IsClosed rest :=
      isClosed_biUnion_finset fun _ he' ↦ P.graph.isClosed_edge (Finset.mem_erase.mp he').2
    have hK_cov : K ⊆ ed ∪ rest := fun x hxK ↦ by
      obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hsub hxK)
      by_cases hEq : e' = ed
      · exact Or.inl (hEq ▸ hxe')
      · exact Or.inr (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'⟩, hxe'⟩)
    have hK_disj : Disjoint K (ed ∩ rest) := by
      rw [disjoint_left]; rintro x hxK ⟨hxe, hxr⟩
      obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp hxr
      obtain ⟨hne, he'P⟩ := Finset.mem_erase.mp he'
      exact disjoint_left.mp havoid hxK (P.graph.edge_disj e' he'P ed hed hne ⟨hxe', hxe⟩)
    have hK_sub_ed : K ⊆ ed := by
      by_contra hnot
      obtain ⟨x₁, hx₁K, hx₁n⟩ := not_subset.mp hnot
      have hcov2 : K ⊆ edᶜ ∪ restᶜ := fun y hy ↦ by
        by_contra hboth; simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
        exact disjoint_left.mp hK_disj hy hboth
      obtain ⟨w, hwK, hwn1, hwn2⟩ := hK_conn.isPreconnected edᶜ restᶜ
        (P.graph.isClosed_edge hed).isOpen_compl hrest_cl.isOpen_compl hcov2
        ⟨x₁, hx₁K, hx₁n⟩ ⟨x₀, hx₀K, fun hr ↦ disjoint_left.mp hK_disj hx₀K ⟨hx₀e, hr⟩⟩
      exact (hK_cov hwK).elim hwn1 hwn2
    obtain ⟨a, _, b, _, _, γ, hγ_inj, rfl, _⟩ := P.graph.edge_arc ed hed
    let preK : Set I := γ ⁻¹' K
    have hemb_γ := γ.continuous.isClosedEmbedding hγ_inj
    have hpre_conn : IsConnected preK := by
      have himg : γ '' preK = K := image_preimage_eq_iff.mpr hK_sub_ed
      obtain ⟨t, ht⟩ : preK.Nonempty := by
        obtain ⟨x, hx⟩ := hK_conn.nonempty; obtain ⟨t, rfl⟩ := hK_sub_ed hx; exact ⟨t, hx⟩
      refine ⟨⟨t, ht⟩, (hemb_γ.isInducing.isPreconnected_image (s := preK)).mp ?_⟩
      rw [himg]; exact hK_conn.isPreconnected
    have hK_comp : IsCompact K := by
      have himg : (fun c : Circle ↦ (eK c : S)) '' univ = K := by
        ext x; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨c, h⟩ ↦ h ▸ (eK c).2, fun hx ↦ ⟨eK.symm ⟨x, hx⟩, congrArg Subtype.val
          (eK.apply_symm_apply ⟨x, hx⟩)⟩⟩
      rw [← himg]; exact isCompact_univ.image (continuous_subtype_val.comp eK.continuous)
    have hpre_comp : IsCompact preK := hemb_γ.isCompact_preimage hK_comp
    have hpre_real_conn : IsConnected ((Subtype.val : I → ℝ) '' preK) :=
      hpre_conn.image _ continuous_subtype_val.continuousOn
    have hpre_real_comp : IsCompact ((Subtype.val : I → ℝ) '' preK) :=
      hpre_comp.image continuous_subtype_val
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
      hpre_real_comp.exists_isMinOn hpre_real_conn.nonempty continuousOn_id
    obtain ⟨t₂, ht₂_mem, ht₂_max⟩ :=
      hpre_real_comp.exists_isMaxOn hpre_real_conn.nonempty continuousOn_id
    have hpre_eq : (Subtype.val : I → ℝ) '' preK = Icc t₁ t₂ :=
      Subset.antisymm (fun x hx ↦ ⟨ht₁_min hx, ht₂_max hx⟩)
        (hpre_real_conn.isPreconnected.Icc_subset ht₁_mem ht₂_mem)
    have ht12 : t₁ < t₂ := by
      rcases lt_or_eq_of_le (ht₁_min ht₂_mem) with hlt | heq
      · exact hlt
      · exfalso
        have hsing : ∀ x ∈ K, ∀ y ∈ K, x = y := fun x hx y hy ↦ by
          obtain ⟨s₁, rfl⟩ := hK_sub_ed hx; obtain ⟨s₂, rfl⟩ := hK_sub_ed hy
          have hs₁ : s₁.1 ∈ Icc t₁ t₂ := hpre_eq ▸ ⟨s₁, hx, rfl⟩
          have hs₂ : s₂.1 ∈ Icc t₁ t₂ := hpre_eq ▸ ⟨s₂, hy, rfl⟩
          have h12 : t₁ = t₂ := heq
          have : s₁ = s₂ := Subtype.ext (by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, h12])
          rw [this]
        have h1 : (eK 1 : S) = (eK (-1) : S) := hsing _ (eK 1).2 _ (eK (-1)).2
        have h2 : (1 : Circle) = -1 := eK.injective (Subtype.ext h1)
        have := congrArg Subtype.val h2; norm_num at this
    -- Build `Circle ≃ₜ Icc t₁ t₂` via `K ≃ₜ preK ≃ₜ Icc t₁ t₂`.
    let f_to : Circle → Icc t₁ t₂ := fun c ↦
      let x := (eK c : S)
      have hx : x ∈ range γ := hK_sub_ed (eK c).2
      let s : I := Classical.choose hx
      have hs : γ s = x := Classical.choose_spec hx
      ⟨s.1, hpre_eq ▸ ⟨s, show γ s ∈ K from hs.symm ▸ (eK c).2, rfl⟩⟩
    have hf_inj : Injective f_to := fun c₁ c₂ h ↦ by
      have h1 : (f_to c₁).1 = (f_to c₂).1 := congrArg Subtype.val h
      have hs : Classical.choose (hK_sub_ed (eK c₁).2) = Classical.choose (hK_sub_ed (eK c₂).2) :=
        Subtype.ext h1
      have hx : (eK c₁ : S) = (eK c₂ : S) := by
        rw [← Classical.choose_spec (hK_sub_ed (eK c₁).2),
          ← Classical.choose_spec (hK_sub_ed (eK c₂).2), hs]
      exact eK.injective (Subtype.ext hx)
    have hf_surj : Surjective f_to := fun ⟨y, hy⟩ ↦ by
      obtain ⟨s, hsK, rfl⟩ := hpre_eq.symm.subset hy
      refine ⟨eK.symm ⟨γ s, hsK⟩, Subtype.ext ?_⟩
      have hspec := Classical.choose_spec (hK_sub_ed (eK (eK.symm ⟨γ s, hsK⟩)).2)
      have heq : (eK (eK.symm ⟨γ s, hsK⟩) : S) = γ s :=
        congrArg Subtype.val (eK.apply_symm_apply ⟨γ s, hsK⟩)
      exact congrArg (Subtype.val : I → ℝ) (hγ_inj (hspec.trans heq))
    have hf_cont : Continuous f_to := by
      have hcomp_cont : Continuous (fun c : Circle ↦ Classical.choose (hK_sub_ed (eK c).2)) := by
        rw [hemb_γ.isInducing.continuous_iff]
        have hEq : (γ ∘ fun c : Circle ↦ Classical.choose (hK_sub_ed (eK c).2)) =
            fun c : Circle ↦ (eK c : S) := funext fun c ↦ Classical.choose_spec (hK_sub_ed (eK c).2)
        rw [hEq]; exact continuous_subtype_val.comp eK.continuous
      exact (continuous_subtype_val.comp hcomp_cont).subtype_mk _
    exact (not_homeomorph_circle_Icc ht12).false
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_to ⟨hf_inj, hf_surj⟩) hf_cont)
  -- Step 2: If no cell contains `K`, return `P`; otherwise split the unique cell containing `K`.
  by_cases hex : ∃ C ∈ P.cells, K ⊆ C
  · obtain ⟨C, hC, hKC⟩ := hex
    have huniq_C : ∀ D ∈ P.cells, K ⊆ D → D = C := fun D hD hKD ↦ by
      by_contra hne
      exact hK_not_locus fun x hx ↦ P.cell_disj D hD C hC hne ⟨hKD hx, hKC hx⟩
    obtain ⟨eC, heC_int, heC_fr, hfr_loc, -, -, -⟩ := P.cell_disk C hC
    let Γ : Set ℂ := (fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ)) '' {z | (eC z : S) ∈ K}
    have hΓ_sub_cb : Γ ⊆ closedBall (0 : ℂ) 1 := by rintro _ ⟨z, -, rfl⟩; exact z.2
    have hΓ_jordan : TauCeti.IsJordanCurve Γ := by
      rw [TauCeti.isJordanCurve_iff]
      let g : Circle → Γ := fun c ↦
        let z := eC.symm ⟨(eK c : S), hKC (eK c).2⟩
        ⟨z.1, ⟨z, by
          change (eC z : S) ∈ K
          have hEq : (eC z : S) = (eK c : S) := congrArg Subtype.val (eC.apply_symm_apply _)
          rw [hEq]; exact (eK c).2, rfl⟩⟩
      have hg_cont : Continuous g := Continuous.subtype_mk
        (continuous_subtype_val.comp (eC.symm.continuous.comp
          ((continuous_subtype_val.comp eK.continuous).subtype_mk _))) _
      have hg_bij : Bijective g := by
        refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨w, ⟨z, hzK, hzw⟩⟩ ↦ ?_⟩
        · have hv : (g c₁ : ℂ) = (g c₂ : ℂ) := congrArg Subtype.val h
          have hz : eC.symm ⟨(eK c₁ : S), hKC (eK c₁).2⟩ =
              eC.symm ⟨(eK c₂ : S), hKC (eK c₂).2⟩ := Subtype.ext hv
          have hCeq := eC.symm.injective hz
          exact eK.injective (Subtype.ext (congrArg (Subtype.val : C → S) hCeq))
        · refine ⟨eK.symm ⟨(eC z : S), hzK⟩, Subtype.ext ?_⟩
          change (eC.symm ⟨(eK (eK.symm ⟨(eC z : S), hzK⟩) : S), _⟩ : ℂ) = w
          have hval : (eK (eK.symm ⟨(eC z : S), hzK⟩) : S) = (eC z : S) :=
            congrArg (Subtype.val : K → S) (eK.apply_symm_apply ⟨(eC z : S), hzK⟩)
          have h1 : (⟨(eK (eK.symm ⟨(eC z : S), hzK⟩) : S),
              hKC (eK (eK.symm ⟨(eC z : S), hzK⟩)).2⟩ : C) = eC z := Subtype.ext hval
          rw [h1, eC.symm_apply_apply]; exact hzw
      exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont).symm⟩
    have hfill_sub : TauCeti.filledHull Γ ⊆ closedBall (0 : ℂ) 1 := by
      have hsph := TauCeti.isJordanCurve_sphere (c := (0 : ℂ)) (r := 1) one_pos
      have hcb_eq : (closedBall (0 : ℂ) 1)ᶜ = TauCeti.jordanOutside (sphere (0 : ℂ) 1) := by
        rw [← TauCeti.filledHull_sphere 0 zero_le_one]
        ext z; exact TauCeti.mem_jordanOutside_iff.symm
      have hcb_self : TauCeti.filledHull (closedBall (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
        TauCeti.filledHull_eq_self (hcb_eq ▸ hsph.isConnected_jordanOutside.isPreconnected)
          (hcb_eq ▸ hsph.not_isBounded_jordanOutside)
      exact hcb_self ▸ TauCeti.filledHull_mono hΓ_sub_cb
    obtain ⟨z₀, hz₀_in⟩ := hΓ_jordan.isConnected_jordanInside.nonempty
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
      have hsub_int : TauCeti.jordanInside Γ ⊆ interior (closedBall (0 : ℂ) 1) :=
        interior_maximal ((TauCeti.jordanInside_subset_filledHull Γ).trans hfill_sub)
          hΓ_jordan.isOpen_jordanInside
      have hz₀_int := hsub_int hz₀_in
      rwa [interior_closedBall (0 : ℂ) one_ne_zero] at hz₀_int
    have hz₀_im_sq : z₀.im ^ 2 < 1 := by
      have h1 : z₀.re ^ 2 + z₀.im ^ 2 < 1 := by
        have hlt := mem_ball_zero_iff.mp hz₀_ball
        have hns : ‖z₀‖ ^ 2 = z₀.re ^ 2 + z₀.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg z₀]
      nlinarith [sq_nonneg z₀.re]
    let xlen : ℝ := Real.sqrt (1 - z₀.im ^ 2)
    have hxlen_pos : 0 < xlen := Real.sqrt_pos.mpr (by linarith)
    have hxlen_sq : xlen ^ 2 = 1 - z₀.im ^ 2 := Real.sq_sqrt (by linarith)
    let L : I → ℂ := fun t ↦ ((-xlen + 2 * xlen * t.1 : ℝ) : ℂ) + (z₀.im : ℂ) * Complex.I
    have hL_cont : Continuous L :=
      (Complex.continuous_ofReal.comp (continuous_const.add
        (continuous_const.mul continuous_subtype_val))).add continuous_const
    have hL_re : ∀ t : I, (L t).re = -xlen + 2 * xlen * t.1 := fun t ↦ by simp [L]
    have hL_im : ∀ t : I, (L t).im = z₀.im := fun t ↦ by simp [L]
    have hL_inj : Injective L := fun s t h ↦ Subtype.ext (by
      have h1 := congrArg Complex.re h
      rw [hL_re, hL_re] at h1; nlinarith)
    have hL_normSq : ∀ t : I, ‖L t‖ ^ 2 = 1 - 4 * xlen ^ 2 * t.1 * (1 - t.1) := fun t ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, hL_re, hL_im]
      nlinarith [hxlen_sq]
    have hL_cb : ∀ t : I, L t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖L t‖ ^ 2 ≤ 1 := by
        rw [hL_normSq t]
        have hnn : 0 ≤ 4 * xlen ^ 2 * t.1 * (1 - t.1) := by
          have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
          have ht1 : (0 : ℝ) ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
          positivity
        linarith
      nlinarith [norm_nonneg (L t)]
    have hL0_sph : L 0 ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖L 0‖ ^ 2 = 1 := by rw [hL_normSq 0]; simp
      nlinarith [norm_nonneg (L 0)]
    have hL1_sph : L 1 ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖L 1‖ ^ 2 = 1 := by rw [hL_normSq 1]; simp
      nlinarith [norm_nonneg (L 1)]
    have hL_int : ∀ t ∈ Ioo (0 : I) 1, L t ∈ ball (0 : ℂ) 1 := fun t ⟨ht0, ht1⟩ ↦ by
      rw [mem_ball_zero_iff]
      have h0 : (0 : ℝ) < t.1 := ht0; have h1 : t.1 < 1 := ht1
      have hsq : ‖L t‖ ^ 2 < 1 := by
        rw [hL_normSq t]
        have hpos : 0 < 4 * xlen ^ 2 * t.1 * (1 - t.1) := by positivity
        linarith
      nlinarith [norm_nonneg (L t)]
    let u : S := (eC ⟨L 0, hL_cb 0⟩ : S)
    let v : S := (eC ⟨L 1, hL_cb 1⟩ : S)
    have huv : u ≠ v := fun h ↦ by
      have h01 := hL_inj (congrArg Subtype.val (eC.injective (Subtype.ext h)))
      have := congrArg Subtype.val h01; norm_num at this
    have hu_loc : u ∈ P.graph.locus := hfr_loc (heC_fr ▸ ⟨⟨L 0, hL_cb 0⟩, hL0_sph, rfl⟩)
    have hv_loc : v ∈ P.graph.locus := hfr_loc (heC_fr ▸ ⟨⟨L 1, hL_cb 1⟩, hL1_sph, rfl⟩)
    obtain ⟨P₁, hP₁_cells, hP₁_car, hP₁_verts, -, -⟩ :=
      P.exists_subdivide_finset {u, v} (by
        rw [Finset.coe_insert, Finset.coe_singleton]
        rintro x (rfl | rfl); exacts [hu_loc, hv_loc])
    have huV₁ : u ∈ P₁.graph.verts :=
      Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (Finset.mem_coe.mpr (by simp)))
    have hvV₁ : v ∈ P₁.graph.verts :=
      Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (Finset.mem_coe.mpr (by simp)))
    let δ : Path u v :=
      { toFun := fun t ↦ (eC ⟨L t, hL_cb t⟩ : S)
        continuous_toFun := (continuous_subtype_val.comp eC.continuous).comp
          (hL_cont.subtype_mk hL_cb)
        source' := rfl
        target' := rfl }
    have hδ_inj : Injective δ := fun s t h ↦
      hL_inj (congrArg Subtype.val (eC.injective (Subtype.ext h)))
    have hδ_int : δ '' Ioo (0 : I) 1 ⊆ interior C := by
      rintro _ ⟨t, ht, rfl⟩
      rw [← heC_int]; exact ⟨⟨L t, hL_cb t⟩, hL_int t ht, rfl⟩
    obtain ⟨P', C₁, C₂, -, -, hcells', hC₁_ne_C₂, _, _, hC₁C₂_un, hC₁C₂_inter, -, -, hcar', -⟩ :=
      P₁.exists_split_crosscut (hP₁_cells.symm ▸ hC) huV₁ hvV₁ huv δ hδ_inj hδ_int
    -- Find two points `w₁, w₂ ∈ Γ` with `w₁.im > z₀.im` and `w₂.im < z₀.im`.
    have hex_up : ∃ w₁ ∈ Γ, z₀.im < w₁.im := by
      let ray : I → ℂ := fun t ↦ z₀ + ((3 * t.1 : ℝ) : ℂ) * Complex.I
      have hray_cont : Continuous ray := continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul
          continuous_const)
      have h0_in : ray 0 ∈ TauCeti.jordanInside Γ := by simpa [ray] using hz₀_in
      have h1_out : ray 1 ∉ TauCeti.filledHull Γ := fun hmem ↦ by
        have hle := mem_closedBall_zero_iff.mp (hfill_sub hmem)
        have him : (ray 1).im = z₀.im + 3 := by simp [ray]
        have habs : |(ray 1).im| ≤ ‖ray 1‖ := Complex.abs_im_le_norm _
        have hz_im_gt : -1 < z₀.im := by nlinarith [hz₀_im_sq]
        have : 2 < (ray 1).im := by linarith
        linarith [le_abs_self (ray 1).im]
      by_contra hnone; push Not at hnone
      have hdisj : ∀ t : I, ray t ∉ Γ := fun t ht ↦ by
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · have : t = 0 := Subtype.ext ht0.symm
          exact (TauCeti.mem_jordanInside_iff.mp h0_in).2 (this ▸ ht)
        · have ht_pos : (0 : ℝ) < t.1 := ht0
          have him : (ray t).im = z₀.im + 3 * t.1 := by simp [ray]
          have : z₀.im < (ray t).im := by linarith
          linarith [hnone (ray t) ht]
      let U₁ := ray ⁻¹' TauCeti.jordanInside Γ
      let U₂ := ray ⁻¹' (TauCeti.filledHull Γ)ᶜ
      have hcov : (univ : Set I) ⊆ U₁ ∪ U₂ := fun t _ ↦ by
        by_cases hf : ray t ∈ TauCeti.filledHull Γ
        · exact Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hf, hdisj t⟩)
        · exact Or.inr hf
      obtain ⟨t, -, ht1, ht2⟩ := isConnected_univ.isPreconnected U₁ U₂
        (hΓ_jordan.isOpen_jordanInside.preimage hray_cont)
        (hΓ_jordan.isClosed.isClosed_filledHull.isOpen_compl.preimage hray_cont)
        hcov ⟨0, mem_univ _, h0_in⟩ ⟨1, mem_univ _, h1_out⟩
      exact ht2 (TauCeti.jordanInside_subset_filledHull Γ ht1)
    have hex_down : ∃ w₂ ∈ Γ, w₂.im < z₀.im := by
      let ray : I → ℂ := fun t ↦ z₀ - ((3 * t.1 : ℝ) : ℂ) * Complex.I
      have hray_cont : Continuous ray := continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul
          continuous_const)
      have h0_in : ray 0 ∈ TauCeti.jordanInside Γ := by simpa [ray] using hz₀_in
      have h1_out : ray 1 ∉ TauCeti.filledHull Γ := fun hmem ↦ by
        have hle := mem_closedBall_zero_iff.mp (hfill_sub hmem)
        have him : (ray 1).im = z₀.im - 3 := by simp [ray]
        have habs : |(ray 1).im| ≤ ‖ray 1‖ := Complex.abs_im_le_norm _
        have hz_im_lt : z₀.im < 1 := by nlinarith [hz₀_im_sq]
        have : (ray 1).im < -2 := by linarith
        linarith [neg_le_abs (ray 1).im]
      by_contra hnone; push Not at hnone
      have hdisj : ∀ t : I, ray t ∉ Γ := fun t ht ↦ by
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · have : t = 0 := Subtype.ext ht0.symm
          exact (TauCeti.mem_jordanInside_iff.mp h0_in).2 (this ▸ ht)
        · have ht_pos : (0 : ℝ) < t.1 := ht0
          have him : (ray t).im = z₀.im - 3 * t.1 := by simp [ray]
          have : (ray t).im < z₀.im := by linarith
          linarith [hnone (ray t) ht]
      let U₁ := ray ⁻¹' TauCeti.jordanInside Γ
      let U₂ := ray ⁻¹' (TauCeti.filledHull Γ)ᶜ
      have hcov : (univ : Set I) ⊆ U₁ ∪ U₂ := fun t _ ↦ by
        by_cases hf : ray t ∈ TauCeti.filledHull Γ
        · exact Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hf, hdisj t⟩)
        · exact Or.inr hf
      obtain ⟨t, -, ht1, ht2⟩ := isConnected_univ.isPreconnected U₁ U₂
        (hΓ_jordan.isOpen_jordanInside.preimage hray_cont)
        (hΓ_jordan.isClosed.isClosed_filledHull.isOpen_compl.preimage hray_cont)
        hcov ⟨0, mem_univ _, h0_in⟩ ⟨1, mem_univ _, h1_out⟩
      exact ht2 (TauCeti.jordanInside_subset_filledHull Γ ht1)
    obtain ⟨w₁, hw₁Γ, hw₁_im⟩ := hex_up
    obtain ⟨w₂, hw₂Γ, hw₂_im⟩ := hex_down
    -- Show `w₁, w₂` lie in opposite halves `C₁ \ C₂` and `C₂ \ C₁`.
    let Upos : Set (closedBall (0 : ℂ) 1) := {z | z₀.im < (z : ℂ).im}
    let Uneg : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ).im < z₀.im}
    have hUpos_conn : IsConnected Upos := by
      let pI : closedBall (0 : ℂ) 1 := ⟨Complex.I, by rw [mem_closedBall_zero_iff, Complex.norm_I]⟩
      have hi_mem : pI ∈ Upos := by
        change z₀.im < Complex.I.im; rw [Complex.I_im]; nlinarith [hz₀_im_sq]
      refine IsPathConnected.isConnected (F := Upos) ⟨pI, hi_mem, fun z hz ↦ ?_⟩
      let γ : Path pI z :=
        { toFun := fun t ↦ ⟨(1 - t.1 : ℝ) • Complex.I + t.1 • (z : ℂ),
            convex_closedBall (0 : ℂ) 1 pI.2 z.2 (sub_nonneg.mpr t.2.2) t.2.1
              (sub_add_cancel 1 t.1)⟩
          continuous_toFun := Continuous.subtype_mk
            (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)) _
          source' := Subtype.ext (by simp [pI])
          target' := Subtype.ext (by simp) }
      refine ⟨γ, fun t ↦ ?_⟩
      change z₀.im < ((1 - t.1 : ℝ) • Complex.I + t.1 • (z : ℂ)).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul]
      have hz' : z₀.im < (z : ℂ).im := hz
      have hi' : z₀.im < 1 := by nlinarith [hz₀_im_sq]
      have h1 : (1 - t.1) * z₀.im ≤ (1 - t.1) * 1 :=
        mul_le_mul_of_nonneg_left hi'.le (sub_nonneg.mpr t.2.2)
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; linarith
      · have h2' : t.1 * z₀.im < t.1 * (z : ℂ).im := mul_lt_mul_of_pos_left hz' ht0
        linarith
    have hUneg_conn : IsConnected Uneg := by
      let pmI : closedBall (0 : ℂ) 1 :=
        ⟨-Complex.I, by rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_I]⟩
      have hmi_mem : pmI ∈ Uneg := by
        change (-Complex.I).im < z₀.im; rw [Complex.neg_im, Complex.I_im]; nlinarith [hz₀_im_sq]
      refine IsPathConnected.isConnected (F := Uneg) ⟨pmI, hmi_mem, fun z hz ↦ ?_⟩
      let γ : Path pmI z :=
        { toFun := fun t ↦ ⟨(1 - t.1 : ℝ) • (-Complex.I) + t.1 • (z : ℂ),
            convex_closedBall (0 : ℂ) 1 pmI.2 z.2 (sub_nonneg.mpr t.2.2) t.2.1
              (sub_add_cancel 1 t.1)⟩
          continuous_toFun := Continuous.subtype_mk
            (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)) _
          source' := Subtype.ext (by simp [pmI])
          target' := Subtype.ext (by simp) }
      refine ⟨γ, fun t ↦ ?_⟩
      change ((1 - t.1 : ℝ) • (-Complex.I) + t.1 • (z : ℂ)).im < z₀.im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_im, Complex.I_re, Complex.I_im,
        mul_neg, mul_one, mul_zero, add_zero, zero_mul]
      have hz' : (z : ℂ).im < z₀.im := hz
      have hmi' : -1 < z₀.im := by nlinarith [hz₀_im_sq]
      have h1 : (1 - t.1) * (-1) ≤ (1 - t.1) * z₀.im :=
        mul_le_mul_of_nonneg_left hmi'.le (sub_nonneg.mpr t.2.2)
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; linarith
      · have h2' : t.1 * (z : ℂ).im < t.1 * z₀.im := mul_lt_mul_of_pos_left hz' ht0
        linarith
    let Q₁ : Set (closedBall (0 : ℂ) 1) := (fun z ↦ (eC z : S)) ⁻¹' (C₁ \ C₂)
    let Q₂ : Set (closedBall (0 : ℂ) 1) := (fun z ↦ (eC z : S)) ⁻¹' (C₂ \ C₁)
    have hC₁_mem : C₁ ∈ P'.cells := Finset.mem_coe.mp (hcells'.symm ▸ Or.inl rfl)
    have hC₂_mem : C₂ ∈ P'.cells := Finset.mem_coe.mp (hcells'.symm ▸ Or.inr (Or.inl rfl))
    have hQ₁_open : IsOpen Q₁ := by
      have hEq : Q₁ = (fun z ↦ (eC z : S)) ⁻¹' C₂ᶜ := by
        ext z; simp only [Q₁, mem_preimage, mem_sdiff, mem_compl_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hC₁C₂_un.symm.subset (eC z).2).resolve_right h, h⟩⟩
      rw [hEq]; exact (P'.isClosed_cell hC₂_mem).isOpen_compl.preimage
        (continuous_subtype_val.comp eC.continuous)
    have hQ₂_open : IsOpen Q₂ := by
      have hEq : Q₂ = (fun z ↦ (eC z : S)) ⁻¹' C₁ᶜ := by
        ext z; simp only [Q₂, mem_preimage, mem_sdiff, mem_compl_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hC₁C₂_un.symm.subset (eC z).2).resolve_left h, h⟩⟩
      rw [hEq]; exact (P'.isClosed_cell hC₁_mem).isOpen_compl.preimage
        (continuous_subtype_val.comp eC.continuous)
    have hQ_cov : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im ≠ z₀.im → z ∈ Q₁ ∪ Q₂ := fun z hne ↦ by
      have hnot_δ : (eC z : S) ∉ range δ := fun ⟨t, ht⟩ ↦ by
        have hzEq : (z : ℂ) = L t := congrArg Subtype.val (eC.injective (Subtype.ext ht.symm))
        exact hne (by rw [hzEq, hL_im])
      have hnot_inter : (eC z : S) ∉ C₁ ∩ C₂ := hC₁C₂_inter.symm ▸ hnot_δ
      rcases hC₁C₂_un.symm.subset (eC z).2 with h1 | h2
      · exact Or.inl ⟨h1, fun h2 ↦ hnot_inter ⟨h1, h2⟩⟩
      · exact Or.inr ⟨h2, fun h1 ↦ hnot_inter ⟨h1, h2⟩⟩
    have hQ_disj : Disjoint Q₁ Q₂ := disjoint_left.mpr fun z h1 h2 ↦ h1.2 h2.1
    have hside : ∀ U : Set (closedBall (0 : ℂ) 1), IsConnected U → U ⊆ Q₁ ∪ Q₂ → U ⊆ Q₁ ∨ U ⊆ Q₂ :=
      fun U hU hsub ↦ by
        by_contra hnot; push Not at hnot
        obtain ⟨a₁, ha₁, ha₁n⟩ := not_subset.mp hnot.1
        obtain ⟨a₂, ha₂, ha₂n⟩ := not_subset.mp hnot.2
        obtain ⟨w, -, hw1, hw2⟩ := hU.isPreconnected Q₁ Q₂ hQ₁_open hQ₂_open hsub
          ⟨a₂, ha₂, (hsub ha₂).resolve_right ha₂n⟩ ⟨a₁, ha₁, (hsub ha₁).resolve_left ha₁n⟩
        exact disjoint_left.mp hQ_disj hw1 hw2
    have hpos_sub : Upos ⊆ Q₁ ∪ Q₂ := fun z hz ↦ hQ_cov z (ne_of_gt hz)
    have hneg_sub : Uneg ⊆ Q₁ ∪ Q₂ := fun z hz ↦ hQ_cov z (ne_of_lt hz)
    have hQ₁_ne : Q₁.Nonempty := by
      obtain ⟨e₁, he₁B, -, -, -, -, hdisj₁⟩ := P'.cell_disk C₁ hC₁_mem
      have h0_int : (e₁ ⟨0, mem_closedBall_self zero_le_one⟩ : S) ∈ interior C₁ :=
        he₁B ▸ ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, rfl⟩
      have hxC : (e₁ ⟨0, mem_closedBall_self zero_le_one⟩ : S) ∈ C :=
        hC₁C₂_un ▸ Or.inl (interior_subset h0_int)
      let z := eC.symm ⟨(e₁ ⟨0, mem_closedBall_self zero_le_one⟩ : S), hxC⟩
      have hz_eq : (eC z : S) = (e₁ ⟨0, mem_closedBall_self zero_le_one⟩ : S) :=
        congrArg Subtype.val (eC.apply_symm_apply _)
      refine ⟨z, by change (eC z : S) ∈ C₁; rw [hz_eq]; exact interior_subset h0_int, fun h2 ↦
        disjoint_left.mp hdisj₁ h0_int (P'.cell_disj C₁ hC₁_mem C₂ hC₂_mem hC₁_ne_C₂
          ⟨interior_subset h0_int, hz_eq ▸ h2⟩)⟩
    have hQ₂_ne : Q₂.Nonempty := by
      obtain ⟨e₂, he₂B, -, -, -, -, hdisj₂⟩ := P'.cell_disk C₂ hC₂_mem
      have h0_int : (e₂ ⟨0, mem_closedBall_self zero_le_one⟩ : S) ∈ interior C₂ :=
        he₂B ▸ ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, rfl⟩
      have hxC : (e₂ ⟨0, mem_closedBall_self zero_le_one⟩ : S) ∈ C :=
        hC₁C₂_un ▸ Or.inr (interior_subset h0_int)
      let z := eC.symm ⟨(e₂ ⟨0, mem_closedBall_self zero_le_one⟩ : S), hxC⟩
      have hz_eq : (eC z : S) = (e₂ ⟨0, mem_closedBall_self zero_le_one⟩ : S) :=
        congrArg Subtype.val (eC.apply_symm_apply _)
      refine ⟨z, by change (eC z : S) ∈ C₂; rw [hz_eq]; exact interior_subset h0_int, fun h1 ↦
        disjoint_left.mp hdisj₂ h0_int (P'.cell_disj C₂ hC₂_mem C₁ hC₁_mem hC₁_ne_C₂.symm
          ⟨interior_subset h0_int, hz_eq ▸ h1⟩)⟩
    have hQ_sub_U : Q₁ ∪ Q₂ ⊆ Upos ∪ Uneg := by
      intro z hz
      by_contra hnot; simp only [mem_union, not_or, Upos, Uneg, mem_ofPred_eq, not_lt] at hnot
      have him_eq : (z : ℂ).im = z₀.im := le_antisymm hnot.1 hnot.2
      have hre_sq : (z : ℂ).re ^ 2 ≤ xlen ^ 2 := by
        have hn : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
        have hns : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
          have h1 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          nlinarith [norm_nonneg (z : ℂ)]
        rw [him_eq] at hns; linarith [hxlen_sq]
      have hre_le : |(z : ℂ).re| ≤ xlen := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hxlen_pos.le]; exact Real.sqrt_le_sqrt hre_sq
      let t : I := ⟨((z : ℂ).re + xlen) / (2 * xlen),
        div_nonneg (by linarith [(abs_le.mp hre_le).1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hre_le).2])⟩
      have hLt : L t = (z : ℂ) := by
        apply Complex.ext
        · rw [hL_re]; change -xlen + 2 * xlen * (((z : ℂ).re + xlen) / (2 * xlen)) = (z : ℂ).re
          field_simp [hxlen_pos.ne']; ring
        · rw [hL_im, him_eq]
      have hzδ : (eC z : S) ∈ range δ :=
        ⟨t, congrArg (fun w : closedBall (0 : ℂ) 1 ↦ (eC w : S)) (Subtype.ext hLt)⟩
      have hz_inter : (eC z : S) ∈ C₁ ∩ C₂ := hC₁C₂_inter.symm ▸ hzδ
      rcases hz with h1 | h2
      · exact h1.2 hz_inter.2
      · exact h2.2 hz_inter.1
    obtain ⟨z₁, hz₁K, hz₁_eq⟩ := hw₁Γ
    obtain ⟨z₂, hz₂K, hz₂_eq⟩ := hw₂Γ
    have hz₁_pos : z₁ ∈ Upos := by
      dsimp only at hz₁_eq; change z₀.im < (z₁ : ℂ).im; rw [hz₁_eq]; exact hw₁_im
    have hz₂_neg : z₂ ∈ Uneg := by
      dsimp only at hz₂_eq; change (z₂ : ℂ).im < z₀.im; rw [hz₂_eq]; exact hw₂_im
    have hnot_C₁ : ¬ K ⊆ C₁ := by
      rcases hside Upos hUpos_conn hpos_sub with hpos1 | hpos2
      · rcases hside Uneg hUneg_conn hneg_sub with hneg1 | hneg2
        · exfalso; obtain ⟨q, hq2⟩ := hQ₂_ne
          rcases hQ_sub_U (Or.inr hq2) with hp | hn
          · exact disjoint_left.mp hQ_disj (hpos1 hp) hq2
          · exact disjoint_left.mp hQ_disj (hneg1 hn) hq2
        · intro hsub; exact (hneg2 hz₂_neg).2 (hsub hz₂K)
      · intro hsub; exact (hpos2 hz₁_pos).2 (hsub hz₁K)
    have hnot_C₂ : ¬ K ⊆ C₂ := by
      rcases hside Upos hUpos_conn hpos_sub with hpos1 | hpos2
      · intro hsub; exact (hpos1 hz₁_pos).2 (hsub hz₁K)
      · rcases hside Uneg hUneg_conn hneg_sub with hneg1 | hneg2
        · intro hsub; exact (hneg1 hz₂_neg).2 (hsub hz₂K)
        · exfalso; obtain ⟨q, hq1⟩ := hQ₁_ne
          rcases hQ_sub_U (Or.inl hq1) with hp | hn
          · exact disjoint_left.mp hQ_disj hq1 (hpos2 hp)
          · exact disjoint_left.mp hQ_disj hq1 (hneg2 hn)
    refine ⟨P', hcar'.trans hP₁_car, fun D hD hKD ↦ ?_⟩
    have hD_mem : D = C₁ ∨ D = C₂ ∨ (D ∈ P.cells ∧ D ≠ C) := by
      have h1 := Set.ext_iff.mp hcells' D
      simp only [Finset.mem_coe, mem_insert_iff, mem_sdiff, mem_singleton_iff, hP₁_cells] at h1
      exact h1.mp hD
    rcases hD_mem with rfl | rfl | ⟨hDP, hDC⟩
    · exact hnot_C₁ hKD
    · exact hnot_C₂ hKD
    · exact hDC (huniq_C D hDP hKD)
  · push Not at hex
    exact ⟨P, rfl, hex⟩

end Homeomorph.MappingClassGroup
