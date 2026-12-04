module

public import PaperLib.Topology.SurfaceMappingClass.CuffBigon
public import PaperLib.Topology.SurfaceMappingClass.CuffDisjoint

import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy
import PaperLib.Topology.SurfaceMappingClass.CuffAnnulus
import PaperLib.Topology.SurfaceMappingClass.CuffPolygonal
import PaperLib.Topology.SurfaceMappingClass.SeamCollar

/-!
# Hyperbolic Cuff Transverse Approximation and Single-Cuff Straightening

This module completes the single-cuff straightening pipeline on closed hyperbolic surfaces `Γ \ ℍ`:

1. **Transverse periodic polygonal approximation inside a thin bicollar**
   (`TauCeti.UpperHalfPlane.exists_transversePeriodicCurve_in_bicollar`): inside the image of a thin
   open Fermi bicollar around a uniformly separated hyperbolic axis
   `L₀ = Set.range (geodesicLine h₀)`, constructs a `g₀`-periodic Klein-polygonal simple curve `C`
   satisfying `IsTransversePeriodicCurve Γ g₀ h₀ C`.
2. **Core-curve isotopy onto `C`**
   (`TauCeti.UpperHalfPlane.exists_equivariant_isotopy_transverse_geodesicLine`): projects
   `f.symm '' C` through `annulusProj h₀ τ₀` to a Jordan curve enclosing `0`, applies the planar
   annulus core-curve isotopy `TauCeti.exists_ambientIsotopy_complex_annulus_core`, lifts along the
   annular covering map, conjugates by `f`, and extends `Γ`-equivariantly via
   `stabilizedStripEquivariantIsotopy` to obtain an equivariant isotopy fixing `M` pointwise whose
   final image of `f '' L₀` is `C`.
3. **Full Single-Cuff Straightening Theorem**
   (`TauCeti.UpperHalfPlane.exists_equivariant_isotopy_fixing_geodesicLine`): composes
   `exists_equivariant_isotopy_transverse_geodesicLine`,
   `exists_equivariant_isotopy_disjoint_geodesicLine_of_transverse` (`CuffBigon`), and
   `exists_equivariant_isotopy_fixing_geodesicLine_of_disjoint` (`CuffDisjoint`) to isotope any
   `Γ`-equivariant self-homeomorphism `f : ℍ ≃ₜ ℍ` fixing `M` pointwise to one fixing `M ∪ L₀`
   (and hence every `γ • L₀`) pointwise.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Transverse Periodic Polygonal Approximation Inside a Thin Bicollar -/

section TransverseApprox

private lemma exists_bicollar_fundamental_arc
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    {w : ℝ} (hw : 0 < w) :
    ∃ (p₀ : ℍ) (t₀ : ℝ) (S_big : Finset Γ)
      (α : Path (kleinVal p₀) (kleinVal (g₀ • p₀))) (α_H : I → ℍ),
      (∀ γ : Γ, (γ • Set.range (geodesicLine h₀) ∩
          f '' (fermiCoord h₀ '' (Icc (t₀ - τ₀ / 4) (t₀ + 5 * τ₀ / 4) ×ˢ Icc (-w) w))).Nonempty →
        ∃ γ' ∈ S_big, γ • Set.range (geodesicLine h₀) = γ' • Set.range (geodesicLine h₀) ∧
          chordStart ((γ : PSL(2, ℝ)) * h₀) = chordStart ((γ' : PSL(2, ℝ)) * h₀) ∧
          chordEnd ((γ : PSL(2, ℝ)) * h₀) = chordEnd ((γ' : PSL(2, ℝ)) * h₀)) ∧
      (∀ γ : Γ, p₀ ∉ γ • Set.range (geodesicLine h₀)) ∧
      Continuous α_H ∧ Injective α_H ∧ (∀ s : I, kleinVal (α_H s) = α s) ∧
      α_H 0 = p₀ ∧ α_H 1 = g₀ • p₀ ∧
      (∀ z ∈ Set.range α_H,
        ((fermiCoord h₀).symm (f.symm z)).1 ∈ Ioo (t₀ - τ₀ / 4) (t₀ + 5 * τ₀ / 4) ∧
        ((fermiCoord h₀).symm (f.symm z)).2 ∈ Ioo (-w) w) ∧
      (g₀ • Set.range α_H) ∩ Set.range α_H = {g₀ • p₀} ∧
      (∀ k : ℤ, 2 ≤ |k| → Disjoint ((g₀ ^ k) • Set.range α_H) (Set.range α_H)) ∧
      (∀ γ ∈ S_big, (Set.range α ∩
        segment ℝ (chordStart ((γ : PSL(2, ℝ)) * h₀))
          (chordEnd ((γ : PSL(2, ℝ)) * h₀))).Finite) ∧
      (∀ γ ∈ S_big, ∀ z ∈ Set.range α_H, z ∈ γ • Set.range (geodesicLine h₀) →
        z ∈ f '' (fermiCoord h₀ '' (Ioo t₀ (t₀ + τ₀) ×ˢ Ioo (-w) w)) ∧
        ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
          TauCeti.cross2 (chordEnd ((γ : PSL(2, ℝ)) * h₀) - chordStart ((γ : PSL(2, ℝ)) * h₀))
            (u - chordStart ((γ : PSL(2, ℝ)) * h₀)) < 0 ∧
          0 < TauCeti.cross2 (chordEnd ((γ : PSL(2, ℝ)) * h₀) - chordStart ((γ : PSL(2, ℝ)) * h₀))
            (v - chordStart ((γ : PSL(2, ℝ)) * h₀)) ∧
          ball (kleinVal z) r ∩ Set.range α = ball (kleinVal z) r ∩ segment ℝ u v) := by
  classical
  set L₀ : Set ℍ := Set.range (geodesicLine h₀)
  have hf_symm_eq : ∀ (γ : Γ) (z : ℍ), f.symm (γ • z) = γ • f.symm z := fun γ z ↦
    f.injective (by rw [f.apply_symm_apply, hf_eq, f.apply_symm_apply])
  have hfermi_zpow : ∀ (k : ℤ) (z : ℍ),
      (fermiCoord h₀).symm (f.symm ((g₀ ^ k) • z)) =
        (((fermiCoord h₀).symm (f.symm z)).1 + k * τ₀, ((fermiCoord h₀).symm (f.symm z)).2) := by
    intro k z
    rcases hp : (fermiCoord h₀).symm (f.symm z) with ⟨t, r⟩
    have hzeq : fermiCoord h₀ (t, r) = f.symm z := by rw [← hp, Homeomorph.apply_symm_apply]
    rw [hf_symm_eq, ← hzeq]
    change (fermiCoord h₀).symm (((g₀ : PSL(2, ℝ)) ^ k) • fermiCoord h₀ (t, r)) = _
    rw [zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, Homeomorph.symm_apply_apply]
  -- Step 1: Pick `p₀` in a thin open box avoiding every `γ • L₀`
  set W₀ : Set ℍ := f '' (fermiCoord h₀ '' (Ioo (-τ₀ / 4) (τ₀ / 4) ×ˢ Ioo (-w) w))
  have hW₀_open : IsOpen W₀ :=
    f.isOpenMap _ ((fermiCoord h₀).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  set z_init : ℍ := f (fermiCoord h₀ (0, 0))
  have hz_init : z_init ∈ W₀ :=
    ⟨fermiCoord h₀ (0, 0), ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hw⟩⟩, rfl⟩, rfl⟩
  obtain ⟨r_init, hr_init, hb_init⟩ :=
    Metric.isOpen_iff.mp (isOpen_kleinVal_image hW₀_open) (kleinVal z_init) ⟨z_init, hz_init, rfl⟩
  have hcb_init : closedBall (kleinVal z_init) (r_init / 2) ⊆ kleinVal '' W₀ :=
    (closedBall_subset_ball (half_lt_self hr_init)).trans hb_init
  have hK_init_cpt : IsCompact (kleinVal ⁻¹' closedBall (kleinVal z_init) (r_init / 2)) := by
    have hsub_ball : closedBall (kleinVal z_init) (r_init / 2) ⊆ ball (0 : ℂ) 1 :=
      hcb_init.trans (by rintro _ ⟨z, -, rfl⟩; exact (kleinHomeomorph z).2)
    have hsub : IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹'
        closedBall (kleinVal z_init) (r_init / 2)) :=
      (isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
        (by rwa [Subtype.range_coe])).mpr (isCompact_closedBall _ _)
    exact kleinHomeomorph.isCompact_preimage.mpr hsub
  obtain ⟨S_init, hS_init⟩ := finite_axis_translates_inter_compact hτ₀ hg₀ hK_init_cpt
  let lines_init : Finset (ℂ × ℂ) :=
    S_init.image fun (γ : Γ) ↦ (chordStart ((γ : PSL(2, ℝ)) * h₀),
      chordEnd ((γ : PSL(2, ℝ)) * h₀) - chordStart ((γ : PSL(2, ℝ)) * h₀))
  obtain ⟨u₀, hu₀_ball, hu₀_avoid⟩ := TauCeti.exists_mem_ball_notMem_finset_lines
    (kleinVal z_init) (half_pos hr_init) lines_init fun l hl ↦ by
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hl
      exact sub_ne_zero.mpr (chordStart_ne_chordEnd _).symm
  obtain ⟨p₀, hp₀_W₀, hp₀_eq⟩ := hcb_init (ball_subset_closedBall hu₀_ball)
  have hp₀_not_L : ∀ γ : Γ, p₀ ∉ γ • L₀ := fun γ hmem ↦ by
    have hp₀_K : p₀ ∈ kleinVal ⁻¹' closedBall (kleinVal z_init) (r_init / 2) := by
      change kleinVal p₀ ∈ closedBall (kleinVal z_init) (r_init / 2)
      rw [hp₀_eq]; exact ball_subset_closedBall hu₀_ball
    obtain ⟨γ', hγ'S, heq, -, -⟩ := hS_init γ ⟨p₀, hmem, hp₀_K⟩
    have hmem' : u₀ ∈ openSegment ℝ (chordStart ((γ' : PSL(2, ℝ)) * h₀))
        (chordEnd ((γ' : PSL(2, ℝ)) * h₀)) := by
      rw [← hp₀_eq, ← kleinVal_smul_geodesicLine_range]
      exact ⟨p₀, heq ▸ hmem, rfl⟩
    rw [openSegment_eq_image'] at hmem'
    obtain ⟨s, -, hs⟩ := hmem'
    have hcr := hu₀_avoid (chordStart ((γ' : PSL(2, ℝ)) * h₀),
        chordEnd ((γ' : PSL(2, ℝ)) * h₀) - chordStart ((γ' : PSL(2, ℝ)) * h₀))
      (Finset.mem_image.mpr ⟨γ', hγ'S, rfl⟩)
    rw [← hs, add_sub_cancel_left] at hcr
    exact hcr (by simp [TauCeti.cross2_apply]; ring)
  rcases hpt₀ : (fermiCoord h₀).symm (f.symm p₀) with ⟨t₀, r₀⟩
  have hp₀_fermi : f (fermiCoord h₀ (t₀, r₀)) = p₀ := by
    rw [← hpt₀, Homeomorph.apply_symm_apply, f.apply_symm_apply]
  have hr₀_Ioo : r₀ ∈ Ioo (-w) w := by
    obtain ⟨_, ⟨⟨t', r'⟩, ⟨-, hr'⟩, rfl⟩, hEq⟩ := hp₀_W₀
    have h2 := (fermiCoord h₀).injective (f.injective (hEq.trans hp₀_fermi.symm))
    exact (Prod.mk.inj h2).2 ▸ hr'
  -- Step 2: Compact ambient box `K_big`, finite chord family `S_big`, and Klein-convex ball `K_p`
  set K_big : Set ℍ := f '' (fermiCoord h₀ '' (Icc (t₀ - τ₀ / 4) (t₀ + 5 * τ₀ / 4) ×ˢ Icc (-w) w))
  have hK_big_cpt : IsCompact K_big :=
    ((isCompact_Icc.prod isCompact_Icc).image (fermiCoord h₀).continuous).image f.continuous
  obtain ⟨S_big, hS_big⟩ := finite_axis_translates_inter_compact hτ₀ hg₀ hK_big_cpt
  set L_union : Set ℍ := ⋃ γ ∈ S_big, γ • L₀
  have hL_union_cl : IsClosed L_union :=
    S_big.finite_toSet.isClosed_biUnion fun γ _ ↦ by
      change IsClosed ((γ : PSL(2, ℝ)) • Set.range (geodesicLine h₀))
      rw [smul_geodesicLine_range]
      exact (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
  set N_p : Set ℍ := f '' (fermiCoord h₀ '' (Ioo (t₀ - τ₀ / 4) (t₀ + τ₀ / 4) ×ˢ Ioo (-w) w))
  have hNp_open : IsOpen N_p :=
    f.isOpenMap _ ((fermiCoord h₀).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  have hp₀_Np : p₀ ∈ N_p :=
    ⟨fermiCoord h₀ (t₀, r₀), ⟨(t₀, r₀), ⟨⟨by linarith, by linarith⟩, hr₀_Ioo⟩, rfl⟩, hp₀_fermi⟩
  have hp₀_not_Lu : p₀ ∉ L_union := by
    simp only [L_union, mem_iUnion]; rintro ⟨γ, -, hmem⟩; exact hp₀_not_L γ hmem
  obtain ⟨ρ_2, hρ_2, hball_ρ2⟩ :=
    Metric.isOpen_iff.mp (hNp_open.inter hL_union_cl.isOpen_compl) p₀ ⟨hp₀_Np, hp₀_not_Lu⟩
  set ρ_p : ℝ := ρ_2 / 2
  have hρ_p : 0 < ρ_p := half_pos hρ_2
  set K_p : Set ℍ := closedBall p₀ ρ_p
  have hKp_sub : K_p ⊆ N_p ∩ L_unionᶜ :=
    (closedBall_subset_ball (half_lt_self hρ_2)).trans hball_ρ2
  have hg₀_Kp_eq : g₀ • K_p = closedBall (g₀ • p₀) ρ_p := by
    ext z; simp only [mem_smul_set, K_p, mem_closedBall]; constructor
    · rintro ⟨x, hx, rfl⟩
      change dist ((g₀ : PSL(2, ℝ)) • x) ((g₀ : PSL(2, ℝ)) • p₀) ≤ ρ_p
      rwa [(isometry_smul ℍ (g₀ : PSL(2, ℝ))).dist_eq]
    · intro hz
      refine ⟨g₀⁻¹ • z, ?_, smul_inv_smul g₀ z⟩
      have h1 : dist ((g₀ : PSL(2, ℝ)) • (g₀⁻¹ • z)) ((g₀ : PSL(2, ℝ)) • p₀) ≤ ρ_p := by
        simpa [Subgroup.smul_def] using hz
      rwa [(isometry_smul ℍ (g₀ : PSL(2, ℝ))).dist_eq] at h1
  have hKp_fermi : ∀ z ∈ K_p,
      ((fermiCoord h₀).symm (f.symm z)).1 ∈ Ioo (t₀ - τ₀ / 4) (t₀ + τ₀ / 4) ∧
      ((fermiCoord h₀).symm (f.symm z)).2 ∈ Ioo (-w) w := fun z hz ↦ by
    obtain ⟨_, ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩, hEq⟩ := (hKp_sub hz).1
    have : (fermiCoord h₀).symm (f.symm z) = (t, r) := by
      rw [← hEq, f.symm_apply_apply, Homeomorph.symm_apply_apply]
    rw [this]; exact ⟨ht, hr⟩
  have hg₀Kp_fermi : ∀ z ∈ g₀ • K_p,
      ((fermiCoord h₀).symm (f.symm z)).1 ∈ Ioo (t₀ + 3 * τ₀ / 4) (t₀ + 5 * τ₀ / 4) ∧
      ((fermiCoord h₀).symm (f.symm z)).2 ∈ Ioo (-w) w := fun z ⟨x, hx, hxz⟩ ↦ by
    dsimp only at hxz
    have h1 := hfermi_zpow 1 x
    rw [zpow_one, Int.cast_one, one_mul, hxz] at h1
    have h2 := hKp_fermi x hx
    rw [h1]; exact ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, h2.2⟩
  have hKp_disj_g₀ : Disjoint K_p (g₀ • K_p) := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    linarith [(hKp_fermi z h1).1.2, (hg₀Kp_fermi z h2).1.1]
  have hKp_disj_L : ∀ γ : Γ, Disjoint K_p (γ • L₀) := fun γ ↦
    Set.disjoint_left.mpr fun z hzK hzL ↦ by
    have hz_big : z ∈ K_big := by
      have hf := hKp_fermi z hzK
      refine ⟨f.symm z, ⟨(fermiCoord h₀).symm (f.symm z),
        ⟨⟨hf.1.1.le, by linarith [hf.1.2]⟩, ⟨hf.2.1.le, hf.2.2.le⟩⟩,
        Homeomorph.apply_symm_apply _ _⟩, f.apply_symm_apply z⟩
    obtain ⟨γ', hγ'S, heq, -, -⟩ := hS_big γ ⟨z, hzL, hz_big⟩
    exact (hKp_sub hzK).2 (Set.mem_iUnion₂.mpr ⟨γ', hγ'S, heq ▸ hzL⟩)
  have hg₀Kp_disj_L : ∀ γ : Γ, Disjoint (g₀ • K_p) (γ • L₀) := fun γ ↦
    Set.disjoint_left.mpr fun z ⟨x, hxK, hxz⟩ hzL ↦ by
      dsimp only at hxz
      exact Set.disjoint_left.mp (hKp_disj_L (g₀⁻¹ * γ)) hxK
        (by rw [mul_smul]; exact ⟨z, hzL, by
          dsimp only; rw [← hxz, ← Subgroup.smul_def, inv_smul_smul]⟩)
  -- Step 3: Connected component `U_K` in Klein coordinates and exit points `a_bd`, `b_bd`
  set R_t₀ : Set ℍ := fermiCoord h₀ '' (Ioo t₀ (t₀ + τ₀) ×ˢ Ioo (-w) w)
  have hRt₀_open : IsOpen (f '' R_t₀) :=
    f.isOpenMap _ ((fermiCoord h₀).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  have hRt₀_fermi : ∀ z : ℍ, z ∈ f '' R_t₀ ↔
      ((fermiCoord h₀).symm (f.symm z)).1 ∈ Ioo t₀ (t₀ + τ₀) ∧
      ((fermiCoord h₀).symm (f.symm z)).2 ∈ Ioo (-w) w := fun z ↦
    ⟨by rintro ⟨_, ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩, rfl⟩; simp [ht, hr],
     fun ⟨ht, hr⟩ ↦ ⟨f.symm z, ⟨(fermiCoord h₀).symm (f.symm z), ⟨ht, hr⟩,
       Homeomorph.apply_symm_apply _ _⟩, f.apply_symm_apply z⟩⟩
  set V_R : Set ℍ := (f '' R_t₀) \ (K_p ∪ g₀ • K_p)
  have hVR_open : IsOpen V_R :=
    hRt₀_open.sdiff (isClosed_closedBall.union (hg₀_Kp_eq ▸ isClosed_closedBall))
  set γ_h : ℝ → ℍ := fun s ↦ f (fermiCoord h₀ (t₀ + s, r₀))
  have hγh_cont : Continuous γ_h :=
    f.continuous.comp ((fermiCoord h₀).continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_const))
  have hγh_0 : γ_h 0 = p₀ := by dsimp [γ_h]; rw [add_zero, hp₀_fermi]
  have hγh_τ₀ : γ_h τ₀ = g₀ • p₀ := by
    dsimp [γ_h]
    have h2 := zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀ 1 t₀ r₀
    rw [zpow_one, Int.cast_one, one_mul] at h2
    rw [← h2, ← Subgroup.smul_def, hf_eq, hp₀_fermi]
  set m_pt : ℍ := γ_h (τ₀ / 2)
  have hm_VR : m_pt ∈ V_R := by
    refine ⟨(hRt₀_fermi _).mpr ?_, fun h ↦ h.elim (fun h1 ↦ ?_) (fun h2 ↦ ?_)⟩
    · simp only [m_pt, γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact ⟨⟨by linarith, by linarith⟩, hr₀_Ioo⟩
    · have h1' := (hKp_fermi _ h1).1.2
      simp only [m_pt, γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply] at h1'; linarith
    · have h2' := (hg₀Kp_fermi _ h2).1.1
      simp only [m_pt, γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply] at h2'; linarith
  set U_K : Set ℂ := connectedComponentIn (kleinVal '' V_R) (kleinVal m_pt)
  have hUK_open : IsOpen U_K := (isOpen_kleinVal_image hVR_open).connectedComponentIn
  have hUK_conn : IsConnected U_K := isConnected_connectedComponentIn_iff.mpr ⟨m_pt, hm_VR, rfl⟩
  have hUK_sub_VR : U_K ⊆ kleinVal '' V_R := connectedComponentIn_subset _ _
  obtain ⟨s_a, hs_a_Ioo, ha_dist, ha_out⟩ := exists_closedBall_exit_param hγh_cont hρ_p
    (half_pos hτ₀) hγh_0 (fun h ↦ hm_VR.2 (Or.inl h))
  set a_bd : ℍ := γ_h s_a
  have ha_Kp : a_bd ∈ K_p := by change dist a_bd p₀ ≤ ρ_p; exact ha_dist.le
  obtain ⟨s_b', hs_b'_Ioo, hb_dist, hb_out'⟩ := exists_closedBall_exit_param
    (hγh_cont.comp (continuous_const.sub continuous_id)) hρ_p (half_pos hτ₀)
    (by simpa using hγh_τ₀) (fun h ↦ hm_VR.2 (Or.inr (by
      rw [hg₀_Kp_eq]; simpa [m_pt, show τ₀ - τ₀ / 2 = τ₀ / 2 by ring] using h)))
  set s_b : ℝ := τ₀ - s_b'
  set b_bd : ℍ := γ_h s_b
  have hs_b_Ioo : s_b ∈ Ioo (τ₀ / 2) τ₀ := ⟨by linarith [hs_b'_Ioo.2], by linarith [hs_b'_Ioo.1]⟩
  have hb_gKp : b_bd ∈ g₀ • K_p := by rw [hg₀_Kp_eq]; exact hb_dist.le
  have hseg_cl : ∀ {c₁ c₂ : ℝ} (h12 : c₁ < c₂),
      (∀ s ∈ Ioo c₁ c₂, γ_h s ∈ V_R) → (c₂ = τ₀ / 2 ∨ c₁ = τ₀ / 2) →
      kleinVal (γ_h c₁) ∈ closure U_K ∧ kleinVal (γ_h c₂) ∈ closure U_K := by
    intro c₁ c₂ h12 hIoo hMid
    have hsub : (kleinVal ∘ γ_h) '' Ioo c₁ c₂ ⊆ U_K := by
      rcases hMid with rfl | rfl
      · have hIoc : (kleinVal ∘ γ_h) '' Ioc c₁ (τ₀ / 2) ⊆ U_K :=
          (isPreconnected_Ioc.image (kleinVal ∘ γ_h)
            (continuous_kleinVal.comp hγh_cont).continuousOn).subset_connectedComponentIn
            ⟨τ₀ / 2, ⟨h12, le_rfl⟩, rfl⟩
            (by rintro _ ⟨s, hs, rfl⟩; rcases eq_or_lt_of_le hs.2 with rfl | hlt
                · exact ⟨m_pt, hm_VR, rfl⟩
                · exact ⟨γ_h s, hIoo s ⟨hs.1, hlt⟩, rfl⟩)
        exact (image_mono Ioo_subset_Ioc_self).trans hIoc
      · have hIco : (kleinVal ∘ γ_h) '' Ico (τ₀ / 2) c₂ ⊆ U_K :=
          (isPreconnected_Ico.image (kleinVal ∘ γ_h)
            (continuous_kleinVal.comp hγh_cont).continuousOn).subset_connectedComponentIn
            ⟨τ₀ / 2, ⟨le_rfl, h12⟩, rfl⟩
            (by rintro _ ⟨s, hs, rfl⟩; rcases eq_or_lt_of_le hs.1 with rfl | hlt
                · exact ⟨m_pt, hm_VR, rfl⟩
                · exact ⟨γ_h s, hIoo s ⟨hlt, hs.2⟩, rfl⟩)
        exact (image_mono Ioo_subset_Ico_self).trans hIco
    have hcl_im : (kleinVal ∘ γ_h) '' closure (Ioo c₁ c₂) ⊆ closure U_K :=
      (image_closure_subset_closure_image (continuous_kleinVal.comp hγh_cont)).trans
        (closure_mono hsub)
    rw [closure_Ioo h12.ne] at hcl_im
    exact ⟨hcl_im ⟨c₁, left_mem_Icc.mpr h12.le, rfl⟩, hcl_im ⟨c₂, right_mem_Icc.mpr h12.le, rfl⟩⟩
  have ha_cl : kleinVal a_bd ∈ closure U_K := (hseg_cl hs_a_Ioo.2 (fun s hs ↦
    ⟨(hRt₀_fermi _).mpr (by
        simp only [γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply]
        exact ⟨⟨by linarith [hs_a_Ioo.1, hs.1], by linarith [hs.2]⟩, hr₀_Ioo⟩),
     fun h ↦ h.elim (ha_out s ⟨hs.1, hs.2.le⟩) (fun h2 ↦ by
       have h2' := (hg₀Kp_fermi _ h2).1.1
       simp only [γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply] at h2'; linarith [hs.2])⟩)
    (Or.inl rfl)).1
  have hb_cl : kleinVal b_bd ∈ closure U_K := (hseg_cl hs_b_Ioo.1 (fun s hs ↦
    ⟨(hRt₀_fermi _).mpr (by
        simp only [γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply]
        exact ⟨⟨by linarith [hs.1], by linarith [hs.2, hs_b_Ioo.2]⟩, hr₀_Ioo⟩),
     fun h ↦ h.elim (fun h1 ↦ by
       have h1' := (hKp_fermi _ h1).1.2
       simp only [γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply] at h1'; linarith [hs.1])
       (fun h2 ↦ hb_out' (τ₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by
         rw [hg₀_Kp_eq] at h2; simpa [sub_sub_cancel] using h2))⟩)
    (Or.inr rfl)).2
  -- Step 4: Small Klein balls around `a_bd`, `b_bd` and direction separation at `g₀ • p₀`
  have hab_ne : a_bd ≠ b_bd := fun h ↦ Set.disjoint_left.mp hKp_disj_g₀ ha_Kp (h ▸ hb_gKp)
  have hg₀a_ne_b : g₀ • a_bd ≠ b_bd := fun h ↦ by
    have h1 := congrArg (fun z ↦ ((fermiCoord h₀).symm (f.symm z)).1) h
    have h2 := hfermi_zpow 1 a_bd; rw [zpow_one, Int.cast_one, one_mul] at h2; rw [h2] at h1
    simp only [a_bd, b_bd, γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply] at h1
    linarith [hs_a_Ioo.1, hs_b_Ioo.2]
  have ha_open_mem : a_bd ∈ (f '' R_t₀) ∩ (g₀ • K_p)ᶜ ∩ L_unionᶜ :=
    ⟨⟨(hRt₀_fermi _).mpr (by
        simp only [a_bd, γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply]
        exact ⟨⟨by linarith [hs_a_Ioo.1], by linarith [hs_a_Ioo.2]⟩, hr₀_Ioo⟩),
      Set.disjoint_left.mp hKp_disj_g₀ ha_Kp⟩, (hKp_sub ha_Kp).2⟩
  have hb_open_mem : b_bd ∈ (f '' R_t₀) ∩ K_pᶜ ∩ L_unionᶜ := by
    refine ⟨⟨(hRt₀_fermi _).mpr (by
        simp only [b_bd, γ_h, f.symm_apply_apply, Homeomorph.symm_apply_apply]
        exact ⟨⟨by linarith [hs_b_Ioo.1], by linarith [hs_b_Ioo.2]⟩, hr₀_Ioo⟩),
      Set.disjoint_right.mp hKp_disj_g₀ hb_gKp⟩, ?_⟩
    simp only [L_union, mem_compl_iff, mem_iUnion]; rintro ⟨γ, -, hmem⟩
    exact Set.disjoint_left.mp (hg₀Kp_disj_L γ) hb_gKp hmem
  obtain ⟨r_a', hr_a', hba'⟩ := Metric.isOpen_iff.mp
    (isOpen_kleinVal_image ((hRt₀_open.inter (hg₀_Kp_eq ▸ isClosed_closedBall).isOpen_compl).inter
      hL_union_cl.isOpen_compl)) (kleinVal a_bd) ⟨a_bd, ha_open_mem, rfl⟩
  obtain ⟨r_b', hr_b', hbb'⟩ := Metric.isOpen_iff.mp
    (isOpen_kleinVal_image ((hRt₀_open.inter isClosed_closedBall.isOpen_compl).inter
      hL_union_cl.isOpen_compl)) (kleinVal b_bd) ⟨b_bd, hb_open_mem, rfl⟩
  set d_ab : ℝ := dist (kleinVal a_bd) (kleinVal b_bd)
  have hd_ab : 0 < d_ab := dist_pos.mpr fun h ↦ hab_ne (kleinVal_injective h)
  set r_a : ℝ := min r_a' (d_ab / 3)
  set r_b : ℝ := min r_b' (d_ab / 3)
  have hr_a : 0 < r_a := lt_min hr_a' (by linarith)
  have hr_b : 0 < r_b := lt_min hr_b' (by linarith)
  have hba_sub : ball (kleinVal a_bd) r_a ⊆ kleinVal '' ((f '' R_t₀) ∩ (g₀ • K_p)ᶜ ∩ L_unionᶜ) :=
    (ball_subset_ball (min_le_left _ _)).trans hba'
  have hbb_sub : ball (kleinVal b_bd) r_b ⊆ kleinVal '' ((f '' R_t₀) ∩ K_pᶜ ∩ L_unionᶜ) :=
    (ball_subset_ball (min_le_left _ _)).trans hbb'
  have hBa_disj_Bb : Disjoint (ball (kleinVal a_bd) r_a) (ball (kleinVal b_bd) r_b) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      have hd1 : dist z (kleinVal a_bd) < d_ab / 3 :=
        lt_of_lt_of_le (mem_ball.mp h1) (min_le_right _ _)
      have hd2 : dist z (kleinVal b_bd) < d_ab / 3 :=
        lt_of_lt_of_le (mem_ball.mp h2) (min_le_right _ _)
      have htri := dist_triangle (kleinVal a_bd) z (kleinVal b_bd)
      rw [dist_comm (kleinVal a_bd) z] at htri; linarith
  obtain ⟨r_in_0, hr_in_0, hbin0⟩ := Metric.isOpen_iff.mp
    (isOpen_kleinVal_image (isOpen_ball (x := p₀) (ε := ρ_p))) (kleinVal p₀)
    ⟨p₀, mem_ball_self hρ_p, rfl⟩
  obtain ⟨δ_seg_a, hδ_seg_a, hseg_a_prop⟩ := exists_convex_ball_segment_subset
    (convex_image_kleinHomeomorph_closedBall p₀ ρ_p) hr_in_0 hr_a
    (hbin0.trans (image_mono ball_subset_closedBall)) ⟨a_bd, ha_Kp, rfl⟩
  obtain ⟨r_in_1, hr_in_1, hbin1⟩ := Metric.isOpen_iff.mp
    (isOpen_kleinVal_image (isOpen_ball (x := g₀ • p₀) (ε := ρ_p))) (kleinVal (g₀ • p₀))
    ⟨g₀ • p₀, mem_ball_self hρ_p, rfl⟩
  obtain ⟨δ_seg_b, hδ_seg_b, hseg_b_prop⟩ := exists_convex_ball_segment_subset
    (convex_image_kleinHomeomorph_closedBall (g₀ • p₀) ρ_p) hr_in_1 hr_b
    (hbin1.trans (image_mono ball_subset_closedBall)) ⟨b_bd, hg₀_Kp_eq ▸ hb_gKp, rfl⟩
  set q : ℂ := kleinVal (g₀ • p₀)
  have hg₀a_dist : dist (g₀ • a_bd) (g₀ • p₀) = ρ_p := by
    change dist ((g₀ : PSL(2, ℝ)) • a_bd) ((g₀ : PSL(2, ℝ)) • p₀) = ρ_p
    rw [(isometry_smul ℍ (g₀ : PSL(2, ℝ))).dist_eq]; exact ha_dist
  obtain ⟨hka_ne_q, hkb_ne_q, hdir_ne⟩ :=
    unit_dir_ne_of_sphere_ne hρ_p hg₀a_dist hb_dist hg₀a_ne_b
  let dirFn : ℂ → ℂ := fun w ↦ (‖w - q‖⁻¹ : ℝ) • (w - q)
  have hdir_cont : ∀ w : ℂ, w ≠ q → ContinuousAt dirFn w := fun w hw ↦
    ((continuousAt_id.sub continuousAt_const).norm.inv₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))).smul (continuousAt_id.sub continuousAt_const)
  let g₀K : ℍ → ℂ := fun z ↦ kleinVal (g₀ • z)
  have hg₀K_cont : Continuous g₀K := continuous_kleinVal.comp (continuous_const_smul g₀)
  let dirA : ball (0 : ℂ) 1 → ℂ := fun u ↦ dirFn (g₀K (kleinHomeomorph.symm u))
  set ε_dir : ℝ := dist (dirFn (kleinVal (g₀ • a_bd))) (dirFn (kleinVal b_bd)) / 3
  have hε_dir : 0 < ε_dir := div_pos (dist_pos.mpr hdir_ne) (by norm_num)
  have hdirA_open : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
      {u : ball (0 : ℂ) 1 | g₀K (kleinHomeomorph.symm u) ≠ q ∧
        dist (dirA u) (dirFn (kleinVal (g₀ • a_bd))) < ε_dir}) := by
    refine isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_iff_mem_nhds.mpr ?_)
    rintro u ⟨hu_ne, hu_d⟩
    let gU : ball (0 : ℂ) 1 → ℂ := fun v ↦ g₀K (kleinHomeomorph.symm v)
    have hg_cont : Continuous gU := hg₀K_cont.comp kleinHomeomorph.symm.continuous
    have h1 : {v : ball (0 : ℂ) 1 | gU v ≠ q} ∈ 𝓝 u :=
      (isClosed_singleton.isOpen_compl.preimage hg_cont).mem_nhds hu_ne
    have h2 : dirA ⁻¹' ball (dirFn (kleinVal (g₀ • a_bd))) ε_dir ∈ 𝓝 u :=
      ((hdir_cont (gU u) hu_ne).comp (f := gU) hg_cont.continuousAt).preimage_mem_nhds
        (isOpen_ball.mem_nhds hu_d)
    exact Filter.inter_mem h1 h2
  obtain ⟨δ_dir_a, hδ_dir_a, hdir_a_ball⟩ := Metric.isOpen_iff.mp hdirA_open (kleinVal a_bd)
    ⟨kleinHomeomorph a_bd, ⟨by simpa [g₀K] using hka_ne_q, by simp [dirA, g₀K, hε_dir]⟩, rfl⟩
  have hdirB_open : IsOpen {w : ℂ | w ≠ q ∧ dist (dirFn w) (dirFn (kleinVal b_bd)) < ε_dir} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro w ⟨hw_ne, hw_d⟩
    exact Filter.inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hw_ne)
      ((hdir_cont w hw_ne).preimage_mem_nhds (isOpen_ball.mem_nhds hw_d))
  obtain ⟨δ_dir_b, hδ_dir_b, hdir_b_ball⟩ := Metric.isOpen_iff.mp hdirB_open (kleinVal b_bd)
    ⟨hkb_ne_q, by simp [hε_dir]⟩
  set δ_a := min (min r_a δ_seg_a) δ_dir_a
  set δ_b := min (min r_b δ_seg_b) δ_dir_b
  obtain ⟨a₁_c, ha₁_UK, ha₁_dist⟩ :=
    Metric.mem_closure_iff.mp ha_cl δ_a (lt_min (lt_min hr_a hδ_seg_a) hδ_dir_a)
  obtain ⟨b₁_c, hb₁_UK, hb₁_dist⟩ :=
    Metric.mem_closure_iff.mp hb_cl δ_b (lt_min (lt_min hr_b hδ_seg_b) hδ_dir_b)
  rw [dist_comm] at ha₁_dist hb₁_dist
  have ha₁_Ba : a₁_c ∈ ball (kleinVal a_bd) r_a :=
    lt_of_lt_of_le ha₁_dist ((min_le_left _ _).trans (min_le_left _ _))
  have hb₁_Bb : b₁_c ∈ ball (kleinVal b_bd) r_b :=
    lt_of_lt_of_le hb₁_dist ((min_le_left _ _).trans (min_le_left _ _))
  have ha₁b₁_ne : a₁_c ≠ b₁_c := fun h ↦
    Set.disjoint_left.mp hBa_disj_Bb ha₁_Ba (h ▸ hb₁_Bb)
  obtain ⟨a₁, -, ha₁_eq⟩ := hUK_sub_VR ha₁_UK
  obtain ⟨b₁, -, hb₁_eq⟩ := hUK_sub_VR hb₁_UK
  have hseg_a_sub : segment ℝ (kleinVal p₀) a₁_c ⊆ kleinVal '' K_p ∪ ball (kleinVal a_bd) r_a :=
    hseg_a_prop a₁_c (lt_of_lt_of_le ha₁_dist ((min_le_left _ _).trans (min_le_right _ _)))
  have hseg_b_sub : segment ℝ b₁_c q ⊆ kleinVal '' (g₀ • K_p) ∪ ball (kleinVal b_bd) r_b := by
    rw [segment_symm, hg₀_Kp_eq]
    exact hseg_b_prop b₁_c (lt_of_lt_of_le hb₁_dist ((min_le_left _ _).trans (min_le_right _ _)))
  have hseg_disj : Disjoint (segment ℝ (kleinVal p₀) a₁_c) (segment ℝ b₁_c q) := by
    refine Set.disjoint_left.mpr fun w h1 h2 ↦ ?_
    rcases hseg_a_sub h1 with ⟨x, hx, rfl⟩ | h1B <;> rcases hseg_b_sub h2 with ⟨y, hy, hEq⟩ | h2B
    · exact Set.disjoint_left.mp hKp_disj_g₀ hx (kleinVal_injective hEq ▸ hy)
    · obtain ⟨y, ⟨⟨-, hyK⟩, -⟩, hEq⟩ := hbb_sub h2B; exact hyK (kleinVal_injective hEq ▸ hx)
    · obtain ⟨x, ⟨⟨-, hxgK⟩, -⟩, hEqx⟩ := hba_sub h1B
      exact hxgK (kleinVal_injective (hEqx.trans hEq.symm) ▸ hy)
    · exact Set.disjoint_left.mp hBa_disj_Bb h1B h2B
  have hg₀seg_inter : segment ℝ q (kleinVal (g₀ • a₁)) ∩ segment ℝ q b₁_c = {q} := by
    obtain ⟨ua, ⟨hua_ne, hua_d⟩, hua_eq⟩ :=
      hdir_a_ball (lt_of_lt_of_le ha₁_dist (min_le_right _ _))
    have hua_a₁ : kleinHomeomorph.symm ua = a₁ := kleinVal_injective <| by
      rw [kleinVal_def, kleinHomeomorph.apply_symm_apply, hua_eq, ha₁_eq]
    obtain ⟨hb_ne, hb_d⟩ := hdir_b_ball (lt_of_lt_of_le hb₁_dist (min_le_right _ _))
    refine segment_inter_segment_eq_singleton_of_unit_ne (by rwa [← hua_a₁]) hb_ne fun heq ↦ ?_
    have heq' : dirFn (kleinVal (g₀ • a₁)) = dirFn b₁_c := heq
    have h1 : dist (dirFn (kleinVal (g₀ • a₁))) (dirFn (kleinVal (g₀ • a_bd))) < ε_dir := by
      simpa [dirA, g₀K, hua_a₁] using hua_d
    have htri := dist_triangle (dirFn (kleinVal (g₀ • a_bd))) (dirFn b₁_c) (dirFn (kleinVal b_bd))
    rw [← heq'] at htri hb_d
    rw [dist_comm (dirFn (kleinVal (g₀ • a_bd))) (dirFn (kleinVal (g₀ • a₁)))] at htri
    have h3 : 3 * ε_dir = dist (dirFn (kleinVal (g₀ • a_bd))) (dirFn (kleinVal b_bd)) := by
      dsimp only [ε_dir]; ring
    linarith
  -- Step 5: Transverse polygonal path `P` in `U_K`, shortcut arc `α`, and lift `α_H`
  let L_fin : Finset (ℂ × ℂ) :=
    S_big.image fun (γ : Γ) ↦ (chordStart ((γ : PSL(2, ℝ)) * h₀), chordEnd ((γ : PSL(2, ℝ)) * h₀))
  have hL_nondeg : ∀ s ∈ L_fin, s.1 ≠ s.2 := fun s hs ↦ by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hs; exact chordStart_ne_chordEnd _
  have hseg_avoid_L : ∀ (s : ℂ × ℂ), s ∈ L_fin →
      Disjoint (segment ℝ (kleinVal p₀) a₁_c) (segment ℝ s.1 s.2) ∧
      Disjoint (segment ℝ b₁_c q) (segment ℝ s.1 s.2) := by
    intro s hs; obtain ⟨γ, hγS, rfl⟩ := Finset.mem_image.mp hs
    have hcheck : ∀ z : ℍ, z ∉ L_union →
        kleinVal z ∉ segment ℝ (chordStart ((γ : PSL(2, ℝ)) * h₀))
          (chordEnd ((γ : PSL(2, ℝ)) * h₀)) := fun z hzLu hzS ↦ by
      have hopen := mem_openSegment_of_mem_ball_inter_chord _ (kleinHomeomorph z).2 hzS
      rw [← kleinVal_smul_geodesicLine_range] at hopen
      obtain ⟨y, hy, hyEq⟩ := hopen
      exact hzLu (Set.mem_iUnion₂.mpr ⟨γ, hγS, kleinVal_injective hyEq ▸ hy⟩)
    refine ⟨Set.disjoint_left.mpr fun w hw1 hwS ↦ ?_, Set.disjoint_left.mpr fun w hw2 hwS ↦ ?_⟩
    · rcases hseg_a_sub hw1 with ⟨z, hzK, rfl⟩ | hwB
      · exact hcheck z (hKp_sub hzK).2 hwS
      · obtain ⟨z, ⟨-, hzLu⟩, rfl⟩ := hba_sub hwB; exact hcheck z hzLu hwS
    · rcases hseg_b_sub hw2 with ⟨z, hzgK, rfl⟩ | hwB
      · exact Set.disjoint_left.mp (hg₀Kp_disj_L γ) hzgK <| by
          have hopen := mem_openSegment_of_mem_ball_inter_chord _ (kleinHomeomorph z).2 hwS
          rw [← kleinVal_smul_geodesicLine_range] at hopen
          obtain ⟨y, hy, hyEq⟩ := hopen; exact kleinVal_injective hyEq ▸ hy
      · obtain ⟨z, ⟨-, hzLu⟩, rfl⟩ := hbb_sub hwB; exact hcheck z hzLu hwS
  obtain ⟨P, hPs, hP0, hP1, hPtr, -, hP_cr, hP_fin, hP_vert⟩ :=
    exists_simple_polygonalPath_transverse_vertices hUK_open hUK_conn ha₁_UK hb₁_UK ha₁b₁_ne
      L_fin hL_nondeg
      (fun s hs hmem ↦ Set.disjoint_left.mp (hseg_avoid_L s hs).1 (right_mem_segment ℝ _ _) hmem)
      (fun s hs hmem ↦ Set.disjoint_left.mp (hseg_avoid_L s hs).2 (left_mem_segment ℝ _ _) hmem)
  have hp₀_not_P : kleinVal p₀ ∉ P.trace := fun h ↦ by
    obtain ⟨z, ⟨-, hz_out⟩, hzEq⟩ := hUK_sub_VR (hPtr h)
    exact hz_out (Or.inl (kleinVal_injective hzEq ▸ mem_closedBall_self hρ_p.le))
  have hq_not_P : q ∉ P.trace := fun h ↦ by
    obtain ⟨z, ⟨-, hz_out⟩, hzEq⟩ := hUK_sub_VR (hPtr h)
    exact hz_out (Or.inr (kleinVal_injective hzEq ▸ (hg₀_Kp_eq ▸ mem_closedBall_self hρ_p.le)))
  obtain ⟨α, hα_inj, hα_sub, hα_fin, hα_loc⟩ :=
    exists_shortcut_periodic_arc L_fin hseg_disj (fun s hs ↦ (hseg_avoid_L s hs).1)
      (fun s hs ↦ (hseg_avoid_L s hs).2) P hPs hP0 hP1 hp₀_not_P hq_not_P hP_cr hP_fin hP_vert
  have hα_sub_ball : ∀ s : I, α s ∈ ball (0 : ℂ) 1 := fun s ↦ by
    rcases hα_sub (mem_range_self s) with (hL | hM) | hR
    · rcases hseg_a_sub hL with ⟨z, -, hEq⟩ | hB
      · exact hEq ▸ (kleinHomeomorph z).2
      · obtain ⟨z, -, hEq⟩ := hba_sub hB; exact hEq ▸ (kleinHomeomorph z).2
    · obtain ⟨z, -, hEq⟩ := hUK_sub_VR (hPtr hM); exact hEq ▸ (kleinHomeomorph z).2
    · rcases hseg_b_sub hR with ⟨z, -, hEq⟩ | hB
      · exact hEq ▸ (kleinHomeomorph z).2
      · obtain ⟨z, -, hEq⟩ := hbb_sub hB; exact hEq ▸ (kleinHomeomorph z).2
  let α_H : I → ℍ := fun s ↦ kleinHomeomorph.symm ⟨α s, hα_sub_ball s⟩
  have hαH_cont : Continuous α_H :=
    kleinHomeomorph.symm.continuous.comp (α.continuous.subtype_mk hα_sub_ball)
  have hαH_inj : Injective α_H := fun s₁ s₂ h ↦
    hα_inj (congrArg Subtype.val (kleinHomeomorph.symm.injective h))
  have hαH_kv : ∀ s : I, kleinVal (α_H s) = α s := fun s ↦ by
    simp [α_H, kleinVal_def, kleinHomeomorph.apply_symm_apply]
  have hαH_0 : α_H 0 = p₀ := kleinVal_injective (by rw [hαH_kv, α.source])
  have hαH_1 : α_H 1 = g₀ • p₀ := kleinVal_injective (by rw [hαH_kv, α.target])
  have hαH_sub : Set.range α_H ⊆ K_p ∪ (f '' R_t₀) ∪ (g₀ • K_p) := by
    rintro _ ⟨s, rfl⟩
    have hα_s : kleinVal (α_H s) ∈ Set.range α := by rw [hαH_kv s]; exact mem_range_self s
    rcases hα_sub hα_s with (hL | hM) | hR
    · rcases hseg_a_sub hL with ⟨z, hz, hEq⟩ | hB
      · exact Or.inl (Or.inl (kleinVal_injective hEq ▸ hz))
      · obtain ⟨z, ⟨⟨hzR, -⟩, -⟩, hEq⟩ := hba_sub hB
        exact Or.inl (Or.inr (kleinVal_injective hEq ▸ hzR))
    · obtain ⟨z, ⟨hzR, -⟩, hEq⟩ := hUK_sub_VR (hPtr hM)
      exact Or.inl (Or.inr (kleinVal_injective hEq ▸ hzR))
    · rcases hseg_b_sub hR with ⟨z, hz, hEq⟩ | hB
      · exact Or.inr (kleinVal_injective hEq ▸ hz)
      · obtain ⟨z, ⟨⟨hzR, -⟩, -⟩, hEq⟩ := hbb_sub hB
        exact Or.inl (Or.inr (kleinVal_injective hEq ▸ hzR))
  have hαH_fermi : ∀ z ∈ Set.range α_H,
      ((fermiCoord h₀).symm (f.symm z)).1 ∈ Ioo (t₀ - τ₀ / 4) (t₀ + 5 * τ₀ / 4) ∧
      ((fermiCoord h₀).symm (f.symm z)).2 ∈ Ioo (-w) w := fun z hz ↦ by
    rcases hαH_sub hz with (h1 | h2) | h3
    · have hf := hKp_fermi z h1; exact ⟨⟨hf.1.1, by linarith [hf.1.2]⟩, hf.2⟩
    · have hf := (hRt₀_fermi z).mp h2; exact ⟨⟨by linarith [hf.1.1], by linarith [hf.1.2]⟩, hf.2⟩
    · have hf := hg₀Kp_fermi z h3; exact ⟨⟨by linarith [hf.1.1], hf.1.2⟩, hf.2⟩
  have hαH_far : ∀ k : ℤ, 2 ≤ |k| → Disjoint ((g₀ ^ k) • Set.range α_H) (Set.range α_H) := by
    intro k hk; refine Set.disjoint_left.mpr fun z ⟨x, hx, hxz⟩ hz ↦ ?_
    dsimp only at hxz
    have h1 := hαH_fermi x hx; have h2 := hαH_fermi z hz
    have hsh := hfermi_zpow k x; rw [hxz] at hsh
    have hfst : ((fermiCoord h₀).symm (f.symm z)).1 =
        ((fermiCoord h₀).symm (f.symm x)).1 + k * τ₀ := by rw [hsh]
    rcases le_or_gt 0 k with hk0 | hk0
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        have : (2 : ℤ) ≤ k := by rw [abs_of_nonneg hk0] at hk; exact hk
        exact_mod_cast this
      nlinarith [h1.1.1, h2.1.2]
    · have hk2 : (k : ℝ) ≤ -2 := by
        have : k ≤ -2 := by rw [abs_of_neg hk0] at hk; omega
        exact_mod_cast this
      nlinarith [h1.1.2, h2.1.1]
  have hαH_adj : (g₀ • Set.range α_H) ∩ Set.range α_H = {g₀ • p₀} := by
    refine Subset.antisymm (fun z ⟨⟨x, hx, hxz⟩, hz⟩ ↦ ?_) (by
      rintro _ rfl; exact ⟨⟨p₀, ⟨0, hαH_0⟩, rfl⟩, ⟨1, hαH_1⟩⟩)
    dsimp only at hxz
    have hsh := hfermi_zpow 1 x; rw [zpow_one, Int.cast_one, one_mul, hxz] at hsh
    have hfst : ((fermiCoord h₀).symm (f.symm z)).1 =
        ((fermiCoord h₀).symm (f.symm x)).1 + τ₀ := by rw [hsh]
    have hx_not_VR : x ∉ V_R := fun hxV ↦ by
      have hxR := (hRt₀_fermi x).mp hxV.1
      rcases hαH_sub hz with (h1 | h2) | h3
      · linarith [(hKp_fermi z h1).1.2, hxR.1.1]
      · linarith [((hRt₀_fermi z).mp h2).1.2, hxR.1.1]
      · obtain ⟨y, hy, hyEq⟩ := h3; dsimp only at hyEq
        have hyx : y = x := by rw [← inv_smul_smul g₀ y, ← inv_smul_smul g₀ x, hyEq, hxz]
        exact hxV.2 (Or.inl (hyx ▸ hy))
    have hz_not_VR : z ∉ V_R := fun hzV ↦ by
      have hzR := (hRt₀_fermi z).mp hzV.1
      rcases hαH_sub hx with (h1 | h2) | h3
      · exact hzV.2 (Or.inr ⟨x, h1, hxz⟩)
      · linarith [((hRt₀_fermi x).mp h2).1.1, hzR.1.2]
      · linarith [(hg₀Kp_fermi x h3).1.1, hzR.1.2]
    have hx_in_α : kleinVal x ∈ Set.range α := by
      obtain ⟨s, rfl⟩ := hx; rw [hαH_kv s]; exact mem_range_self s
    have hz_in_α : kleinVal z ∈ Set.range α := by
      obtain ⟨s, rfl⟩ := hz; rw [hαH_kv s]; exact mem_range_self s
    have hx_seg : kleinVal x ∈ segment ℝ (kleinVal p₀) a₁_c := by
      rcases hα_sub hx_in_α with (hL | hM) | hR
      · exact hL
      · exfalso; obtain ⟨y, hyV, hyEq⟩ := hUK_sub_VR (hPtr hM)
        exact hx_not_VR (kleinVal_injective hyEq ▸ hyV)
      · exfalso
        rcases hseg_b_sub hR with ⟨y, hy, hyEq⟩ | hB
        · linarith [(hg₀Kp_fermi x (kleinVal_injective hyEq ▸ hy)).1.1, (hαH_fermi z hz).1.2]
        · obtain ⟨y, ⟨⟨hyR, hyK⟩, -⟩, hyEq⟩ := hbb_sub hB
          have hxR := (hRt₀_fermi x).mp (kleinVal_injective hyEq ▸ hyR)
          rcases hαH_sub hz with (h1 | h2) | h3
          · linarith [(hKp_fermi z h1).1.2, hxR.1.1]
          · linarith [((hRt₀_fermi z).mp h2).1.2, hxR.1.1]
          · obtain ⟨u, hu, huEq⟩ := h3; dsimp only at huEq
            have hux : u = x := by rw [← inv_smul_smul g₀ u, ← inv_smul_smul g₀ x, huEq, hxz]
            exact hyK (kleinVal_injective hyEq ▸ (hux ▸ hu))
    have hz_seg : kleinVal z ∈ segment ℝ b₁_c q := by
      rcases hα_sub hz_in_α with (hL | hM) | hR
      · exfalso
        rcases hseg_a_sub hL with ⟨y, hy, hyEq⟩ | hB
        · linarith [(hKp_fermi z (kleinVal_injective hyEq ▸ hy)).1.2, (hαH_fermi x hx).1.1]
        · obtain ⟨y, ⟨⟨hyR, hygK⟩, -⟩, hyEq⟩ := hba_sub hB
          have hzR := (hRt₀_fermi z).mp (kleinVal_injective hyEq ▸ hyR)
          rcases hαH_sub hx with (h1 | h2) | h3
          · exact hygK (kleinVal_injective hyEq ▸ ⟨x, h1, hxz⟩)
          · linarith [((hRt₀_fermi x).mp h2).1.1, hzR.1.2]
          · linarith [(hg₀Kp_fermi x h3).1.1, hzR.1.2]
      · exfalso; obtain ⟨y, hyV, hyEq⟩ := hUK_sub_VR (hPtr hM)
        exact hz_not_VR (kleinVal_injective hyEq ▸ hyV)
      · exact hR
    have hz_gseg : kleinVal z ∈ segment ℝ q (kleinVal (g₀ • a₁)) := by
      have hx_gseg : x ∈ geodesicSegment p₀ a₁ := by
        rw [← ha₁_eq] at hx_seg
        change (kleinHomeomorph x : ℂ) ∈ segment ℝ (kleinHomeomorph p₀ : ℂ)
          (kleinHomeomorph a₁ : ℂ) at hx_seg
        rw [← image_kleinHomeomorph_geodesicSegment] at hx_seg
        obtain ⟨y, hy, hyEq⟩ := hx_seg; exact kleinVal_injective hyEq ▸ hy
      have hz_in : z ∈ geodesicSegment (g₀ • p₀) (g₀ • a₁) := by
        rw [← hxz]
        change (g₀ : PSL(2, ℝ)) • x ∈ geodesicSegment ((g₀ : PSL(2, ℝ)) • p₀)
          ((g₀ : PSL(2, ℝ)) • a₁)
        rw [← smul_geodesicSegment]; exact ⟨x, hx_gseg, rfl⟩
      change (kleinHomeomorph z : ℂ) ∈ segment ℝ (kleinHomeomorph (g₀ • p₀) : ℂ)
        (kleinHomeomorph (g₀ • a₁) : ℂ)
      rw [← image_kleinHomeomorph_geodesicSegment]; exact ⟨z, hz_in, rfl⟩
    have hmem : kleinVal z ∈ segment ℝ q (kleinVal (g₀ • a₁)) ∩ segment ℝ q b₁_c :=
      ⟨hz_gseg, segment_symm ℝ b₁_c q ▸ hz_seg⟩
    rw [hg₀seg_inter, mem_singleton_iff] at hmem
    exact kleinVal_injective hmem
  refine ⟨p₀, t₀, S_big, α, α_H, hS_big, hp₀_not_L, hαH_cont, hαH_inj, hαH_kv, hαH_0, hαH_1,
    hαH_fermi, hαH_adj, hαH_far, fun γ hγS ↦ hα_fin _ (Finset.mem_image.mpr ⟨γ, hγS, rfl⟩),
    fun γ hγS z hzα hzL ↦ ?_⟩
  have hz_in_α : kleinVal z ∈ Set.range α := by
    obtain ⟨s, rfl⟩ := hzα; rw [hαH_kv s]; exact mem_range_self s
  have hz_in_seg : kleinVal z ∈ segment ℝ (chordStart ((γ : PSL(2, ℝ)) * h₀))
      (chordEnd ((γ : PSL(2, ℝ)) * h₀)) :=
    openSegment_subset_segment ℝ _ _
      (kleinVal_smul_geodesicLine_range _ _ ▸ ⟨z, hzL, rfl⟩)
  obtain ⟨hzP, r₁, hr₁, u, v, huP, hvP, hcru, hcrv, hloc₁⟩ :=
    hα_loc _ (Finset.mem_image.mpr ⟨γ, hγS, rfl⟩) (kleinVal z) hz_in_α hz_in_seg
  obtain ⟨y_z, ⟨hzR, -⟩, hyzEq⟩ := hUK_sub_VR (hPtr hzP)
  have huB : u ∈ ball (0 : ℂ) 1 := by
    obtain ⟨x, -, rfl⟩ := hUK_sub_VR (hPtr huP); exact (kleinHomeomorph x).2
  have hvB : v ∈ ball (0 : ℂ) 1 := by
    obtain ⟨x, -, rfl⟩ := hUK_sub_VR (hPtr hvP); exact (kleinHomeomorph x).2
  exact ⟨kleinVal_injective hyzEq ▸ hzR, r₁, hr₁, u, v, huB, hvB, hcru, hcrv, hloc₁⟩

/-- **Transverse Periodic Polygonal Approximation**: inside the image `f '' {z | infDist z L₀ < w}`
of a thin open Fermi bicollar around a uniformly separated hyperbolic axis
`L₀ = Set.range (geodesicLine h₀)` (with `0 < w < δ / 2`), there exists a simple `g₀`-periodic
Klein-polygonal curve `C` satisfying `IsTransversePeriodicCurve Γ g₀ h₀ C`. -/
theorem exists_transversePeriodicCurve_in_bicollar
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ}
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    {w : ℝ} (hw : 0 < w) (hwδ : w < δ / 2) :
    ∃ C : Set ℍ,
      C ⊆ f '' (fermiCoord h₀ '' (univ ×ˢ Ioo (-w) w)) ∧
      IsTransversePeriodicCurve Γ g₀ h₀ C := by
  classical
  set L₀ : Set ℍ := Set.range (geodesicLine h₀)
  set O : Set ℍ := f '' (fermiCoord h₀ '' (univ ×ˢ Ioo (-w) w))
  have hf_symm_eq : ∀ (γ : Γ) (z : ℍ), f.symm (γ • z) = γ • f.symm z := fun γ z ↦
    f.injective (by rw [f.apply_symm_apply, hf_eq, f.apply_symm_apply])
  have hfermi_zpow : ∀ (k : ℤ) (z : ℍ),
      (fermiCoord h₀).symm (f.symm ((g₀ ^ k) • z)) =
        (((fermiCoord h₀).symm (f.symm z)).1 + k * τ₀, ((fermiCoord h₀).symm (f.symm z)).2) := by
    intro k z
    rcases hp : (fermiCoord h₀).symm (f.symm z) with ⟨t, r⟩
    have hzeq : fermiCoord h₀ (t, r) = f.symm z := by rw [← hp, Homeomorph.apply_symm_apply]
    rw [hf_symm_eq, ← hzeq]
    change (fermiCoord h₀).symm (((g₀ : PSL(2, ℝ)) ^ k) • fermiCoord h₀ (t, r)) = _
    rw [zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, Homeomorph.symm_apply_apply]
  obtain ⟨p₀, t₀, S_big, α, α_H, hS_big, hp₀_not_L, hαH_cont, hαH_inj, hαH_kv, hαH_0, hαH_1,
    hαH_fermi, hαH_adj, hαH_far, hα_fin, hα_loc⟩ :=
    exists_bicollar_fundamental_arc hτ₀ hg₀ f hf_eq hw
  obtain ⟨c, hc_cont, hc_inj, hC_cov, hc_per, hC_zpow⟩ :=
    exists_periodic_param_of_arc g₀ α_H hαH_cont hαH_inj hαH_0 hαH_1 hαH_adj hαH_far
  set C : Set ℍ := Set.range c
  have hC_sub_O : C ⊆ O := by
    rw [hC_cov]; rintro _ ⟨_, ⟨k, rfl⟩, x, hx, rfl⟩
    refine ⟨f.symm ((g₀ ^ k) • x), ⟨(fermiCoord h₀).symm (f.symm ((g₀ ^ k) • x)),
      ⟨trivial, by rw [hfermi_zpow k x]; exact (hαH_fermi x hx).2⟩,
      Homeomorph.apply_symm_apply _ _⟩, f.apply_symm_apply _⟩
  have hC_smul : g₀ • C = C := by simpa using hC_zpow 1
  have hC_disj : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint (γ • C) C := fun γ hγ ↦
    Set.disjoint_left.mpr fun z ⟨x, hx, hxz⟩ hz ↦ by
      dsimp only at hxz
      obtain ⟨_, ⟨⟨tx, rx⟩, ⟨-, hrx⟩, rfl⟩, hfx⟩ := hC_sub_O hx
      obtain ⟨_, ⟨⟨tz, rz⟩, ⟨-, hrz⟩, rfl⟩, hfz⟩ := hC_sub_O hz
      have hfeq : γ • fermiCoord h₀ (tx, rx) = fermiCoord h₀ (tz, rz) :=
        f.injective (by rw [hf_eq, hfx, hxz, hfz])
      have hdist1 : dist (geodesicLine h₀ tz) (γ • geodesicLine h₀ tx) ≤ |rz| + |rx| := by
        have htri := dist_triangle (geodesicLine h₀ tz) (fermiCoord h₀ (tz, rz))
          (γ • geodesicLine h₀ tx)
        rw [dist_comm (geodesicLine h₀ tz) (fermiCoord h₀ (tz, rz)),
          dist_fermiCoord_geodesicLine_self, ← hfeq] at htri
        have h3 : dist (γ • fermiCoord h₀ (tx, rx)) (γ • geodesicLine h₀ tx) = |rx| := by
          change dist ((γ : PSL(2, ℝ)) • fermiCoord h₀ (tx, rx))
            ((γ : PSL(2, ℝ)) • geodesicLine h₀ tx) = |rx|
          rw [(isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, dist_fermiCoord_geodesicLine_self]
        linarith
      have hsep_lt := hsep γ hγ (geodesicLine h₀ tz) ⟨tz, rfl⟩ (γ • geodesicLine h₀ tx)
        ⟨geodesicLine h₀ tx, ⟨tx, rfl⟩, rfl⟩
      linarith [abs_lt.mpr hrx, abs_lt.mpr hrz]
  have hαH_cross_fin : {z ∈ Set.range α_H | ∃ γ : Γ, z ∈ γ • L₀}.Finite := by
    have hsub : {z ∈ Set.range α_H | ∃ γ : Γ, z ∈ γ • L₀} ⊆
        ⋃ γ ∈ S_big, kleinVal ⁻¹' (Set.range α ∩
          segment ℝ (chordStart ((γ : PSL(2, ℝ)) * h₀)) (chordEnd ((γ : PSL(2, ℝ)) * h₀))) := by
      rintro z ⟨⟨s, rfl⟩, γ, hzL⟩
      have hz_big : α_H s ∈ f '' (fermiCoord h₀ ''
          (Icc (t₀ - τ₀ / 4) (t₀ + 5 * τ₀ / 4) ×ˢ Icc (-w) w)) := by
        have hf := hαH_fermi (α_H s) (mem_range_self s)
        refine ⟨f.symm (α_H s), ⟨(fermiCoord h₀).symm (f.symm (α_H s)),
          ⟨⟨hf.1.1.le, hf.1.2.le⟩, ⟨hf.2.1.le, hf.2.2.le⟩⟩, Homeomorph.apply_symm_apply _ _⟩,
          f.apply_symm_apply _⟩
      obtain ⟨γ', hγ'S, heq, -, -⟩ := hS_big γ ⟨α_H s, hzL, hz_big⟩
      refine Set.mem_iUnion₂.mpr ⟨γ', hγ'S, ?_, ?_⟩
      · rw [hαH_kv s]; exact mem_range_self s
      · exact openSegment_subset_segment ℝ _ _
          (kleinVal_smul_geodesicLine_range _ _ ▸ ⟨α_H s, heq ▸ hzL, rfl⟩)
    exact (S_big.finite_toSet.biUnion fun γ hγS ↦
      (hα_fin γ hγS).preimage kleinVal_injective.injOn).subset hsub
  have hfin_orbits : (crossingOrbits Γ g₀ h₀ C).Finite := by
    rw [crossingOrbits_def, curveCrossings_def]
    refine (hαH_cross_fin.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g₀) ℍ))).subset
      ?_
    rintro _ ⟨z, ⟨hzC, γ, hzL⟩, rfl⟩
    rw [hC_cov, mem_iUnion] at hzC; obtain ⟨k, x, hx, hxz⟩ := hzC
    dsimp only at hxz
    refine ⟨x, ⟨hx, g₀ ^ (-k) * γ, ?_⟩, Quotient.sound ⟨⟨g₀ ^ (-k), -k, rfl⟩, ?_⟩⟩
    · rw [mul_smul]; exact ⟨z, hzL, by
        dsimp only; rw [← hxz, ← Subgroup.smul_def, ← mul_smul, ← zpow_add,
          neg_add_cancel, zpow_zero, one_smul]⟩
    · change (g₀ ^ (-k)) • z = x
      rw [← hxz, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  set R_t₀ : Set ℍ := fermiCoord h₀ '' (Ioo t₀ (t₀ + τ₀) ×ˢ Ioo (-w) w)
  have hRt₀_open : IsOpen (f '' R_t₀) :=
    f.isOpenMap _ ((fermiCoord h₀).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  have hloc_base : ∀ (γ : Γ) (z : ℍ), z ∈ Set.range α_H → z ∈ γ • L₀ →
      ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
        TauCeti.cross2 (chordEnd ((γ : PSL(2, ℝ)) * h₀) - chordStart ((γ : PSL(2, ℝ)) * h₀))
          (u - chordStart ((γ : PSL(2, ℝ)) * h₀)) < 0 ∧
        0 < TauCeti.cross2 (chordEnd ((γ : PSL(2, ℝ)) * h₀) - chordStart ((γ : PSL(2, ℝ)) * h₀))
          (v - chordStart ((γ : PSL(2, ℝ)) * h₀)) ∧
        ball (kleinVal z) r ∩ (kleinVal '' C) = ball (kleinVal z) r ∩ segment ℝ u v := by
    intro γ z hzα hzL
    have hz_big : z ∈ f '' (fermiCoord h₀ ''
        (Icc (t₀ - τ₀ / 4) (t₀ + 5 * τ₀ / 4) ×ˢ Icc (-w) w)) := by
      have hf := hαH_fermi z hzα
      refine ⟨f.symm z, ⟨(fermiCoord h₀).symm (f.symm z),
        ⟨⟨hf.1.1.le, hf.1.2.le⟩, ⟨hf.2.1.le, hf.2.2.le⟩⟩, Homeomorph.apply_symm_apply _ _⟩,
        f.apply_symm_apply _⟩
    obtain ⟨γ', hγ'S, heq, hst, hend⟩ := hS_big γ ⟨z, hzL, hz_big⟩
    obtain ⟨hzR', r₁, hr₁, u, v, huB, hvB, hcru, hcrv, hloc₁⟩ :=
      hα_loc γ' hγ'S z hzα (heq ▸ hzL)
    have hother_cl : IsClosed (kleinVal '' ((g₀ • Set.range α_H) ∪ (g₀⁻¹ • Set.range α_H))) := by
      have hcpt : IsCompact (Set.range α_H) := isCompact_range hαH_cont
      exact (((hcpt.image (continuous_const_smul g₀)).union
        (hcpt.image (continuous_const_smul g₀⁻¹))).image continuous_kleinVal).isClosed
    have hz_not_other : kleinVal z ∉
        kleinVal '' ((g₀ • Set.range α_H) ∪ (g₀⁻¹ • Set.range α_H)) := by
      rintro ⟨y, hy, hyEq⟩
      have hyz : y = z := kleinVal_injective hyEq; subst hyz
      rcases hy with hy1 | hym1
      · have hmem : y ∈ (g₀ • Set.range α_H) ∩ Set.range α_H := ⟨hy1, hzα⟩
        rw [hαH_adj, mem_singleton_iff] at hmem
        exact hp₀_not_L (g₀⁻¹ * γ) (by
          rw [mul_smul]
          exact ⟨y, hzL, by dsimp only; rw [hmem, ← Subgroup.smul_def, inv_smul_smul]⟩)
      · obtain ⟨x, hx, hxy⟩ := hym1; dsimp only at hxy
        have hmem : x ∈ (g₀ • Set.range α_H) ∩ Set.range α_H :=
          ⟨⟨y, hzα, by dsimp only; rw [← hxy, smul_inv_smul]⟩, hx⟩
        rw [hαH_adj, mem_singleton_iff] at hmem
        have hyp : y = p₀ := by rw [← hxy, hmem, inv_smul_smul]
        exact hp₀_not_L γ (hyp ▸ hzL)
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp
      ((isOpen_kleinVal_image hRt₀_open).inter hother_cl.isOpen_compl) (kleinVal z)
      ⟨⟨z, hzR', rfl⟩, hz_not_other⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, u, v, huB, hvB, by rwa [hst, hend], by rwa [hst, hend], ?_⟩
    have hball_eq : ball (kleinVal z) (min r₁ r₂) ∩ (kleinVal '' C) =
        ball (kleinVal z) (min r₁ r₂) ∩ Set.range α := by
      ext w; simp only [mem_inter_iff]; constructor
      · rintro ⟨hwB, ⟨x, hxC, rfl⟩⟩
        refine ⟨hwB, ?_⟩
        obtain ⟨⟨y, hyR, hyEq⟩, hx_not_other⟩ := hb₂ (ball_subset_ball (min_le_right _ _) hwB)
        have hxR : x ∈ f '' R_t₀ := kleinVal_injective hyEq ▸ hyR
        rw [hC_cov, mem_iUnion] at hxC; obtain ⟨k, u_x, hu_x, hkx⟩ := hxC
        dsimp only at hkx
        have hk0 : k = 0 := by
          by_contra hk_ne
          by_cases hk1 : k = 1
          · subst hk1; exact hx_not_other ⟨x, Or.inl ⟨u_x, hu_x, by simpa using hkx⟩, rfl⟩
          · by_cases hkm1 : k = -1
            · subst hkm1; exact hx_not_other ⟨x, Or.inr ⟨u_x, hu_x, by simpa using hkx⟩, rfl⟩
            · have hsh := hfermi_zpow k u_x; rw [hkx] at hsh
              have hf_u := hαH_fermi u_x hu_x
              obtain ⟨_, ⟨⟨tx, rx⟩, ⟨htx, -⟩, rfl⟩, hfx⟩ := hxR
              have hfx_fst : ((fermiCoord h₀).symm (f.symm x)).1 = tx := by
                rw [← hfx, f.symm_apply_apply, Homeomorph.symm_apply_apply]
              have hfst : tx = ((fermiCoord h₀).symm (f.symm u_x)).1 + k * τ₀ := by
                rw [← hfx_fst, hsh]
              rcases lt_or_gt_of_ne hk_ne with hneg | hpos
              · have hle : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
                nlinarith [hf_u.1.2, htx.1]
              · have hge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
                nlinarith [hf_u.1.1, htx.2]
        subst hk0; rw [zpow_zero, one_smul] at hkx; subst hkx
        obtain ⟨s, rfl⟩ := hu_x; rw [hαH_kv s]; exact mem_range_self s
      · rintro ⟨hwB, ⟨s, rfl⟩⟩
        exact ⟨hwB, ⟨α_H s, hC_cov ▸ mem_iUnion.mpr ⟨0, by simp⟩, hαH_kv s⟩⟩
    rw [hball_eq]
    ext w; simp only [mem_inter_iff]; constructor
    · rintro ⟨hwB, hwα⟩
      exact ⟨hwB, ((Set.ext_iff.mp hloc₁ w).mp ⟨ball_subset_ball (min_le_left _ _) hwB, hwα⟩).2⟩
    · rintro ⟨hwB, hwS⟩
      exact ⟨hwB, ((Set.ext_iff.mp hloc₁ w).mpr ⟨ball_subset_ball (min_le_left _ _) hwB, hwS⟩).2⟩
  refine ⟨C, hC_sub_O, ⟨hC_smul, hC_disj, ⟨c, hc_cont, hc_inj, rfl, hc_per⟩, hfin_orbits, ?_⟩⟩
  intro γ z hzC hzL
  rw [hC_cov, mem_iUnion] at hzC; obtain ⟨k, x, hxα, hxz⟩ := hzC
  dsimp only at hxz
  have hxL : x ∈ (g₀ ^ (-k) * γ) • L₀ := by
    rw [mul_smul]; exact ⟨z, hzL, by
      dsimp only; rw [← hxz, ← Subgroup.smul_def, ← mul_smul, ← zpow_add,
        neg_add_cancel, zpow_zero, one_smul]⟩
  obtain ⟨r₀, hr₀, u₀, v₀, hu₀, hv₀, hcru, hcrv, hloc₀⟩ := hloc_base (g₀ ^ (-k) * γ) x hxα hxL
  have htr := local_segment_transport (g₀ ^ k) (hC_zpow k) (g₀ ^ (-k) * γ)
    hr₀ hu₀ hv₀ hcru hcrv hloc₀
  have hmul : g₀ ^ k * (g₀ ^ (-k) * γ) = γ := by
    rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  rw [hmul, hxz] at htr; exact htr

end TransverseApprox

/-! ### 2. Core-Curve Isotopy onto a Transverse Periodic Curve -/

section CoreCurveIsotopy

/-- **Transverse-Approximation Equivariant Isotopy Theorem**: given a discrete subgroup
`Γ ≤ PSL(2, ℝ)`, a uniformly separated hyperbolic axis `L₀ = Set.range (geodesicLine h₀)` with
translation `g₀ = h₀ * dilation τ₀ * h₀⁻¹ ∈ Γ` (`0 < τ₀`), a closed `Γ`-invariant set `M` disjoint
from `L₀`, and a `Γ`-equivariant `f : ℍ ≃ₜ ℍ` fixing `M` pointwise, there exists a `Γ`-equivariant
ambient isotopy `Φ` fixing `M` pointwise at all times such that `(Φ.finalHomeomorph ∘ f) '' L₀`
satisfies `IsTransversePeriodicCurve Γ g₀ h₀`. -/
theorem exists_equivariant_isotopy_transverse_geodesicLine
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_closed : IsClosed M)
    (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    (hM_disj : Disjoint M (Set.range (geodesicLine h₀)))
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hM_fix : ∀ z ∈ M, f z = z) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      IsTransversePeriodicCurve Γ g₀ h₀
        ((Φ.finalHomeomorph ∘ f) '' Set.range (geodesicLine h₀)) := by
  set L₀ : Set ℍ := Set.range (geodesicLine h₀)
  have hf_symm_eq : ∀ (γ : Γ) (z : ℍ), f.symm (γ • z) = γ • f.symm z := fun γ z ↦
    f.injective (by rw [f.apply_symm_apply, hf_eq, f.apply_symm_apply])
  -- Choose collar width `w > 0` separating translates of `B₀` and avoiding `M`
  set K_axis : Set ℍ := geodesicLine h₀ '' Icc 0 τ₀
  have hK_axis_cpt : IsCompact K_axis := isCompact_Icc.image (isometry_geodesicLine h₀).continuous
  obtain ⟨wM, hwM, hwM_le⟩ := exists_pos_le_dist_of_isCompact_isClosed_disjoint hK_axis_cpt
    hM_closed (hM_disj.symm.mono_left (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩))
  have hM_dist : ∀ z ∈ M, wM ≤ Metric.infDist z L₀ := fun z hzM ↦ by
    refine (Metric.le_infDist ⟨geodesicLine h₀ 0, mem_range_self 0⟩).mpr ?_
    rintro _ ⟨t, rfl⟩
    set k : ℤ := ⌊t / τ₀⌋
    have hk_le : (k : ℝ) * τ₀ ≤ t := (le_div_iff₀ hτ₀).mp (Int.floor_le (t / τ₀))
    have ht_lt : t < ((k : ℝ) + 1) * τ₀ := (div_lt_iff₀ hτ₀).mp (Int.lt_floor_add_one (t / τ₀))
    have h1 := hwM_le _ ⟨t - k * τ₀, ⟨by linarith, by linarith⟩, rfl⟩ _ (hM_inv (g₀ ^ (-k)) z hzM)
    have h2 : dist (geodesicLine h₀ (t - k * τ₀)) ((g₀ ^ (-k)) • z) =
        dist (geodesicLine h₀ t) z := by
      have h3 := (isometry_smul ℍ ((g₀ : PSL(2, ℝ)) ^ k)).dist_eq
        (geodesicLine h₀ (t - k * τ₀)) ((g₀ ^ (-k)) • z)
      rw [← h3]
      have hL : ((g₀ : PSL(2, ℝ)) ^ k) • geodesicLine h₀ (t - k * τ₀) = geodesicLine h₀ t := by
        simpa [Subgroup.smul_def, Subgroup.coe_zpow] using
          (zpow_smul_geodesicLine hg₀ k (t - k * τ₀)).trans (by rw [sub_add_cancel])
      have hR : ((g₀ : PSL(2, ℝ)) ^ k) • ((g₀ ^ (-k)) • z) = z := by
        change (g₀ ^ k) • ((g₀ ^ (-k)) • z) = z
        rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
      rw [hL, hR]
    rw [dist_comm, ← h2]; exact h1
  set w : ℝ := min (δ / 3) (wM / 2)
  have hw : 0 < w := lt_min (by linarith) (half_pos hwM)
  have hwδ : w < δ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hwwM : w < wM := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hwM)
  -- Construct the transverse periodic approximation `C` inside the thin bicollar
  obtain ⟨C, hC_sub, hC_trans⟩ :=
    exists_transversePeriodicCurve_in_bicollar hτ₀ hg₀ hsep f hf_eq hw hwδ
  obtain ⟨c, hc_cont, hc_inj, hc_rng, hc_per⟩ := hC_trans.exists_param
  set c' : ℝ → ℍ := fun t ↦ f.symm (c t)
  have hc'_cont : Continuous c' := f.symm.continuous.comp hc_cont
  have hc'_inj : Injective c' := f.symm.injective.comp hc_inj
  have hc'_per : ∀ t : ℝ, c' (t + 1) = g₀ • c' t := fun t ↦ by
    dsimp only [c']; rw [hc_per, hf_symm_eq]
  have hC'_eq : Set.range c' = f.symm '' C := by rw [← hc_rng, ← Set.range_comp]; rfl
  set J_f : Set ℂ := annulusProj h₀ τ₀ '' (f.symm '' C)
  obtain ⟨hJ_jc, h0_in⟩ :=
    isJordanCurve_and_zero_mem_filledHull_annulusProj hτ₀ hg₀ hc'_cont hc'_inj hc'_per
  rw [hC'_eq] at hJ_jc h0_in
  have hJ_ann : J_f ⊆ {z : ℂ | Real.exp (-w) < ‖z‖ ∧ ‖z‖ < Real.exp w} := by
    rintro _ ⟨x, ⟨y, hyC, rfl⟩, rfl⟩
    obtain ⟨_, ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩, hEq⟩ := hC_sub hyC
    have hxy : f.symm y = fermiCoord h₀ (t, r) := by rw [← hEq, f.symm_apply_apply]
    rw [hxy]
    change Real.exp (-w) < ‖annulusProj h₀ τ₀ (fermiCoord h₀ (t, r))‖ ∧
      ‖annulusProj h₀ τ₀ (fermiCoord h₀ (t, r))‖ < Real.exp w
    rw [norm_annulusProj_fermiCoord]
    exact ⟨Real.exp_lt_exp.mpr hr.1, Real.exp_lt_exp.mpr hr.2⟩
  -- Planar annulus core-curve isotopy carrying `sphere 0 1` onto `J_f`
  obtain ⟨Φ_C, hΦ_C_fix, hΦ_C_img⟩ := TauCeti.exists_ambientIsotopy_complex_annulus_core
    (Real.exp_pos (-w)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw))
    (Real.one_lt_exp_iff.mpr hw) hJ_jc hJ_ann h0_in
  have hΦ_C_0 : ∀ s : I, Φ_C.toContinuousMap (s, 0) = 0 := fun s ↦
    hΦ_C_fix s 0 (Or.inl (by simp [(Real.exp_pos (-w)).le]))
  -- Lift to `ℍ` along `annulusProj h₀ τ₀`, conjugate by `f`, and extend `Γ`-equivariantly
  set Ψ_H : TauCeti.AmbientIsotopy ℍ := liftAnnulusAmbientIsotopy h₀ hτ₀ Φ_C hΦ_C_0
  set B₀ : Set ℍ := {z : ℍ | Metric.infDist z L₀ ≤ w}
  have hB₀_cl : IsClosed B₀ := isClosed_le (Metric.continuous_infDist_pt L₀) continuous_const
  have hΨ_H_fix : ∀ (s : I) (z : ℍ), z ∉ B₀ → Ψ_H.toContinuousMap (s, z) = z := fun s z hz ↦ by
    refine liftAnnulusAmbientIsotopy_fix h₀ hτ₀ Φ_C hΦ_C_0 (fun t ↦ hΦ_C_fix t _ ?_) s
    rcases hp : (fermiCoord h₀).symm z with ⟨t_z, r_z⟩
    have hzeq : fermiCoord h₀ (t_z, r_z) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have hgt : w < |r_z| := lt_of_not_ge <| by
      have h : ¬ Metric.infDist z L₀ ≤ w := hz
      rwa [← hzeq, infDist_fermiCoord_range_geodesicLine] at h
    rw [norm_annulusProj, hp]
    rcases lt_abs.mp hgt with hpos | hneg
    · exact Or.inr (Real.exp_le_exp.mpr hpos.le)
    · exact Or.inl (Real.exp_le_exp.mpr (by linarith))
  have hΨ_H_img : Ψ_H.finalHomeomorph '' L₀ = f.symm '' C := by
    have hC'_g₀ : ∀ (k : ℤ) (z : ℍ), z ∈ f.symm '' C → (g₀ ^ k) • z ∈ f.symm '' C := fun k z hz ↦ by
      rw [← hC'_eq] at hz ⊢; obtain ⟨t, rfl⟩ := hz
      exact ⟨t + k, periodic_param_add_int hc'_per k t⟩
    have hmem_iff : ∀ z : ℍ, annulusProj h₀ τ₀ z ∈ J_f ↔ z ∈ f.symm '' C := fun z ↦
      ⟨fun ⟨y, hy, hyEq⟩ ↦ by
        obtain ⟨k, hk⟩ := (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ z y).mp hyEq.symm
        exact hk ▸ hC'_g₀ k y hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
    ext w; constructor
    · rintro ⟨z, hzL, rfl⟩
      refine (hmem_iff _).mp ?_
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        liftAnnulusAmbientIsotopy_proj, ← TauCeti.AmbientIsotopy.final_apply,
        ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      dsimp only [J_f]; rw [← hΦ_C_img]
      exact ⟨annulusProj h₀ τ₀ z, (annulusProj_mem_sphere_iff h₀ τ₀ z).mpr hzL, rfl⟩
    · intro hwC'
      set z := Ψ_H.finalHomeomorph.symm w
      refine ⟨z, (annulusProj_mem_sphere_iff h₀ τ₀ z).mp ?_, Ψ_H.finalHomeomorph.apply_symm_apply w⟩
      have h1 : Φ_C.finalHomeomorph (annulusProj h₀ τ₀ z) ∈ J_f := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          ← liftAnnulusAmbientIsotopy_proj h₀ hτ₀ Φ_C hΦ_C_0 1 z,
          ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          Ψ_H.finalHomeomorph.apply_symm_apply]
        exact (hmem_iff w).mpr hwC'
      dsimp only [J_f] at h1; rw [← hΦ_C_img] at h1; obtain ⟨u, huS, huEq⟩ := h1
      exact Φ_C.finalHomeomorph.injective huEq ▸ huS
  set Ψ_f : TauCeti.AmbientIsotopy ℍ := Ψ_H.conj f
  set B : Set ℍ := f '' B₀
  set K₀ : Set ℍ := f '' (fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-w) w))
  have hB_cl : IsClosed B := f.isClosedMap _ hB₀_cl
  have hK₀_cpt : IsCompact K₀ :=
    ((isCompact_Icc.prod isCompact_Icc).image (fermiCoord h₀).continuous).image f.continuous
  have hB_cov : B = ⋃ k : ℤ, (g₀ ^ k) • K₀ := by
    have hcov₀ := closedCollar_cov h₀ hτ₀ g₀ hg₀ w
    change f '' {z : ℍ | Metric.infDist z (Set.range (geodesicLine h₀)) ≤ w} = _
    rw [hcov₀, Set.image_iUnion]
    refine iUnion_congr fun k ↦ ?_
    ext z; simp only [mem_image, mem_smul_set, K₀]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, (hf_eq (g₀ ^ k) x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(g₀ ^ k) • x, ⟨x, hx, rfl⟩, hf_eq (g₀ ^ k) x⟩
  have hB_disj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g₀ := by
    intro γ ⟨z, ⟨_, ⟨x, hxB₀, rfl⟩, hxz⟩, ⟨y, hyB₀, hyz⟩⟩
    dsimp only at hxz
    by_contra hnot
    rcases hpx : (fermiCoord h₀).symm x with ⟨tx, rx⟩
    have hx_eq : fermiCoord h₀ (tx, rx) = x := by rw [← hpx, Homeomorph.apply_symm_apply]
    rcases hpy : (fermiCoord h₀).symm y with ⟨ty, ry⟩
    have hy_eq : fermiCoord h₀ (ty, ry) = y := by rw [← hpy, Homeomorph.apply_symm_apply]
    have hrx : |rx| ≤ w := by
      have h : Metric.infDist x (Set.range (geodesicLine h₀)) ≤ w := hxB₀
      rwa [← hx_eq, infDist_fermiCoord_range_geodesicLine] at h
    have hry : |ry| ≤ w := by
      have h : Metric.infDist y (Set.range (geodesicLine h₀)) ≤ w := hyB₀
      rwa [← hy_eq, infDist_fermiCoord_range_geodesicLine] at h
    have hγxy : γ • x = y := f.injective (by rw [hf_eq, hxz, hyz])
    have h1 : dist (geodesicLine h₀ ty) (γ • geodesicLine h₀ tx) ≤ |ry| + |rx| := by
      have htri := dist_triangle (geodesicLine h₀ ty) y (γ • geodesicLine h₀ tx)
      have hdy : dist (geodesicLine h₀ ty) y = |ry| := by
        rw [dist_comm, ← hy_eq, dist_fermiCoord_geodesicLine_self]
      have hdx : dist y (γ • geodesicLine h₀ tx) = |rx| := by
        rw [← hγxy]
        change dist ((γ : PSL(2, ℝ)) • x) ((γ : PSL(2, ℝ)) • geodesicLine h₀ tx) = |rx|
        rw [(isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, ← hx_eq, dist_fermiCoord_geodesicLine_self]
      linarith
    have hsep_le := hsep γ hnot (geodesicLine h₀ ty) ⟨ty, rfl⟩ (γ • geodesicLine h₀ tx)
      ⟨geodesicLine h₀ tx, ⟨tx, rfl⟩, rfl⟩
    linarith
  have hΨ_f_comm : ∀ (t : I) (z : ℍ),
      Ψ_f.toContinuousMap (t, g₀ • z) = g₀ • Ψ_f.toContinuousMap (t, z) := fun t z ↦ by
    dsimp only [Ψ_f]; rw [TauCeti.AmbientIsotopy.conj_apply, TauCeti.AmbientIsotopy.conj_apply,
      hf_symm_eq]
    change f (Ψ_H.toContinuousMap (t, (g₀ : PSL(2, ℝ)) • f.symm z)) = _
    rw [liftAnnulusAmbientIsotopy_comm h₀ hτ₀ g₀ hg₀ Φ_C hΦ_C_0 t (f.symm z),
      ← Subgroup.smul_def, hf_eq]
  have hΨ_f_fix : ∀ (t : I) (z : ℍ), z ∉ B → Ψ_f.toContinuousMap (t, z) = z := fun t z hz ↦ by
    dsimp only [Ψ_f]; rw [TauCeti.AmbientIsotopy.conj_apply]
    have hz0 : f.symm z ∉ B₀ := fun h ↦ hz ⟨f.symm z, h, f.apply_symm_apply z⟩
    rw [hΨ_H_fix t (f.symm z) hz0, f.apply_symm_apply]
  set Φ := stabilizedStripEquivariantIsotopy Γ g₀ hB_cl hK₀_cpt hB_cov hB_disj Ψ_f hΨ_f_comm
    hΨ_f_fix
  have hΦ_M : ∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z := fun t z hzM ↦ by
    refine stabilizedStripEquivariantIsotopy_apply_not_mem Γ g₀ hB_cl hK₀_cpt hB_cov hB_disj Ψ_f
      hΨ_f_comm hΨ_f_fix t ?_
    rw [Set.mem_iUnion]; rintro ⟨γ, _, ⟨x, hxB₀, rfl⟩, hEq⟩
    dsimp only at hEq
    have hxM : x ∈ M := by
      have h1 : γ⁻¹ • z ∈ M := hM_inv γ⁻¹ z hzM
      have h2 : f x = γ⁻¹ • z := by rw [← hEq, inv_smul_smul]
      exact (f.injective (h2.trans (hM_fix _ h1).symm)) ▸ h1
    linarith [hM_dist x hxM, show Metric.infDist x L₀ ≤ w from hxB₀]
  have hΦ_on_L₀ : ∀ z ∈ L₀, Φ.finalHomeomorph (f z) = f (Ψ_H.finalHomeomorph z) := fun z hzL ↦ by
    have hfzB : f z ∈ B := ⟨z, by
      change Metric.infDist z L₀ ≤ w; rw [Metric.infDist_zero_of_mem hzL]; exact hw.le, rfl⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      stabilizedStripEquivariantIsotopy_apply_mem Γ g₀ hB_cl hK₀_cpt hB_cov hB_disj Ψ_f
        hΨ_f_comm hΨ_f_fix 1 hfzB]
    simp [Ψ_f, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  have hΦ_img : (Φ.finalHomeomorph ∘ f) '' L₀ = C := by
    have h1 : (Φ.finalHomeomorph ∘ f) '' L₀ = f '' (Ψ_H.finalHomeomorph '' L₀) := by
      ext y; simp only [mem_image, Function.comp_apply]
      exact ⟨by rintro ⟨z, hzL, rfl⟩; exact ⟨Ψ_H.finalHomeomorph z, ⟨z, hzL, rfl⟩,
          (hΦ_on_L₀ z hzL).symm⟩,
        by rintro ⟨_, ⟨z, hzL, rfl⟩, rfl⟩; exact ⟨z, hzL, hΦ_on_L₀ z hzL⟩⟩
    rw [h1, hΨ_H_img]
    ext y; simp only [mem_image]; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨f.symm y, ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩⟩
  exact ⟨Φ, stabilizedStripEquivariantIsotopy_isEquivariant Γ g₀ hB_cl hK₀_cpt hB_cov hB_disj
    Ψ_f hΨ_f_comm hΨ_f_fix, hΦ_M, hΦ_img ▸ hC_trans⟩

end CoreCurveIsotopy

/-! ### 3. Full Single-Cuff Straightening Theorem -/

section SingleCuffStraightening

private lemma comp_equivariant_and_fix {Γ : Subgroup PSL(2, ℝ)} {M : Set ℍ}
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z) (hM_fix : ∀ z ∈ M, f z = z)
    (Φ : TauCeti.AmbientIsotopy ℍ) (hΦ_eq : IsEquivariantAmbientIsotopy Γ Φ)
    (hΦ_M : ∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) :
    (∀ (γ : Γ) (z : ℍ), (f.trans Φ.finalHomeomorph) (γ • z) =
      γ • (f.trans Φ.finalHomeomorph) z) ∧
    (∀ z ∈ M, (f.trans Φ.finalHomeomorph) z = z) :=
  ⟨fun γ z ↦ by
    change Φ.finalHomeomorph (f (γ • z)) = γ • Φ.finalHomeomorph (f z)
    rw [hf_eq, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def Γ Φ).mp hΦ_eq 1 γ (f z),
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply],
   fun z hz ↦ by
    change Φ.finalHomeomorph (f z) = z
    rw [hM_fix z hz, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΦ_M 1 z hz]⟩

/-- **Full Hyperbolic Single-Cuff Straightening Theorem**: given a discrete cocompact torsion-free
subgroup `Γ ≤ PSL(2, ℝ)`, a uniformly separated hyperbolic cuff axis
`L₀ = Set.range (geodesicLine h₀)` with primitive translation `g₀ = h₀ * dilation τ₀ * h₀⁻¹ ∈ Γ`
(`0 < τ₀`), a closed `Γ`-invariant union `M` of complete geodesics disjoint from `L₀`, and any
`Γ`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` fixing `M` pointwise, there exists a `Γ`-equivariant
ambient isotopy `Φ : TauCeti.AmbientIsotopy ℍ` fixing `M` pointwise at all times such that
`Φ.finalHomeomorph (f z) = z` for all `z ∈ L₀` (and hence for all `z ∈ M ∪ ⋃ γ : Γ, γ • L₀`). -/
theorem exists_equivariant_isotopy_fixing_geodesicLine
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
    (hM_fix : ∀ z ∈ M, f z = z) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ Set.range (geodesicLine h₀), Φ.finalHomeomorph (f z) = z) := by
  have hM_disj : Disjoint M (Set.range (geodesicLine h₀)) :=
    Set.disjoint_left.mpr fun z hzM hzL ↦ by
    obtain ⟨m, hzm, -, hdisj⟩ := hM_geod z hzM
    exact Set.disjoint_left.mp hdisj hzm hzL
  -- Step 1: Isotope `f` inside a thin bicollar to a transverse periodic curve
  obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_M, hf₁_trans⟩ :=
    exists_equivariant_isotopy_transverse_geodesicLine hτ₀ hg₀ hδ hsep hM_closed hM_inv hM_disj
      f hf_eq hM_fix
  let f₁ : ℍ ≃ₜ ℍ := f.trans Φ₁.finalHomeomorph
  obtain ⟨hf₁_eq, hf₁_M⟩ := comp_equivariant_and_fix f hf_eq hM_fix Φ₁ hΦ₁_eq hΦ₁_M
  -- Step 2: Eliminate all bigons to make the image disjoint from every `γ • L₀`
  obtain ⟨Φ₂, hΦ₂_eq, hΦ₂_M, hf₂_disj⟩ :=
    exists_equivariant_isotopy_disjoint_geodesicLine_of_transverse hτ₀ hg₀ hδ hsep hM_closed
      hM_inv hM_geod f₁ hf₁_eq hf₁_M hf₁_trans
  let f₂ : ℍ ≃ₜ ℍ := f₁.trans Φ₂.finalHomeomorph
  obtain ⟨hf₂_eq, hf₂_M⟩ := comp_equivariant_and_fix f₁ hf₁_eq hf₁_M Φ₂ hΦ₂_eq hΦ₂_M
  have hf₂_bdd : ∃ M₀ : ℝ, ∀ z : ℍ, dist z (f₂ z) ≤ M₀ :=
    exists_bound_dist_of_equivariant_cocompact Γ f₂ hf₂_eq
  -- Step 3: Straighten the disjoint curve onto `L₀` and fix `L₀` pointwise
  obtain ⟨Φ₃, hΦ₃_eq, hΦ₃_M, hΦ₃_fix⟩ :=
    exists_equivariant_isotopy_fixing_geodesicLine_of_disjoint Γ h₀ hτ₀ g₀ hg₀ hδ hsep
      hM_closed hM_inv f₂ hf₂_eq hf₂_bdd hf₂_disj hf₂_M hM_geod
  refine ⟨(Φ₁.trans Φ₂).trans Φ₃, (hΦ₁_eq.trans hΦ₂_eq).trans hΦ₃_eq, fun t z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.trans_apply,
      hΦ₁_M t z hz, hΦ₂_M t z hz, hΦ₃_M t z hz]
  · simpa only [f₁, f₂, Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_trans] using
      hΦ₃_fix z hz

end SingleCuffStraightening

end TauCeti.UpperHalfPlane

end
