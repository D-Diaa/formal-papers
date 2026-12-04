module

public import PaperLib.Geometry.Packing.PackingStarRegion
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Global Univalence and Disk Circle Packing Realization

Proves openness and frontier containment of `starRegion`, deduces that every open packing disk
`Metric.ball (c v) (r v)` lies inside its own `starRegion`, and concludes that every developing
circle packing satisfying the boundary and `2π` interior angle-sum conditions forms a genuine
`DiskCirclePacking`.
-/

public section

open Equiv Equiv.Perm PlanarPacking

namespace PaperLib.CirclePacking

section StarRegionTopology

/-- Every closed real segment in `ℂ` is closed. -/
lemma isClosed_segment_complex (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) := by fun_prop
  exact (isCompact_Icc.image hcont).isClosed

/-- `starRegion M d_out c v` is open in `ℂ` for every vertex `v`. -/
lemma isOpen_starRegion {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (v : V) : IsOpen (starRegion M d_out c v) := by
  obtain ⟨_, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hsf_fp : ∀ e : G.Dart, M.SameFace d_out e → M.SameFace d_out (M.facePerm e) :=
    fun _ he ↦ he.trans ⟨1, by simp⟩
  have hlt1 : ∀ u : V, ‖c u‖ < 1 := fun u ↦ by linarith [hdev.r_pos u, hdev.norm_add_r_le_one u]
  have hu_ne_of_outer : ∀ e : G.Dart, M.SameFace d_out e →
      unitDir (c e.fst) ≠ unitDir (c e.snd) := by
    intro e he hEq
    rw [← M.facePerm_fst e] at hEq
    exact facePerm_ne_self M e (hu_inj he (hsf_fp e he) hEq).symm
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rw [starRegion_def] at hp
  rcases hp with ((hp_open | hp_cv) | hp_edge) | hp_ray
  · exact Filter.mem_of_superset ((isOpen_starOpen M d_out c v).mem_nhds hp_open) fun z hz ↦ by
      rw [starRegion_def]; exact Or.inl (Or.inl (Or.inl hz))
  · rw [Set.mem_singleton_iff] at hp_cv; subst hp_cv
    obtain ⟨ε, hε, hsub⟩ := exists_ball_subset_starRegion hT hdev hs_outer hs_sum v
    exact Filter.mem_of_superset (Metric.ball_mem_nhds (c v) hε) hsub
  · rw [Set.mem_iUnion₂] at hp_edge
    obtain ⟨d, hd, hp_seg⟩ := hp_edge
    have hp_disk : p ∈ unitDisk := by
      obtain ⟨t, ht0, ht1, hEq⟩ := (mem_openSegment_iff_complex _ _ p).mp hp_seg
      rw [mem_unitDisk, hEq]
      calc ‖((1 - t : ℝ) : ℂ) * c v + (t : ℂ) * c d.snd‖
          ≤ ‖((1 - t : ℝ) : ℂ) * c v‖ + ‖(t : ℂ) * c d.snd‖ := norm_add_le _ _
        _ = (1 - t) * ‖c v‖ + t * ‖c d.snd‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), Real.norm_of_nonneg ht0.le]
        _ < (1 - t) * 1 + t * 1 := by nlinarith [hlt1 v, hlt1 d.snd]
        _ = 1 := by ring
    have hev_side : ∀ (e : G.Dart), e.fst = v ∨ e.snd = v →
        p ∈ openSegment ℝ (c e.fst) (c e.snd) →
        ∀ᶠ z in nhds p, IsPosOrientedTriple (c e.snd) (c e.fst) z → z ∈ starOpen M d_out c v := by
      intro e he_inc hp_e
      by_cases hsf : M.SameFace d_out e
      · have hc0 := hc_ne0 e hsf
        have hc1 : c e.snd ≠ 0 := by
          simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) (hsf_fp e hsf)
        have hev := eventually_mem_openCap_openSegment_edge hc0 hc1 (hu_ne_of_outer e hsf)
          hp_disk hp_e
        filter_upwards [hev] with z hz hpos
        rw [starOpen_def]; right
        exact Set.mem_biUnion ⟨hsf, he_inc⟩ (hz.mpr hpos)
      · have hsf' : ¬ M.SameFace e d_out := fun h ↦ hsf h.symm
        have hpos_tri : IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.facePerm e).snd) :=
          pos_inner_facePerm hdev hsf'
        have hp_es : p ∈ openSegment ℝ (c e.snd) (c e.fst) := by rwa [openSegment_symm]
        have hev := eventually_mem_openTriOfDart_openSegment c hpos_tri hp_es
        filter_upwards [hev] with z hz hpos
        rw [starOpen_def]; left
        rw [Set.mem_iUnion₂]
        refine ⟨Quotient.mk (Perm.SameCycle.setoid M.facePerm) e,
          ⟨fun hq ↦ hsf' (@Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) e d_out hq), ?_⟩, ?_⟩
        · rcases he_inc with h1 | h2
          · exact ⟨e, h1, rfl⟩
          · exact ⟨M.facePerm e, by rw [M.facePerm_fst]; exact h2,
              Quotient.sound ⟨-1, by rw [zpow_neg_one]; exact M.facePerm.symm_apply_apply e⟩⟩
        · rw [openTri_eq_openTriOfDart hT c hsf']; exact hz.mpr hpos
    have hp_d : p ∈ openSegment ℝ (c d.fst) (c d.snd) := by rwa [hd]
    have hp_ds : p ∈ openSegment ℝ (c d.symm.fst) (c d.symm.snd) :=
      openSegment_symm ℝ (c d.fst) (c d.snd) ▸ hp_d
    have hev1 := hev_side d (Or.inl hd) hp_d
    have hev2 := hev_side d.symm (Or.inr hd) hp_ds
    obtain ⟨t₀, ht0, ht1, hp_eq⟩ := (mem_openSegment_iff_complex (c v) (c d.snd) p).mp hp_seg
    have hdv_ne : c d.snd - c v ≠ 0 := by
      intro h0
      have hdist := hdev.tangent d.adj
      rw [hd, dist_eq_norm, show c v - c d.snd = -(c d.snd - c v) by ring, h0, neg_zero,
        norm_zero] at hdist
      linarith [hdev.r_pos v, hdev.r_pos d.snd]
    have hndv : 0 < ‖c d.snd - c v‖ := norm_pos_iff.mpr hdv_ne
    set δ := min t₀ (1 - t₀) * ‖c d.snd - c v‖
    have hδ : 0 < δ := mul_pos (lt_min ht0 (by linarith)) hndv
    have hball_nhds : ∀ᶠ z in nhds p, z ∈ Metric.ball p δ := Metric.ball_mem_nhds p hδ
    filter_upwards [hev1, hev2, hball_nhds] with z hz1 hz2 hzb
    rcases lt_trichotomy (cross2 (c d.fst - c d.snd) (z - c d.snd)) 0 with hlt | heq | hgt
    · rw [starRegion_def]; left; left; left
      apply hz2
      rw [isPosOrientedTriple_iff_cross2]
      change 0 < cross2 (c d.snd - c d.fst) (z - c d.fst)
      have : cross2 (c d.snd - c d.fst) (z - c d.fst) =
          -cross2 (c d.fst - c d.snd) (z - c d.snd) := by
        simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
      linarith
    · rw [starRegion_def]; left; right
      rw [Set.mem_iUnion₂]; refine ⟨d, hd, ?_⟩
      have hcr0 : cross2 (c d.snd - c v) (z - c v) = 0 := by
        rw [← hd]
        have : cross2 (c d.snd - c d.fst) (z - c d.fst) =
            -cross2 (c d.fst - c d.snd) (z - c d.snd) := by
          simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
        linarith
      obtain ⟨t, ht_eq⟩ := exists_param_of_cross2_zero (sub_ne_zero.mp hdv_ne).symm hcr0
      have hdiff : z - p = ((t - t₀ : ℝ) : ℂ) * (c d.snd - c v) := by
        rw [ht_eq, hp_eq]; push_cast; ring
      have hnorm_diff : |t - t₀| * ‖c d.snd - c v‖ < min t₀ (1 - t₀) * ‖c d.snd - c v‖ := by
        have hb' : ‖z - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hb'
        exact hb'
      have habs : |t - t₀| < min t₀ (1 - t₀) := lt_of_mul_lt_mul_right hnorm_diff hndv.le
      rw [abs_lt] at habs
      exact (mem_openSegment_iff_complex _ _ _).mpr ⟨t,
        by linarith [min_le_left t₀ (1 - t₀)], by linarith [min_le_right t₀ (1 - t₀)], ht_eq⟩
    · rw [starRegion_def]; left; left; left
      exact hz1 ((isPosOrientedTriple_iff_cross2 _ _ _).mpr hgt)
  · obtain ⟨hv, hp_ray'⟩ := hp_ray
    obtain ⟨d_v, hdv_sf, hdv_fst⟩ := hv
    set e_prev := M.facePerm⁻¹ d_v
    have heprev_sf : M.SameFace d_out e_prev :=
      hdv_sf.trans ⟨-1, by rw [zpow_neg_one]⟩
    have heprev_snd : e_prev.snd = v := by
      have h1 := M.facePerm_fst e_prev
      dsimp only [e_prev] at h1
      rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm.trans hdv_fst
    have hcv_ne : c v ≠ 0 := by rw [← hdv_fst]; exact hc_ne0 d_v hdv_sf
    have hcdv_ne : c d_v.snd ≠ 0 := by
      simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm d_v) (hsf_fp d_v hdv_sf)
    have hceprev_ne : c e_prev.fst ≠ 0 := hc_ne0 e_prev heprev_sf
    obtain ⟨t₀, ht0, ht1, hp_eq⟩ :=
      (mem_openSegment_iff_complex (c v) (unitDir (c v)) p).mp hp_ray'
    have hp_disk : p ∈ unitDisk := by
      rw [mem_unitDisk, hp_eq]
      calc ‖((1 - t₀ : ℝ) : ℂ) * c v + (t₀ : ℂ) * unitDir (c v)‖
          ≤ ‖((1 - t₀ : ℝ) : ℂ) * c v‖ + ‖(t₀ : ℂ) * unitDir (c v)‖ := norm_add_le _ _
        _ = (1 - t₀) * ‖c v‖ + t₀ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_unitDir, mul_one,
              Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), Real.norm_of_nonneg ht0.le]
        _ < (1 - t₀) * 1 + t₀ := by nlinarith [hlt1 v]
        _ = 1 := by ring
    have hev1 := eventually_mem_openCap_openSegment_u0 (by rwa [hdv_fst]) hcdv_ne
      (by rw [hdv_fst]; exact hlt1 v) (hu_ne_of_outer d_v hdv_sf) hp_disk
      (by rwa [hdv_fst])
    have hev2 := eventually_mem_openCap_openSegment_u1 hceprev_ne (by rwa [heprev_snd])
      (by rw [heprev_snd]; exact hlt1 v) (hu_ne_of_outer e_prev heprev_sf) hp_disk
      (by rwa [heprev_snd])
    set u_v := unitDir (c v)
    set nc := ‖c v‖
    have hcv' : c v = (nc : ℂ) * u_v := (mul_unitDir_eq_self (c v)).symm
    set s₀ := (1 - t₀) * nc + t₀
    have hp_s0 : p = (s₀ : ℂ) * u_v := by
      rw [hp_eq, hcv']; dsimp only [s₀]; push_cast; ring
    have hs0_gt : nc < s₀ := by dsimp only [s₀, nc]; nlinarith [hlt1 v]
    have hs0_lt : s₀ < 1 := by dsimp only [s₀, nc]; nlinarith [hlt1 v]
    set δ := min (s₀ - nc) (1 - s₀)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hball_nhds : ∀ᶠ z in nhds p, z ∈ Metric.ball p δ := Metric.ball_mem_nhds p hδ
    filter_upwards [hev1, hev2, hball_nhds] with z hz1 hz2 hzb
    rcases lt_trichotomy (cross2 u_v z) 0 with hlt | heq | hgt
    · rw [starRegion_def]; left; left; left; rw [starOpen_def]; right
      refine Set.mem_biUnion ⟨heprev_sf, Or.inr heprev_snd⟩ ?_
      rw [hz2, heprev_snd, isPosOrientedTriple_iff_cross2, sub_zero, sub_zero, cross2_anticomm]
      linarith
    · rw [starRegion_def]; right; refine ⟨⟨d_v, hdv_sf, hdv_fst⟩, ?_⟩
      obtain ⟨s, hs_eq⟩ := exists_real_mul_of_cross2_zero (unitDir_ne_zero (c v)) heq
      have hs_eq' : z = (s : ℂ) * u_v := hs_eq
      have hdiff : z - p = ((s - s₀ : ℝ) : ℂ) * u_v := by
        rw [hs_eq', hp_s0]; push_cast; ring
      have habs : |s - s₀| < δ := by
        have hb' : ‖z - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
        rwa [hdiff, norm_mul, Complex.norm_real, norm_unitDir, mul_one, Real.norm_eq_abs] at hb'
      rw [abs_lt] at habs
      have hs_gt : nc < s := by linarith [min_le_left (s₀ - nc) (1 - s₀)]
      have hs_lt : s < 1 := by linarith [min_le_right (s₀ - nc) (1 - s₀)]
      have h1m : 0 < 1 - nc := by linarith [hlt1 v]
      rw [mem_openSegment_iff_complex]
      refine ⟨(s - nc) / (1 - nc), div_pos (by linarith) h1m,
        (div_lt_one h1m).mpr (by linarith), ?_⟩
      change z = ((1 - (s - nc) / (1 - nc) : ℝ) : ℂ) * c v +
        (((s - nc) / (1 - nc) : ℝ) : ℂ) * u_v
      rw [hs_eq', hcv']
      have hne : (1 : ℂ) - (nc : ℂ) ≠ 0 := by exact_mod_cast h1m.ne'
      push_cast; field_simp [hne]; ring
    · rw [starRegion_def]; left; left; left; rw [starOpen_def]; right
      refine Set.mem_biUnion ⟨hdv_sf, Or.inl hdv_fst⟩ ?_
      rw [hz1, hdv_fst, isPosOrientedTriple_iff_cross2, sub_zero, sub_zero]
      exact hgt

/-- `starRegion M d_out c v` is disjoint from every non-incident open inner triangle and every
non-incident open boundary cap. -/
lemma starRegion_disjoint_nonincident {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (v : V) :
    (∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
      q ≠ Quotient.mk _ d_out → ¬ isTriIncident M v q →
      Disjoint (starRegion M d_out c v) (openTri M c q)) ∧
    (∀ e : G.Dart, M.SameFace d_out e → ¬ isCapIncident v e →
      Disjoint (starRegion M d_out c v) (openCap c e)) := by
  have hopen := isOpen_starRegion hT hdev hs_outer hs_sum v
  have hstar_diff : ∀ z ∈ starRegion M d_out c v, z ∉ packingSkeleton M d_out c →
      z ∈ starOpen M d_out c v := by
    intro z hz hns
    rw [starRegion_def] at hz
    rcases hz with ((h1 | h2) | h3) | h4
    · exact h1
    · exfalso; apply hns; rw [Set.mem_singleton_iff] at h2; subst h2
      obtain ⟨d, hd⟩ := exists_dart_of_fst hT v
      rw [packingSkeleton_def]; left; rw [Set.mem_iUnion]
      exact ⟨d, by rw [hd]; exact left_mem_segment ℝ (c v) (c d.snd)⟩
    · exfalso; apply hns
      rw [Set.mem_iUnion₂] at h3; obtain ⟨d, hd, hseg⟩ := h3
      rw [packingSkeleton_def]; left; rw [Set.mem_iUnion]
      exact ⟨d, by rw [hd]; exact openSegment_subset_segment ℝ _ _ hseg⟩
    · exfalso; apply hns
      obtain ⟨⟨d_v, hdv_sf, hdv_fst⟩, h4'⟩ := h4
      rw [packingSkeleton_def]; right; rw [Set.mem_iUnion]
      exact ⟨⟨d_v, hdv_sf⟩, by rw [hdv_fst]; exact openSegment_subset_segment ℝ _ _ h4'⟩
  refine ⟨fun q hq hni ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_,
    fun e he hni ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_⟩
  · have hopen_int : IsOpen (starRegion M d_out c v ∩ openTri M c q) :=
      hopen.inter (isOpen_openTri M c q)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen_int p ⟨hp1, hp2⟩
    obtain ⟨z, hz_ball, hns⟩ := exists_mem_ball_not_mem_skeleton hdev hρ
    have ⟨hz_star, hz_tri⟩ := hball hz_ball
    have hz_open := hstar_diff z hz_star hns
    have hz_disk : z ∈ unitDisk := openTri_subset_unitDisk hT hdev hq hz_tri
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum hz_disk hns
    rw [starOpen_def] at hz_open
    rcases hz_open with h1 | h2
    · rw [Set.mem_iUnion₂] at h1; obtain ⟨q', ⟨hq', hinc'⟩, hz'⟩ := h1
      have := hun.2.1 q' q hq' hq hz' hz_tri
      exact hni (this ▸ hinc')
    · rw [Set.mem_iUnion₂] at h2; obtain ⟨e', ⟨he', _⟩, hz'⟩ := h2
      exact hun.2.2.2 q e' hq he' hz_tri hz'
  · have hopen_int : IsOpen (starRegion M d_out c v ∩ openCap c e) :=
      hopen.inter (isOpen_openCap c e)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen_int p ⟨hp1, hp2⟩
    obtain ⟨z, hz_ball, hns⟩ := exists_mem_ball_not_mem_skeleton hdev hρ
    have ⟨hz_star, hz_cap⟩ := hball hz_ball
    have hz_open := hstar_diff z hz_star hns
    have hz_disk : z ∈ unitDisk := openCap_subset_unitDisk c e hz_cap
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum hz_disk hns
    rw [starOpen_def] at hz_open
    rcases hz_open with h1 | h2
    · rw [Set.mem_iUnion₂] at h1; obtain ⟨q', ⟨hq', _⟩, hz'⟩ := h1
      exact hun.2.2.2 q' e hq' he hz' hz_cap
    · rw [Set.mem_iUnion₂] at h2; obtain ⟨e', ⟨he', hinc'⟩, hz'⟩ := h2
      have := hun.2.2.1 e' e he' he hz' hz_cap
      exact hni (this ▸ hinc')

/-- Every point of `(closure (starRegion M d_out c v) \ starRegion M d_out c v) ∩ unitDisk` lies
in the closed disk of some neighbor of `v`. -/
lemma frontier_starRegion_inter_unitDisk_subset {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (v : V) :
    (closure (starRegion M d_out c v) \ starRegion M d_out c v) ∩ unitDisk ⊆
      ⋃ w ∈ {w : V | G.Adj v w}, Metric.closedBall (c w) (r w) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.Dart
  obtain ⟨_, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hsf_fp : ∀ e : G.Dart, M.SameFace d_out e → M.SameFace d_out (M.facePerm e) :=
    fun _ he ↦ he.trans ⟨1, by simp⟩
  have hlt1 : ∀ u : V, ‖c u‖ < 1 := fun u ↦ by linarith [hdev.r_pos u, hdev.norm_add_r_le_one u]
  have hu_ne_of_outer : ∀ e : G.Dart, M.SameFace d_out e →
      unitDir (c e.fst) ≠ unitDir (c e.snd) := by
    intro e he hEq
    rw [← M.facePerm_fst e] at hEq
    exact facePerm_ne_self M e (hu_inj he (hsf_fp e he) hEq).symm
  have hseg_v_to_w : ∀ {z : ℂ} {w : V}, G.Adj v w → z ∉ starRegion M d_out c v →
      z ∈ segment ℝ (c v) (c w) → z ∈ ⋃ u ∈ {u : V | G.Adj v u}, Metric.closedBall (c u) (r u) := by
    intro z w hadj hns hseg
    obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex (c v) (c w) z).mp hseg
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exfalso; apply hns
      rw [starRegion_def]; left; left; right; rw [hEq]; simp
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · rw [Set.mem_iUnion₂]
        refine ⟨w, hadj, ?_⟩
        rw [hEq]; simp [Metric.mem_closedBall_self (hdev.r_pos w).le]
      · exfalso; apply hns
        rw [starRegion_def]; left; right; rw [Set.mem_iUnion₂]
        exact ⟨⟨(v, w), hadj⟩, rfl, (mem_openSegment_iff_complex _ _ _).mpr ⟨t, ht0', ht1', hEq⟩⟩
  have hray_v : ∀ {z : ℂ}, SimpleGraph.onOuter M d_out v → z ∈ unitDisk →
      z ∉ starRegion M d_out c v → z ∉ segment ℝ (c v) (unitDir (c v)) := by
    intro z hv hz_disk hns hseg
    obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex (c v) (unitDir (c v)) z).mp hseg
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · apply hns; rw [starRegion_def]; left; left; right; rw [hEq]; simp
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · have : ‖z‖ = 1 := by rw [hEq]; simp [norm_unitDir]
        linarith [mem_unitDisk.mp hz_disk]
      · apply hns; rw [starRegion_def]; right
        exact ⟨hv, (mem_openSegment_iff_complex _ _ _).mpr ⟨t, ht0', ht1', hEq⟩⟩
  intro z ⟨⟨hz_cl, hz_not⟩, hz_disk⟩
  rw [starRegion_def, closure_union, closure_union, closure_union, starOpen_def, closure_union]
    at hz_cl
  rcases hz_cl with (((h1 | h2) | h3) | h4) | h5
  · rw [Set.Finite.closure_biUnion (Set.toFinite _)] at h1
    rw [Set.mem_iUnion₂] at h1
    obtain ⟨q, ⟨hq, ⟨d, hd_fst, hqd⟩⟩, hz_cl_q⟩ := h1
    have hd_inner : ¬ M.SameFace d d_out := fun hsf ↦
      hq (by rw [← hqd]; exact Quotient.sound hsf)
    rw [← hqd, openTri_eq_openTriOfDart hT c hd_inner] at hz_cl_q
    have hz_not_tri : z ∉ openTriOfDart M c d := fun h ↦ by
      apply hz_not; rw [starRegion_def]; left; left; left; rw [starOpen_def]; left
      exact Set.mem_biUnion ⟨hq, ⟨d, hd_fst, hqd⟩⟩
        (by rwa [← hqd, openTri_eq_openTriOfDart hT c hd_inner])
    have hpos : IsPosOrientedTriple (c d.snd) (c d.fst) (c (M.facePerm d).snd) :=
      pos_inner_facePerm hdev hd_inner
    have hle := closure_openTriOfDart_subset M c d hz_cl_q
    rw [openTriOfDart_def] at hz_not_tri
    have hbd := mem_tri_boundary_of_closure_diff hpos hle.1 hle.2.1 hle.2.2 hz_not_tri
    have ⟨hadj1, hadj2⟩ := tri_vertices_adj_of_incident hT hd_inner
    rw [hd_fst] at hadj1 hadj2
    rcases hbd with (hs1 | hs2) | hs3
    · rw [hd_fst, segment_symm] at hs1
      exact hseg_v_to_w hadj1 hz_not hs1
    · rw [hd_fst] at hs2
      exact hseg_v_to_w hadj2 hz_not hs2
    · rw [segment_symm] at hs3
      have hadj12 : G.Adj d.snd (M.facePerm d).snd := by
        have := (M.facePerm d).adj; rwa [M.facePerm_fst] at this
      rcases segment_adj_subset_union_closedBall hdev hadj12 hs3 with hm1 | hm2
      · exact Set.mem_biUnion hadj1 hm1
      · exact Set.mem_biUnion hadj2 hm2
  · rw [Set.Finite.closure_biUnion (Set.toFinite _)] at h2
    rw [Set.mem_iUnion₂] at h2
    obtain ⟨e, ⟨he_sf, he_inc⟩, hz_cl_e⟩ := h2
    have hz_not_cap : z ∉ openCap c e := fun h ↦ by
      apply hz_not; rw [starRegion_def]; left; left; left; rw [starOpen_def]; right
      exact Set.mem_biUnion ⟨he_sf, he_inc⟩ h
    have hc0 : c e.fst ≠ 0 := hc_ne0 e he_sf
    have hc1 : c e.snd ≠ 0 := by
      simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) (hsf_fp e he_sf)
    have hbd := mem_cap_boundary_of_closure_diff hc0 hc1 (hlt1 e.fst) (hlt1 e.snd)
      (hu_ne_of_outer e he_sf) hz_disk hz_cl_e hz_not_cap
    rcases he_inc with h1 | h2
    · have hadj : G.Adj v e.snd := h1 ▸ e.adj
      have hv_out : SimpleGraph.onOuter M d_out v := ⟨e, he_sf, h1⟩
      rcases hbd with (hs1 | hs2) | hs3
      · rw [h1] at hs1; exact hseg_v_to_w hadj hz_not hs1
      · rw [h1] at hs2; exact (hray_v hv_out hz_disk hz_not hs2).elim
      · have hb1 := norm_add_r_eq_one_of_onOuter hdev hs_outer
          ⟨M.facePerm e, hsf_fp e he_sf, M.facePerm_fst e⟩
        exact Set.mem_biUnion hadj (segment_outer_ray_subset_closedBall (hdev.r_pos e.snd) hb1 hs3)
    · have hadj : G.Adj v e.fst := (h2 ▸ e.adj).symm
      have hv_out : SimpleGraph.onOuter M d_out v := ⟨M.facePerm e, hsf_fp e he_sf, by
        rw [M.facePerm_fst, h2]⟩
      rcases hbd with (hs1 | hs2) | hs3
      · rw [h2, segment_symm] at hs1; exact hseg_v_to_w hadj hz_not hs1
      · have hb0 := norm_add_r_eq_one_of_onOuter hdev hs_outer ⟨e, he_sf, rfl⟩
        exact Set.mem_biUnion hadj (segment_outer_ray_subset_closedBall (hdev.r_pos e.fst) hb0 hs2)
      · rw [h2] at hs3; exact (hray_v hv_out hz_disk hz_not hs3).elim
  · rw [closure_singleton] at h3
    exfalso; apply hz_not; rw [starRegion_def]; left; left; right; exact h3
  · rw [Set.Finite.closure_biUnion (Set.toFinite _)] at h4
    rw [Set.mem_iUnion₂] at h4
    obtain ⟨d, hd, hcl_seg⟩ := h4
    have hseg : z ∈ segment ℝ (c v) (c d.snd) :=
      closure_minimal (openSegment_subset_segment ℝ _ _) (isClosed_segment_complex _ _) hcl_seg
    exact hseg_v_to_w (hd ▸ d.adj) hz_not hseg
  · by_cases hv : SimpleGraph.onOuter M d_out v
    · have hsub : {w : ℂ | SimpleGraph.onOuter M d_out v ∧
          w ∈ openSegment ℝ (c v) (unitDir (c v))} ⊆ segment ℝ (c v) (unitDir (c v)) :=
        fun _ h ↦ openSegment_subset_segment ℝ _ _ h.2
      have hseg : z ∈ segment ℝ (c v) (unitDir (c v)) :=
        closure_minimal hsub (isClosed_segment_complex _ _) h5
      exact (hray_v hv hz_disk hz_not hseg).elim
    · have hemp : {w : ℂ | SimpleGraph.onOuter M d_out v ∧
          w ∈ openSegment ℝ (c v) (unitDir (c v))} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ hv h.1
      rw [hemp, closure_empty] at h5; exact h5.elim

/-- **Key Containment Theorem**: every open packing disk `Metric.ball (c v) (r v)` is contained in
its own open star region `starRegion M d_out c v`. -/
theorem ball_subset_starRegion {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (v : V) :
    Metric.ball (c v) (r v) ⊆ starRegion M d_out c v := by
  have hopen := isOpen_starRegion hT hdev hs_outer hs_sum v
  have hconn : IsPreconnected (Metric.ball (c v) (r v)) := Metric.isPreconnected_ball
  have hsub_union : Metric.ball (c v) (r v) ⊆
      starRegion M d_out c v ∪ (closure (starRegion M d_out c v))ᶜ := by
    intro z hz
    by_cases hzs : z ∈ starRegion M d_out c v
    · exact Or.inl hzs
    · right
      intro hz_cl
      have hz_disk : z ∈ unitDisk := by
        rw [mem_unitDisk]
        have h1 : ‖z - c v‖ < r v := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖c v + (z - c v)‖ := by ring_nf
          _ ≤ ‖c v‖ + ‖z - c v‖ := norm_add_le _ _
          _ < ‖c v‖ + r v := by linarith
          _ ≤ 1 := hdev.norm_add_r_le_one v
      have hmem := frontier_starRegion_inter_unitDisk_subset hT hdev hs_outer hs_sum v
        ⟨⟨hz_cl, hzs⟩, hz_disk⟩
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨w, hadj, hzw⟩ := hmem
      have h1 : dist z (c v) < r v := Metric.mem_ball.mp hz
      have h2 : dist z (c w) ≤ r w := Metric.mem_closedBall.mp hzw
      have h3 : dist (c v) (c w) = r v + r w := hdev.tangent hadj
      have htri : dist (c v) (c w) ≤ dist (c v) z + dist z (c w) := dist_triangle _ _ _
      rw [dist_comm (c v) z] at htri
      linarith
  have hdisj : Disjoint (starRegion M d_out c v) (closure (starRegion M d_out c v))ᶜ :=
    Disjoint.mono_right (Set.compl_subset_compl.mpr subset_closure) disjoint_compl_right
  have hne : (Metric.ball (c v) (r v) ∩ starRegion M d_out c v).Nonempty :=
    ⟨c v, Metric.mem_ball_self (hdev.r_pos v), by rw [starRegion_def]; left; left; right; rfl⟩
  exact hconn.subset_left_of_subset_union hopen isClosed_closure.isOpen_compl hdisj hsub_union hne

end StarRegionTopology

section DiskCirclePackingRealization

/-- Distinct vertices of a developing packing satisfying the boundary and `2π` interior angle-sum
conditions have disjoint open disks. -/
theorem disjoint_ball_of_isDevelopingPacking {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) :
    Pairwise fun u v ↦ Disjoint (Metric.ball (c u) (r u)) (Metric.ball (c v) (r v)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro p hpu hpv
  have hopen : IsOpen (Metric.ball (c u) (r u) ∩ Metric.ball (c v) (r v)) :=
    Metric.isOpen_ball.inter Metric.isOpen_ball
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen p ⟨hpu, hpv⟩
  obtain ⟨z, hz_ball, hns⟩ := exists_mem_ball_not_mem_skeleton hdev hρ
  have ⟨hzu, hzv⟩ := hball hz_ball
  have hz_su : z ∈ starRegion M d_out c u :=
    ball_subset_starRegion hT hdev hs_outer hs_sum u hzu
  have hz_sv : z ∈ starRegion M d_out c v :=
    ball_subset_starRegion hT hdev hs_outer hs_sum v hzv
  have hz_disk : z ∈ unitDisk := by
    rw [mem_unitDisk]
    have h1 : ‖z - c u‖ < r u := by simpa [Metric.mem_ball, dist_eq_norm] using hzu
    calc ‖z‖ = ‖c u + (z - c u)‖ := by ring_nf
      _ ≤ ‖c u‖ + ‖z - c u‖ := norm_add_le _ _
      _ < ‖c u‖ + r u := by linarith
      _ ≤ 1 := hdev.norm_add_r_le_one u
  have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum hz_disk hns
  have hdisj_u := starRegion_disjoint_nonincident hT hdev hs_outer hs_sum u
  have hdisj_v := starRegion_disjoint_nonincident hT hdev hs_outer hs_sum v
  have hadj : G.Adj u v := by
    rcases hun.1 with ⟨q, hq, hzq⟩ | ⟨e, he, hze⟩
    · have hiu : isTriIncident M u q := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_u.1 q hq hni) hz_su hzq
      have hiv : isTriIncident M v q := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_v.1 q hq hni) hz_sv hzq
      obtain ⟨du, hdu_fst, hdu_q⟩ := hiu
      obtain ⟨dv, hdv_fst, hdv_q⟩ := hiv
      have hdu_in : ¬ M.SameFace du d_out := fun hsf ↦
        hq (by rw [← hdu_q]; exact Quotient.sound hsf)
      have hsame : M.SameFace du dv :=
        @Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) du dv (hdu_q.trans hdv_q.symm)
      have hdv_in3 := sameFace_inner_tri_cases hT hdu_in hsame
      have ⟨ha1, ha2⟩ := tri_vertices_adj_of_incident hT hdu_in
      rcases hdv_in3 with rfl | rfl | rfl
      · exact absurd (hdu_fst.symm.trans hdv_fst) huv
      · rw [M.facePerm_fst] at hdv_fst; rwa [← hdu_fst, ← hdv_fst]
      · rw [M.facePerm_fst] at hdv_fst; rwa [← hdu_fst, ← hdv_fst]
    · have hiu : isCapIncident u e := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_u.2 e he hni) hz_su hze
      have hiv : isCapIncident v e := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_v.2 e he hni) hz_sv hze
      rcases hiu with h1 | h1 <;> rcases hiv with h2 | h2
      · exact absurd (h1.symm.trans h2) huv
      · rw [← h1, ← h2]; exact e.adj
      · rw [← h1, ← h2]; exact e.adj.symm
      · exact absurd (h1.symm.trans h2) huv
  have h1 : dist z (c u) < r u := Metric.mem_ball.mp hzu
  have h2 : dist z (c v) < r v := Metric.mem_ball.mp hzv
  have h3 : dist (c u) (c v) = r u + r v := hdev.tangent hadj
  have htri : dist (c u) (c v) ≤ dist (c u) z + dist z (c v) := dist_triangle _ _ _
  rw [dist_comm (c u) z] at htri
  linarith

/-- Two distinct externally tangent circles in a developing packing must be adjacent in `G`. -/
theorem adj_of_dist_eq_add_r {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {u v : V} (huv : u ≠ v) (htang : dist (c u) (c v) = r u + r v) : G.Adj u v := by
  have hdisj_balls := disjoint_ball_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hru := hdev.r_pos u
  have hrv := hdev.r_pos v
  set t := r u / (r u + r v)
  have ht0 : 0 < t := div_pos hru (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set p := ((1 - t : ℝ) : ℂ) * c u + (t : ℂ) * c v
  have hp_sub_u : p - c u = (t : ℂ) * (c v - c u) := by dsimp only [p]; push_cast; ring
  have hp_sub_v : p - c v = -(((1 - t : ℝ) : ℂ) * (c v - c u)) := by
    dsimp only [p]; push_cast; ring
  have hdist_vu : ‖c v - c u‖ = r u + r v := by
    rw [← dist_eq_norm, dist_comm]; exact htang
  have hpu : dist p (c u) = r u := by
    rw [dist_eq_norm, hp_sub_u, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hdist_vu]
    dsimp only [t]; field_simp [(by linarith : r u + r v ≠ 0)]
  have hpv : dist p (c v) = r v := by
    rw [dist_eq_norm, hp_sub_v, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), hdist_vu]
    dsimp only [t]; field_simp [(by linarith : r u + r v ≠ 0)]; ring
  have hp_cl_u : p ∈ closure (starRegion M d_out c u) := by
    have h1 : p ∈ closure (Metric.ball (c u) (r u)) := by
      rw [closure_ball (c u) hru.ne', Metric.mem_closedBall]; exact hpu.le
    exact closure_mono (ball_subset_starRegion hT hdev hs_outer hs_sum u) h1
  have hp_disk : p ∈ unitDisk := by
    rw [mem_unitDisk]
    have hlt_u : ‖c u‖ < 1 := by linarith [hru, hdev.norm_add_r_le_one u]
    have hlt_v : ‖c v‖ < 1 := by linarith [hrv, hdev.norm_add_r_le_one v]
    calc ‖p‖ ≤ ‖((1 - t : ℝ) : ℂ) * c u‖ + ‖(t : ℂ) * c v‖ := norm_add_le _ _
      _ = (1 - t) * ‖c u‖ + t * ‖c v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
      _ < (1 - t) * 1 + t * 1 := by nlinarith
      _ = 1 := by ring
  by_cases hp_in : p ∈ starRegion M d_out c u
  · have hopen_u := isOpen_starRegion hT hdev hs_outer hs_sum u
    obtain ⟨δ, hδ, hball_u⟩ := Metric.isOpen_iff.mp hopen_u p hp_in
    set s_step := min (δ / 2) (r v / 2)
    have hs_pos : 0 < s_step := lt_min (by linarith) (by linarith)
    set q := p + ((s_step / r v : ℝ) : ℂ) * (c v - p)
    have hq_u : q ∈ starRegion M d_out c u := by
      apply hball_u
      rw [Metric.mem_ball, dist_eq_norm, show q - p = ((s_step / r v : ℝ) : ℂ) * (c v - p) by
          dsimp only [q]; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hs_pos.le hrv.le)]
      have hnorm_vp : ‖c v - p‖ = r v := by rw [← dist_eq_norm, dist_comm]; exact hpv
      rw [hnorm_vp, div_mul_cancel₀ _ hrv.ne']
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hq_v : q ∈ Metric.ball (c v) (r v) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q - c v = (((1 - s_step / r v : ℝ) : ℂ)) * (p - c v) := by
        dsimp only [q]; push_cast; ring
      have hratio_lt : s_step / r v < 1 := (div_lt_one hrv).mpr
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        show ‖p - c v‖ = r v by rw [← dist_eq_norm]; exact hpv]
      have : 0 < s_step / r v := div_pos hs_pos hrv
      nlinarith
    have hopen_int : IsOpen (starRegion M d_out c u ∩ Metric.ball (c v) (r v)) :=
      hopen_u.inter Metric.isOpen_ball
    obtain ⟨ρ, hρ, hball_q⟩ := Metric.isOpen_iff.mp hopen_int q ⟨hq_u, hq_v⟩
    obtain ⟨z, hz_ball, hns⟩ := exists_mem_ball_not_mem_skeleton hdev hρ
    have ⟨hz_su, hz_bv⟩ := hball_q hz_ball
    have hz_sv : z ∈ starRegion M d_out c v :=
      ball_subset_starRegion hT hdev hs_outer hs_sum v hz_bv
    have hz_disk : z ∈ unitDisk := by
      rw [mem_unitDisk]
      have h1 : ‖z - c v‖ < r v := by simpa [Metric.mem_ball, dist_eq_norm] using hz_bv
      calc ‖z‖ = ‖c v + (z - c v)‖ := by ring_nf
        _ ≤ ‖c v‖ + ‖z - c v‖ := norm_add_le _ _
        _ < ‖c v‖ + r v := by linarith
        _ ≤ 1 := hdev.norm_add_r_le_one v
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum hz_disk hns
    have hdisj_u := starRegion_disjoint_nonincident hT hdev hs_outer hs_sum u
    have hdisj_v := starRegion_disjoint_nonincident hT hdev hs_outer hs_sum v
    rcases hun.1 with ⟨qf, hqf, hzq⟩ | ⟨e, he, hze⟩
    · have hiu : isTriIncident M u qf := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_u.1 qf hqf hni) hz_su hzq
      have hiv : isTriIncident M v qf := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_v.1 qf hqf hni) hz_sv hzq
      obtain ⟨du, hdu_fst, hdu_q⟩ := hiu
      obtain ⟨dv, hdv_fst, hdv_q⟩ := hiv
      have hdu_in : ¬ M.SameFace du d_out := fun hsf ↦
        hqf (by rw [← hdu_q]; exact Quotient.sound hsf)
      have hsame : M.SameFace du dv :=
        @Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) du dv (hdu_q.trans hdv_q.symm)
      have hdv_in3 := sameFace_inner_tri_cases hT hdu_in hsame
      have ⟨ha1, ha2⟩ := tri_vertices_adj_of_incident hT hdu_in
      rcases hdv_in3 with rfl | rfl | rfl
      · exact absurd (hdu_fst.symm.trans hdv_fst) huv
      · rw [M.facePerm_fst] at hdv_fst; rwa [← hdu_fst, ← hdv_fst]
      · rw [M.facePerm_fst] at hdv_fst; rwa [← hdu_fst, ← hdv_fst]
    · have hiu : isCapIncident u e := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_u.2 e he hni) hz_su hze
      have hiv : isCapIncident v e := by
        by_contra hni; exact Set.disjoint_left.mp (hdisj_v.2 e he hni) hz_sv hze
      rcases hiu with h1 | h1 <;> rcases hiv with h2 | h2
      · exact absurd (h1.symm.trans h2) huv
      · rw [← h1, ← h2]; exact e.adj
      · rw [← h1, ← h2]; exact e.adj.symm
      · exact absurd (h1.symm.trans h2) huv
  · have hmem := frontier_starRegion_inter_unitDisk_subset hT hdev hs_outer hs_sum u
      ⟨⟨hp_cl_u, hp_in⟩, hp_disk⟩
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨w, hadj_uw, hpw⟩ := hmem
    have hrw := hdev.r_pos w
    have hduw : dist (c u) (c w) = r u + r w := hdev.tangent hadj_uw
    have hpw_eq : dist p (c w) = r w := by
      have hle : dist p (c w) ≤ r w := Metric.mem_closedBall.mp hpw
      have htri : dist (c u) (c w) ≤ dist (c u) p + dist p (c w) := dist_triangle _ _ _
      rw [dist_comm (c u) p, hpu, hduw] at htri
      linarith
    have hcol : c w - p = ((r w / r u : ℝ) : ℂ) * (p - c u) := by
      set x := p - c u
      set y := c w - p
      have hnx : ‖x‖ = r u := by rw [← dist_eq_norm]; exact hpu
      have hny : ‖y‖ = r w := by rw [← dist_eq_norm, dist_comm]; exact hpw_eq
      have hnxy : ‖x + y‖ = r u + r w := by
        rw [show x + y = c w - c u by ring, ← dist_eq_norm, dist_comm]; exact hduw
      have hsq : ‖((r w : ℝ) : ℂ) * x - ((r u : ℝ) : ℂ) * y‖ ^ 2 = 0 := by
        have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (starRingEnd ℂ x * y).re + ‖y‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        have hdot : (starRingEnd ℂ x * y).re = r u * r w := by
          rw [hnx, hny, hnxy] at h1; linarith
        rw [← Complex.normSq_eq_norm_sq]
        have hexp : Complex.normSq (((r w : ℝ) : ℂ) * x - ((r u : ℝ) : ℂ) * y) =
            r w ^ 2 * Complex.normSq x - 2 * r u * r w * (starRingEnd ℂ x * y).re +
              r u ^ 2 * Complex.normSq y := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
            Complex.conj_im]; ring
        rw [hexp, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnx, hny, hdot]; ring
      have hzero : ((r w : ℝ) : ℂ) * x - ((r u : ℝ) : ℂ) * y = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hru_ne : (r u : ℂ) ≠ 0 := by exact_mod_cast hru.ne'
      calc y = (((r u : ℝ) : ℂ) * y) / (r u : ℂ) := by field_simp [hru_ne]
        _ = (((r w : ℝ) : ℂ) * x) / (r u : ℂ) := by rw [sub_eq_zero.mp hzero]
        _ = ((r w / r u : ℝ) : ℂ) * x := by push_cast; ring
    have hcv_p : c v - p = ((r v / r u : ℝ) : ℂ) * (p - c u) := by
      rw [hp_sub_u, show c v - p = -(p - c v) by ring, hp_sub_v, neg_neg]
      have h1 : (1 - t) = (r v / r u) * t := by
        dsimp only [t]; field_simp [(by linarith : r u + r v ≠ 0), hru.ne']; ring
      rw [h1]; push_cast; ring
    have hwv : w = v := by
      by_contra hne
      set ε := min (r w / 2) (r v / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      set q := p + ((ε / r u : ℝ) : ℂ) * (p - c u)
      have hq_w : q ∈ Metric.ball (c w) (r w) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q - c w = -(((r w / r u - ε / r u : ℝ) : ℂ) * (p - c u)) := by
          rw [show q - c w = (q - p) - (c w - p) by ring, hcol]
          dsimp only [q]; push_cast; ring
        have hpos' : 0 ≤ r w / r u - ε / r u := by
          rw [← sub_div]; exact div_nonneg (by linarith [min_le_left (r w / 2) (r v / 2)]) hru.le
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos',
          show ‖p - c u‖ = r u by rw [← dist_eq_norm]; exact hpu, ← sub_div,
          div_mul_cancel₀ _ hru.ne']
        linarith
      have hq_v : q ∈ Metric.ball (c v) (r v) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q - c v = -(((r v / r u - ε / r u : ℝ) : ℂ) * (p - c u)) := by
          rw [show q - c v = (q - p) - (c v - p) by ring, hcv_p]
          dsimp only [q]; push_cast; ring
        have hpos' : 0 ≤ r v / r u - ε / r u := by
          rw [← sub_div]; exact div_nonneg (by linarith [min_le_right (r w / 2) (r v / 2)]) hru.le
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos',
          show ‖p - c u‖ = r u by rw [← dist_eq_norm]; exact hpu, ← sub_div,
          div_mul_cancel₀ _ hru.ne']
        linarith
      exact Set.disjoint_left.mp (hdisj_balls hne) hq_w hq_v
    exact hwv ▸ hadj_uw

/-- **Main Realization Theorem (Part 1)**: every developing circle packing of `(M, d_out)`
satisfying `hs_outer` and `hs_sum` forms a genuine `DiskCirclePacking`. -/
theorem diskCirclePacking_of_isDevelopingPacking {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) :
    DiskCirclePacking G {v | SimpleGraph.onOuter M d_out v} c r where
  r_pos := hdev.r_pos
  disjoint_ball := disjoint_ball_of_isDevelopingPacking hT hdev hs_outer hs_sum
  adj_iff_tangent := fun _ _ huv ↦
    ⟨fun hadj ↦ hdev.tangent hadj,
      fun htang ↦ adj_of_dist_eq_add_r hT hdev hs_outer hs_sum huv htang⟩
  boundary_tangent := fun _ hv ↦ norm_add_r_eq_one_of_onOuter hdev hs_outer hv
  interior_in_disk := fun _ hv ↦ norm_add_r_lt_one_of_not_onOuter hdev hs_sum hv

end DiskCirclePackingRealization

end PaperLib.CirclePacking
