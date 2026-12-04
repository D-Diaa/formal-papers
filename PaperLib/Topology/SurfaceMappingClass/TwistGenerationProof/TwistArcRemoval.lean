module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface

import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Local Path-Connectedness and Arc Removal on Hyperbolic Surfaces

Surface-topology primitives on `TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

- `TopologicalSpace.locallyPathConnectedSpace_hyperbolicSurface`: every closed hyperbolic surface
  is locally path-connected.
- `TopologicalSpace.isConnected_sdiff_of_open_local_sdiff_connected`: removing a subset `S` inside
  an open subset `N ⊆ U` from an open connected set `U` preserves connectedness whenever `U \ S`
  is open and `N \ S` is connected.
- `TopologicalSpace.isConnected_sdiff_range_injective_path`: removing the range of an injective
  path contained in an open connected subset `U` of `HyperbolicSurface g hg` preserves
  connectedness.
-/

@[expose] public section

noncomputable section

open Filter Topology UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval

namespace TopologicalSpace

/-- `HyperbolicSurface g hg` is locally path-connected via the covering projection from `ℍ`. -/
theorem locallyPathConnectedSpace_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    LocallyPathConnectedSpace (HyperbolicSurface g hg) := by
  have : LocallyPathConnectedSpace ℍ :=
    UpperHalfPlane.isOpenEmbedding_coe.locallyPathConnectedSpace
  have hcov := isCoveringMap_hyperbolicSurfaceProj g hg
  refine ⟨fun x ↦ ?_⟩
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨z₀, hz₀⟩ := hyperbolicSurfaceProj_surjective g hg x
  have hpre : hyperbolicSurfaceProj g hg ⁻¹' U ∈ 𝓝 z₀ :=
    hcov.continuous.continuousAt.preimage_mem_nhds (hz₀.symm ▸ hU)
  obtain ⟨V, ⟨hV_open, hz₀V, hV_pc⟩, hV_sub⟩ :=
    (isOpen_isPathConnected_basis z₀).mem_iff.mp hpre
  refine ⟨hyperbolicSurfaceProj g hg '' V, ?_, ?_, ?_⟩
  · exact (hcov.isOpenMap V hV_open).mem_nhds ⟨z₀, hz₀V, hz₀⟩
  · exact hV_pc.image' hcov.continuous.continuousOn
  · rintro _ ⟨w, hwV, rfl⟩; exact hV_sub hwV

/-- Removing a subset `S` of an open subset `N ⊆ U` from an open connected subset `U` of
`HyperbolicSurface g hg` preserves connectedness whenever `U \ S` is open and `N \ S` is
connected. -/
theorem isConnected_sdiff_of_open_local_sdiff_connected {g : ℕ} (hg : 2 ≤ g)
    {U N S : Set (HyperbolicSurface g hg)} (hU_conn : IsConnected U)
    (hN_open : IsOpen N) (hNU : N ⊆ U) (hSN : S ⊆ N)
    (hUS_open : IsOpen (U \ S)) (hNS_conn : IsConnected (N \ S)) :
    IsConnected (U \ S) := by
  have : LocallyPathConnectedSpace (HyperbolicSurface g hg) :=
    locallyPathConnectedSpace_hyperbolicSurface hg
  obtain ⟨x₀, hx₀⟩ := hNS_conn.nonempty
  let W : Set (HyperbolicSurface g hg) := connectedComponentIn (U \ S) x₀
  have hW_sub : W ⊆ U \ S := connectedComponentIn_subset _ _
  have hW_open : IsOpen W := hUS_open.connectedComponentIn
  have hRest_open : IsOpen ((U \ S) \ W) := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyW⟩
    refine Filter.mem_of_superset (hUS_open.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hyU)) ?_
    intro z hz
    refine ⟨connectedComponentIn_subset _ _ hz, fun hzW ↦ hyW ?_⟩
    have hzy : y ∈ connectedComponentIn (U \ S) z :=
      (connectedComponentIn_eq hz) ▸ mem_connectedComponentIn hyU
    have hzx : connectedComponentIn (U \ S) x₀ = connectedComponentIn (U \ S) z :=
      connectedComponentIn_eq hzW
    change y ∈ connectedComponentIn (U \ S) x₀
    rw [hzx]; exact hzy
  have hNS_sub_W : N \ S ⊆ W :=
    hNS_conn.isPreconnected.subset_connectedComponentIn hx₀ (fun y hy ↦ ⟨hNU hy.1, hy.2⟩)
  have hW_union_eq : W ∪ S = W ∪ N := by
    ext y; constructor
    · rintro (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (hSN hy)
    · rintro (hy | hy)
      · exact Or.inl hy
      · by_cases hyS : y ∈ S
        · exact Or.inr hyS
        · exact Or.inl (hNS_sub_W ⟨hy, hyS⟩)
  have hW_union_open : IsOpen (W ∪ S) := hW_union_eq ▸ hW_open.union hN_open
  have hRest_empty : (U \ S) \ W = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hcovU : U ⊆ (W ∪ S) ∪ ((U \ S) \ W) := fun z hz ↦ by
      by_cases hzS : z ∈ S
      · exact Or.inl (Or.inr hzS)
      · by_cases hzW : z ∈ W
        · exact Or.inl (Or.inl hzW)
        · exact Or.inr ⟨⟨hz, hzS⟩, hzW⟩
    obtain ⟨w, -, hw1, hw2⟩ := hU_conn.isPreconnected _ _ hW_union_open hRest_open hcovU
      ⟨x₀, hNU hx₀.1, Or.inl (mem_connectedComponentIn ⟨hNU hx₀.1, hx₀.2⟩)⟩
      ⟨y, hy.1.1, hy⟩
    rcases hw1 with hwW | hwS
    · exact hw2.2 hwW
    · exact hw2.1.2 hwS
  have hW_eq : U \ S = W :=
    Set.Subset.antisymm (fun y hy ↦ by_contra fun hyW ↦ by
      have : y ∈ (U \ S) \ W := ⟨hy, hyW⟩
      rw [hRest_empty] at this; exact this) hW_sub
  rw [hW_eq]
  exact ⟨⟨x₀, mem_connectedComponentIn ⟨hNU hx₀.1, hx₀.2⟩⟩, isPreconnected_connectedComponentIn⟩

/-- Every compact subset `K ⊆ ℍ` on which `hyperbolicSurfaceProj g hg` is injective and maps into
an open set `U` admits an open Euclidean `r`-thickening `N_C ⊆ {w : ℂ | 0 < w.im}` on whose
preimage `N ⊆ ℍ` the covering projection is injective and maps into `U`. -/
private lemma exists_openEmbedding_nhds_compact {g : ℕ} (hg : 2 ≤ g)
    {K : Set ℍ} (hK : IsCompact K) (hKne : K.Nonempty)
    {U : Set (HyperbolicSurface g hg)} (hU : IsOpen U)
    (hKU : hyperbolicSurfaceProj g hg '' K ⊆ U)
    (hKinj : Set.InjOn (hyperbolicSurfaceProj g hg) K) :
    ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ K, Metric.closedBall (z : ℂ) r ⊆ {w : ℂ | 0 < w.im}) ∧
      (∀ w : ℍ, (∃ z ∈ K, dist (w : ℂ) (z : ℂ) < r) → hyperbolicSurfaceProj g hg w ∈ U) ∧
      Set.InjOn (hyperbolicSurfaceProj g hg)
        {w : ℍ | ∃ z ∈ K, dist (w : ℂ) (z : ℂ) < r} := by
  have hcov := isCoveringMap_hyperbolicSurfaceProj g hg
  let K_C : Set ℂ := ((↑) : ℍ → ℂ) '' K
  have hK_C : IsCompact K_C := hK.image UpperHalfPlane.continuous_coe
  let V_C : Set ℂ := ((↑) : ℍ → ℂ) '' (hyperbolicSurfaceProj g hg ⁻¹' U)
  have hV_C_open : IsOpen V_C :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (hU.preimage hcov.continuous)
  have hKV_C : K_C ⊆ V_C := by
    rintro _ ⟨z, hzK, rfl⟩
    exact ⟨z, hKU ⟨z, hzK, rfl⟩, rfl⟩
  have hr₁_ex : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ w ∈ K_C, Metric.closedBall w r₁ ⊆ V_C := by
    by_cases hVc : V_Cᶜ.Nonempty
    · have hcont : Continuous (fun w : ℂ ↦ Metric.infDist w V_Cᶜ) :=
        Metric.continuous_infDist_pt V_Cᶜ
      obtain ⟨w₀, hw₀K, hmin⟩ := hK_C.exists_isMinOn (hKne.image _) hcont.continuousOn
      have hpos : 0 < Metric.infDist w₀ V_Cᶜ := by
        rw [← hV_C_open.isClosed_compl.notMem_iff_infDist_pos hVc]
        exact fun h ↦ h (hKV_C hw₀K)
      refine ⟨Metric.infDist w₀ V_Cᶜ / 2, half_pos hpos, fun w hwK x hx ↦ ?_⟩
      by_contra hxV
      have h1 : Metric.infDist w V_Cᶜ ≤ dist w x := Metric.infDist_le_dist_of_mem hxV
      have h2 : dist w x ≤ Metric.infDist w₀ V_Cᶜ / 2 := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hx
      have h3 : Metric.infDist w₀ V_Cᶜ ≤ Metric.infDist w V_Cᶜ := hmin hwK
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
      exact ⟨1, one_pos, fun _ _ _ _ ↦ hVc ▸ trivial⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hr₁_ex
  have hr₂_ex : ∃ r₂ : ℝ, 0 < r₂ ∧
      Set.InjOn (hyperbolicSurfaceProj g hg)
        {w : ℍ | ∃ z ∈ K, dist (w : ℂ) (z : ℂ) < r₂} := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ w₁ w₂ : ℍ, (∃ z₁ ∈ K, dist (w₁ : ℂ) (z₁ : ℂ) < 1 / ((n : ℝ) + 1)) ∧
        (∃ z₂ ∈ K, dist (w₂ : ℂ) (z₂ : ℂ) < 1 / ((n : ℝ) + 1)) ∧
        hyperbolicSurfaceProj g hg w₁ = hyperbolicSurfaceProj g hg w₂ ∧ w₁ ≠ w₂ := fun n ↦ by
      have h := hno (1 / ((n : ℝ) + 1)) (by positivity)
      rw [Set.InjOn] at h; push Not at h
      obtain ⟨w₁, hw₁, w₂, hw₂, hp, hne⟩ := h
      exact ⟨w₁, w₂, hw₁, hw₂, hp, hne⟩
    choose w₁ w₂ hw₁ hw₂ hp hne using hex
    choose z₁ hz₁K hdz₁ using hw₁
    choose z₂ hz₂K hdz₂ using hw₂
    obtain ⟨a, haK, φ₁, hφ₁_mono, hφ₁_lim⟩ := hK.tendsto_subseq hz₁K
    obtain ⟨b, hbK, φ₂, hφ₂_mono, hφ₂_lim⟩ := hK.tendsto_subseq (fun k ↦ hz₂K (φ₁ k))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ_top : Tendsto ψ atTop atTop :=
      hφ₁_mono.tendsto_atTop.comp hφ₂_mono.tendsto_atTop
    have hz₁_lim : Tendsto (fun k ↦ (z₁ (ψ k) : ℂ)) atTop (𝓝 (a : ℂ)) :=
      (UpperHalfPlane.continuous_coe.tendsto a).comp (hφ₁_lim.comp hφ₂_mono.tendsto_atTop)
    have hz₂_lim : Tendsto (fun k ↦ (z₂ (ψ k) : ℂ)) atTop (𝓝 (b : ℂ)) :=
      (UpperHalfPlane.continuous_coe.tendsto b).comp hφ₂_lim
    have hinv_zero : Tendsto (fun k ↦ (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ_top
    have hw₁_C : Tendsto (fun k ↦ (w₁ (ψ k) : ℂ)) atTop (𝓝 (a : ℂ)) := by
      rw [Metric.tendsto_nhds] at hz₁_lim hinv_zero ⊢
      intro ε hε
      filter_upwards [hz₁_lim (ε / 2) (half_pos hε), hinv_zero (ε / 2) (half_pos hε)] with k hk1 hk2
      have h2 : 1 / ((ψ k : ℝ) + 1) < ε / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2; exact hk2
      exact (dist_triangle _ (z₁ (ψ k) : ℂ) _).trans_lt (by linarith [hdz₁ (ψ k)])
    have hw₂_C : Tendsto (fun k ↦ (w₂ (ψ k) : ℂ)) atTop (𝓝 (b : ℂ)) := by
      rw [Metric.tendsto_nhds] at hz₂_lim hinv_zero ⊢
      intro ε hε
      filter_upwards [hz₂_lim (ε / 2) (half_pos hε), hinv_zero (ε / 2) (half_pos hε)] with k hk1 hk2
      have h2 : 1 / ((ψ k : ℝ) + 1) < ε / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2; exact hk2
      exact (dist_triangle _ (z₂ (ψ k) : ℂ) _).trans_lt (by linarith [hdz₂ (ψ k)])
    have hw₁_lim : Tendsto (fun k ↦ w₁ (ψ k)) atTop (𝓝 a) :=
      UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr hw₁_C
    have hw₂_lim : Tendsto (fun k ↦ w₂ (ψ k)) atTop (𝓝 b) :=
      UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr hw₂_C
    have hpab : hyperbolicSurfaceProj g hg a = hyperbolicSurfaceProj g hg b :=
      tendsto_nhds_unique ((hcov.continuous.tendsto a).comp hw₁_lim)
        (by simpa only [Function.comp_def, hp] using (hcov.continuous.tendsto b).comp hw₂_lim)
    have hab : a = b := hKinj haK hbK hpab
    subst hab
    obtain ⟨e, ha_src, he_eq⟩ := hcov.isLocalHomeomorph a
    have hev : ∀ᶠ k in atTop, w₁ (ψ k) ∈ e.source ∧ w₂ (ψ k) ∈ e.source :=
      (hw₁_lim.eventually (e.open_source.mem_nhds ha_src)).and
        (hw₂_lim.eventually (e.open_source.mem_nhds ha_src))
    obtain ⟨k, hk1, hk2⟩ := hev.exists
    have heq : e (w₁ (ψ k)) = e (w₂ (ψ k)) := by
      rw [← congrFun he_eq (w₁ (ψ k)), ← congrFun he_eq (w₂ (ψ k))]; exact hp (ψ k)
    exact hne (ψ k) (e.injOn hk1 hk2 heq)
  obtain ⟨r₂, hr₂_pos, hr₂_inj⟩ := hr₂_ex
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_, ?_, ?_⟩
  · intro z hzK w hw
    have hwV : w ∈ V_C := hr₁_sub (z : ℂ) ⟨z, hzK, rfl⟩
      (Metric.closedBall_subset_closedBall (min_le_left r₁ r₂) hw)
    obtain ⟨u, _, rfl⟩ := hwV
    exact u.im_pos
  · rintro w ⟨z, hzK, hdz⟩
    have hwV : (w : ℂ) ∈ V_C := hr₁_sub (z : ℂ) ⟨z, hzK, rfl⟩
      (Metric.mem_closedBall.mpr (hdz.le.trans (min_le_left r₁ r₂)))
    obtain ⟨u, huU, huw⟩ := hwV
    have : u = w := UpperHalfPlane.coe_injective huw
    exact this ▸ huU
  · refine hr₂_inj.mono ?_
    rintro w ⟨z, hzK, hdz⟩
    exact ⟨z, hzK, hdz.trans_le (min_le_right r₁ r₂)⟩

/-- Removing the range of an injective path `p` contained in an open connected subset `U` of
`HyperbolicSurface g hg` preserves connectedness. -/
theorem isConnected_sdiff_range_injective_path {g : ℕ} (hg : 2 ≤ g)
    {U : Set (HyperbolicSurface g hg)} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {a b : HyperbolicSurface g hg} {p : Path a b} (hp_inj : Function.Injective p)
    (hp_sub : Set.range p ⊆ U) :
    IsConnected (U \ Set.range p) := by
  have hcov := isCoveringMap_hyperbolicSurfaceProj g hg
  obtain ⟨z₀, hz₀⟩ := hyperbolicSurfaceProj_surjective g hg (p 0)
  obtain ⟨pLift, hpLift_p, -⟩ := hcov.exists_path_lifts p.toContinuousMap z₀ hz₀.symm
  have hpLift_proj : ∀ t : I, hyperbolicSurfaceProj g hg (pLift t) = p t :=
    fun t ↦ congrFun hpLift_p t
  have hpLift_inj : Function.Injective pLift := fun s t h ↦
    hp_inj (by rw [← hpLift_proj s, ← hpLift_proj t, h])
  have hK_inj : Set.InjOn (hyperbolicSurfaceProj g hg) (Set.range pLift) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hp
    rw [hpLift_proj s, hpLift_proj t] at hp
    rw [hp_inj hp]
  have hK_comp : IsCompact (Set.range pLift) := isCompact_range pLift.continuous
  have hKU : hyperbolicSurfaceProj g hg '' Set.range pLift ⊆ U := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [hpLift_proj t]; exact hp_sub ⟨t, rfl⟩
  obtain ⟨r, hr_pos, hr_im, hr_U, hr_inj⟩ :=
    exists_openEmbedding_nhds_compact hg hK_comp ⟨pLift 0, 0, rfl⟩ hU_open hKU hK_inj
  let p_C : Path (pLift 0 : ℂ) (pLift 1 : ℂ) :=
    { toFun := fun t ↦ (pLift t : ℂ)
      continuous_toFun := UpperHalfPlane.continuous_coe.comp pLift.continuous
      source' := rfl
      target' := rfl }
  have hp_C_inj : Function.Injective p_C := UpperHalfPlane.coe_injective.comp hpLift_inj
  have hp_C_comp : IsCompact (Set.range p_C) := isCompact_range p_C.continuous
  let N_C : Set ℂ := ⋃ w ∈ Set.range p_C, Metric.ball w r
  have hN_C_open : IsOpen N_C := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hp_C_sub_N : Set.range p_C ⊆ N_C := fun w hw ↦
    Set.mem_biUnion hw (Metric.mem_ball_self hr_pos)
  have hN_C_bdd : Bornology.IsBounded N_C := by
    obtain ⟨R, hR⟩ := hp_C_comp.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + r)).subset ?_
    rintro z hz
    simp only [N_C, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨w, hw, hdw⟩ := hz
    rw [Metric.mem_closedBall]
    exact (dist_triangle z w 0).trans
      (by linarith [Metric.mem_ball.mp hdw, Metric.mem_closedBall.mp (hR hw)])
  have hN_C_conn : IsConnected N_C := by
    refine ⟨⟨p_C 0, hp_C_sub_N ⟨0, rfl⟩⟩, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
    simp only [N_C, Set.mem_iUnion, exists_prop] at hx hy
    obtain ⟨w₁, hw₁, hx₁⟩ := hx
    obtain ⟨w₂, hw₂, hy₂⟩ := hy
    have h1 : IsPreconnected (Metric.ball w₁ r ∪ Set.range p_C) :=
      (convex_ball w₁ r).isPreconnected.union w₁ (Metric.mem_ball_self hr_pos) hw₁
        (isConnected_range p_C.continuous).isPreconnected
    have h2 : IsPreconnected ((Metric.ball w₁ r ∪ Set.range p_C) ∪ Metric.ball w₂ r) :=
      h1.union w₂ (Or.inr hw₂) (Metric.mem_ball_self hr_pos) (convex_ball w₂ r).isPreconnected
    refine ⟨_, Set.union_subset (Set.union_subset (Set.subset_biUnion_of_mem hw₁) hp_C_sub_N)
      (Set.subset_biUnion_of_mem hw₂), Or.inl (Or.inl hx₁), Or.inr hy₂, h2⟩
  have hfr_comp : IsCompact (frontier N_C) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hN_C_bdd.closure.subset frontier_subset_closure)
  have hfr_disj : frontier N_C ∩ Set.range p_C = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hfr hz
    exact (hN_C_open.frontier_eq ▸ hfr).2 (hp_C_sub_N hz)
  have hN_C_sdiff_ne : (N_C \ Set.range p_C).Nonempty := by
    have hfr_ne : (frontier N_C).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl : IsClosed N_C := by
        rw [← frontier_subset_iff_isClosed, hempty]; exact Set.empty_subset _
      have huniv : N_C = Set.univ :=
        IsClopen.eq_univ ⟨hcl, hN_C_open⟩ hN_C_conn.nonempty
      exact NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hN_C_bdd)
    obtain ⟨y, hy_fr⟩ := hfr_ne
    have hy_not : y ∉ Set.range p_C := fun h ↦ by
      have : y ∈ frontier N_C ∩ Set.range p_C := ⟨hy_fr, h⟩
      rw [hfr_disj] at this; exact this
    obtain ⟨x, hx_not, hx_N⟩ := mem_closure_iff.mp hy_fr.1 (Set.range p_C)ᶜ
      hp_C_comp.isClosed.isOpen_compl hy_not
    exact ⟨x, hx_N, hx_not⟩
  have hN_C_sdiff_conn : IsConnected (N_C \ Set.range p_C) := by
    refine ⟨hN_C_sdiff_ne, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
    have h1 : y ∈ connectedComponentIn (frontier N_C)ᶜ x := by
      have hsub : N_C ⊆ (frontier N_C)ᶜ := fun z hz hfr ↦ (hN_C_open.frontier_eq ▸ hfr).2 hz
      exact (hN_C_conn.isPreconnected.subset_connectedComponentIn hx.1 hsub) hy.1
    have h2 : y ∈ connectedComponentIn (Set.range p_C)ᶜ x := by
      have hc := p_C.isConnected_compl_range_of_injective hp_C_inj
      exact (hc.isPreconnected.connectedComponentIn hx.2).symm ▸ hy.2
    have h3 : y ∈ connectedComponentIn (frontier N_C ∪ Set.range p_C)ᶜ x :=
      TauCeti.janiszewski isClosed_frontier hp_C_comp.isClosed
        hfr_comp.isBounded hp_C_comp.isBounded
        (hfr_disj ▸ isPreconnected_empty) h1 h2
    have hsub_sdiff : connectedComponentIn (frontier N_C ∪ Set.range p_C)ᶜ x ⊆
        N_C \ Set.range p_C := by
      have hopen₁ : IsOpen (N_C \ Set.range p_C) := hN_C_open.sdiff hp_C_comp.isClosed
      have hopen₂ : IsOpen (closure N_C)ᶜ := isClosed_closure.isOpen_compl
      have hpart : (frontier N_C ∪ Set.range p_C)ᶜ ⊆ (N_C \ Set.range p_C) ∪ (closure N_C)ᶜ := by
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hz
        by_cases hzN : z ∈ N_C
        · exact Or.inl ⟨hzN, hz.2⟩
        · right; intro hcl; exact hz.1 (hN_C_open.frontier_eq.symm ▸ ⟨hcl, hzN⟩)
      have hdisj : Disjoint (N_C \ Set.range p_C) (closure N_C)ᶜ :=
        Set.disjoint_left.mpr fun z hz hcl ↦ hcl (subset_closure hz.1)
      intro z hz
      by_contra hnot
      have hne1 : (connectedComponentIn (frontier N_C ∪ Set.range p_C)ᶜ x ∩
          (N_C \ Set.range p_C)).Nonempty :=
        ⟨x, mem_connectedComponentIn (by
          simp only [Set.mem_compl_iff, Set.mem_union, not_or]
          exact ⟨fun hfr ↦ (hN_C_open.frontier_eq ▸ hfr).2 hx.1, hx.2⟩), hx⟩
      have hne2 : (connectedComponentIn (frontier N_C ∪ Set.range p_C)ᶜ x ∩
          (closure N_C)ᶜ).Nonempty :=
        ⟨z, hz, (hpart (connectedComponentIn_subset _ _ hz)).resolve_left hnot⟩
      obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_connectedComponentIn
        (F := (frontier N_C ∪ Set.range p_C)ᶜ) (x := x) (N_C \ Set.range p_C) (closure N_C)ᶜ
        hopen₁ hopen₂ ((connectedComponentIn_subset _ _).trans hpart) hne1 hne2
      exact Set.disjoint_left.mp hdisj hw1 hw2
    exact ⟨connectedComponentIn (frontier N_C ∪ Set.range p_C)ᶜ x, hsub_sdiff,
      mem_connectedComponentIn (by
        simp only [Set.mem_compl_iff, Set.mem_union, not_or]
        exact ⟨fun hfr ↦ (hN_C_open.frontier_eq ▸ hfr).2 hx.1, hx.2⟩),
      h3, isPreconnected_connectedComponentIn⟩
  let N : Set ℍ := {w : ℍ | ∃ z ∈ Set.range pLift, dist (w : ℂ) (z : ℂ) < r}
  have hN_eq : N = ((↑) : ℍ → ℂ) ⁻¹' N_C := by
    ext w; simp only [N, N_C, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, exists_prop,
      Metric.mem_ball]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, hd⟩ ↦ ⟨p_C t, ⟨t, rfl⟩, hd⟩,
      fun ⟨_, ⟨t, rfl⟩, hd⟩ ↦ ⟨pLift t, ⟨t, rfl⟩, hd⟩⟩
  have hN_open : IsOpen N := hN_eq ▸ hN_C_open.preimage UpperHalfPlane.continuous_coe
  have hN_C_im : ∀ w ∈ N_C, 0 < w.im := by
    intro w hw
    simp only [N_C, Set.mem_iUnion, exists_prop] at hw
    obtain ⟨_, ⟨t, rfl⟩, hdw⟩ := hw
    exact hr_im (pLift t) ⟨t, rfl⟩ (Metric.ball_subset_closedBall hdw)
  have hN_sdiff_conn : IsConnected (N \ Set.range pLift) := by
    have himg : ((↑) : ℍ → ℂ) '' (N \ Set.range pLift) = N_C \ Set.range p_C := by
      ext w; constructor
      · rintro ⟨u, ⟨huN, hup⟩, rfl⟩
        refine ⟨by rwa [← Set.mem_preimage, ← hN_eq],
          fun ⟨t, ht⟩ ↦ hup ⟨t, UpperHalfPlane.coe_injective ht⟩⟩
      · rintro ⟨hwN, hwp⟩
        refine ⟨⟨w, hN_C_im w hwN⟩, ⟨by rw [hN_eq]; exact hwN, fun ⟨t, ht⟩ ↦ hwp ⟨t, ?_⟩⟩, rfl⟩
        exact congrArg (fun z : ℍ ↦ (z : ℂ)) ht
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw⟩ := hN_C_sdiff_conn.nonempty
      rw [← himg] at hw; obtain ⟨u, hu, _⟩ := hw; exact ⟨u, hu⟩
    · intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
      have hU₁C : IsOpen (((↑) : ℍ → ℂ) '' U₁) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU₁
      have hU₂C : IsOpen (((↑) : ℍ → ℂ) '' U₂) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU₂
      have hcovC : N_C \ Set.range p_C ⊆ ((↑) : ℍ → ℂ) '' U₁ ∪ ((↑) : ℍ → ℂ) '' U₂ := by
        rw [← himg, ← Set.image_union]; exact Set.image_mono hcov
      obtain ⟨w, hw, ⟨u₁, hu₁, heq₁⟩, ⟨u₂, hu₂, heq₂⟩⟩ :=
        hN_C_sdiff_conn.isPreconnected _ _ hU₁C hU₂C hcovC
          (let ⟨u, hu, hu1⟩ := hne₁; ⟨(u : ℂ), himg ▸ ⟨u, hu, rfl⟩, ⟨u, hu1, rfl⟩⟩)
          (let ⟨u, hu, hu2⟩ := hne₂; ⟨(u : ℂ), himg ▸ ⟨u, hu, rfl⟩, ⟨u, hu2, rfl⟩⟩)
      rw [← himg] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨u, hu, UpperHalfPlane.coe_injective heq₁ ▸ hu₁,
        UpperHalfPlane.coe_injective heq₂ ▸ hu₂⟩
  have hpN_sdiff_eq : hyperbolicSurfaceProj g hg '' (N \ Set.range pLift) =
      (hyperbolicSurfaceProj g hg '' N) \ Set.range p := by
    ext x; constructor
    · rintro ⟨w, ⟨hwN, hwp⟩, rfl⟩
      refine ⟨⟨w, hwN, rfl⟩, fun ⟨t, ht⟩ ↦ hwp ⟨t, hr_inj ⟨pLift t, ⟨t, rfl⟩, by simp [hr_pos]⟩ hwN
        ((hpLift_proj t).trans ht)⟩⟩
    · rintro ⟨⟨w, hwN, rfl⟩, hnot⟩
      exact ⟨w, ⟨hwN, fun ⟨t, htw⟩ ↦ hnot ⟨t, htw ▸ (hpLift_proj t).symm⟩⟩, rfl⟩
  have hpN_sdiff_conn : IsConnected ((hyperbolicSurfaceProj g hg '' N) \ Set.range p) :=
    hpN_sdiff_eq ▸ hN_sdiff_conn.image _ hcov.continuous.continuousOn
  exact isConnected_sdiff_of_open_local_sdiff_connected hg hU_conn
    (hcov.isOpenMap N hN_open) (by rintro _ ⟨w, hwN, rfl⟩; exact hr_U w hwN)
    (by rintro _ ⟨t, rfl⟩; exact ⟨pLift t, ⟨pLift t, ⟨t, rfl⟩, by simp [hr_pos]⟩, hpLift_proj t⟩)
    (hU_open.sdiff (isCompact_range p.continuous).isClosed) hpN_sdiff_conn

/-- Every path component in `F` is contained in the corresponding connected component in `F`. -/
theorem pathComponentIn_sub_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {F : Set X} {x : X} (hx : x ∈ F) :
    pathComponentIn F x ⊆ connectedComponentIn F x :=
  (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
    (mem_pathComponentIn_self hx) pathComponentIn_subset

/-- In a locally path-connected space, the connected component and path component of a point in an
open set coincide. -/
theorem connectedComponentIn_eq_pathComponentIn_of_isOpen {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    connectedComponentIn U x = pathComponentIn U x := by
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  ext y; constructor
  · intro hy
    have hmem : y ∈ U := connectedComponentIn_subset _ _ hy
    have hsub : (⟨y, hmem⟩ : U) ∈ connectedComponent (⟨x, hx⟩ : U) := by
      have hpc : IsPreconnected ((Subtype.val : U → _) ⁻¹' connectedComponentIn U x) := by
        rw [← hU.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image,
          Subtype.image_preimage_coe, Set.inter_eq_right.mpr (connectedComponentIn_subset _ _)]
        exact isPreconnected_connectedComponentIn
      exact hpc.subset_connectedComponent (mem_connectedComponentIn hx) hy
    rw [← pathComponent_eq_connectedComponent] at hsub
    obtain ⟨γ⟩ := hsub
    exact ⟨γ.map continuous_subtype_val, fun t ↦ (γ t).2⟩
  · exact fun hy ↦ pathComponentIn_sub_connectedComponentIn hx hy

/-- In a locally path-connected space, every connected component of an open set is open. -/
theorem isOpen_connectedComponentIn_of_isOpen {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    IsOpen (connectedComponentIn U x) :=
  (connectedComponentIn_eq_pathComponentIn_of_isOpen hU hx) ▸ hU.pathComponentIn x

/-- In a locally path-connected space, the complement inside an open set `U` of one of its
connected components is open. -/
theorem isOpen_sdiff_connectedComponentIn_of_isOpen {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {U : Set X} (hU : IsOpen U) {x : X} :
    IsOpen (U \ connectedComponentIn U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y ⟨hyU, hyW⟩
  refine Filter.mem_of_superset
    ((hU.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyU)) ?_
  intro z hz
  refine ⟨pathComponentIn_subset hz, fun hzW ↦ hyW ?_⟩
  have hzy : y ∈ connectedComponentIn U z :=
    pathComponentIn_sub_connectedComponentIn (pathComponentIn_subset hz) hz.symm
  exact (connectedComponentIn_eq hzW).symm ▸ hzy

/-- Shrinking the radial interval of a product collar yields an open embedding. -/
theorem isOpenEmbedding_prod_Ioo_shrink {δ₁ δ₂ : ℝ} (h12 : δ₁ < δ₂) :
    Topology.IsOpenEmbedding (fun q : Circle × Set.Ioo (-δ₁) δ₁ ↦
      (q.1, (⟨q.2.1, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩ : Set.Ioo (-δ₂) δ₂))) := by
  let g : Set.Ioo (-δ₁) δ₁ → Set.Ioo (-δ₂) δ₂ :=
    fun r ↦ ⟨r.1, by linarith [r.2.1], by linarith [r.2.2]⟩
  refine (Topology.IsOpenEmbedding.id (X := Circle)).prodMap <|
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (f := g)
      (continuous_induced_rng.mpr continuous_subtype_val)
      (fun a b h ↦ Subtype.ext (by
        have := congrArg (Subtype.val : Set.Ioo (-δ₂) δ₂ → ℝ) h
        exact this)) fun U hU ↦ ?_
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU
  have himg : g '' (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' (W ∩ Set.Ioo (-δ₁) δ₁) := by
    ext r; constructor
    · rintro ⟨q, hqW, hqr⟩
      have hv : q.1 = r.1 := congrArg Subtype.val hqr
      exact ⟨hv ▸ hqW, hv ▸ q.2⟩
    · rintro ⟨hrW, hrI⟩; exact ⟨⟨r.1, hrI⟩, hrW, rfl⟩
  rw [himg]; exact (hW_open.inter isOpen_Ioo).preimage continuous_subtype_val

/-- Descend a loop `L : Path x x` to a continuous map `Circle → X` sending
`Circle.exp (2 * π * t)` to `L ⟨t, ht⟩` for all `t ∈ [0, 1]`. -/
noncomputable def loopToCircle {X : Type*} [TopologicalSpace X] {x : X} (L : Path x x) :
    C(Circle, X) := by
  let F : ℝ → X := fun t ↦ L ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hF_per : ∀ t : ℝ, F (t + 1) = F t := fun t ↦ by
    dsimp only [F]; congr 1; exact Subtype.ext (Int.fract_add_one t)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = (⌊t⌋ : ℝ)
    · rw [ht]
      set n : ℤ := ⌊t⌋
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · let gL : ℝ → X := fun s ↦ L (Set.projIcc (0 : ℝ) 1 zero_le_one (s - (n : ℝ) + 1))
        have hgL_cont : Continuous gL :=
          L.continuous.comp (continuous_projIcc.comp
            ((continuous_id.sub continuous_const).add continuous_const))
        have hval : F n = gL n := by
          dsimp only [F, gL]
          have h1 : Int.fract (n : ℝ) = 0 := Int.fract_intCast n
          have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ) - (n : ℝ) + 1) = 1 := by
            ext; simp
          rw [h2, show (⟨Int.fract (n : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = 0
            from Subtype.ext h1, L.source, L.target]
        have heq : F =ᶠ[𝓝[≤] (n : ℝ)] gL := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by linarith : (n : ℝ) - 1 < n)),
            self_mem_nhdsWithin] with s hs_gt hs_le
          have hs_gt' : (n : ℝ) - 1 < s := hs_gt
          have hs_le' : s ≤ (n : ℝ) := hs_le
          rcases eq_or_lt_of_le hs_le' with rfl | hlt
          · exact hval
          · dsimp only [F, gL]
            have hfl : ⌊s⌋ = n - 1 :=
              Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
            have hfr : Int.fract s = s - (n : ℝ) + 1 := by rw [Int.fract, hfl]; push_cast; ring
            have hmem : s - (n : ℝ) + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
            congr 1; apply Subtype.ext
            change Int.fract s = (Set.projIcc (0 : ℝ) 1 zero_le_one (s - (n : ℝ) + 1) : ℝ)
            rw [hfr, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]
        exact hgL_cont.continuousWithinAt.congr_of_eventuallyEq heq hval
      · let gR : ℝ → X := fun s ↦ L (Set.projIcc (0 : ℝ) 1 zero_le_one (s - (n : ℝ)))
        have hgR_cont : Continuous gR :=
          L.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
        have heq : F =ᶠ[𝓝[≥] (n : ℝ)] gR := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : (n : ℝ) < n + 1)),
            self_mem_nhdsWithin] with s hs_lt hs_ge
          have hs_lt' : s < (n : ℝ) + 1 := hs_lt
          have hs_ge' : (n : ℝ) ≤ s := hs_ge
          dsimp only [F, gR]
          have hfl : ⌊s⌋ = n := Int.floor_eq_iff.mpr ⟨hs_ge', hs_lt'⟩
          have hfr : Int.fract s = s - (n : ℝ) := by rw [Int.fract, hfl]
          have hmem : s - (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          congr 1; apply Subtype.ext
          change Int.fract s = (Set.projIcc (0 : ℝ) 1 zero_le_one (s - (n : ℝ)) : ℝ)
          rw [hfr, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]
        exact hgR_cont.continuousWithinAt.congr_of_eventuallyEq heq (by
          dsimp only [F, gR]; congr 1; apply Subtype.ext; simp [Int.fract_intCast])
    · set n : ℤ := ⌊t⌋
      have hgt : (n : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm ht)
      have hlt : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
      let gM : ℝ → X := fun s ↦ L (Set.projIcc (0 : ℝ) 1 zero_le_one (s - (n : ℝ)))
      have hgM_cont : Continuous gM :=
        L.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
      have heq : F =ᶠ[𝓝 t] gM := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩] with s hs
        dsimp only [F, gM]
        have hfl : ⌊s⌋ = n := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
        have hfr : Int.fract s = s - (n : ℝ) := by rw [Int.fract, hfl]
        have hmem : s - (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        congr 1; apply Subtype.ext
        change Int.fract s = (Set.projIcc (0 : ℝ) 1 zero_le_one (s - (n : ℝ)) : ℝ)
        rw [hfr, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]
      exact hgM_cont.continuousAt.congr heq.symm
  exact descendPeriodicCircle F hF_cont hF_per

/-- Evaluation of `loopToCircle L` on `Circle.exp (2 * π * t)` for `t ∈ [0, 1]`. -/
theorem loopToCircle_apply_exp_of_mem_Icc {X : Type*} [TopologicalSpace X] {x : X}
    (L : Path x x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    loopToCircle L (Circle.exp (2 * Real.pi * t)) = L ⟨t, ht⟩ := by
  dsimp only [loopToCircle]
  rw [descendPeriodicCircle_apply_exp]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [show (⟨Int.fract (1 : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = 0
      from Subtype.ext Int.fract_one, L.source]
    exact L.target.symm
  · congr 1; exact Subtype.ext (Int.fract_eq_self.mpr ⟨ht.1, hlt⟩)

/-- The range of `loopToCircle L` equals `Set.range L`. -/
@[simp] theorem range_loopToCircle {X : Type*} [TopologicalSpace X] {x : X} (L : Path x x) :
    Set.range (loopToCircle L) = Set.range L := by
  ext y; constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    set q : ℝ := θ / (2 * Real.pi)
    set t : ℝ := Int.fract q
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hexp : Circle.exp θ = Circle.exp (2 * Real.pi * t) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hq : θ = 2 * Real.pi * q := by dsimp only [q]; field_simp [h2pi]
      rw [hq, circleExp2Pi_eq_iff]
      exact ⟨⌊q⌋, by dsimp only [t]; rw [Int.fract]; ring⟩
    rw [hexp, loopToCircle_apply_exp_of_mem_Icc L ht]
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * (t : ℝ)), loopToCircle_apply_exp_of_mem_Icc L t.2⟩

/-- Gluing two internally disjoint injective paths `P₁ : Path x y` and `P₂ : Path y x` (`x ≠ y`)
via `loopToCircle (P₁.trans P₂)` produces an injective continuous map `Circle → X`. -/
theorem injective_loopToCircle_of_paths {X : Type*} [TopologicalSpace X] {x y : X}
    {P₁ : Path x y} {P₂ : Path y x} (hP₁ : Function.Injective P₁) (hP₂ : Function.Injective P₂)
    (hinter : Set.range P₁ ∩ Set.range P₂ = {x, y}) :
    Function.Injective (loopToCircle (P₁.trans P₂)) := by
  intro u₁ u₂ hu
  have hex : ∀ u : Circle, ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧ u = Circle.exp (2 * Real.pi * t) := by
    intro u
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    set q : ℝ := θ / (2 * Real.pi)
    refine ⟨Int.fract q, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hq : θ = 2 * Real.pi * q := by dsimp only [q]; field_simp [h2pi]
    rw [hq, circleExp2Pi_eq_iff]
    exact ⟨⌊q⌋, by rw [Int.fract]; ring⟩
  obtain ⟨t₁, ht₁, rfl⟩ := hex u₁
  obtain ⟨t₂, ht₂, rfl⟩ := hex u₂
  rw [loopToCircle_apply_exp_of_mem_Icc _ ⟨ht₁.1, ht₁.2.le⟩,
    loopToCircle_apply_exp_of_mem_Icc _ ⟨ht₂.1, ht₂.2.le⟩] at hu
  have hts : t₁ = t₂ := by
    rw [Path.trans_apply, Path.trans_apply] at hu
    split_ifs at hu with h1 h2 h2
    · linarith [congrArg Subtype.val (hP₁ hu)]
    · have hmem : P₁ ⟨2 * t₁, ⟨by linarith [ht₁.1], by linarith⟩⟩ ∈ ({x, y} : Set X) := by
        rw [← hinter]; exact ⟨⟨_, rfl⟩, hu ▸ ⟨_, rfl⟩⟩
      rcases hmem with hx | hy
      · have : 2 * t₂ - 1 = 1 :=
          congrArg Subtype.val (hP₂ ((hu.symm.trans hx).trans P₂.target.symm))
        linarith [ht₂.2]
      · have h1' : 2 * t₁ = 1 := congrArg Subtype.val (hP₁ (hy.trans P₁.target.symm))
        have h2' : 2 * t₂ - 1 = 0 :=
          congrArg Subtype.val (hP₂ ((hu.symm.trans hy).trans P₂.source.symm))
        linarith
    · have hmem : P₁ ⟨2 * t₂, ⟨by linarith [ht₂.1], by linarith⟩⟩ ∈ ({x, y} : Set X) := by
        rw [← hinter]; exact ⟨⟨_, rfl⟩, hu.symm ▸ ⟨_, rfl⟩⟩
      rcases hmem with hx | hy
      · have : 2 * t₁ - 1 = 1 :=
          congrArg Subtype.val (hP₂ ((hu.trans hx).trans P₂.target.symm))
        linarith [ht₁.2]
      · have h2' : 2 * t₂ = 1 := congrArg Subtype.val (hP₁ (hy.trans P₁.target.symm))
        have h1' : 2 * t₁ - 1 = 0 :=
          congrArg Subtype.val (hP₂ ((hu.trans hy).trans P₂.source.symm))
        linarith
    · linarith [congrArg Subtype.val (hP₂ hu)]
  rw [hts]

end TopologicalSpace
