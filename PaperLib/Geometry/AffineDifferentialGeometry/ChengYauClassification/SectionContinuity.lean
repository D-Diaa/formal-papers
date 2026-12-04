module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SectionGraph
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Continuity Method and Global Section Graphs for Hyperbolic Affine Spheres

Using the section-graph calculus from `SectionGraph`, we run the continuity method on the connected
sublevels `U_C = sectionSublevel f ν p₀ C` to establish:

- `TauCeti.IsHyperbolicAffineSphere.sectionGraph_of_isCompact_closure` (Theorem A): if
  `closure U_C` is compact (`C > lam⁻¹`), then `proj = sectionMap p₀` is injective on
  `closure U_C`, `lam⁻¹ ≤ w` on `closure U_C`, and `proj '' U_C` is open convex with smooth
  inverse.
- `TauCeti.IsHyperbolicAffineSphere.globalSectionGraph_of_forall_isCompact` (Theorem B): if `M`
  is connected and every `closure U_C` (`C > lam⁻¹`) is compact, then `proj` is a global
  smooth diffeomorphism onto `ker (ν p₀)` with convex height `F = u ∘ ψ`.
- `TauCeti.IsHyperbolicAffineSphere.sectionGraph_sup_of_not_forall_isCompact` (Theorem C): if some
  sublevel closure fails to be compact, there is a minimal non-compact threshold `C* > lam⁻¹` on
  which `U_{C*}` is still a convex section graph with `lam⁻¹ ≤ w, u`.
- `TauCeti.IsHyperbolicAffineSphere.forall_isCompact_of_isProperMap` (Theorem D): a proper
  immersion `f : M → V` has compact sublevel closures `closure U_C` for all `C > lam⁻¹`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff Manifold Submodule

namespace TauCeti

section ContinuityMethod

variable {n : ℕ} {M V : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- Base step of the continuity method: there always exists `t₀ > lam⁻¹` such that `U_{t₀}`
is a convex section graph with compact closure and `0 < w` on `U_{t₀}`. -/
private lemma exists_base_sectionGraph
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M) :
    ∃ t₀ : ℝ, lam⁻¹ < t₀ ∧
      Set.InjOn (hS.sectionMap p₀) (sectionSublevel f ν p₀ t₀) ∧
      Convex ℝ (hS.sectionMap p₀ '' sectionSublevel f ν p₀ t₀) ∧
      (∀ p ∈ sectionSublevel f ν p₀ t₀, 0 < ν p (f p₀)) ∧
      IsCompact (closure (sectionSublevel f ν p₀ t₀)) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  have hw0 : ν p₀ (f p₀) ≠ 0 := by
    rw [hS.conormal_imm p₀]; exact inv_ne_zero hS.lam_pos.ne'
  obtain ⟨V₀, W₀, ψ₀, hV₀_o, hp₀V₀, hW₀_o, h0W₀,
      hψ₀_sm, hV₀_prop, hW₀_prop⟩ :=
    hS.exists_local_sectionGraph p₀ p₀ hw0
  rw [hS.sectionMap_self p₀] at h0W₀
  have hψ0 : ψ₀ 0 = p₀ := by
    have := (hV₀_prop p₀ hp₀V₀).2.1; rwa [hS.sectionMap_self p₀] at this
  have hw_cont : Continuous (fun q ↦ ν q (f p₀)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (f p₀)).continuous).comp hS.contMDiff_conormal.continuous
  let N : Set M := V₀ ∩ {q : M | 0 < ν q (f p₀)}
  have hN_open : IsOpen N := hV₀_o.inter (isOpen_lt continuous_const hw_cont)
  have hp₀N : p₀ ∈ N :=
    ⟨hp₀V₀, by
      change 0 < ν p₀ (f p₀); rw [hS.conormal_imm p₀]; exact inv_pos.mpr hS.lam_pos⟩
  let W_N : Set H := W₀ ∩ ψ₀ ⁻¹' N
  have hWN_open : IsOpen W_N := hψ₀_sm.continuousOn.isOpen_inter_preimage hW₀_o hN_open
  have h0WN : (0 : H) ∈ W_N := ⟨h0W₀, by change ψ₀ 0 ∈ N; rwa [hψ0]⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hWN_open 0 h0WN
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcl_sub : closure (Metric.ball (0 : H) r') ⊆ W_N :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by dsimp only [r']; linarith)).trans hr_sub)
  have hN_prop : ∀ q ∈ N, proj q ∈ W_N ∧ ψ₀ (proj q) = q ∧ 0 < ν q (f p₀) :=
    fun q hq ↦
      ⟨⟨(hV₀_prop q hq.1).1, by
        change ψ₀ (proj q) ∈ N; rw [(hV₀_prop q hq.1).2.1]; exact hq⟩,
        (hV₀_prop q hq.1).2.1, hq.2⟩
  have hWN_prop : ∀ y ∈ W_N, ψ₀ y ∈ N ∧ proj (ψ₀ y) = y :=
    fun y hy ↦ ⟨hy.2, (hW₀_prop y hy.1).2⟩
  let F₀ : H → ℝ := fun y ↦ ν p₀ (f (ψ₀ y))
  have hF₀_cont : ContinuousOn F₀ W_N :=
    ((ν p₀).continuous.comp hS.contMDiff_imm.continuous).comp_continuousOn
      (hψ₀_sm.continuousOn.mono inter_subset_left)
  have hfr_gt : ∀ y ∈ frontier (Metric.ball (0 : H) r'), lam⁻¹ < F₀ y := fun y hy ↦ by
    have hy_ne : y ≠ 0 := by
      intro h0y
      have : (0 : H) ∈ interior (Metric.ball (0 : H) r') := by
        rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr'_pos
      exact hy.2 (h0y ▸ this)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ W_N := fun t ht ↦ by
      have h1 : t • y ∈ closure (Metric.ball (0 : H) r') := by
        have h2 := (convex_ball (0 : H) r').closure (subset_closure (Metric.mem_ball_self hr'_pos))
          hy.1 (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
        simpa only [smul_zero, zero_add] using h2
      exact hcl_sub h1
    exact hS.sectionGraph_radial_gt_inv_lam p₀ hWN_open (hψ₀_sm.mono inter_subset_left)
      (fun z hz ↦ (hWN_prop z hz).2) hψ0 hy_ne hseg
      fun s hs ↦ (hN_prop _ (hWN_prop _ (hseg s hs)).1).2.2
  have hfr_comp : IsCompact (frontier (Metric.ball (0 : H) r')) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      Metric.isBounded_ball.closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier (Metric.ball (0 : H) r')).Nonempty := by
    have hfinH : Module.finrank ℝ H = n := hS.finrank_ker_conormal p₀
    have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hfinH]; omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    let y : H := (r' / ‖u‖) • u
    have hy_norm : ‖y‖ = r' := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr'_pos (norm_pos_iff.mpr hu)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    refine ⟨y, ?_, ?_⟩
    · have htend : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • y) atTop (𝓝 y) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero, one_smul] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const y
      refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk1 : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), hy_norm]
      nlinarith [inv_pos.mpr hk]
    · rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, hy_norm]
      exact lt_irrefl _
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    hfr_comp.exists_isMinOn hfr_ne (hF₀_cont.mono (frontier_subset_closure.trans hcl_sub))
  let t₀ : ℝ := (lam⁻¹ + F₀ y_min) / 2
  have ht₀_gt : lam⁻¹ < t₀ := by dsimp only [t₀]; linarith [hfr_gt y_min hy_min_mem]
  have ht₀_fr : ∀ y ∈ frontier (Metric.ball (0 : H) r'), t₀ < F₀ y := fun y hy ↦ by
    have hle : F₀ y_min ≤ F₀ y := hy_min hy
    dsimp only [t₀]; linarith [hfr_gt y_min hy_min_mem]
  obtain ⟨_, him, hS_conv, hinj, hw_pos, hcl_comp⟩ :=
    hS.sectionSublevel_eq_image_of_convex_nbhd p₀ hN_open hWN_open
      (hψ₀_sm.mono inter_subset_left) hN_prop hWN_prop hψ0
      Metric.isOpen_ball (convex_ball 0 r') Metric.isBounded_ball
      (Metric.mem_ball_self hr'_pos) hcl_sub ht₀_gt ht₀_fr
  exact ⟨t₀, ht₀_gt, hinj, him ▸ hS_conv, hw_pos, hcl_comp⟩

omit [FiniteDimensional ℝ V] in
/-- **Union identity**: for a nonempty bounded-above set `T` of thresholds `> lam⁻¹` closed under
`max`, `U_{sSup T} = ⋃ t ∈ T, U_t`. -/
private lemma sectionSublevel_sSup_eq_biUnion
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {T : Set ℝ} (hT_ne : T.Nonempty) (hT_bdd : BddAbove T)
    (hT_gt : ∀ t ∈ T, lam⁻¹ < t)
    (hT_max : ∀ t₁ ∈ T, ∀ t₂ ∈ T, max t₁ t₂ ∈ T) :
    sectionSublevel f ν p₀ (sSup T) = ⋃ t ∈ T, sectionSublevel f ν p₀ t := by
  let t_star := sSup T
  let A : Set M := ⋃ t ∈ T, sectionSublevel f ν p₀ t
  have hA_sub : A ⊆ sectionSublevel f ν p₀ t_star :=
    iUnion₂_subset fun t ht ↦ hS.sectionSublevel_mono p₀ (le_csSup hT_bdd ht)
  have hA_open : IsOpen A := isOpen_biUnion fun t _ ↦ hS.isOpen_sectionSublevel p₀ t
  obtain ⟨t₀, ht₀⟩ := id hT_ne
  have ht_star_gt : lam⁻¹ < t_star := (hT_gt t₀ ht₀).trans_le (le_csSup hT_bdd ht₀)
  have hp₀A : p₀ ∈ A :=
    mem_biUnion ht₀ (hS.mem_sectionSublevel_self p₀ (hT_gt t₀ ht₀))
  let _ : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin n)) (M := M)
  have hu_cont : Continuous (fun q ↦ ν p₀ (f q)) :=
    (ν p₀).continuous.comp hS.contMDiff_imm.continuous
  have hdiff_open : IsOpen (sectionSublevel f ν p₀ t_star \ A) := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hpU, hpA⟩
    have hup : ν p₀ (f p) < t_star := sectionSublevel_lt p₀ hpU
    obtain ⟨t, htT, hlt⟩ := exists_lt_of_lt_csSup hT_ne hup
    let V := connectedComponentIn {q : M | ν p₀ (f q) < t} p
    have hV_open : IsOpen V := (isOpen_lt hu_cont continuous_const).connectedComponentIn
    have hpV : p ∈ V := mem_connectedComponentIn hlt
    have hV_sub_U : V ⊆ sectionSublevel f ν p₀ t_star := by
      have h1 : V ⊆ {q : M | ν p₀ (f q) < t_star} := fun q hq ↦
        (connectedComponentIn_subset _ _ hq).trans_le (le_csSup hT_bdd htT)
      have h2 := isPreconnected_connectedComponentIn.subset_connectedComponentIn hpV h1
      rwa [← connectedComponentIn_eq hpU] at h2
    have hV_disj : Disjoint V A := by
      rw [disjoint_left]
      rintro q hqV hqA
      obtain ⟨t', ht'T, hqU'⟩ := mem_iUnion₂.mp hqA
      let t'' := max t t'
      have hV_sub : V ⊆ {r : M | ν p₀ (f r) < t''} := fun r hr ↦
        (connectedComponentIn_subset _ _ hr).trans_le (le_max_left t t')
      have hU'_sub : sectionSublevel f ν p₀ t' ⊆ {r : M | ν p₀ (f r) < t''} := fun r hr ↦
        (connectedComponentIn_subset _ _ hr).trans_le (le_max_right t t')
      have hunion_conn : IsPreconnected (V ∪ sectionSublevel f ν p₀ t') :=
        isPreconnected_connectedComponentIn.union' ⟨q, hqV, hqU'⟩
          isPreconnected_connectedComponentIn
      have hunion_sub : V ∪ sectionSublevel f ν p₀ t' ⊆ sectionSublevel f ν p₀ t'' :=
        hunion_conn.subset_connectedComponentIn
          (Or.inr (hS.mem_sectionSublevel_self p₀ (hT_gt t' ht'T)))
          (union_subset hV_sub hU'_sub)
      exact hpA (mem_biUnion (hT_max t htT t' ht'T) (hunion_sub (Or.inl hpV)))
    exact Filter.mem_of_superset (hV_open.mem_nhds hpV) fun q hqV ↦
      ⟨hV_sub_U hqV, disjoint_left.mp hV_disj hqV⟩
  refine Subset.antisymm (fun p hpU ↦ ?_) hA_sub
  by_contra hpA
  have hcov : sectionSublevel f ν p₀ t_star ⊆ A ∪ (sectionSublevel f ν p₀ t_star \ A) :=
    fun q hq ↦ by by_cases h : q ∈ A <;> simp [h, hq]
  obtain ⟨q, -, hqA, hqnotA⟩ :=
    isPreconnected_connectedComponentIn A (sectionSublevel f ν p₀ t_star \ A)
      hA_open hdiff_open hcov ⟨p₀, hS.mem_sectionSublevel_self p₀ ht_star_gt, hp₀A⟩
      ⟨p, hpU, hpU, hpA⟩
  exact hqnotA.2 hqA

/-- **Boundary injectivity**: if `U_t` is a convex section graph with `0 < w` on `U_t` and
`lam⁻¹ < t`, then `proj = sectionMap p₀` is injective on the entire closure `closure U_t` and
`lam⁻¹ ≤ w` on `closure U_t`. -/
private lemma injOn_closure_sectionSublevel
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {t : ℝ} (ht : lam⁻¹ < t)
    (hinj : Set.InjOn (hS.sectionMap p₀) (sectionSublevel f ν p₀ t))
    (hconv : Convex ℝ (hS.sectionMap p₀ '' sectionSublevel f ν p₀ t))
    (hw_pos : ∀ p ∈ sectionSublevel f ν p₀ t, 0 < ν p (f p₀)) :
    (∀ p ∈ closure (sectionSublevel f ν p₀ t), lam⁻¹ ≤ ν p (f p₀)) ∧
      Set.InjOn (hS.sectionMap p₀) (closure (sectionSublevel f ν p₀ t)) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let U := sectionSublevel f ν p₀ t
  let Ω := proj '' U
  obtain ⟨hΩ_open, ψ, hψ_sm, hψ_left, hψ_right⟩ :=
    hS.exists_smooth_inverse_on_image p₀ (hS.isOpen_sectionSublevel p₀ t) hinj
      fun p hp ↦ (hw_pos p hp).ne'
  have h0Ω : (0 : H) ∈ Ω :=
    ⟨p₀, hS.mem_sectionSublevel_self p₀ ht, hS.sectionMap_self p₀⟩
  have hψ0 : ψ 0 = p₀ := by
    have := hψ_left p₀ (hS.mem_sectionSublevel_self p₀ ht)
    rwa [hS.sectionMap_self p₀] at this
  have hbds := hS.sectionGraph_bounds_on_convex p₀ hΩ_open hconv h0Ω hψ_sm
    (fun y hy ↦ (hψ_right y hy).2) hψ0 fun y hy ↦ hw_pos _ (hψ_right y hy).1
  have hw_cl : ∀ p ∈ closure U, lam⁻¹ ≤ ν p (f p₀) := fun p hp ↦ by
    have hw_cont : Continuous (fun q ↦ ν q (f p₀)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (f p₀)).continuous).comp
        hS.contMDiff_conormal.continuous
    exact closure_minimal (fun q hq ↦ by
      have h := (hbds (proj q) ⟨q, hq, rfl⟩).1
      rwa [hψ_left q hq] at h) (isClosed_le continuous_const hw_cont) hp
  refine ⟨hw_cl, fun p₁ hp₁ p₂ hp₂ hprojeq ↦ ?_⟩
  have hmemU : ∀ q₁ ∈ U, ∀ q₂ ∈ closure U, proj q₁ = proj q₂ → q₁ = q₂ :=
    fun q₁ hq₁ q₂ hq₂ heq ↦ by
      obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hq₂
      have hproj_tend : Tendsto (fun k ↦ proj (seq k)) atTop (𝓝 (proj q₁)) := by
        rw [heq]
        exact ((hS.contMDiff_sectionMap p₀).continuous.continuousAt.tendsto).comp hseq_tend
      have hψ_tend : Tendsto (fun k ↦ ψ (proj (seq k))) atTop (𝓝 (ψ (proj q₁))) :=
        (hψ_sm.continuousOn.continuousAt
          (hΩ_open.mem_nhds ⟨q₁, hq₁, rfl⟩)).tendsto.comp hproj_tend
      have hseq_eq : (fun k ↦ ψ (proj (seq k))) = seq :=
        funext fun k ↦ hψ_left (seq k) (hseq_mem k)
      rw [hseq_eq, hψ_left q₁ hq₁] at hψ_tend
      exact tendsto_nhds_unique hψ_tend hseq_tend
  by_cases h1U : p₁ ∈ U
  · exact hmemU p₁ h1U p₂ hp₂ hprojeq
  by_cases h2U : p₂ ∈ U
  · exact (hmemU p₂ h2U p₁ hp₁ hprojeq.symm).symm
  by_contra hne
  have hu1 : ν p₀ (f p₁) = t := hS.eq_of_mem_closure_diff_sectionSublevel p₀ hp₁ h1U
  have hu2 : ν p₀ (f p₂) = t := hS.eq_of_mem_closure_diff_sectionSublevel p₀ hp₂ h2U
  let y : H := proj p₁
  have hprojp₂ : proj p₂ = y := hprojeq.symm
  obtain ⟨V₁, W₁, ψ₁, hV₁_o, hp₁V₁, hW₁_o, hyW₁,
      hψ₁_sm, hV₁_p, hW₁_p⟩ :=
    hS.exists_local_sectionGraph p₀ p₁
      ((inv_pos.mpr hS.lam_pos).trans_le (hw_cl p₁ hp₁)).ne'
  obtain ⟨V₂, W₂, ψ₂, hV₂_o, hp₂V₂, hW₂_o, hyW₂,
      hψ₂_sm, hV₂_p, hW₂_p⟩ :=
    hS.exists_local_sectionGraph p₀ p₂
      ((inv_pos.mpr hS.lam_pos).trans_le (hw_cl p₂ hp₂)).ne'
  change proj p₂ ∈ W₂ at hyW₂
  rw [hprojp₂] at hyW₂
  obtain ⟨D₁, D₂, hD₁_o, hD₂_o, hp₁D₁, hp₂D₂, hdisj⟩ := t2_separation hne
  have hw_cont : Continuous (fun q ↦ ν q (f p₀)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (f p₀)).continuous).comp hS.contMDiff_conormal.continuous
  let N₁ := V₁ ∩ D₁ ∩ {q : M | 0 < ν q (f p₀)}
  let N₂ := V₂ ∩ D₂ ∩ {q : M | 0 < ν q (f p₀)}
  have hN₁_o : IsOpen N₁ := (hV₁_o.inter hD₁_o).inter (isOpen_lt continuous_const hw_cont)
  have hN₂_o : IsOpen N₂ := (hV₂_o.inter hD₂_o).inter (isOpen_lt continuous_const hw_cont)
  have hp₁N₁ : p₁ ∈ N₁ :=
    ⟨⟨hp₁V₁, hp₁D₁⟩, (inv_pos.mpr hS.lam_pos).trans_le (hw_cl p₁ hp₁)⟩
  have hp₂N₂ : p₂ ∈ N₂ :=
    ⟨⟨hp₂V₂, hp₂D₂⟩, (inv_pos.mpr hS.lam_pos).trans_le (hw_cl p₂ hp₂)⟩
  let W : Set H := (W₁ ∩ ψ₁ ⁻¹' N₁) ∩ (W₂ ∩ ψ₂ ⁻¹' N₂)
  have hW_o : IsOpen W :=
    (hψ₁_sm.continuousOn.isOpen_inter_preimage hW₁_o hN₁_o).inter
      (hψ₂_sm.continuousOn.isOpen_inter_preimage hW₂_o hN₂_o)
  have hyW : y ∈ W := by
    refine ⟨⟨hyW₁, ?_⟩, ⟨hyW₂, ?_⟩⟩
    · change ψ₁ (proj p₁) ∈ N₁; rw [(hV₁_p p₁ hp₁V₁).2.1]; exact hp₁N₁
    · change ψ₂ y ∈ N₂; rw [← hprojp₂, (hV₂_p p₂ hp₂V₂).2.1]; exact hp₂N₂
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hW_o y hyW
  have hbranch : ∀ (p_i : M) (N_i : Set M) (W_i : Set H) (ψ_i : H → M),
      p_i ∈ closure U → ν p₀ (f p_i) = t → proj p_i = y →
      IsOpen N_i → p_i ∈ N_i →
      ContMDiffOn 𝓘(ℝ, H) (𝓡 n) ∞ ψ_i (Metric.ball y ρ) →
      (∀ z ∈ Metric.ball y ρ,
        ψ_i z ∈ N_i ∧ proj (ψ_i z) = z ∧ 0 < ν (ψ_i z) (f p₀)) →
      (∀ q ∈ N_i, proj q ∈ W_i ∧ ψ_i (proj q) = q) →
      ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
        (1 - s) • y ∈ Metric.ball y ρ ∧ ψ_i ((1 - s) • y) ∈ U := by
    intro p_i N_i W_i ψ_i hp_cl hu_i hproj_i hNi_o hp_Ni hψi_sm hBi_p hNi_p
    let F_i : H → ℝ := fun z ↦ ν p₀ (f (ψ_i z))
    have hFi_cd : ContDiffOn ℝ ∞ F_i (Metric.ball y ρ) := by
      have h1 : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ F_i (Metric.ball y ρ) :=
        ((ν p₀).contDiff.contMDiff (n := ∞)).comp_contMDiffOn
          (hS.contMDiff_imm.comp_contMDiffOn hψi_sm)
      exact contMDiffOn_iff_contDiffOn.mp h1
    have hψi_y : ψ_i y = p_i := by rw [← hproj_i, (hNi_p p_i hp_Ni).2]
    have hFi_y : F_i y = t := by dsimp only [F_i]; rw [hψi_y, hu_i]
    have hslope_pos : 0 < fderiv ℝ F_i y y := by
      obtain ⟨seq, hseq_U, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hp_cl
      have hproj_tend : Tendsto (fun k ↦ proj (seq k)) atTop (𝓝 y) := by
        rw [← hproj_i]
        exact ((hS.contMDiff_sectionMap p₀).continuous.continuousAt.tendsto).comp hseq_tend
      have h_ev : ∀ᶠ k in atTop, seq k ∈ N_i ∧ proj (seq k) ∈ Metric.ball y ρ :=
        (hseq_tend.eventually (hNi_o.mem_nhds hp_Ni)).and
          (hproj_tend.eventually (Metric.ball_mem_nhds y hρ_pos))
      have h_fderiv_ge : ∀ᶠ k in atTop, ν p₀ (f (seq k)) - lam⁻¹ ≤
          fderiv ℝ F_i (proj (seq k)) (proj (seq k)) := by
        filter_upwards [h_ev] with k ⟨hkN, hkB⟩
        let z := proj (seq k)
        have hF_agree : F_i =ᶠ[𝓝 z] fun w ↦ ν p₀ (f (ψ w)) := by
          let Wz : Set H := Metric.ball y ρ ∩ ψ_i ⁻¹' U
          have hWz_o : IsOpen Wz :=
            hψi_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
              (hS.isOpen_sectionSublevel p₀ t)
          have hzWz : z ∈ Wz :=
            ⟨hkB, by
              change ψ_i (proj (seq k)) ∈ U; rw [(hNi_p (seq k) hkN).2]; exact hseq_U k⟩
          filter_upwards [hWz_o.mem_nhds hzWz] with w hw
          have hψiw_U : ψ_i w ∈ U := hw.2
          have hprojw : proj (ψ_i w) = w := (hBi_p w hw.1).2.1
          have hψeq : ψ w = ψ_i w :=
            calc ψ w = ψ (proj (ψ_i w)) := by rw [hprojw]
              _ = ψ_i w := hψ_left (ψ_i w) hψiw_U
          dsimp only [F_i]; rw [hψeq]
        rw [hF_agree.fderiv_eq]
        have h3 := (hbds z ⟨seq k, hseq_U k, rfl⟩).2.2
        rwa [hψ_left (seq k) (hseq_U k)] at h3
      have hcont_fd : ContinuousAt (fun z : H ↦ fderiv ℝ F_i z z) y := by
        have h1 : ContinuousAt (fderiv ℝ F_i) y :=
          (hFi_cd.contDiffAt (Metric.ball_mem_nhds y hρ_pos)).continuousAt_fderiv (by simp)
        exact h1.clm_apply continuousAt_id
      have hlim_rhs : Tendsto (fun k ↦ fderiv ℝ F_i (proj (seq k)) (proj (seq k))) atTop
          (𝓝 (fderiv ℝ F_i y y)) := hcont_fd.tendsto.comp hproj_tend
      have hlim_lhs :
          Tendsto (fun k ↦ ν p₀ (f (seq k)) - lam⁻¹) atTop (𝓝 (t - lam⁻¹)) := by
        rw [← hu_i]
        exact (((ν p₀).continuous.comp hS.contMDiff_imm.continuous).continuousAt.tendsto.comp
          hseq_tend).sub tendsto_const_nhds
      have hle' := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs h_fderiv_ge
      linarith
    have hrad : HasDerivAt (fun s : ℝ ↦ F_i ((1 - s) • y)) (-fderiv ℝ F_i y y) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • y) (-y) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
        simpa only [neg_one_smul] using h1.smul_const y
      have hfd :
          HasFDerivAt F_i (fderiv ℝ F_i ((1 - (0 : ℝ)) • y)) ((1 - (0 : ℝ)) • y) := by
        simpa only [sub_zero, one_smul] using
          ((hFi_cd.contDiffAt (Metric.ball_mem_nhds y hρ_pos)).differentiableAt
            (by simp)).hasFDerivAt
      simpa only [Function.comp_def, sub_zero, one_smul, map_neg] using hfd.comp_hasDerivAt 0 hline
    have hrad_neg : ∃ δ₁ > 0, ∀ s ∈ Ioo (0 : ℝ) δ₁, F_i ((1 - s) • y) < t := by
      have hquot : Tendsto (fun s : ℝ ↦ (F_i ((1 - s) • y) - F_i y) / s) (𝓝[≠] 0)
          (𝓝 (-fderiv ℝ F_i y y)) := by
        simpa only [zero_add, smul_eq_mul, inv_mul_eq_div, sub_zero, one_smul] using
          hrad.tendsto_slope_zero
      have hev := hquot.eventually (Iio_mem_nhds (neg_lt_zero.mpr hslope_pos))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
      refine ⟨δ₁, hδ₁_pos, fun s hs ↦ ?_⟩
      have h1 : (F_i ((1 - s) • y) - F_i y) / s < 0 :=
        hδ₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1.ne'
      have h2 : F_i ((1 - s) • y) - F_i y < 0 :=
        ((div_neg_iff.mp h1).resolve_left (fun h ↦ not_lt.mpr hs.1.le h.2)).1
      linarith [hFi_y]
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hrad_neg
    have hcont_ray : ContinuousAt (fun s : ℝ ↦ (1 - s) • y) 0 :=
      (continuous_const.sub continuous_id).continuousAt.smul continuousAt_const
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
      (hcont_ray.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds y hρ_pos))
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hs_ball : (1 - s) • y ∈ Metric.ball y ρ :=
      hδ₂ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hs.2.trans_le (min_le_right _ _))
    have hs_lt : F_i ((1 - s) • y) < t := hδ₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hFi_conv : ConvexOn ℝ (Metric.ball y ρ) F_i :=
      hS.sectionGraph_convexOn p₀ Metric.isOpen_ball (convex_ball y ρ) hψi_sm
        (fun z hz ↦ (hBi_p z hz).2.1) (fun z hz ↦ (hBi_p z hz).2.2)
    have hnbhd : N_i ∩ proj ⁻¹' Metric.ball y ρ ∈ 𝓝 p_i :=
      (hNi_o.inter
        (Metric.isOpen_ball.preimage (hS.contMDiff_sectionMap p₀).continuous)).mem_nhds
        ⟨hp_Ni, by
          change proj p_i ∈ Metric.ball y ρ
          rw [hproj_i]; exact Metric.mem_ball_self hρ_pos⟩
    obtain ⟨q, ⟨hqNi, hqB⟩, hqU⟩ := mem_closure_iff_nhds.mp hp_cl _ hnbhd
    let z := proj q
    have hFz_lt : F_i z < t := by
      dsimp only [F_i, z]; rw [(hNi_p q hqNi).2]; exact sectionSublevel_lt p₀ hqU
    have hseg_sub : ψ_i '' segment ℝ z ((1 - s) • y) ⊆ {r : M | ν p₀ (f r) < t} := by
      rintro _ ⟨w, hw_seg, rfl⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw_seg
      have hconv_ineq : F_i (a • z + b • ((1 - s) • y)) ≤
          a * F_i z + b * F_i ((1 - s) • y) := by
        simpa only [smul_eq_mul] using hFi_conv.2 hqB hs_ball ha hb hab
      change F_i (a • z + b • ((1 - s) • y)) < t
      refine hconv_ineq.trans_lt ?_
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hs_lt]
      · have h1 : a * F_i z < a * t := mul_lt_mul_of_pos_left hFz_lt ha_pos
        have h2 : b * F_i ((1 - s) • y) ≤ b * t := mul_le_mul_of_nonneg_left hs_lt.le hb
        have h3 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
        linarith
    have hseg_conn : IsPreconnected (ψ_i '' segment ℝ z ((1 - s) • y)) :=
      (convex_segment z ((1 - s) • y)).isPreconnected.image ψ_i
        (hψi_sm.continuousOn.mono ((convex_ball y ρ).segment_subset hqB hs_ball))
    have hq_mem_seg : q ∈ ψ_i '' segment ℝ z ((1 - s) • y) :=
      ⟨z, left_mem_segment ℝ z ((1 - s) • y), (hNi_p q hqNi).2⟩
    have hmemU_seg : ψ_i '' segment ℝ z ((1 - s) • y) ⊆ U := by
      have h := hseg_conn.subset_connectedComponentIn hq_mem_seg hseg_sub
      rwa [← connectedComponentIn_eq hqU] at h
    exact ⟨hs_ball, hmemU_seg ⟨(1 - s) • y, right_mem_segment ℝ z ((1 - s) • y), rfl⟩⟩
  obtain ⟨δ₁, hδ₁_pos, h1⟩ := hbranch p₁ N₁ W₁ ψ₁ hp₁ hu1 rfl hN₁_o hp₁N₁
    (hψ₁_sm.mono fun z hz ↦ (hρ_sub hz).1.1)
    (fun z hz ↦ ⟨(hρ_sub hz).1.2, (hW₁_p z (hρ_sub hz).1.1).2, (hρ_sub hz).1.2.2⟩)
    (fun q hq ↦ ⟨(hV₁_p q hq.1.1).1, (hV₁_p q hq.1.1).2.1⟩)
  obtain ⟨δ₂, hδ₂_pos, h2⟩ :=
    hbranch p₂ N₂ W₂ ψ₂ hp₂ hu2 hprojp₂ hN₂_o hp₂N₂
      (hψ₂_sm.mono fun z hz ↦ (hρ_sub hz).2.1)
      (fun z hz ↦ ⟨(hρ_sub hz).2.2, (hW₂_p z (hρ_sub hz).2.1).2, (hρ_sub hz).2.2.2⟩)
      (fun q hq ↦ ⟨(hV₂_p q hq.1.1).1, (hV₂_p q hq.1.1).2.1⟩)
  let s₀ := min δ₁ δ₂ / 2
  have hs₀_1 : s₀ ∈ Ioo (0 : ℝ) δ₁ :=
    ⟨half_pos (lt_min hδ₁_pos hδ₂_pos),
      by dsimp only [s₀]; linarith [min_le_left δ₁ δ₂, hδ₁_pos, hδ₂_pos]⟩
  have hs₀_2 : s₀ ∈ Ioo (0 : ℝ) δ₂ :=
    ⟨half_pos (lt_min hδ₁_pos hδ₂_pos),
      by dsimp only [s₀]; linarith [min_le_right δ₁ δ₂, hδ₁_pos, hδ₂_pos]⟩
  obtain ⟨hb1, hu1'⟩ := h1 s₀ hs₀_1
  obtain ⟨hb2, hu2'⟩ := h2 s₀ hs₀_2
  have hproj_eq' : proj (ψ₁ ((1 - s₀) • y)) = proj (ψ₂ ((1 - s₀) • y)) := by
    dsimp only [proj]
    rw [(hW₁_p _ (hρ_sub hb1).1.1).2, (hW₂_p _ (hρ_sub hb2).2.1).2]
  have hpt_eq : ψ₁ ((1 - s₀) • y) = ψ₂ ((1 - s₀) • y) := hinj hu1' hu2' hproj_eq'
  have hD1 : ψ₁ ((1 - s₀) • y) ∈ D₁ := (hρ_sub hb1).1.2.1.2
  have hD2 : ψ₁ ((1 - s₀) • y) ∈ D₂ := hpt_eq ▸ (hρ_sub hb2).2.2.1.2
  exact disjoint_left.mp hdisj hD1 hD2

/-- **Compact open-extension step**: if `t* > lam⁻¹`, `U_{t*}` is a convex section graph with
`0 < w` on `U_{t*}`, and `closure U_{t*}` is compact, then there exists `t₁ > t*` such that
`U_{t₁}` is also a convex section graph with `0 < w` and compact closure. -/
private lemma exists_gt_sectionGraph_of_isCompact_closure
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M)
    {t_star : ℝ} (ht_star : lam⁻¹ < t_star)
    (hK_comp : IsCompact (closure (sectionSublevel f ν p₀ t_star)))
    (hinj : Set.InjOn (hS.sectionMap p₀) (sectionSublevel f ν p₀ t_star))
    (hconv : Convex ℝ (hS.sectionMap p₀ '' sectionSublevel f ν p₀ t_star))
    (hw_pos : ∀ p ∈ sectionSublevel f ν p₀ t_star, 0 < ν p (f p₀)) :
    ∃ t₁ : ℝ, t_star < t₁ ∧
      Set.InjOn (hS.sectionMap p₀) (sectionSublevel f ν p₀ t₁) ∧
      Convex ℝ (hS.sectionMap p₀ '' sectionSublevel f ν p₀ t₁) ∧
      (∀ p ∈ sectionSublevel f ν p₀ t₁, 0 < ν p (f p₀)) ∧
      IsCompact (closure (sectionSublevel f ν p₀ t₁)) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let U := sectionSublevel f ν p₀ t_star
  let K := closure U
  let Ω := proj '' U
  obtain ⟨hw_cl, hinj_K⟩ := injOn_closure_sectionSublevel hS p₀ ht_star hinj hconv hw_pos
  have hw_cont : Continuous (fun q ↦ ν q (f p₀)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (f p₀)).continuous).comp hS.contMDiff_conormal.continuous
  have hK_ne : K.Nonempty := ⟨p₀, subset_closure (hS.mem_sectionSublevel_self p₀ ht_star)⟩
  have hexists_N :
      ∃ N : Set M, IsOpen N ∧ K ⊆ N ∧ Set.InjOn proj N ∧
        ∀ p ∈ N, 0 < ν p (f p₀) := by
    by_contra hno
    push Not at hno
    have hstep : ∀ k : ℕ, ∃ a b : M,
        Metric.infDist a K < ((k : ℝ) + 1)⁻¹ ∧ 0 < ν a (f p₀) ∧
        Metric.infDist b K < ((k : ℝ) + 1)⁻¹ ∧ 0 < ν b (f p₀) ∧
        proj a = proj b ∧ a ≠ b := fun k ↦ by
      let N_k : Set M :=
        {p : M | Metric.infDist p K < ((k : ℝ) + 1)⁻¹} ∩ {p : M | 0 < ν p (f p₀)}
      have hNk_o : IsOpen N_k :=
        (isOpen_lt (Metric.continuous_infDist_pt K) continuous_const).inter
          (isOpen_lt continuous_const hw_cont)
      have hK_sub : K ⊆ N_k := fun p hp ↦
        ⟨by change Metric.infDist p K < _; rw [Metric.infDist_zero_of_mem hp]; positivity,
          (inv_pos.mpr hS.lam_pos).trans_le (hw_cl p hp)⟩
      have hnot_inj : ¬ Set.InjOn proj N_k := fun hi ↦ by
        obtain ⟨p, hp, hle⟩ := hno N_k hNk_o hK_sub hi
        exact not_lt.mpr hle hp.2
      unfold Set.InjOn at hnot_inj; push Not at hnot_inj
      obtain ⟨a, ha, b, hb, hprojab, hne⟩ := hnot_inj
      exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hprojab, hne⟩
    choose a b ha_d _ hb_d _ hprojab hab_ne using hstep
    have ha' : ∀ k : ℕ, ∃ x ∈ K, dist (a k) x < ((k : ℝ) + 1)⁻¹ := fun k ↦
      (Metric.infDist_lt_iff hK_ne).mp (ha_d k)
    have hb' : ∀ k : ℕ, ∃ y ∈ K, dist (b k) y < ((k : ℝ) + 1)⁻¹ := fun k ↦
      (Metric.infDist_lt_iff hK_ne).mp (hb_d k)
    choose x hxK hax using ha'
    choose y hyK hby using hb'
    obtain ⟨p_a, hpaK, φ₁, hφ₁_mono, hφ₁_tend⟩ := hK_comp.tendsto_subseq hxK
    obtain ⟨p_b, hpbK, φ₂, hφ₂_mono, hφ₂_tend⟩ :=
      hK_comp.tendsto_subseq fun k ↦ hyK (φ₁ k)
    let ψ_sub : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ_tend : Tendsto ψ_sub atTop atTop :=
      hφ₁_mono.tendsto_atTop.comp hφ₂_mono.tendsto_atTop
    have hinv_tend : Tendsto (fun k : ℕ ↦ ((ψ_sub k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hψ_tend
    have ha_tend : Tendsto (a ∘ ψ_sub) atTop (𝓝 p_a) := by
      rw [Metric.tendsto_atTop] at hinv_tend ⊢
      have hx_tend : Tendsto (x ∘ ψ_sub) atTop (𝓝 p_a) :=
        hφ₁_tend.comp hφ₂_mono.tendsto_atTop
      rw [Metric.tendsto_atTop] at hx_tend
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hinv_tend (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hx_tend (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 : ((ψ_sub k : ℝ) + 1)⁻¹ < ε / 2 := by
        have := hN₁ k (le_of_max_le_left hk)
        rwa [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at this
      have h2 : dist (x (ψ_sub k)) p_a < ε / 2 := hN₂ k (le_of_max_le_right hk)
      calc dist (a (ψ_sub k)) p_a
          ≤ dist (a (ψ_sub k)) (x (ψ_sub k)) + dist (x (ψ_sub k)) p_a :=
            dist_triangle _ _ _
        _ < ((ψ_sub k : ℝ) + 1)⁻¹ + ε / 2 := add_lt_add (hax (ψ_sub k)) h2
        _ < ε := by linarith
    have hb_tend : Tendsto (b ∘ ψ_sub) atTop (𝓝 p_b) := by
      rw [Metric.tendsto_atTop] at hinv_tend ⊢
      rw [Metric.tendsto_atTop] at hφ₂_tend
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hinv_tend (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hφ₂_tend (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 : ((ψ_sub k : ℝ) + 1)⁻¹ < ε / 2 := by
        have := hN₁ k (le_of_max_le_left hk)
        rwa [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at this
      have h2 : dist (y (ψ_sub k)) p_b < ε / 2 := hN₂ k (le_of_max_le_right hk)
      calc dist (b (ψ_sub k)) p_b
          ≤ dist (b (ψ_sub k)) (y (ψ_sub k)) + dist (y (ψ_sub k)) p_b :=
            dist_triangle _ _ _
        _ < ((ψ_sub k : ℝ) + 1)⁻¹ + ε / 2 := add_lt_add (hby (ψ_sub k)) h2
        _ < ε := by linarith
    have hproj_eq : proj p_a = proj p_b := by
      have haproj :=
        ((hS.contMDiff_sectionMap p₀).continuous.continuousAt.tendsto).comp ha_tend
      have hbproj :=
        ((hS.contMDiff_sectionMap p₀).continuous.continuousAt.tendsto).comp hb_tend
      have heq_seq : (proj ∘ a ∘ ψ_sub) = (proj ∘ b ∘ ψ_sub) :=
        funext fun k ↦ hprojab (ψ_sub k)
      rw [heq_seq] at haproj
      exact tendsto_nhds_unique haproj hbproj
    have hpeq : p_a = p_b := hinj_K hpaK hpbK hproj_eq
    subst hpeq
    obtain ⟨V_a, _, ψ_a, hVa_o, hpaVa, _, _, _, hVa_p, _⟩ :=
      hS.exists_local_sectionGraph p₀ p_a ((inv_pos.mpr hS.lam_pos).trans_le (hw_cl p_a hpaK)).ne'
    have hev := (ha_tend.eventually (hVa_o.mem_nhds hpaVa)).and
      (hb_tend.eventually (hVa_o.mem_nhds hpaVa))
    obtain ⟨k, hka, hkb⟩ := hev.exists
    have h_eq : a (ψ_sub k) = b (ψ_sub k) := by
      dsimp only [proj] at hprojab
      rw [← (hVa_p (a (ψ_sub k)) hka).2.1, ← (hVa_p (b (ψ_sub k)) hkb).2.1, hprojab (ψ_sub k)]
    exact hab_ne (ψ_sub k) h_eq
  obtain ⟨N, hN_open, hK_sub_N, hinj_N, hw_N⟩ := hexists_N
  obtain ⟨hWN_open, ψ_N, hψN_sm, hψN_left, hψN_right⟩ :=
    hS.exists_smooth_inverse_on_image p₀ hN_open hinj_N fun p hp ↦ (hw_N p hp).ne'
  let W_N := proj '' N
  have hψ0 : ψ_N 0 = p₀ := by
    have := hψN_left p₀ (hK_sub_N (subset_closure (hS.mem_sectionSublevel_self p₀ ht_star)))
    rwa [hS.sectionMap_self p₀] at this
  have hprojK_eq : proj '' K = closure Ω := by
    have hprojK_comp : IsCompact (proj '' K) :=
      hK_comp.image (hS.contMDiff_sectionMap p₀).continuous
    refine Subset.antisymm
      (image_closure_subset_closure_image (hS.contMDiff_sectionMap p₀).continuous)
      (hprojK_comp.isClosed.closure_subset_iff.mpr (image_mono subset_closure))
  have hprojK_comp : IsCompact (proj '' K) :=
    hK_comp.image (hS.contMDiff_sectionMap p₀).continuous
  have hprojK_conv : Convex ℝ (proj '' K) := hprojK_eq ▸ hconv.closure
  have hprojK_sub : proj '' K ⊆ W_N := image_mono hK_sub_N
  have hprojK_ne : (proj '' K).Nonempty := hK_ne.image proj
  have hexists_eps : ∃ ε > 0, ∀ y : H, Metric.infDist y (proj '' K) ≤ ε → y ∈ W_N := by
    by_cases hcompl : W_Nᶜ.Nonempty
    · have hpos : ∀ y ∈ proj '' K, 0 < Metric.infDist y W_Nᶜ := fun y hy ↦
        (hWN_open.isClosed_compl.notMem_iff_infDist_pos hcompl).mp (not_not.mpr (hprojK_sub hy))
      obtain ⟨y₀, hy₀, hmin⟩ :=
        hprojK_comp.exists_isMinOn hprojK_ne (Metric.continuous_infDist_pt W_Nᶜ).continuousOn
      refine ⟨Metric.infDist y₀ W_Nᶜ / 2, half_pos (hpos y₀ hy₀), fun y hy ↦ ?_⟩
      by_contra hnot
      obtain ⟨k, hk, hkdist⟩ := hprojK_comp.exists_infDist_eq_dist hprojK_ne y
      have h1 : Metric.infDist k W_Nᶜ ≤ dist y k := by
        rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hnot
      have h2 : Metric.infDist y₀ W_Nᶜ ≤ Metric.infDist k W_Nᶜ := hmin hk
      linarith [hpos y₀ hy₀]
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
      exact ⟨1, zero_lt_one, fun y _ ↦ hcompl ▸ mem_univ y⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := hexists_eps
  let W_ε : Set H := {y : H | Metric.infDist y (proj '' K) < ε}
  have hWε_open : IsOpen W_ε :=
    isOpen_lt (Metric.continuous_infDist_pt (proj '' K)) continuous_const
  have hWε_conv : Convex ℝ W_ε := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    obtain ⟨k₁, hk₁, hd₁⟩ := (Metric.infDist_lt_iff hprojK_ne).mp hy₁
    obtain ⟨k₂, hk₂, hd₂⟩ := (Metric.infDist_lt_iff hprojK_ne).mp hy₂
    refine (Metric.infDist_le_dist_of_mem (hprojK_conv hk₁ hk₂ ha hb hab)).trans_lt ?_
    calc dist (a • y₁ + b • y₂) (a • k₁ + b • k₂)
        = ‖a • (y₁ - k₁) + b • (y₂ - k₂)‖ := by rw [dist_eq_norm]; congr 1; module
      _ ≤ ‖a • (y₁ - k₁)‖ + ‖b • (y₂ - k₂)‖ := norm_add_le _ _
      _ = a * dist y₁ k₁ + b * dist y₂ k₂ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            dist_eq_norm, dist_eq_norm]
      _ < a * ε + b * ε := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · rcases hb.eq_or_lt with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              rw [ha1]; linarith
            · exact add_lt_add (mul_lt_mul_of_pos_left hd₁ ha_pos)
                (mul_lt_mul_of_pos_left hd₂ hb_pos)
      _ = ε := by rw [← add_mul, hab, one_mul]
  have hWε_cl_sub : closure W_ε ⊆ W_N := fun y hy ↦ by
    have hle : Metric.infDist y (proj '' K) ≤ ε :=
      closure_minimal (fun z hz ↦ le_of_lt hz)
        (isClosed_le (Metric.continuous_infDist_pt (proj '' K)) continuous_const) hy
    exact hε_sub y hle
  have hWε_bdd : Bornology.IsBounded W_ε := by
    obtain ⟨R, hR⟩ := hprojK_comp.isBounded.subset_closedBall (0 : H)
    rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
    refine ⟨R + ε, fun y hy ↦ ?_⟩
    obtain ⟨k, hk, hdk⟩ := (Metric.infDist_lt_iff hprojK_ne).mp hy
    have hkR : dist k 0 ≤ R := Metric.mem_closedBall.mp (hR hk)
    rw [Metric.mem_closedBall]
    calc dist y 0 ≤ dist y k + dist k 0 := dist_triangle y k 0
      _ ≤ ε + R := add_le_add hdk.le hkR
      _ = R + ε := add_comm _ _
  have h0_projK : (0 : H) ∈ proj '' K :=
    ⟨p₀, subset_closure (hS.mem_sectionSublevel_self p₀ ht_star), hS.sectionMap_self p₀⟩
  have h0_Wε : (0 : H) ∈ W_ε := by
    change Metric.infDist (0 : H) (proj '' K) < ε
    rw [Metric.infDist_zero_of_mem h0_projK]; exact hε_pos
  let F_N : H → ℝ := fun y ↦ ν p₀ (f (ψ_N y))
  have hFN_on : ContDiffOn ℝ ∞ F_N W_N := by
    have h1 : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ F_N W_N :=
      ((ν p₀).contDiff.contMDiff (n := ∞)).comp_contMDiffOn
        (hS.contMDiff_imm.comp_contMDiffOn hψN_sm)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hΩ_open : IsOpen Ω :=
    (hS.exists_smooth_inverse_on_image p₀ (hS.isOpen_sectionSublevel p₀ t_star) hinj
      fun p hp ↦ (hw_pos p hp).ne').1
  have h0_Ω : (0 : H) ∈ Ω :=
    ⟨p₀, hS.mem_sectionSublevel_self p₀ ht_star, hS.sectionMap_self p₀⟩
  have hfr_gt : ∀ y ∈ frontier W_ε, t_star < F_N y := fun y hy ↦ by
    have hy_notWε : y ∉ W_ε := by have h := hy.2; rwa [hWε_open.interior_eq] at h
    have hy_not_clΩ : y ∉ closure Ω := fun h ↦ by
      rw [← hprojK_eq] at h
      exact hy_notWε (by
        change Metric.infDist y (proj '' K) < ε
        rw [Metric.infDist_zero_of_mem h]; exact hε_pos)
    have hy_ne : y ≠ 0 := fun h0 ↦ hy_notWε (h0 ▸ h0_Wε)
    let S_ray : Set ℝ := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ s • y ∈ Ω}
    have hS_ne : S_ray.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h0_Ω⟩
    have hS_bdd : BddAbove S_ray := ⟨1, fun s hs ↦ hs.1.2⟩
    let s₁ := sSup S_ray
    have hs₁_pos : 0 < s₁ := by
      have hcont : ContinuousAt (fun s : ℝ ↦ s • y) 0 :=
        continuousAt_id.smul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.preimage_mem_nhds (by simpa using hΩ_open.mem_nhds h0_Ω))
      let s₀ := min (δ / 2) 1
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hδ_pos) zero_lt_one
      have hs₀_mem : s₀ ∈ S_ray := ⟨⟨hs₀_pos.le, min_le_right _ _⟩,
        hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))⟩
      exact hs₀_pos.trans_le (le_csSup hS_bdd hs₀_mem)
    have hs₁_lt : s₁ < 1 := by
      have hcont : ContinuousAt (fun s : ℝ ↦ s • y) 1 :=
        continuousAt_id.smul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.preimage_mem_nhds
          (by simpa using isClosed_closure.isOpen_compl.mem_nhds hy_not_clΩ))
      have hle : s₁ ≤ 1 - min (δ / 2) (1 / 2) := by
        refine csSup_le hS_ne fun s hs ↦ ?_
        by_contra hgt; push Not at hgt
        have hdist : dist s 1 < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1.2])]
          linarith [min_le_left (δ / 2) (1 / 2), hδ_pos]
        exact hδ hdist (subset_closure hs.2)
      linarith [lt_min (half_pos hδ_pos) (half_pos zero_lt_one)]
    have hs₁_cl : s₁ • y ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      have hlt : s₁ - δ / (‖y‖ + 1) < s₁ := by
        have : 0 < δ / (‖y‖ + 1) := div_pos hδ (by positivity)
        linarith
      obtain ⟨s, hs, hlt'⟩ := exists_lt_of_lt_csSup hS_ne hlt
      refine ⟨s • y, hs.2, ?_⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (le_csSup hS_bdd hs))]
      have h1 : s₁ - s < δ / (‖y‖ + 1) := by linarith
      calc (s₁ - s) * ‖y‖ < (δ / (‖y‖ + 1)) * (‖y‖ + 1) := by
            have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
            nlinarith [div_pos hδ (by positivity : (0 : ℝ) < ‖y‖ + 1)]
        _ = δ := div_mul_cancel₀ δ (by positivity)
    have hs₁_notΩ : s₁ • y ∉ Ω := fun hmem ↦ by
      have hcont : ContinuousAt (fun s : ℝ ↦ s • y) s₁ :=
        continuousAt_id.smul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.preimage_mem_nhds (hΩ_open.mem_nhds hmem))
      let s₂ := min (s₁ + δ / 2) 1
      have hs₂_gt : s₁ < s₂ := lt_min (by linarith) hs₁_lt
      have hs₂_mem : s₂ ∈ S_ray := ⟨⟨by linarith, min_le_right _ _⟩,
        hδ (by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith [min_le_left (s₁ + δ / 2) 1, hδ_pos])⟩
      exact not_lt.mpr (le_csSup hS_bdd hs₂_mem) hs₂_gt
    have hFN_s₁ : F_N (s₁ • y) = t_star := by
      rw [← hprojK_eq] at hs₁_cl
      obtain ⟨q, hqK, hprojq⟩ := hs₁_cl
      have hq_eq : ψ_N (s₁ • y) = q :=
        calc ψ_N (s₁ • y) = ψ_N (proj q) := by rw [hprojq]
          _ = q := hψN_left q (hK_sub_N hqK)
      have hq_notU : q ∉ U := fun hqU ↦ hs₁_notΩ ⟨q, hqU, hprojq⟩
      dsimp only [F_N]; rw [hq_eq]
      exact hS.eq_of_mem_closure_diff_sectionSublevel p₀ hqK hq_notU
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • y ∈ W_N := fun s hs ↦ by
      have h1 : s • y ∈ closure W_ε := by
        have h2 := hWε_conv.closure (subset_closure h0_Wε) hy.1 (a := 1 - s) (b := s)
          (by linarith [hs.2]) hs.1 (by ring)
        simpa only [smul_zero, zero_add] using h2
      exact hWε_cl_sub h1
    let φ : ℝ → ℝ := fun s ↦ F_N (s • y)
    have hray_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ s • y) := contDiff_id.smul contDiff_const
    have hφ_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ s := fun s hs ↦
      ContDiffAt.comp (g := F_N) s
        (hFN_on.contDiffAt (hWN_open.mem_nhds (hseg s hs))) hray_cd.contDiffAt
    have hstrict := hS.sectionGraph_radial_strictMono_deriv p₀ hWN_open hψN_sm
      (fun z hz ↦ (hψN_right z hz).2) hy_ne hseg fun s hs ↦ hw_N _ (hψN_right _ (hseg s hs)).1
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope φ hs₁_pos
      (fun s hs ↦ (hφ_cd s ⟨hs.1, hs.2.trans hs₁_lt.le⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hφ_cd s ⟨hs.1.le, hs.2.le.trans hs₁_lt.le⟩).differentiableAt
        (by simp)).differentiableWithinAt)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope φ hs₁_lt
      (fun s hs ↦ (hφ_cd s ⟨hs₁_pos.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hφ_cd s ⟨hs₁_pos.le.trans hs.1.le, hs.2.le⟩).differentiableAt
        (by simp)).differentiableWithinAt)
    have hlt_der : deriv φ c₁ < deriv φ c₂ :=
      hstrict ⟨hc₁.1.le, hc₁.2.le.trans hs₁_lt.le⟩
        ⟨hs₁_pos.le.trans hc₂.1.le, hc₂.2.le⟩ (hc₁.2.trans hc₂.1)
    have hφ0 : φ 0 = lam⁻¹ := by simp [φ, F_N, hψ0, hS.conormal_imm p₀]
    have hφs₁ : φ s₁ = t_star := hFN_s₁
    have hφ1 : φ 1 = F_N y := by simp [φ]
    rw [hslope₁, hslope₂, hφ0, hφs₁, hφ1, sub_zero] at hlt_der
    have hpos₁ : 0 < (t_star - lam⁻¹) / s₁ := div_pos (by linarith) hs₁_pos
    have hpos₂ : 0 < (F_N y - t_star) / (1 - s₁) := hpos₁.trans hlt_der
    have hnum : 0 < F_N y - t_star :=
      ((div_pos_iff.mp hpos₂).resolve_right
        (fun h ↦ not_lt.mpr (by linarith : 0 ≤ 1 - s₁) h.2)).1
    linarith
  have hfr_comp : IsCompact (frontier W_ε) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      hWε_bdd.closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier W_ε).Nonempty := by
    have hfinH : Module.finrank ℝ H = n := hS.finrank_ker_conormal p₀
    have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hfinH]; omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    obtain ⟨R, hR⟩ := hWε_bdd.subset_closedBall (0 : H)
    let y₁ : H := ((max R 0 + 1) / ‖u‖) • u
    have hy₁_not : y₁ ∉ W_ε := fun h ↦ by
      have h1 := hR h
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 : ‖y₁‖ = max R 0 + 1 := by
        dsimp only [y₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) (norm_pos_iff.mpr hu)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
      linarith [le_max_left R 0]
    let S_f : Set ℝ := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ s • y₁ ∈ W_ε}
    have hSf_ne : S_f.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h0_Wε⟩
    have hSf_bdd : BddAbove S_f := ⟨1, fun s hs ↦ hs.1.2⟩
    let s_f := sSup S_f
    refine ⟨s_f • y₁, ?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hSf_ne
        (show s_f - δ / (‖y₁‖ + 1) < s_f by
          linarith [div_pos hδ (by positivity : (0 : ℝ) < ‖y₁‖ + 1)])
      refine ⟨s • y₁, hs.2, ?_⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (le_csSup hSf_bdd hs))]
      calc (s_f - s) * ‖y₁‖ < (δ / (‖y₁‖ + 1)) * (‖y₁‖ + 1) := by
            have hny : 0 ≤ ‖y₁‖ := norm_nonneg y₁
            nlinarith [div_pos hδ (by positivity : (0 : ℝ) < ‖y₁‖ + 1)]
        _ = δ := div_mul_cancel₀ δ (by positivity)
    · rw [hWε_open.interior_eq]
      intro hmem
      have hsf_le : s_f ≤ 1 := csSup_le hSf_ne fun s hs ↦ hs.1.2
      rcases hsf_le.eq_or_lt with h1 | hlt1
      · rw [h1, one_smul] at hmem; exact hy₁_not hmem
      · have hcont : ContinuousAt (fun s : ℝ ↦ s • y₁) s_f :=
          continuousAt_id.smul continuousAt_const
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
          (hcont.preimage_mem_nhds (hWε_open.mem_nhds hmem))
        let s₂ := min (s_f + δ / 2) 1
        have hs₂_gt : s_f < s₂ := lt_min (by linarith) hlt1
        have h0_Sf : (0 : ℝ) ∈ S_f := ⟨⟨le_rfl, zero_le_one⟩, by simpa using h0_Wε⟩
        have hs₂_mem : s₂ ∈ S_f :=
          ⟨⟨(le_csSup hSf_bdd h0_Sf).trans hs₂_gt.le, min_le_right _ _⟩,
          hδ (by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith [min_le_left (s_f + δ / 2) 1, hδ_pos])⟩
        exact not_lt.mpr (le_csSup hSf_bdd hs₂_mem) hs₂_gt
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    hfr_comp.exists_isMinOn hfr_ne
      (hFN_on.continuousOn.mono (frontier_subset_closure.trans hWε_cl_sub))
  let t₁ : ℝ := (t_star + F_N y_min) / 2
  have ht₁_gt : t_star < t₁ := by dsimp only [t₁]; linarith [hfr_gt y_min hy_min_mem]
  have ht₁_fr : ∀ y ∈ frontier W_ε, t₁ < F_N y := fun y hy ↦ by
    have hle : F_N y_min ≤ F_N y := hy_min hy
    dsimp only [t₁]; linarith [hfr_gt y_min hy_min_mem]
  obtain ⟨_, him, hS_conv, hinj₁, hw₁, hcl₁⟩ :=
    hS.sectionSublevel_eq_image_of_convex_nbhd p₀ hN_open hWN_open hψN_sm
      (fun q hq ↦ ⟨⟨q, hq, rfl⟩, hψN_left q hq, hw_N q hq⟩) hψN_right hψ0
      hWε_open hWε_conv hWε_bdd h0_Wε hWε_cl_sub (ht_star.trans ht₁_gt) ht₁_fr
  exact ⟨t₁, ht₁_gt, hinj₁, him ▸ hS_conv, hw₁, hcl₁⟩

/-- **Theorem A (Continuity method on a compact sublevel)**: if `C > lam⁻¹` and
`IsCompact (closure (sectionSublevel f ν p₀ C))`, then `proj = sectionMap p₀` is injective on
`closure U_C`, `lam⁻¹ ≤ w` on `closure U_C`, `Ω_C = proj '' U_C` is open convex with
`0 ∈ Ω_C` and admits a smooth inverse `ψ` on `Ω_C`. -/
theorem IsHyperbolicAffineSphere.sectionGraph_of_isCompact_closure
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M)
    {C : ℝ} (hC : lam⁻¹ < C) (hC_comp : IsCompact (closure (sectionSublevel f ν p₀ C))) :
    Set.InjOn (hS.sectionMap p₀) (closure (sectionSublevel f ν p₀ C)) ∧
      (∀ p ∈ closure (sectionSublevel f ν p₀ C), lam⁻¹ ≤ ν p (f p₀)) ∧
      IsOpen (hS.sectionMap p₀ '' sectionSublevel f ν p₀ C) ∧
      Convex ℝ (hS.sectionMap p₀ '' sectionSublevel f ν p₀ C) ∧
      ∃ ψ : LinearMap.ker (ν p₀).toLinearMap → M,
        ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ
          (hS.sectionMap p₀ '' sectionSublevel f ν p₀ C) ∧
        (∀ p ∈ sectionSublevel f ν p₀ C, ψ (hS.sectionMap p₀ p) = p) ∧
        (∀ y ∈ hS.sectionMap p₀ '' sectionSublevel f ν p₀ C,
          ψ y ∈ sectionSublevel f ν p₀ C ∧ hS.sectionMap p₀ (ψ y) = y) := by
  let proj := hS.sectionMap p₀
  let T : Set ℝ := {t : ℝ | lam⁻¹ < t ∧ t ≤ C ∧
    Set.InjOn proj (sectionSublevel f ν p₀ t) ∧
    Convex ℝ (proj '' sectionSublevel f ν p₀ t) ∧
    ∀ p ∈ sectionSublevel f ν p₀ t, 0 < ν p (f p₀)}
  have hsub_of_gt : ∀ t : ℝ, C < t →
      Set.InjOn proj (sectionSublevel f ν p₀ t) →
      Convex ℝ (proj '' sectionSublevel f ν p₀ t) →
      (∀ p ∈ sectionSublevel f ν p₀ t, 0 < ν p (f p₀)) →
      C ∈ T := fun t hC_lt hinj_t hconv_t hw_t ↦ by
    obtain ⟨hΩ_o, ψ_t, hψ_sm, hψ_l, hψ_r⟩ :=
      hS.exists_smooth_inverse_on_image p₀ (hS.isOpen_sectionSublevel p₀ t) hinj_t
        fun p hp ↦ (hw_t p hp).ne'
    let S_C := {y ∈ proj '' sectionSublevel f ν p₀ t | ν p₀ (f (ψ_t y)) < C}
    have hF_conv := hS.sectionGraph_convexOn p₀ hΩ_o hconv_t hψ_sm
      (fun y hy ↦ (hψ_r y hy).2) (fun y hy ↦ hw_t _ (hψ_r y hy).1)
    have hSC_conv : Convex ℝ S_C := hF_conv.convex_lt C
    have h0_eq : ψ_t 0 = p₀ := by
      have := hψ_l p₀ (hS.mem_sectionSublevel_self p₀ (hC.trans hC_lt))
      rwa [hS.sectionMap_self p₀] at this
    have hUC_eq : proj '' sectionSublevel f ν p₀ C = S_C := by
      have hψSC_sub : ψ_t '' S_C ⊆ sectionSublevel f ν p₀ C :=
        (hSC_conv.isPreconnected.image ψ_t
          (hψ_sm.continuousOn.mono fun y hy ↦ hy.1)).subset_connectedComponentIn
          ⟨0, ⟨⟨p₀, hS.mem_sectionSublevel_self p₀ (hC.trans hC_lt),
            hS.sectionMap_self p₀⟩, by
            rw [h0_eq, hS.conormal_imm p₀]; exact hC⟩, h0_eq⟩
          (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨p, hpC, rfl⟩
        have hpt : p ∈ sectionSublevel f ν p₀ t := hS.sectionSublevel_mono p₀ hC_lt.le hpC
        refine ⟨⟨p, hpt, rfl⟩, ?_⟩
        rw [hψ_l p hpt]; exact sectionSublevel_lt p₀ hpC
      · intro hy
        exact ⟨ψ_t y, hψSC_sub ⟨y, hy, rfl⟩, (hψ_r y hy.1).2⟩
    exact ⟨hC, le_rfl, hinj_t.mono (hS.sectionSublevel_mono p₀ hC_lt.le),
      hUC_eq ▸ hSC_conv, fun p hp ↦ hw_t p (hS.sectionSublevel_mono p₀ hC_lt.le hp)⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨t₀, ht₀, hinj₀, hconv₀, hw₀, _⟩ := exists_base_sectionGraph hS hn p₀
    by_cases hle : t₀ ≤ C
    · exact ⟨t₀, ht₀, hle, hinj₀, hconv₀, hw₀⟩
    · exact ⟨C, hsub_of_gt t₀ (lt_of_not_ge hle) hinj₀ hconv₀ hw₀⟩
  have hT_bdd : BddAbove T := ⟨C, fun t ht ↦ ht.2.1⟩
  have hT_max : ∀ t₁ ∈ T, ∀ t₂ ∈ T, max t₁ t₂ ∈ T :=
    fun t₁ h₁ t₂ h₂ ↦ by
      rcases le_total t₁ t₂ with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
  let t_star := sSup T
  have ht_star_le : t_star ≤ C := csSup_le hT_ne fun t ht ↦ ht.2.1
  have ht_star_gt : lam⁻¹ < t_star := by
    obtain ⟨t₀, ht₀⟩ := hT_ne
    exact ht₀.1.trans_le (le_csSup hT_bdd ht₀)
  have hU_union := sectionSublevel_sSup_eq_biUnion hS p₀ hT_ne hT_bdd (fun t ht ↦ ht.1) hT_max
  have hinj_star : Set.InjOn proj (sectionSublevel f ν p₀ t_star) := by
    rw [hU_union]
    rintro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨t₁, ht₁, hp₁'⟩ := mem_iUnion₂.mp hp₁
    obtain ⟨t₂, ht₂, hp₂'⟩ := mem_iUnion₂.mp hp₂
    exact (hT_max t₁ ht₁ t₂ ht₂).2.2.1
      (hS.sectionSublevel_mono p₀ (le_max_left t₁ t₂) hp₁')
      (hS.sectionSublevel_mono p₀ (le_max_right t₁ t₂) hp₂') heq
  have hconv_star : Convex ℝ (proj '' sectionSublevel f ν p₀ t_star) := by
    rw [hU_union]
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    obtain ⟨t₁, ht₁, hp₁'⟩ := mem_iUnion₂.mp hp₁
    obtain ⟨t₂, ht₂, hp₂'⟩ := mem_iUnion₂.mp hp₂
    have hmem := (hT_max t₁ ht₁ t₂ ht₂).2.2.2.1
      ⟨p₁, hS.sectionSublevel_mono p₀ (le_max_left t₁ t₂) hp₁', rfl⟩
      ⟨p₂, hS.sectionSublevel_mono p₀ (le_max_right t₁ t₂) hp₂', rfl⟩ ha hb hab
    obtain ⟨q, hq, hq_eq⟩ := hmem
    exact ⟨q, mem_biUnion (hT_max t₁ ht₁ t₂ ht₂) hq, hq_eq⟩
  have hw_star : ∀ p ∈ sectionSublevel f ν p₀ t_star, 0 < ν p (f p₀) := by
    rw [hU_union]
    intro p hp
    obtain ⟨t, ht, hp'⟩ := mem_iUnion₂.mp hp
    exact ht.2.2.2.2 p hp'
  have ht_star_eq : t_star = C := by
    refine le_antisymm ht_star_le (le_of_not_gt fun hlt ↦ ?_)
    have hK_comp : IsCompact (closure (sectionSublevel f ν p₀ t_star)) :=
      hC_comp.of_isClosed_subset isClosed_closure
        (closure_mono (hS.sectionSublevel_mono p₀ ht_star_le))
    obtain ⟨t₁, ht₁_gt, hinj₁, hconv₁, hw₁, _⟩ :=
      exists_gt_sectionGraph_of_isCompact_closure hS hn p₀ ht_star_gt hK_comp
        hinj_star hconv_star hw_star
    by_cases hle : t₁ ≤ C
    · exact not_lt.mpr
        (le_csSup hT_bdd ⟨ht_star_gt.trans ht₁_gt, hle, hinj₁, hconv₁, hw₁⟩) ht₁_gt
    · exact not_lt.mpr
        (le_csSup hT_bdd (hsub_of_gt t₁ (lt_of_not_ge hle) hinj₁ hconv₁ hw₁)) hlt
  rw [ht_star_eq] at hinj_star hconv_star hw_star
  obtain ⟨hw_cl, hinj_cl⟩ :=
    injOn_closure_sectionSublevel hS p₀ hC hinj_star hconv_star hw_star
  obtain ⟨hΩ_o, ψ, hψ_sm, hψ_l, hψ_r⟩ :=
    hS.exists_smooth_inverse_on_image p₀ (hS.isOpen_sectionSublevel p₀ C) hinj_star
      fun p hp ↦ (hw_star p hp).ne'
  exact ⟨hinj_cl, hw_cl, hΩ_o, hconv_star, ψ, hψ_sm, hψ_l, hψ_r⟩

/-- **Theorem B (Global section diffeomorphism)**: if `M` is connected and every sublevel closure
`closure (sectionSublevel f ν p₀ C)` (`C > lam⁻¹`) is compact, then `sectionMap p₀` is a
global
smooth diffeomorphism onto ALL of `ker (ν p₀)` with convex height function `F`. -/
theorem IsHyperbolicAffineSphere.globalSectionGraph_of_forall_isCompact
    [ConnectedSpace M]
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M)
    (hcomp : ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C))) :
    Function.Bijective (hS.sectionMap p₀) ∧
      (∀ p : M, lam⁻¹ ≤ ν p (f p₀)) ∧
      (∀ p : M, lam⁻¹ ≤ ν p₀ (f p)) ∧
      ∃ ψ : LinearMap.ker (ν p₀).toLinearMap → M,
        ContMDiff 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ ∧
        (∀ p : M, ψ (hS.sectionMap p₀ p) = p) ∧
        (∀ y : LinearMap.ker (ν p₀).toLinearMap, hS.sectionMap p₀ (ψ y) = y) ∧
        ConvexOn ℝ univ (fun y ↦ ν p₀ (f (ψ y))) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  have hcov : ∀ p : M, ∃ C : ℝ, lam⁻¹ < C ∧ p ∈ sectionSublevel f ν p₀ C := by
    let A : Set M := ⋃ (C : ℝ) (_ : lam⁻¹ < C), sectionSublevel f ν p₀ C
    have hA_open : IsOpen A :=
      isOpen_iUnion fun C ↦ isOpen_iUnion fun _ ↦ hS.isOpen_sectionSublevel p₀ C
    have hA_ne : A.Nonempty :=
      ⟨p₀, mem_iUnion₂.mpr ⟨lam⁻¹ + 1, by linarith,
        hS.mem_sectionSublevel_self p₀ (by linarith)⟩⟩
    have hA_closed : IsClosed A := by
      rw [← closure_subset_iff_isClosed]
      intro p hp_cl
      let _ : LocallyConnectedSpace M :=
        ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin n)) (M := M)
      have hu_cont : Continuous (fun q ↦ ν p₀ (f q)) :=
        (ν p₀).continuous.comp hS.contMDiff_imm.continuous
      let C := max (lam⁻¹ + 1) (ν p₀ (f p) + 1)
      have hC_gt : lam⁻¹ < C := by linarith [le_max_left (lam⁻¹ + 1) (ν p₀ (f p) + 1)]
      have hup : ν p₀ (f p) < C := by linarith [le_max_right (lam⁻¹ + 1) (ν p₀ (f p) + 1)]
      let V := connectedComponentIn {q : M | ν p₀ (f q) < C} p
      have hV_open : IsOpen V := (isOpen_lt hu_cont continuous_const).connectedComponentIn
      obtain ⟨q, hqV, hqA⟩ := mem_closure_iff.mp hp_cl V hV_open (mem_connectedComponentIn hup)
      obtain ⟨C', hC'_gt, hqU'⟩ := mem_iUnion₂.mp hqA
      let C'' := max C C'
      have hunion : IsPreconnected (V ∪ sectionSublevel f ν p₀ C') :=
        isPreconnected_connectedComponentIn.union' ⟨q, hqV, hqU'⟩
          isPreconnected_connectedComponentIn
      have hsub : V ∪ sectionSublevel f ν p₀ C' ⊆ sectionSublevel f ν p₀ C'' :=
        hunion.subset_connectedComponentIn (Or.inr (hS.mem_sectionSublevel_self p₀ hC'_gt))
          (union_subset
            (fun r hr ↦ lt_of_lt_of_le (connectedComponentIn_subset _ _ hr) (le_max_left C C'))
            (fun r hr ↦ lt_of_lt_of_le (connectedComponentIn_subset _ _ hr) (le_max_right C C')))
      exact mem_iUnion₂.mpr ⟨C'', hC_gt.trans_le (le_max_left C C'),
        hsub (Or.inl (mem_connectedComponentIn hup))⟩
    have hA_univ : A = univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
    intro p
    have : p ∈ A := hA_univ ▸ mem_univ p
    obtain ⟨C, hC, hpC⟩ := mem_iUnion₂.mp this
    exact ⟨C, hC, hpC⟩
  have hinj : Function.Injective proj := fun p₁ p₂ heq ↦ by
    obtain ⟨C₁, hC₁, hp₁⟩ := hcov p₁
    obtain ⟨C₂, hC₂, hp₂⟩ := hcov p₂
    let C := max C₁ C₂
    have hA := hS.sectionGraph_of_isCompact_closure hn p₀ (hC₁.trans_le (le_max_left _ _))
      (hcomp C (hC₁.trans_le (le_max_left _ _)))
    exact hA.1 (subset_closure (hS.sectionSublevel_mono p₀ (le_max_left _ _) hp₁))
      (subset_closure (hS.sectionSublevel_mono p₀ (le_max_right _ _) hp₂)) heq
  have hw_ge : ∀ p : M, lam⁻¹ ≤ ν p (f p₀) := fun p ↦ by
    obtain ⟨C, hC, hp⟩ := hcov p
    exact (hS.sectionGraph_of_isCompact_closure hn p₀ hC (hcomp C hC)).2.1 p (subset_closure hp)
  have hΩ_conv : Convex ℝ (Set.range proj) := by
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ a b ha hb hab
    obtain ⟨C₁, hC₁, hp₁⟩ := hcov p₁
    obtain ⟨C₂, hC₂, hp₂⟩ := hcov p₂
    let C := max C₁ C₂
    have hA := hS.sectionGraph_of_isCompact_closure hn p₀ (hC₁.trans_le (le_max_left _ _))
      (hcomp C (hC₁.trans_le (le_max_left _ _)))
    obtain ⟨q, -, hq⟩ := hA.2.2.2.1
      ⟨p₁, hS.sectionSublevel_mono p₀ (le_max_left _ _) hp₁, rfl⟩
      ⟨p₂, hS.sectionSublevel_mono p₀ (le_max_right _ _) hp₂, rfl⟩ ha hb hab
    exact ⟨q, hq⟩
  have hinv_all :=
    hS.exists_smooth_inverse_on_image p₀ isOpen_univ (fun p₁ _ p₂ _ h ↦ hinj h)
      fun p _ ↦ ((inv_pos.mpr hS.lam_pos).trans_le (hw_ge p)).ne'
  rw [image_univ] at hinv_all
  obtain ⟨hΩ_open, ψ, hψ_sm, hψ_l, hψ_r⟩ := hinv_all
  have hψ_left : ∀ p : M, ψ (proj p) = p := fun p ↦ hψ_l p (mem_univ p)
  have hψ_right : ∀ y ∈ Set.range proj, proj (ψ y) = y := fun y hy ↦ (hψ_r y hy).2
  have h0_Ω : (0 : H) ∈ Set.range proj := ⟨p₀, hS.sectionMap_self p₀⟩
  have hψ0 : ψ 0 = p₀ := by rw [← hS.sectionMap_self p₀, hψ_left p₀]
  have hu_ge : ∀ p : M, lam⁻¹ ≤ ν p₀ (f p) := fun p ↦ by
    have hbds := hS.sectionGraph_bounds_on_convex p₀ hΩ_open hΩ_conv h0_Ω hψ_sm hψ_right hψ0
      fun y _ ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge (ψ y))
    have h := (hbds (proj p) ⟨p, rfl⟩).2.1
    rwa [hψ_left p] at h
  have hsurj : Function.Surjective proj := fun y ↦ by
    by_contra hnot
    have hy_not : y ∉ Set.range proj := fun ⟨p, hp⟩ ↦ hnot ⟨p, hp⟩
    let S_ray : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ Set.range proj}
    have hS_ne : S_ray.Nonempty := ⟨0, le_rfl, by simpa using h0_Ω⟩
    have hS_bdd : BddAbove S_ray := ⟨1, fun t ⟨_, htΩ⟩ ↦ by
      by_contra hgt; push Not at hgt
      have ht_pos : 0 < t := zero_lt_one.trans hgt
      have hy_in : y ∈ Set.range proj := by
        have heq : y = (1 - t⁻¹) • (0 : H) + t⁻¹ • (t • y) := by
          rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rw [heq]
        exact hΩ_conv h0_Ω htΩ (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hgt.le)
          (inv_pos.mpr ht_pos).le (by ring)
      exact hy_not hy_in⟩
    let t₀ := sSup S_ray
    have ht₀_pos : 0 < t₀ := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • y) 0 :=
        continuousAt_id.smul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.preimage_mem_nhds (by simpa using hΩ_open.mem_nhds h0_Ω))
      have hmem : δ / 2 ∈ S_ray := ⟨(half_pos hδ_pos).le,
        hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos)⟩
      exact (half_pos hδ_pos).trans_le (le_csSup hS_bdd hmem)
    have ht₀_not : t₀ • y ∉ Set.range proj := fun hmem ↦ by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • y) t₀ :=
        continuousAt_id.smul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.preimage_mem_nhds (hΩ_open.mem_nhds hmem))
      have hmem' : t₀ + δ / 2 ∈ S_ray := ⟨by linarith,
        hδ (by
          rw [Real.dist_eq, show t₀ + δ / 2 - t₀ = δ / 2 by ring,
            abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos)⟩
      exact not_lt.mpr (le_csSup hS_bdd hmem') (by linarith)
    have hray_in : ∀ t ∈ Ico (0 : ℝ) t₀, t • y ∈ Set.range proj := fun t ht ↦ by
      obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      have hs_pos : 0 < s := ht.1.trans_lt hts
      have heq : t • y = (1 - t / s) • (0 : H) + (t / s) • (s • y) := by
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ t hs_pos.ne']
      rw [heq]
      exact hΩ_conv h0_Ω hs.2 (by rw [sub_nonneg]; exact (div_le_one hs_pos).mpr hts.le)
        (div_nonneg ht.1 hs_pos.le) (by ring)
    let F : H → ℝ := fun z ↦ ν p₀ (f (ψ z))
    have hanti := hS.sectionGraph_radial_div_strictAntiOn p₀ hΩ_open hψ_sm hψ_right (y := y)
      (convex_Ioo 0 t₀) (fun t ht ↦ ht.1) (fun t ht ↦ hray_in t ⟨ht.1.le, ht.2⟩)
      fun t _ ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge _)
    have hF_conv := hS.sectionGraph_convexOn p₀ hΩ_open hΩ_conv hψ_sm hψ_right
      fun z _ ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge _)
    let C₀ : ℝ := 2 * F ((t₀ / 2) • y) + 1
    have hF_half_ge : lam⁻¹ ≤ F ((t₀ / 2) • y) := hu_ge _
    have hC₀_gt : lam⁻¹ < C₀ := by
      dsimp only [C₀]; linarith [inv_pos.mpr hS.lam_pos]
    have hF_le : ∀ t ∈ Ico (0 : ℝ) t₀, F (t • y) < C₀ := fun t ht ↦ by
      by_cases hle : t ≤ t₀ / 2
      · have hconv_t :
            F (t • y) ≤
              (1 - t / (t₀ / 2)) * F 0 + (t / (t₀ / 2)) * F ((t₀ / 2) • y) := by
          have h := (hF_conv.2 h0_Ω
            (hray_in (t₀ / 2) ⟨(half_pos ht₀_pos).le, half_lt_self ht₀_pos⟩))
            (a := 1 - t / (t₀ / 2)) (b := t / (t₀ / 2))
            (by rw [sub_nonneg]; exact (div_le_one (half_pos ht₀_pos)).mpr hle)
            (div_nonneg ht.1 (half_pos ht₀_pos).le) (by ring)
          simpa only [smul_zero, zero_add, smul_smul,
            div_mul_cancel₀ t (half_pos ht₀_pos).ne', smul_eq_mul] using h
        have hF0 : F 0 = lam⁻¹ := by dsimp only [F]; rw [hψ0, hS.conormal_imm p₀]
        have hcoef : 0 ≤ 1 - t / (t₀ / 2) := by
          rw [sub_nonneg]; exact (div_le_one (half_pos ht₀_pos)).mpr hle
        dsimp only [C₀]
        nlinarith [hF_half_ge, hF0, inv_pos.mpr hS.lam_pos]
      · have hgt : t₀ / 2 < t := lt_of_not_ge hle
        have hdiv : F (t • y) / t < F ((t₀ / 2) • y) / (t₀ / 2) :=
          hanti ⟨half_pos ht₀_pos, half_lt_self ht₀_pos⟩
            ⟨(half_pos ht₀_pos).trans hgt, ht.2⟩ hgt
        have ht_pos : 0 < t := (half_pos ht₀_pos).trans hgt
        have hmul : F (t • y) < t / (t₀ / 2) * F ((t₀ / 2) • y) := by
          have := mul_lt_mul_of_pos_left hdiv ht_pos
          rw [mul_div_cancel₀ _ ht_pos.ne'] at this
          simpa only [mul_div_assoc, div_mul_eq_mul_div] using this
        have hrat : t / (t₀ / 2) ≤ 2 := by
          rw [div_le_iff₀ (half_pos ht₀_pos)]; linarith [ht.2]
        have hF_pos : 0 ≤ F ((t₀ / 2) • y) := (inv_pos.mpr hS.lam_pos).le.trans hF_half_ge
        dsimp only [C₀]; nlinarith
    have hcurve_U :
        ∀ t ∈ Ico (0 : ℝ) t₀, ψ (t • y) ∈ sectionSublevel f ν p₀ C₀ := by
      have hconn : IsPreconnected ((fun t : ℝ ↦ ψ (t • y)) '' Ico 0 t₀) :=
        (convex_Ico 0 t₀).isPreconnected.image (fun t ↦ ψ (t • y))
          (hψ_sm.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
            fun t ht ↦ hray_in t ht)
      have hsub :
          ((fun t : ℝ ↦ ψ (t • y)) '' Ico 0 t₀) ⊆ sectionSublevel f ν p₀ C₀ :=
        hconn.subset_connectedComponentIn
          ⟨0, ⟨le_rfl, ht₀_pos⟩, by simpa using hψ0⟩
          (by rintro _ ⟨t, ht, rfl⟩; exact hF_le t ht)
      exact fun t ht ↦ hsub ⟨t, ht, rfl⟩
    let t_seq : ℕ → ℝ := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) * t₀
    have ht_seq_mem : ∀ k : ℕ, t_seq k ∈ Ico (0 : ℝ) t₀ := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk1 : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      refine ⟨mul_nonneg (by linarith) ht₀_pos.le, ?_⟩
      nlinarith [inv_pos.mpr hk]
    have ht_seq_tend : Tendsto t_seq atTop (𝓝 t₀) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero, one_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const t₀
    obtain ⟨p_lim, -, φ_sub, hφ_mono, hφ_tend⟩ :=
      (hcomp C₀ hC₀_gt).tendsto_subseq
        fun k ↦ subset_closure (hcurve_U (t_seq k) (ht_seq_mem k))
    have hproj_lim : proj p_lim = t₀ • y := by
      have h1 := ((hS.contMDiff_sectionMap p₀).continuous.continuousAt.tendsto).comp hφ_tend
      have h2 : (fun k ↦ proj (ψ (t_seq (φ_sub k) • y))) = fun k ↦ t_seq (φ_sub k) • y :=
        funext fun k ↦ hψ_right _ (hray_in (t_seq (φ_sub k)) (ht_seq_mem (φ_sub k)))
      have h3 : Tendsto (fun k ↦ t_seq (φ_sub k) • y) atTop (𝓝 (t₀ • y)) :=
        (ht_seq_tend.comp hφ_mono.tendsto_atTop).smul_const y
      change Tendsto (fun k ↦ proj (ψ (t_seq (φ_sub k) • y))) atTop (𝓝 (proj p_lim)) at h1
      rw [h2] at h1
      exact tendsto_nhds_unique h1 h3
    exact ht₀_not ⟨p_lim, hproj_lim⟩
  have hrange_univ : Set.range proj = univ := Set.range_eq_univ.mpr hsurj
  rw [hrange_univ] at hψ_sm hψ_right
  have hF_conv : ConvexOn ℝ univ (fun y ↦ ν p₀ (f (ψ y))) :=
    hS.sectionGraph_convexOn p₀ isOpen_univ convex_univ hψ_sm
      (fun y _ ↦ hψ_right y (mem_univ y))
      fun y _ ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge (ψ y))
  exact ⟨⟨hinj, hsurj⟩, hw_ge, hu_ge, ψ, contMDiffOn_univ.mp hψ_sm, hψ_left,
    fun y ↦ hψ_right y (mem_univ y), hF_conv⟩

/-- **Theorem C (Maximal compact sublevel threshold)**: if some sublevel closure fails to be
compact, there is a minimal non-compact threshold `C* > lam⁻¹` such that `U_{C*}` is still a
convex section graph with `lam⁻¹ ≤ w` and `lam⁻¹ ≤ u`, every smaller sublevel (`C < C*`)
has compact closure, and `closure U_{C*}` is NOT compact. -/
theorem IsHyperbolicAffineSphere.sectionGraph_sup_of_not_forall_isCompact
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M)
    (hnot : ¬ ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C))) :
    ∃ C_star : ℝ, lam⁻¹ < C_star ∧
      ¬ IsCompact (closure (sectionSublevel f ν p₀ C_star)) ∧
      (∀ C : ℝ, lam⁻¹ < C → C < C_star →
        IsCompact (closure (sectionSublevel f ν p₀ C))) ∧
      Set.InjOn (hS.sectionMap p₀) (sectionSublevel f ν p₀ C_star) ∧
      IsOpen (hS.sectionMap p₀ '' sectionSublevel f ν p₀ C_star) ∧
      Convex ℝ (hS.sectionMap p₀ '' sectionSublevel f ν p₀ C_star) ∧
      (∀ p ∈ sectionSublevel f ν p₀ C_star,
        lam⁻¹ ≤ ν p (f p₀) ∧ lam⁻¹ ≤ ν p₀ (f p)) ∧
      ∃ ψ : LinearMap.ker (ν p₀).toLinearMap → M,
        ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ
          (hS.sectionMap p₀ '' sectionSublevel f ν p₀ C_star) ∧
        (∀ p ∈ sectionSublevel f ν p₀ C_star, ψ (hS.sectionMap p₀ p) = p) ∧
        (∀ y ∈ hS.sectionMap p₀ '' sectionSublevel f ν p₀ C_star,
          ψ y ∈ sectionSublevel f ν p₀ C_star ∧ hS.sectionMap p₀ (ψ y) = y) := by
  let proj := hS.sectionMap p₀
  let B : Set ℝ :=
    {C : ℝ | lam⁻¹ < C ∧ ¬ IsCompact (closure (sectionSublevel f ν p₀ C))}
  have hB_ne : B.Nonempty := by push Not at hnot; exact hnot
  obtain ⟨t₀, ht₀, _, _, _, ht₀_comp⟩ := exists_base_sectionGraph hS hn p₀
  have hB_le : ∀ C ∈ B, t₀ ≤ C := fun C ⟨_, hC_nc⟩ ↦ by
    by_contra hlt; push Not at hlt
    exact hC_nc (ht₀_comp.of_isClosed_subset isClosed_closure
      (closure_mono (hS.sectionSublevel_mono p₀ hlt.le)))
  have hB_bdd : BddBelow B := ⟨t₀, hB_le⟩
  let C_star := sInf B
  have hC_star_ge : t₀ ≤ C_star := le_csInf hB_ne hB_le
  have hC_star_gt : lam⁻¹ < C_star := ht₀.trans_le hC_star_ge
  have hlt_comp : ∀ C : ℝ, lam⁻¹ < C → C < C_star →
      IsCompact (closure (sectionSublevel f ν p₀ C)) := fun C hC hClt ↦ by
    by_contra hnc
    exact not_lt.mpr (csInf_le hB_bdd ⟨hC, hnc⟩) hClt
  let T : Set ℝ := Ioo lam⁻¹ C_star
  have hT_ne : T.Nonempty := ⟨(lam⁻¹ + C_star) / 2, by linarith, by linarith⟩
  have hT_bdd : BddAbove T := ⟨C_star, fun t ht ↦ ht.2.le⟩
  have hsSup_T : sSup T = C_star := csSup_Ioo hC_star_gt
  have hU_union : sectionSublevel f ν p₀ C_star = ⋃ t ∈ T, sectionSublevel f ν p₀ t := by
    rw [← hsSup_T]
    exact sectionSublevel_sSup_eq_biUnion hS p₀ hT_ne hT_bdd (fun _ ht ↦ ht.1)
      fun t₁ h₁ t₂ h₂ ↦ ⟨lt_max_of_lt_left h₁.1, max_lt h₁.2 h₂.2⟩
  have hinj : Set.InjOn proj (sectionSublevel f ν p₀ C_star) := by
    rw [hU_union]
    rintro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨t₁, ht₁, hp₁'⟩ := mem_iUnion₂.mp hp₁
    obtain ⟨t₂, ht₂, hp₂'⟩ := mem_iUnion₂.mp hp₂
    let t := max t₁ t₂
    have ht_gt : lam⁻¹ < t := lt_max_of_lt_left ht₁.1
    have ht_lt : t < C_star := max_lt ht₁.2 ht₂.2
    have hA := hS.sectionGraph_of_isCompact_closure hn p₀ ht_gt (hlt_comp t ht_gt ht_lt)
    exact hA.1 (subset_closure (hS.sectionSublevel_mono p₀ (le_max_left _ _) hp₁'))
      (subset_closure (hS.sectionSublevel_mono p₀ (le_max_right _ _) hp₂')) heq
  have hconv : Convex ℝ (proj '' sectionSublevel f ν p₀ C_star) := by
    rw [hU_union]
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    obtain ⟨t₁, ht₁, hp₁'⟩ := mem_iUnion₂.mp hp₁
    obtain ⟨t₂, ht₂, hp₂'⟩ := mem_iUnion₂.mp hp₂
    let t := max t₁ t₂
    have ht_gt : lam⁻¹ < t := lt_max_of_lt_left ht₁.1
    have ht_lt : t < C_star := max_lt ht₁.2 ht₂.2
    have hA := hS.sectionGraph_of_isCompact_closure hn p₀ ht_gt (hlt_comp t ht_gt ht_lt)
    obtain ⟨q, hq, hq_eq⟩ := hA.2.2.2.1
      ⟨p₁, hS.sectionSublevel_mono p₀ (le_max_left _ _) hp₁', rfl⟩
      ⟨p₂, hS.sectionSublevel_mono p₀ (le_max_right _ _) hp₂', rfl⟩ ha hb hab
    exact ⟨q, mem_biUnion ⟨ht_gt, ht_lt⟩ hq, hq_eq⟩
  have hw_ge : ∀ p ∈ sectionSublevel f ν p₀ C_star, lam⁻¹ ≤ ν p (f p₀) := by
    rw [hU_union]
    intro p hp
    obtain ⟨t, ht, hp'⟩ := mem_iUnion₂.mp hp
    have hA := hS.sectionGraph_of_isCompact_closure hn p₀ ht.1 (hlt_comp t ht.1 ht.2)
    exact hA.2.1 p (subset_closure hp')
  obtain ⟨hΩ_o, ψ, hψ_sm, hψ_l, hψ_r⟩ :=
    hS.exists_smooth_inverse_on_image p₀ (hS.isOpen_sectionSublevel p₀ C_star) hinj
      fun p hp ↦ ((inv_pos.mpr hS.lam_pos).trans_le (hw_ge p hp)).ne'
  have h0_Ω :
      (0 : LinearMap.ker (ν p₀).toLinearMap) ∈ proj '' sectionSublevel f ν p₀ C_star :=
    ⟨p₀, hS.mem_sectionSublevel_self p₀ hC_star_gt, hS.sectionMap_self p₀⟩
  have hψ0 : ψ 0 = p₀ := by
    have := hψ_l p₀ (hS.mem_sectionSublevel_self p₀ hC_star_gt)
    rwa [hS.sectionMap_self p₀] at this
  have hbds := hS.sectionGraph_bounds_on_convex p₀ hΩ_o hconv h0_Ω hψ_sm
    (fun y hy ↦ (hψ_r y hy).2) hψ0
    fun y hy ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge _ (hψ_r y hy).1)
  have hnot_comp : ¬ IsCompact (closure (sectionSublevel f ν p₀ C_star)) :=
    fun hcomp_star ↦ by
      obtain ⟨t₁, ht₁_gt, _, _, _, ht₁_comp⟩ :=
        exists_gt_sectionGraph_of_isCompact_closure hS hn p₀ hC_star_gt hcomp_star hinj hconv
          fun p hp ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge p hp)
      obtain ⟨C, hCB, hClt⟩ := exists_lt_of_csInf_lt hB_ne ht₁_gt
      exact hCB.2 (ht₁_comp.of_isClosed_subset isClosed_closure
        (closure_mono (hS.sectionSublevel_mono p₀ hClt.le)))
  refine ⟨C_star, hC_star_gt, hnot_comp, hlt_comp, hinj, hΩ_o, hconv, fun p hp ↦ ?_,
    ψ, hψ_sm, hψ_l, hψ_r⟩
  have h := hbds (proj p) ⟨p, hp, rfl⟩
  rw [hψ_l p hp] at h
  exact ⟨h.1, h.2.1⟩

/-- **Theorem D (Proper immersion implies compact sublevels)**: if `f : M → V` is proper, then
every sublevel closure `closure (sectionSublevel f ν p₀ C)` (`C > lam⁻¹`) is compact. -/
theorem IsHyperbolicAffineSphere.forall_isCompact_of_isProperMap
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M)
    (hprop : IsProperMap f) :
    ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C)) := by
  by_contra hnot
  obtain ⟨C_star, hC_star_gt, hnot_comp, _, _, hΩ_o, hconv, hbds, ψ, hψ_sm, hψ_l, hψ_r⟩ :=
    hS.sectionGraph_sup_of_not_forall_isCompact hn p₀ hnot
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let Ω := proj '' sectionSublevel f ν p₀ C_star
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have h0_Ω : (0 : H) ∈ Ω :=
    ⟨p₀, hS.mem_sectionSublevel_self p₀ hC_star_gt, hS.sectionMap_self p₀⟩
  have hψ0 : ψ 0 = p₀ := by
    have := hψ_l p₀ (hS.mem_sectionSublevel_self p₀ hC_star_gt)
    rwa [hS.sectionMap_self p₀] at this
  have hF0 : F 0 = lam⁻¹ := by dsimp only [F]; rw [hψ0, hS.conormal_imm p₀]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_o 0 h0_Ω
  let r' := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hsph_sub : Metric.sphere (0 : H) r' ⊆ Ω :=
    Metric.sphere_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by dsimp only [r']; linarith)).trans hr_sub)
  have hF_cont : ContinuousOn F Ω :=
    ((ν p₀).continuous.comp hS.contMDiff_imm.continuous).comp_continuousOn hψ_sm.continuousOn
  have hF_gt_sph : ∀ y ∈ Metric.sphere (0 : H) r', lam⁻¹ < F y := fun y hy ↦ by
    have hy_ne : y ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy; linarith
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ Ω := fun t ht ↦ by
      have h1 := hconv h0_Ω (hsph_sub hy) (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
      simpa only [smul_zero, zero_add] using h1
    exact hS.sectionGraph_radial_gt_inv_lam p₀ hΩ_o hψ_sm (fun z hz ↦ (hψ_r z hz).2) hψ0
      hy_ne hseg fun s hs ↦
        (inv_pos.mpr hS.lam_pos).trans_le (hbds _ (hψ_r _ (hseg s hs)).1).1
  have hsph_ne : (Metric.sphere (0 : H) r').Nonempty := by
    have hfinH : Module.finrank ℝ H = n := hS.finrank_ker_conormal p₀
    have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hfinH]; omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    refine ⟨(r' / ‖u‖) • u, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr'_pos (norm_pos_iff.mpr hu)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    (isCompact_sphere (0 : H) r').exists_isMinOn hsph_ne (hF_cont.mono hsph_sub)
  let m := F y_min
  have hm_gt : lam⁻¹ < m := hF_gt_sph y_min hy_min_mem
  have hF_conv := hS.sectionGraph_convexOn p₀ hΩ_o hconv hψ_sm (fun z hz ↦ (hψ_r z hz).2)
    fun z hz ↦ (inv_pos.mpr hS.lam_pos).trans_le (hbds _ (hψ_r z hz).1).1
  let R_H : ℝ := max r' (r' * (C_star - lam⁻¹) / (m - lam⁻¹))
  have hΩ_bdd : ∀ y ∈ Ω, ‖y‖ ≤ R_H := fun y hy ↦ by
    by_cases hle : ‖y‖ ≤ r'
    · exact hle.trans (le_max_left _ _)
    · have hgt : r' < ‖y‖ := lt_of_not_ge hle
      have hy_pos : 0 < ‖y‖ := hr'_pos.trans hgt
      let s := r' / ‖y‖
      have hs_pos : 0 < s := div_pos hr'_pos hy_pos
      have hs_lt : s < 1 := (div_lt_one hy_pos).mpr hgt
      have hsy_sph : s • y ∈ Metric.sphere (0 : H) r' := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
          div_mul_cancel₀ _ hy_pos.ne']
      have hconv_s : F (s • y) ≤ (1 - s) * F 0 + s * F y := by
        have h := (hF_conv.2 h0_Ω hy) (a := 1 - s) (b := s) (by linarith) hs_pos.le (by ring)
        simpa only [smul_zero, zero_add, smul_eq_mul] using h
      have hm_le : m ≤ F (s • y) := hy_min hsy_sph
      have hFy_lt : F y < C_star := sectionSublevel_lt p₀ (hψ_r y hy).1
      have hineq : m - lam⁻¹ ≤ s * (C_star - lam⁻¹) := by nlinarith [hF0]
      have hmul : ‖y‖ * (m - lam⁻¹) ≤ r' * (C_star - lam⁻¹) := by
        have h := mul_le_mul_of_nonneg_left hineq hy_pos.le
        have hcan : ‖y‖ * (s * (C_star - lam⁻¹)) = r' * (C_star - lam⁻¹) := by
          dsimp only [s]; field_simp [hy_pos.ne']
        linarith
      have hdiv : ‖y‖ ≤ r' * (C_star - lam⁻¹) / (m - lam⁻¹) :=
        (le_div_iff₀ (by linarith)).mpr hmul
      exact hdiv.trans (le_max_right _ _)
  let R_V : ℝ := R_H + C_star * ‖lam • f p₀‖
  have hf_bdd :
      closure (sectionSublevel f ν p₀ C_star) ⊆ f ⁻¹' Metric.closedBall (0 : V) R_V := by
    refine closure_minimal (fun p hp ↦ ?_)
      (Metric.isClosed_closedBall.preimage hS.contMDiff_imm.continuous)
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, ← hS.sectionMap_add_smul p₀ p]
    have h1 : ‖(proj p : V)‖ ≤ R_H := hΩ_bdd (proj p) ⟨p, hp, rfl⟩
    have h2 : 0 ≤ ν p₀ (f p) := (inv_pos.mpr hS.lam_pos).le.trans (hbds p hp).2
    have h3 : ν p₀ (f p) ≤ C_star := (sectionSublevel_lt p₀ hp).le
    calc ‖(proj p : V) + ν p₀ (f p) • (lam • f p₀)‖
        ≤ ‖(proj p : V)‖ + ‖ν p₀ (f p) • (lam • f p₀)‖ := norm_add_le _ _
      _ = ‖(proj p : V)‖ + ν p₀ (f p) * ‖lam • f p₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg h2]
      _ ≤ R_H + C_star * ‖lam • f p₀‖ :=
          add_le_add h1 (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  exact hnot_comp ((hprop.isCompact_preimage (isCompact_closedBall (0 : V) R_V)).of_isClosed_subset
    isClosed_closure hf_bdd)

end ContinuityMethod

end TauCeti

end
