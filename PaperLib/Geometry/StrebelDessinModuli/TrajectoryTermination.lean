module

public import PaperLib.Geometry.StrebelDessinModuli.RegularTrajectories
public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli

/-!
# Maximal Trajectory Termination and Existence of Strebel Zeros

Proves `exists_terminal_ray_of_maximal`: every maximal unit-speed regular critical trajectory
avoiding a finite marked set `V` (`q.zeroFinset ⊆ V`) terminates in finite time at a vertex
`z' ∈ V` along a critical ray of any chosen flat chart at `z'`. As an immediate corollary
(`V = ∅`), `IsStrebelOn.zeroFinset_nonempty` shows every Strebel differential with `≥ 3` poles on a
compact connected Hausdorff Riemann surface has at least one zero.

## Main declarations

* `TauCeti.RiemannSurface.exists_terminal_ray_of_maximal`.
* `TauCeti.RiemannSurface.IsStrebelOn.zeroFinset_nonempty`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface


section EndpointTermination

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Endpoint Termination Theorem**: If `γ` is a maximal unit-speed regular critical trajectory on
`(0, T)` avoiding a finite marked set `V` (`q.zeroFinset ⊆ V`, `(V : Set X) ⊆ W.criticalSet`),
then `γ` terminates at a vertex `z' ∈ V` along a critical ray of ANY chosen flat chart at `z'`. -/
theorem exists_terminal_ray_of_maximal
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) {W : StrebelWitness q P L}
    {V : Finset X} (hV_zero : q.zeroFinset ⊆ V)
    (r_of : V → ℝ) (e_of : V → OpenPartialHomeomorph X ℂ)
    (hr_pos : ∀ z : V, 0 < r_of z)
    (he_max : ∀ z : V, e_of z ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hz_src : ∀ z : V, z.1 ∈ (e_of z).source)
    (he_zero : ∀ z : V, e_of z z.1 = 0)
    (he_tgt : ∀ z : V, (e_of z).target = Metric.ball 0 (r_of z))
    (he_poles : ∀ z : V, (e_of z).source ⊆ (P : Set X)ᶜ)
    (he_verts : ∀ z : V, (e_of z).source ∩ (V : Set X) = {z.1})
    (he_coeff : ∀ z : V, ∀ w ∈ Metric.ball (0 : ℂ) (r_of z),
      q.coeff (e_of z) w =
        ((((((q.order z.1).untop₀.toNat + 2 : ℕ) : ℂ) / 2) ^ 2)) *
          w ^ ((q.order z.1).untop₀.toNat))
    {T : ℝ} (hT : 0 < T) {γ : ℝ → X} (hγ : IsRegularTraj W V 0 T γ)
    (hmax : ∀ T' > T, ∀ γ' : ℝ → X, IsRegularTraj W V 0 T' γ' →
      Set.EqOn γ' γ (Set.Ioo 0 T) → False) :
    ∃ (z' : V) (j' : Fin ((q.order z'.1).untop₀.toNat + 2)) (δ : ℝ),
      0 < δ ∧ δ ≤ min T (r_of z' ^ (((q.order z'.1).untop₀.toNat + 2 : ℝ) / 2)) ∧
      ∀ s ∈ Set.Ioo 0 δ,
        γ (T - s) = (e_of z').symm
          (sectorCoord ((q.order z'.1).untop₀.toNat + 2) j' (s : ℂ)) := by
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot T
  obtain ⟨z', -, hz'_cl⟩ := @isCompact_univ X _ _
    (Filter.map γ (𝓝[<] T)) (hne.map γ) (by simp)
  have hz'_crit : z' ∈ W.criticalSet := by
    rw [← W.isClosed_criticalSet.closure_eq]
    rw [mem_closure_iff_clusterPt]
    have hle : Filter.map γ (𝓝[<] T) ≤ Filter.principal W.criticalSet := by
      rw [le_principal_iff, Filter.mem_map]
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact (hγ t ht).1
    exact hz'_cl.mono hle
  have hz'_notP : z' ∉ P := W.notMem_poles_of_mem_criticalSet hz'_crit
  have hz'_hol : q.HolomorphicAt z' := hq.holomorphicAt_of_notMem hz'_notP
  -- First rule out `z' ∉ V`: a regular non-vertex cluster point allows extending `γ` past `T`.
  by_cases hz'V : z' ∈ V
  · let zV : V := ⟨z', hz'V⟩
    set m : ℕ := (q.order z').untop₀.toNat
    set k : ℕ := m + 2
    have hk2 : 2 ≤ k := by omega
    have hk_ne : k ≠ 0 := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    set r' : ℝ := r_of zV
    set e' : OpenPartialHomeomorph X ℂ := e_of zV
    set R' : ℝ := r' ^ ((k : ℝ) / 2)
    have hr'_pos : 0 < r' := hr_pos zV
    have hR'_pos : 0 < R' := Real.rpow_pos_of_pos hr'_pos _
    have hcrit_loc := (localStructure_criticalSet hq W hz'_crit hr'_pos (he_max zV) (hz_src zV)
      (he_zero zV) (he_tgt zV) (he_poles zV) (he_coeff zV)).2
    -- Pick a small ball inside `e'.target` corresponding to ray length `< min (R' / 4) T`.
    let ρ₀ : ℝ := (min (R' / 4) T) ^ ((2 : ℝ) / (k : ℝ))
    have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos (lt_min (by positivity) hT) _
    have hρ₀_lt : ρ₀ < r' := by
      have h1 : min (R' / 4) T < R' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have h2 := Real.rpow_lt_rpow (lt_min (by positivity) hT).le h1
        (by positivity : (0 : ℝ) < 2 / k)
      rwa [← Real.rpow_mul hr'_pos.le,
        show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'], Real.rpow_one] at h2
    let U : Set X := e'.symm '' Metric.ball (0 : ℂ) ρ₀
    have hU_open : IsOpen U := by
      have heq : U = (restrBallChart e' ρ₀).source := by
        ext y; constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨e'.map_target ((he_tgt zV).symm ▸ Metric.ball_subset_ball hρ₀_lt.le hw), ?_⟩
          change e' (e'.symm w) ∈ Metric.ball 0 ρ₀
          rw [e'.right_inv ((he_tgt zV).symm ▸ Metric.ball_subset_ball hρ₀_lt.le hw)]; exact hw
        · intro hy
          exact ⟨e' y, hy.2, e'.left_inv hy.1⟩
      rw [heq]; exact (restrBallChart e' ρ₀).open_source
    have hz'_U : z' ∈ U :=
      ⟨0, Metric.mem_ball_self hρ₀_pos, by rw [← he_zero zV, e'.left_inv (hz_src zV)]⟩
    have hfreq : ∃ᶠ t in 𝓝[<] T, γ t ∈ U :=
      Filter.frequently_map.mp (clusterPt_iff_frequently.mp hz'_cl U (hU_open.mem_nhds hz'_U))
    have hIoo_mem : Set.Ioo (max 0 (T - R' / 4)) T ∈ 𝓝[<] T :=
      Ioo_mem_nhdsLT (max_lt hT (by linarith))
    obtain ⟨tstar, htstar_U, htstar_I⟩ := (hfreq.and_eventually hIoo_mem).exists
    have htstar_0T : tstar ∈ Set.Ioo 0 T :=
      ⟨lt_of_le_of_lt (le_max_left _ _) htstar_I.1, htstar_I.2⟩
    have hT_sub : T - tstar < R' / 4 := by
      have h1 := lt_of_le_of_lt (le_max_right _ _) htstar_I.1; linarith
    obtain ⟨w₀, hw₀_b, hw₀_eq⟩ := htstar_U
    have hw₀_r' : w₀ ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball hρ₀_lt.le hw₀_b
    have hγstar_e : γ tstar ∈ e'.source := by
      rw [← hw₀_eq]; exact e'.map_target ((he_tgt zV).symm ▸ hw₀_r')
    have hγstar_ray : γ tstar ∈ e'.symm '' (⋃ j : Fin k, criticalRay r' k j) :=
      hcrit_loc ▸ ⟨hγstar_e, (hγ tstar htstar_0T).1⟩
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := hγstar_ray
    have hw₁_eq_w₀ : w₁ = w₀ := by
      have hw₁_r' : w₁ ∈ Metric.ball (0 : ℂ) r' := by
        simp only [mem_iUnion] at hw₁
        obtain ⟨j, s, hs, rfl⟩ := hw₁
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hs.2
      exact e'.symm.injOn
        (by rw [OpenPartialHomeomorph.symm_source, he_tgt zV]; exact hw₁_r')
        (by rw [OpenPartialHomeomorph.symm_source, he_tgt zV]; exact hw₀_r')
        (hw₁_eq.trans hw₀_eq.symm)
    rw [hw₁_eq_w₀] at hw₁
    simp only [mem_iUnion] at hw₁
    obtain ⟨j', s_rad, hs_rad, hw₀_ray⟩ := hw₁
    have hs_rad_pos : 0 < s_rad := by
      rcases eq_or_lt_of_le hs_rad.1 with rfl | hpos
      · exfalso
        have hw0 : w₀ = 0 := by simpa using hw₀_ray
        have hγz : γ tstar = z' := by
          rw [← hw₀_eq, hw0, ← he_zero zV, e'.left_inv (hz_src zV)]
        exact (hγ tstar htstar_0T).2.1 (hγz.symm ▸ hz'V)
      · exact hpos
    let s₀ : ℝ := s_rad ^ ((k : ℝ) / 2)
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hs_rad_pos _
    have hs₀_lt : s₀ < min (R' / 4) T := by
      have hnorm : s_rad < ρ₀ := by
        have h1 := mem_ball_zero_iff.mp hw₀_b
        rw [hw₀_ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_rad_pos.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        exact h1
      have h2 := Real.rpow_lt_rpow hs_rad_pos.le hnorm (by positivity : (0 : ℝ) < (k : ℝ) / 2)
      dsimp only [ρ₀] at h2
      rwa [← Real.rpow_mul (lt_min (by positivity) hT).le,
        show (2 / (k : ℝ)) * ((k : ℝ) / 2) = 1 by field_simp [hkpos.ne'], Real.rpow_one] at h2
    have hs₀_lt_R4 : s₀ < R' / 4 := lt_of_lt_of_le hs₀_lt (min_le_left _ _)
    have hs₀_lt_R : s₀ < R' := by linarith
    have hw₀_sec : w₀ = sectorCoord k j' (s₀ : ℂ) := by
      rw [hw₀_ray, sectorCoord_ofReal_pos j' hs₀_pos]
      congr 2
      dsimp only [s₀]
      rw [← Real.rpow_mul hs_rad_pos.le,
        show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'], Real.rpow_one]
    -- Build regular ray trajectories `γpos` (outward) and `γneg` (inward) through `γ tstar`.
    let γray : ℝ → X := fun u ↦ e'.symm (sectorCoord k j' (u : ℂ))
    have hγray_reg : IsRegularTraj W V 0 R' γray := fun u hu ↦ by
      obtain ⟨hray_mem, hray_ne⟩ := sectorCoord_ofReal_mem_criticalRay hr'_pos hk_ne j' hu.1 hu.2
      have hw_r' : sectorCoord k j' (u : ℂ) ∈ Metric.ball (0 : ℂ) r' := by
        obtain ⟨t1, ht1, heq⟩ := hray_mem
        rw [heq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1.1,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ht1.2
      have hsrc_u : γray u ∈ e'.source := e'.map_target ((he_tgt zV).symm ▸ hw_r')
      have hcrit_u : γray u ∈ W.criticalSet := by
        have hmem : γray u ∈ e'.symm '' (⋃ j : Fin k, criticalRay r' k j) :=
          ⟨sectorCoord k j' (u : ℂ), mem_iUnion.mpr ⟨j', hray_mem⟩, rfl⟩
        exact (hcrit_loc.symm ▸ hmem).2
      have hnotV_u : γray u ∉ V := fun hV ↦ by
        have h1 : γray u ∈ e'.source ∩ (V : Set X) := ⟨hsrc_u, hV⟩
        rw [he_verts zV, mem_singleton_iff] at h1
        have h2 := congrArg e' h1
        rw [e'.right_inv ((he_tgt zV).symm ▸ hw_r'), he_zero zV] at h2
        exact hray_ne h2
      obtain ⟨δ, er, hδ_pos, hδ_le, her_max, her_src, her_tgt, her_symm, her_coeff⟩ :=
        exists_rayFlatChart hr'_pos (he_max zV) (he_tgt zV) (he_coeff zV) j' hu.1 hu.2
      have hγu_er : γray u ∈ er.source := by
        have h := er.map_target (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
        simpa [her_symm 0 (Metric.mem_ball_self hδ_pos), γray] using h
      have her0 : er (γray u) = 0 := by
        have h := her_symm 0 (Metric.mem_ball_self hδ_pos)
        simp only [add_zero] at h
        dsimp only [γray]
        rw [← h, er.right_inv (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)]
      refine ⟨hcrit_u, hnotV_u, δ, er, hδ_pos, her_max, hγu_er, her0, her_tgt,
        her_src.trans (he_poles zV), her_coeff, fun s hs _ ↦ ?_⟩
      have hs_b : (s : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
      rw [her_symm (s : ℂ) hs_b, ← Complex.ofReal_add]
    let γpos : ℝ → X := fun t ↦ γray (t + (s₀ - tstar))
    let γneg : ℝ → X := fun t ↦ γray ((tstar + s₀) - t)
    have hγpos_reg : IsRegularTraj W V (tstar - s₀) (tstar + (R' - s₀)) γpos := by
      have h := hγray_reg.shift (c := s₀ - tstar)
      rwa [show 0 - (s₀ - tstar) = tstar - s₀ by ring,
        show R' - (s₀ - tstar) = tstar + (R' - s₀) by ring] at h
    have hγneg_reg : IsRegularTraj W V (tstar + s₀ - R') (tstar + s₀) γneg := by
      have h := hγray_reg.rev (c := tstar + s₀)
      rwa [show tstar + s₀ - 0 = tstar + s₀ by ring] at h
    have hγpos_star : γpos tstar = γ tstar := by
      dsimp only [γpos, γray]; rw [show tstar + (s₀ - tstar) = s₀ by ring, ← hw₀_sec, hw₀_eq]
    -- Compare charts of `γ` and `γpos` at `tstar` via `flatChart_transition_eq_self_or_neg`.
    obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, _, hc₁, hloc₁⟩ := hγ tstar htstar_0T
    have htstar_pos : tstar ∈ Set.Ioo (tstar - s₀) (tstar + (R' - s₀)) := ⟨by linarith, by linarith⟩
    obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, _, hc₂, hloc₂⟩ :=
      hγpos_reg tstar htstar_pos
    rw [hγpos_star] at hsrc₂ he₂0
    obtain ⟨δ, hδ_pos, hδ_le, hpm⟩ := flatChart_transition_eq_self_or_neg hr₁ hr₂ hmax₁ hmax₂
      hsrc₁ hsrc₂ he₁0 he₂0 htgt₁ htgt₂ hc₁ hc₂
    rcases hpm with hplus | hminus
    · -- Outward sign `+`: extends `γ` past `T` up to `tstar + (R' - s₀) > T`!
      exfalso
      let a' : ℝ := max 0 (tstar - s₀)
      have ha'_lt : a' < tstar := max_lt htstar_0T.1 (by linarith)
      have hT_lt : T < tstar + (R' - s₀) := by linarith
      have hev : γ =ᶠ[𝓝 tstar] γpos := by
        let η : ℝ := min δ (min (tstar - a') (T - tstar))
        have hη_pos : 0 < η := lt_min hδ_pos (lt_min (sub_pos.mpr ha'_lt) (sub_pos.mpr htstar_0T.2))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with u hu
        have hs : |u - tstar| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        have hsδ : |u - tstar| < δ := lt_of_lt_of_le hs (min_le_left _ _)
        have hu1 : tstar + (u - tstar) ∈ Set.Ioo 0 T := by
          rw [add_sub_cancel]
          have h1 := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
          have h2 := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _))
          exact ⟨by linarith [(abs_lt.mp h1).1, le_max_left 0 (tstar - s₀)],
            by linarith [(abs_lt.mp h2).2]⟩
        have hu2 : tstar + (u - tstar) ∈ Set.Ioo (tstar - s₀) (tstar + (R' - s₀)) := by
          rw [add_sub_cancel]
          have h1 := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
          exact ⟨by linarith [(abs_lt.mp h1).1, le_max_right 0 (tstar - s₀)], by linarith [hu1.2]⟩
        have h1 := hloc₁ (u - tstar) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _))) hu1
        have h2 := hloc₂ (u - tstar) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _))) hu2
        rw [add_sub_cancel] at h1 h2
        rw [h1, h2, hplus ((u - tstar : ℝ) : ℂ)
          (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hsδ)]
      have hEq := (hγ.mono (le_max_left _ _) (le_refl T)).eqOn_of_eventuallyEq
        (hγpos_reg.mono (le_max_right _ _) hT_lt.le) ⟨ha'_lt, htstar_0T.2⟩ hev
      let γext := fun t ↦ if t < T then γ t else γpos t
      have hγext : IsRegularTraj W V 0 (tstar + (R' - s₀)) γext :=
        hγ.glue (lt_trans ha'_lt htstar_0T.2) (hγpos_reg.mono (le_max_right _ _) (le_refl _)) hEq
      exact hmax (tstar + (R' - s₀)) hT_lt γext hγext fun t ht ↦ by simp [γext, ht.2]
    · -- Inward sign `-`: `γ` agrees with `γneg` near `tstar`, forcing `tstar + s₀ = T`.
      let a' : ℝ := max 0 (tstar + s₀ - R')
      have ha'_lt : a' < tstar := max_lt htstar_0T.1 (by linarith)
      let b' : ℝ := min T (tstar + s₀)
      have htstar_b' : tstar < b' := lt_min htstar_0T.2 (by linarith)
      have hev : γ =ᶠ[𝓝 tstar] γneg := by
        let η : ℝ := min δ (min (tstar - a') (min (b' - tstar) s₀))
        have hη_pos : 0 < η := lt_min hδ_pos (lt_min (sub_pos.mpr ha'_lt)
          (lt_min (sub_pos.mpr htstar_b') hs₀_pos))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with u hu
        have hs : |u - tstar| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        have hsδ : |u - tstar| < δ := lt_of_lt_of_le hs (min_le_left _ _)
        have h1a := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1b := lt_of_lt_of_le hs
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h1s := lt_of_lt_of_le hs
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hu1 : tstar + (u - tstar) ∈ Set.Ioo 0 T := by
          rw [add_sub_cancel]
          exact ⟨by linarith [(abs_lt.mp h1a).1, le_max_left 0 (tstar + s₀ - R')],
            by linarith [(abs_lt.mp h1b).2, min_le_left T (tstar + s₀)]⟩
        have hu2 : tstar + (-(u - tstar)) ∈ Set.Ioo (tstar - s₀) (tstar + (R' - s₀)) :=
          ⟨by linarith [(abs_lt.mp h1s).2],
            by linarith [(abs_lt.mp h1a).1, le_max_right 0 (tstar + s₀ - R')]⟩
        have h1 := hloc₁ (u - tstar) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _))) hu1
        have h2 := hloc₂ (-(u - tstar))
          (by rw [abs_neg]; exact lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _))) hu2
        rw [add_sub_cancel] at h1
        have harg : γpos (tstar + -(u - tstar)) = γneg u := by
          dsimp only [γpos, γneg]; congr 1; ring
        rw [harg, Complex.ofReal_neg] at h2
        have h3 := hminus ((-(u - tstar) : ℝ) : ℂ) (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hsδ)
        rw [Complex.ofReal_neg, neg_neg] at h3
        exact h1.trans (h3.symm.trans h2.symm)
      have hEq := (hγ.mono (le_max_left _ _) (min_le_left _ _)).eqOn_of_eventuallyEq
        (hγneg_reg.mono (le_max_right _ _) (min_le_right _ _)) ⟨ha'_lt, htstar_b'⟩ hev
      rcases lt_trichotomy (tstar + s₀) T with hlt | heqT | hgt
      · exfalso
        have hmem : tstar + s₀ ∈ Set.Ioo 0 T := ⟨by linarith [htstar_0T.1], hlt⟩
        have hcont1 : Tendsto γ (𝓝[<] (tstar + s₀)) (𝓝 (γ (tstar + s₀))) :=
          ((hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).tendsto).mono_left
            nhdsWithin_le_nhds
        have hcont2 : Tendsto γneg (𝓝[<] (tstar + s₀)) (𝓝 z') := by
          have hsec0 : Tendsto (fun t : ℝ ↦ sectorCoord k j' (((tstar + s₀) - t : ℝ) : ℂ))
              (𝓝[<] (tstar + s₀)) (𝓝 (0 : ℂ)) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            let η : ℝ := (min ε r') ^ ((k : ℝ) / 2)
            have hη_pos : 0 < η := Real.rpow_pos_of_pos (lt_min hε hr'_pos) _
            filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (tstar + s₀) hη_pos)] with t ht
            have hpos : 0 < (tstar + s₀) - t := sub_pos.mpr ht.2
            rw [dist_zero_right, sectorCoord_ofReal_pos j' hpos, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le, mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            have hlt1 : (tstar + s₀) - t < η := by linarith [ht.1]
            have h2 := Real.rpow_lt_rpow hpos.le hlt1 (by positivity : (0 : ℝ) < 2 / k)
            dsimp only [η] at h2
            rw [← Real.rpow_mul (lt_min hε hr'_pos).le,
              show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'], Real.rpow_one] at h2
            exact lt_of_lt_of_le h2 (min_le_left _ _)
          have hsym0 : ContinuousAt e'.symm 0 :=
            e'.continuousAt_symm ((he_tgt zV).symm ▸ Metric.mem_ball_self hr'_pos)
          have he'0 : e'.symm 0 = z' := by rw [← he_zero zV, e'.left_inv (hz_src zV)]
          exact he'0 ▸ hsym0.tendsto.comp hsec0
        have hev_eq : γ =ᶠ[𝓝[<] (tstar + s₀)] γneg := by
          filter_upwards [Ioo_mem_nhdsLT (lt_trans ha'_lt
            (by linarith : tstar < tstar + s₀))] with t ht
          exact hEq ⟨ht.1, by rw [min_eq_right hlt.le]; exact ht.2⟩
        have hγz : γ (tstar + s₀) = z' := tendsto_nhds_unique (hcont1.congr' hev_eq) hcont2
        exact (hγ _ hmem).2.1 (hγz.symm ▸ hz'V)
      · refine ⟨zV, j', s₀, hs₀_pos, le_min (by linarith [htstar_0T.1, heqT])
          (by simpa only [R', k, m, r', Nat.cast_add, Nat.cast_ofNat] using hs₀_lt_R.le),
          fun s hs ↦ ?_⟩
        have ht_mem : T - s ∈ Set.Ioo a' b' := by
          dsimp only [b']; rw [heqT, min_self]
          exact ⟨lt_trans ha'_lt (by linarith [hs.2]), by linarith [hs.1]⟩
        have h := hEq ht_mem
        simpa [γneg, heqT] using h
      · exfalso
        let γext := fun t ↦ if t < T then γ t else γneg t
        have hEq' : Set.EqOn γ γneg (Set.Ioo a' T) := fun t ht ↦
          hEq ⟨ht.1, lt_min ht.2 (lt_trans ht.2 hgt)⟩
        have hγext : IsRegularTraj W V 0 (tstar + s₀) γext :=
          hγ.glue (lt_trans ha'_lt htstar_0T.2) (hγneg_reg.mono (le_max_right _ _) (le_refl _)) hEq'
        exact hmax (tstar + s₀) hgt γext hγext fun t ht ↦ by simp [γext, ht.2]
  · exfalso
    -- `z' ∉ V`, so `z' ∉ q.zeroFinset`, hence `q.order z' = 0` and we extend `γ` past `T`.
    have hz'_ord0 : q.order z' = ((0 : ℕ) : ℤ) := by
      have hnt := hq.order_ne_top z'
      have hge : (0 : WithTop ℤ) ≤ q.order z' := by
        rw [QuadraticDifferential.order_def]
        exact hz'_hol.meromorphicOrderAt_nonneg
      have hle : q.order z' ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hz'V (hV_zero ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt
          hq.order_ne_top).mpr hgt))
      exact le_antisymm hle hge
    have hnhd : (P : Set X)ᶜ ∩ (V : Set X)ᶜ ∈ 𝓝 z' :=
      (P.finite_toSet.isClosed.isOpen_compl.inter V.finite_toSet.isClosed.isOpen_compl).mem_nhds
        ⟨hz'_notP, hz'V⟩
    obtain ⟨r', e', hr'_pos, he'_max, hz'_src, he'_zero, he'_sub, he'_tgt, he'_coeff0⟩ :=
      exists_localFlatChart hz'_hol hz'_ord0 hnhd
    have he'_coeff : ∀ w ∈ Metric.ball (0 : ℂ) r', q.coeff e' w = 1 := fun w hw ↦ by
      have h := he'_coeff0 w hw; norm_num at h; exact h
    have hcrit_loc := (localStructure_regularCritical hq W hz'_crit hr'_pos he'_max hz'_src
      he'_zero he'_tgt (he'_sub.trans inter_subset_left) he'_coeff).2.2
    let U : Set X := e'.symm '' Metric.ball (0 : ℂ) (r' / 4)
    have hU_open : IsOpen U := by
      have heq : U = (restrBallChart e' (r' / 4)).source := by
        ext y; constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨e'.map_target (he'_tgt.symm ▸ Metric.ball_subset_ball (by linarith) hw), ?_⟩
          change e' (e'.symm w) ∈ Metric.ball 0 (r' / 4)
          rw [e'.right_inv (he'_tgt.symm ▸ Metric.ball_subset_ball (by linarith) hw)]; exact hw
        · intro hy; exact ⟨e' y, hy.2, e'.left_inv hy.1⟩
      rw [heq]; exact (restrBallChart e' (r' / 4)).open_source
    have hz'_U : z' ∈ U :=
      ⟨0, Metric.mem_ball_self (by positivity), by rw [← he'_zero, e'.left_inv hz'_src]⟩
    have hfreq : ∃ᶠ t in 𝓝[<] T, γ t ∈ U :=
      Filter.frequently_map.mp (clusterPt_iff_frequently.mp hz'_cl U (hU_open.mem_nhds hz'_U))
    have hIoo_mem : Set.Ioo (max 0 (T - r' / 4)) T ∈ 𝓝[<] T :=
      Ioo_mem_nhdsLT (max_lt hT (by linarith))
    obtain ⟨tstar, htstar_U, htstar_I⟩ := (hfreq.and_eventually hIoo_mem).exists
    have htstar_0T : tstar ∈ Set.Ioo 0 T :=
      ⟨lt_of_le_of_lt (le_max_left _ _) htstar_I.1, htstar_I.2⟩
    have hT_sub : T - tstar < r' / 4 := by
      have h1 := lt_of_le_of_lt (le_max_right _ _) htstar_I.1; linarith
    obtain ⟨w₀, hw₀_b, hw₀_eq⟩ := htstar_U
    have hw₀_r' : w₀ ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (by linarith) hw₀_b
    have hγstar_e : γ tstar ∈ e'.source := by
      rw [← hw₀_eq]; exact e'.map_target (he'_tgt.symm ▸ hw₀_r')
    have hmem_im : γ tstar ∈ e'.symm '' {w ∈ Metric.ball (0 : ℂ) r' | w.im = 0} :=
      hcrit_loc ▸ ⟨hγstar_e, (hγ tstar htstar_0T).1⟩
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := hmem_im
    have hw₁_eq_w₀ : w₁ = w₀ := e'.symm.injOn
      (by rw [OpenPartialHomeomorph.symm_source, he'_tgt]; exact hw₁.1)
      (by rw [OpenPartialHomeomorph.symm_source, he'_tgt]; exact hw₀_r')
      (hw₁_eq.trans hw₀_eq.symm)
    have hw₀_im : w₀.im = 0 := hw₁_eq_w₀ ▸ hw₁.2
    let s₀ : ℝ := w₀.re
    have hw₀_real : w₀ = (s₀ : ℂ) := Complex.ext rfl (by simp [hw₀_im])
    have hs₀_abs : |s₀| < r' / 4 := by
      have h := mem_ball_zero_iff.mp hw₀_b
      rwa [hw₀_real, Complex.norm_real, Real.norm_eq_abs] at h
    -- Build the shifted regular trajectory `γline (t) = e'.symm (s₀ + (t - tstar))` on
    -- `(tstar - r'/2, tstar + r'/2)`.
    let γline : ℝ → X := fun u ↦ e'.symm (u : ℂ)
    have hγline_reg : IsRegularTraj W V (-r') r' γline := fun u hu ↦ by
      have hu_abs : |u| < r' := abs_lt.mpr hu
      have hu_b : (u : ℂ) ∈ Metric.ball (0 : ℂ) r' := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu_abs
      have hsrc_u : γline u ∈ e'.source := e'.map_target (he'_tgt.symm ▸ hu_b)
      have hcrit_u : γline u ∈ W.criticalSet := by
        have h : γline u ∈ e'.symm '' {w ∈ Metric.ball (0 : ℂ) r' | w.im = 0} :=
          ⟨(u : ℂ), ⟨hu_b, Complex.ofReal_im u⟩, rfl⟩
        exact (hcrit_loc.symm ▸ h).2
      have hnotV_u : γline u ∉ V := (he'_sub hsrc_u).2
      let δ : ℝ := r' - |u|
      have hδ_pos : 0 < δ := sub_pos.mpr hu_abs
      have hsub_u : Metric.ball (u : ℂ) δ ⊆ e'.target := by
        rw [he'_tgt]; intro z hz; rw [mem_ball_zero_iff]
        have h1 : ‖z - (u : ℂ)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖(u : ℂ) + (z - (u : ℂ))‖ := by ring_nf
          _ ≤ ‖(u : ℂ)‖ + ‖z - (u : ℂ)‖ := norm_add_le _ _
          _ = |u| + ‖z - (u : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ < r' := by linarith
      let es := shiftBallChart e' (u : ℂ) δ
      have hes_tgt : es.target = Metric.ball 0 δ := shiftBallChart_target hsub_u
      refine ⟨hcrit_u, hnotV_u, δ, es, hδ_pos, shiftBallChart_mem_maximalAtlas he'_max (u : ℂ) δ,
        by
          have h := es.map_target (hes_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
          simpa [es, γline] using h,
        by rw [shiftBallChart_apply, e'.right_inv (he'_tgt.symm ▸ hu_b), sub_self],
        hes_tgt,
        (shiftBallChart_source_subset e' (u : ℂ) δ).trans (he'_sub.trans inter_subset_left),
        fun w hw ↦ by
          rw [coeff_shiftBallChart q he'_max (hes_tgt.symm ▸ hw)]
          have hwu : w + (u : ℂ) ∈ Metric.ball (0 : ℂ) r' := by
            rw [← he'_tgt]; apply hsub_u
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hw
          exact he'_coeff _ hwu,
        fun s _ _ ↦ by
          dsimp only [γline, es]; rw [shiftBallChart_symm_apply, Complex.ofReal_add, add_comm]⟩
    let γp : ℝ → X := fun t ↦ γline (t + (s₀ - tstar))
    let γm : ℝ → X := fun t ↦ γline ((tstar + s₀) - t)
    have hγp_reg : IsRegularTraj W V (tstar - s₀ - r') (tstar - s₀ + r') γp := by
      have h := hγline_reg.shift (c := s₀ - tstar)
      rwa [show -r' - (s₀ - tstar) = tstar - s₀ - r' by ring,
        show r' - (s₀ - tstar) = tstar - s₀ + r' by ring] at h
    have hγm_reg : IsRegularTraj W V (tstar + s₀ - r') (tstar + s₀ + r') γm := by
      have h := hγline_reg.rev (c := tstar + s₀)
      rwa [show tstar + s₀ - -r' = tstar + s₀ + r' by ring] at h
    have hγp_star : γp tstar = γ tstar := by
      dsimp only [γp, γline]; rw [show tstar + (s₀ - tstar) = s₀ by ring, ← hw₀_real, hw₀_eq]
    obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, _, hc₁, hloc₁⟩ := hγ tstar htstar_0T
    have htstar_p : tstar ∈ Set.Ioo (tstar - s₀ - r') (tstar - s₀ + r') :=
      ⟨by linarith [(abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos],
       by linarith [(abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos]⟩
    obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, _, hc₂, hloc₂⟩ := hγp_reg tstar htstar_p
    rw [hγp_star] at hsrc₂ he₂0
    obtain ⟨δ, hδ_pos, hδ_le, hpm⟩ := flatChart_transition_eq_self_or_neg hr₁ hr₂ hmax₁ hmax₂
      hsrc₁ hsrc₂ he₁0 he₂0 htgt₁ htgt₂ hc₁ hc₂
    rcases hpm with hplus | hminus
    · let a' : ℝ := max 0 (tstar - s₀ - r')
      have ha'_lt : a' < tstar := max_lt htstar_0T.1
        (by linarith [(abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos])
      have hT_lt : T < tstar - s₀ + r' :=
        by linarith [(abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos, hT_sub]
      have hev : γ =ᶠ[𝓝 tstar] γp := by
        let η : ℝ := min δ (min (tstar - a') (T - tstar))
        have hη_pos : 0 < η := lt_min hδ_pos (lt_min (sub_pos.mpr ha'_lt) (sub_pos.mpr htstar_0T.2))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with u hu
        have hs : |u - tstar| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        have hsδ : |u - tstar| < δ := lt_of_lt_of_le hs (min_le_left _ _)
        have h1a := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1b := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _))
        have hu1 : tstar + (u - tstar) ∈ Set.Ioo 0 T := by
          rw [add_sub_cancel]
          exact ⟨by linarith [(abs_lt.mp h1a).1, le_max_left 0 (tstar - s₀ - r')],
            by linarith [(abs_lt.mp h1b).2]⟩
        have hu2 : tstar + (u - tstar) ∈ Set.Ioo (tstar - s₀ - r') (tstar - s₀ + r') := by
          rw [add_sub_cancel]
          exact ⟨by linarith [(abs_lt.mp h1a).1, le_max_right 0 (tstar - s₀ - r')],
            by linarith [hu1.2]⟩
        have h1 := hloc₁ (u - tstar) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _))) hu1
        have h2 := hloc₂ (u - tstar) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _))) hu2
        rw [add_sub_cancel] at h1 h2
        rw [h1, h2, hplus ((u - tstar : ℝ) : ℂ)
          (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hsδ)]
      have hEq := (hγ.mono (le_max_left _ _) (le_refl T)).eqOn_of_eventuallyEq
        (hγp_reg.mono (le_max_right _ _) hT_lt.le) ⟨ha'_lt, htstar_0T.2⟩ hev
      let γext := fun t ↦ if t < T then γ t else γp t
      exact hmax (tstar - s₀ + r') hT_lt γext
        (hγ.glue (lt_trans ha'_lt htstar_0T.2) (hγp_reg.mono (le_max_right _ _) (le_refl _)) hEq)
        fun t ht ↦ by simp [γext, ht.2]
    · let a' : ℝ := max 0 (tstar + s₀ - r')
      have ha'_lt : a' < tstar := max_lt htstar_0T.1
        (by linarith [(abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos])
      have hT_lt : T < tstar + s₀ + r' :=
        by linarith [(abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos, hT_sub]
      have hev : γ =ᶠ[𝓝 tstar] γm := by
        let η : ℝ := min δ (min (tstar - a') (min (T - tstar) (r' / 2)))
        have hη_pos : 0 < η := lt_min hδ_pos (lt_min (sub_pos.mpr ha'_lt)
          (lt_min (sub_pos.mpr htstar_0T.2) (half_pos hr'_pos)))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with u hu
        have hs : |u - tstar| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        have hsδ : |u - tstar| < δ := lt_of_lt_of_le hs (min_le_left _ _)
        have h1a := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1b := lt_of_lt_of_le hs
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h1r := lt_of_lt_of_le hs
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hu1 : tstar + (u - tstar) ∈ Set.Ioo 0 T := by
          rw [add_sub_cancel]
          exact ⟨by linarith [(abs_lt.mp h1a).1, le_max_left 0 (tstar + s₀ - r')],
            by linarith [(abs_lt.mp h1b).2]⟩
        have hu2 : tstar + -(u - tstar) ∈ Set.Ioo (tstar - s₀ - r') (tstar - s₀ + r') :=
          ⟨by linarith [(abs_lt.mp h1r).1, (abs_lt.mp h1r).2,
              (abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos],
           by linarith [(abs_lt.mp h1r).1, (abs_lt.mp h1r).2,
              (abs_lt.mp hs₀_abs).1, (abs_lt.mp hs₀_abs).2, hr'_pos]⟩
        have h1 := hloc₁ (u - tstar) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _))) hu1
        have h2 := hloc₂ (-(u - tstar))
          (by rw [abs_neg]; exact lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _))) hu2
        rw [add_sub_cancel] at h1
        have harg : γp (tstar + -(u - tstar)) = γm u := by dsimp only [γp, γm]; congr 1; ring
        rw [harg, Complex.ofReal_neg] at h2
        have h3 := hminus ((-(u - tstar) : ℝ) : ℂ) (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hsδ)
        rw [Complex.ofReal_neg, neg_neg] at h3
        exact h1.trans (h3.symm.trans h2.symm)
      have hEq := (hγ.mono (le_max_left _ _) (le_refl T)).eqOn_of_eventuallyEq
        (hγm_reg.mono (le_max_right _ _) hT_lt.le) ⟨ha'_lt, htstar_0T.2⟩ hev
      let γext := fun t ↦ if t < T then γ t else γm t
      exact hmax (tstar + s₀ + r') hT_lt γext
        (hγ.glue (lt_trans ha'_lt htstar_0T.2) (hγm_reg.mono (le_max_right _ _) (le_refl _)) hEq)
        fun t ht ↦ by simp [γext, ht.2]

/-- Every Strebel differential with at least `3` poles on a compact connected Hausdorff Riemann
surface has at least one zero (`q.zeroFinset.Nonempty`). -/
theorem IsStrebelOn.zeroFinset_nonempty [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) :
    q.zeroFinset.Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨W⟩ := hq.nonempty_witness
  -- `W.criticalSet` is nonempty because `3 ≤ P.card` and `X` is connected.
  have hcrit_ne : W.criticalSet.Nonempty := by
    by_contra hce
    rw [Set.not_nonempty_iff_eq_empty] at hce
    have hcov : (⋃ p : P, W.U p) = Set.univ := by
      ext x; simp only [mem_univ, iff_true]
      by_contra hnot
      have hx : x ∈ W.criticalSet := by
        rw [StrebelWitness.mem_criticalSet_iff]; simpa [mem_iUnion] using hnot
      rw [hce] at hx; exact hx
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    obtain ⟨p₁, hp₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) p₀
    let U₁ : Set X := W.U ⟨p₀, hp₀⟩
    let U₂ : Set X := ⋃ (p : P) (_ : p ≠ ⟨p₀, hp₀⟩), W.U p
    have hU₁ : IsOpen U₁ := W.isOpen_U _
    have hU₂ : IsOpen U₂ := isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ W.isOpen_U p
    have hunion : (Set.univ : Set X) ⊆ U₁ ∪ U₂ := fun x _ ↦ by
      have hx : x ∈ ⋃ p : P, W.U p := hcov.symm ▸ mem_univ x
      simp only [mem_iUnion] at hx
      obtain ⟨p, hp⟩ := hx
      by_cases hpp : p = ⟨p₀, hp₀⟩
      · exact Or.inl (by dsimp only [U₁]; rwa [← hpp])
      · exact Or.inr (mem_iUnion₂.mpr ⟨p, hpp, hp⟩)
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [U₂, mem_iUnion] at hx2
      obtain ⟨p, hpp, hp⟩ := hx2
      exact Set.disjoint_left.mp (W.pairwise_disjoint (Ne.symm hpp)) hx1 hp
    have hne1 : (Set.univ ∩ U₁).Nonempty := ⟨p₀, mem_univ _, W.mem_U ⟨p₀, hp₀⟩⟩
    have hne2 : (Set.univ ∩ U₂).Nonempty :=
      ⟨p₁, mem_univ _, mem_iUnion₂.mpr ⟨⟨p₁, hp₁⟩, fun h ↦ hne (congrArg Subtype.val h), W.mem_U _⟩⟩
    obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_univ U₁ U₂ hU₁ hU₂ hunion hne1 hne2
    exact Set.disjoint_left.mp hdisj hx1 hx2
  obtain ⟨x₀, hx₀⟩ := hcrit_ne
  have hx₀_notP : x₀ ∉ P := W.notMem_poles_of_mem_criticalSet hx₀
  have hx₀_hol : q.HolomorphicAt x₀ := hq.holomorphicAt_of_notMem hx₀_notP
  have hx₀_ord0 : q.order x₀ = ((0 : ℕ) : ℤ) := by
    have hge : (0 : WithTop ℤ) ≤ q.order x₀ := by
      rw [QuadraticDifferential.order_def]; exact hx₀_hol.meromorphicOrderAt_nonneg
    have hle : q.order x₀ ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hm := (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mpr hgt
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    exact le_antisymm hle hge
  obtain ⟨r₀, e₀, hr₀, he₀_max, hx₀_src, he₀_zero, he₀_sub, he₀_tgt, he₀_c0⟩ :=
    exists_localFlatChart hx₀_hol hx₀_ord0 (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx₀_notP)
  have he₀_c : ∀ w ∈ Metric.ball (0 : ℂ) r₀, q.coeff e₀ w = 1 := fun w hw ↦ by
    have h := he₀_c0 w hw; norm_num at h; exact h
  have hcrit_loc := (localStructure_regularCritical hq W hx₀ hr₀ he₀_max hx₀_src he₀_zero he₀_tgt
    he₀_sub he₀_c).2.2
  let γ₀ : ℝ → X := fun u ↦ e₀.symm (u : ℂ)
  have hγ₀_reg : IsRegularTraj W ∅ 0 r₀ γ₀ := fun u hu ↦ by
    have hu_b : (u : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
    have hcrit_u : γ₀ u ∈ W.criticalSet := by
      have h : γ₀ u ∈ e₀.symm '' {w ∈ Metric.ball (0 : ℂ) r₀ | w.im = 0} :=
        ⟨(u : ℂ), ⟨hu_b, Complex.ofReal_im u⟩, rfl⟩
      exact (hcrit_loc.symm ▸ h).2
    let δ : ℝ := r₀ - u
    have hδ_pos : 0 < δ := sub_pos.mpr hu.2
    have hsub_u : Metric.ball (u : ℂ) δ ⊆ e₀.target := by
      rw [he₀_tgt]; intro z hz; rw [mem_ball_zero_iff]
      have h1 : ‖z - (u : ℂ)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(u : ℂ) + (z - (u : ℂ))‖ := by ring_nf
        _ ≤ ‖(u : ℂ)‖ + ‖z - (u : ℂ)‖ := norm_add_le _ _
        _ = u + ‖z - (u : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        _ < r₀ := by linarith
    let es := shiftBallChart e₀ (u : ℂ) δ
    have hes_tgt : es.target = Metric.ball 0 δ := shiftBallChart_target hsub_u
    refine ⟨hcrit_u, Finset.notMem_empty _, δ, es, hδ_pos,
      shiftBallChart_mem_maximalAtlas he₀_max (u : ℂ) δ,
      by
        have h := es.map_target (hes_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
        simpa [es, γ₀] using h,
      by rw [shiftBallChart_apply, e₀.right_inv (he₀_tgt.symm ▸ hu_b), sub_self], hes_tgt,
      (shiftBallChart_source_subset e₀ (u : ℂ) δ).trans he₀_sub,
      fun w hw ↦ by
        rw [coeff_shiftBallChart q he₀_max (hes_tgt.symm ▸ hw)]
        have hwu : w + (u : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
          rw [← he₀_tgt]; apply hsub_u
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hw
        exact he₀_c _ hwu,
      fun s _ _ ↦ by
        dsimp only [γ₀, es]; rw [shiftBallChart_symm_apply, Complex.ofReal_add, add_comm]⟩
  -- Take the maximal regular trajectory extending `γ₀` on `(0, r₀)`.
  let Good : Set ℝ := {b : ℝ | r₀ ≤ b ∧ ∃ γ : ℝ → X,
    IsRegularTraj W ∅ 0 b γ ∧ Set.EqOn γ γ₀ (Set.Ioo 0 r₀)}
  have hGood_ne : Good.Nonempty := ⟨r₀, le_refl r₀, γ₀, hγ₀_reg, Set.eqOn_refl _ _⟩
  obtain ⟨pHi0, pLo0, CHi0, CLo0, _, _, hside0⟩ := hγ₀_reg.side_data hq hr₀
  have hGood_bdd : BddAbove Good := by
    refine ⟨L pHi0.1, ?_⟩
    rintro b ⟨hb, γ, hγ, hEq⟩
    obtain ⟨pHi, pLo, CHi, CLo, _, _, hside⟩ := hγ.side_data hq (lt_of_lt_of_le hr₀ hb)
    have hlen := (hγ.length_le hq hP (lt_of_lt_of_le hr₀ hb) hside).1
    -- Show `pHi = pHi0` by comparing at `r₀ / 2`.
    have ht : r₀ / 2 ∈ Set.Ioo 0 r₀ := ⟨half_pos hr₀, half_lt_self hr₀⟩
    obtain ⟨_, _, r1, e1, hr1, hmax1, hsrc1, he10, htgt1, hpol1, hc1, hloc1⟩ := hγ₀_reg (r₀ / 2) ht
    let δ : ℝ := min r1 (r₀ / 4)
    have hδ_pos : 0 < δ := lt_min hr1 (by positivity)
    let er := restrBallChart e1 δ
    have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt1 (min_le_left _ _)
    have hγeq_m : γ (r₀ / 2) = γ₀ (r₀ / 2) := hEq ht
    have hloc_γ : ∀ s : ℝ, |s| < δ → r₀ / 2 + s ∈ Set.Ioo 0 b → γ (r₀ / 2 + s) = er.symm (s : ℂ) :=
      fun s hs _ ↦ by
        have hlt1 : |s| < r₀ / 4 := lt_of_lt_of_le hs (min_le_right _ _)
        have hmem : r₀ / 2 + s ∈ Set.Ioo 0 r₀ :=
          ⟨by linarith [(abs_lt.mp hlt1).1], by linarith [(abs_lt.mp hlt1).2]⟩
        exact (hEq hmem).trans (hloc1 s (lt_of_lt_of_le hs (min_le_left _ _)) hmem)
    have h1 := (hside (r₀ / 2) ⟨ht.1, lt_of_lt_of_le ht.2 hb⟩ hδ_pos
      (restrBallChart_mem_maximalAtlas hmax1 δ)
      (hγeq_m.symm ▸ ⟨hsrc1, by
        change e1 (γ₀ (r₀ / 2)) ∈ Metric.ball 0 δ; rw [he10]; exact Metric.mem_ball_self hδ_pos⟩)
      (by rw [hγeq_m]; exact he10) her_tgt ((restrBallChart_source_subset e1 δ).trans hpol1)
      (fun w hw ↦ (coeff_restrBallChart q hmax1 (her_tgt.symm ▸ hw)).trans
        (hc1 w (Metric.ball_subset_ball (min_le_left _ _) hw))) hloc_γ).1
      (Complex.I * ((δ / 2 : ℝ) : ℂ))
      (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith)
      (by simp [half_pos hδ_pos])
    have h2 := (hside0 (r₀ / 2) ht hr1 hmax1 hsrc1 he10 htgt1 hpol1 hc1 hloc1).1
      (Complex.I * ((δ / 2 : ℝ) : ℂ))
      (Metric.ball_subset_ball (min_le_left r1 (r₀ / 4)) (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hδ_pos).le]; dsimp only [δ]; linarith))
      (by simp [half_pos hδ_pos])
    have hp_eq : pHi = pHi0 := by
      by_contra hne; exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1.1 h2.1
    rw [← hp_eq]; linarith
  let T : ℝ := sSup Good
  have hT_ge' : r₀ ≤ T := le_csSup hGood_bdd ⟨le_refl r₀, γ₀, hγ₀_reg, Set.eqOn_refl _ _⟩
  have hT_pos : 0 < T := lt_of_lt_of_le hr₀ hT_ge'
  have huniq : ∀ {b₁ b₂ : ℝ} {γ₁ γ₂ : ℝ → X},
      r₀ ≤ b₁ → r₀ ≤ b₂ → IsRegularTraj W ∅ 0 b₁ γ₁ → IsRegularTraj W ∅ 0 b₂ γ₂ →
      Set.EqOn γ₁ γ₀ (Set.Ioo 0 r₀) → Set.EqOn γ₂ γ₀ (Set.Ioo 0 r₀) →
      Set.EqOn γ₁ γ₂ (Set.Ioo 0 (min b₁ b₂)) := by
    intro b₁ b₂ γ₁ γ₂ hb₁ hb₂ h₁ h₂ he1 he2
    have hmid : r₀ / 2 ∈ Set.Ioo 0 (min b₁ b₂) :=
      ⟨half_pos hr₀, lt_min (lt_of_lt_of_le (half_lt_self hr₀) hb₁)
        (lt_of_lt_of_le (half_lt_self hr₀) hb₂)⟩
    have hev : γ₁ =ᶠ[𝓝 (r₀ / 2)] γ₂ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨half_pos hr₀, half_lt_self hr₀⟩) fun u hu ↦
        (he1 hu).trans (he2 hu).symm
    exact (h₁.mono (le_refl 0) (min_le_left _ _)).eqOn_of_eventuallyEq
      (h₂.mono (le_refl 0) (min_le_right _ _)) hmid hev
  have hex_lt : ∀ t ∈ Set.Ioo 0 T, ∃ b ∈ Good, t < b := fun t ht ↦
    exists_lt_of_lt_csSup hGood_ne ht.2
  let γT : ℝ → X := fun t ↦ if ht : t ∈ Set.Ioo 0 T then
    (hex_lt t ht).choose_spec.1.2.choose t else x₀
  have hγT_eq : ∀ {b : ℝ} {γ : ℝ → X}, r₀ ≤ b → IsRegularTraj W ∅ 0 b γ →
      Set.EqOn γ γ₀ (Set.Ioo 0 r₀) → Set.EqOn γT γ (Set.Ioo 0 (min T b)) := by
    intro b γ hb hγ hEq t ht
    have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have htb : t < b := lt_of_lt_of_le ht.2 (min_le_right _ _)
    dsimp only [γT]; simp only [htT, ↓reduceDIte]
    have hspec_t := (hex_lt t htT).choose_spec
    have hγt_spec := hspec_t.1.2.choose_spec
    exact huniq hspec_t.1.1 hb hγt_spec.1 hγ hγt_spec.2 hEq ⟨ht.1, lt_min hspec_t.2 htb⟩
  have hγT_reg : IsRegularTraj W ∅ 0 T γT := fun t ht ↦ by
    obtain ⟨b, hbG, htb⟩ := hex_lt t ht
    obtain ⟨hbr₀, γb, hγb, hEqb⟩ := hbG
    have hbT : b ≤ T := le_csSup hGood_bdd ⟨hbr₀, γb, hγb, hEqb⟩
    have hEq_b := hγT_eq hbr₀ hγb hEqb
    have hmin_b : min T b = b := min_eq_right hbT
    rw [hmin_b] at hEq_b
    obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγb t ⟨ht.1, htb⟩
    let δ : ℝ := min r (b - t)
    have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr htb)
    let er := restrBallChart e δ
    have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt (min_le_left _ _)
    rw [hEq_b ⟨ht.1, htb⟩]
    refine ⟨hc, hv, δ, er, hδ_pos, restrBallChart_mem_maximalAtlas hmax δ,
      ⟨hsrc, by
        change e (γb t) ∈ Metric.ball 0 δ; rw [he0]; exact Metric.mem_ball_self hδ_pos⟩,
      he0, her_tgt,
      (restrBallChart_source_subset e δ).trans hpol,
      fun w hw ↦ (coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)).trans
        (hcoeff w (Metric.ball_subset_ball (min_le_left _ _) hw)),
      fun s hs hts ↦ ?_⟩
    have hltb : t + s < b := by
      have h1 := lt_of_lt_of_le hs (min_le_right _ _); linarith [(abs_lt.mp h1).2]
    exact (hEq_b ⟨hts.1, hltb⟩).trans (hloc s (lt_of_lt_of_le hs (min_le_left _ _)) ⟨hts.1, hltb⟩)
  have hγT_max : ∀ T' > T, ∀ γ' : ℝ → X, IsRegularTraj W ∅ 0 T' γ' →
      Set.EqOn γ' γT (Set.Ioo 0 T) → False := fun T' hT' γ' hγ' hEq' ↦ by
    have hEq0 : Set.EqOn γ' γ₀ (Set.Ioo 0 r₀) := fun t ht ↦ by
      have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hT_ge'⟩
      have h1 := hγT_eq (le_refl r₀) hγ₀_reg (Set.eqOn_refl _ _)
      rw [min_eq_right hT_ge'] at h1
      exact (hEq' htT).trans (h1 ht)
    have hmem : T' ∈ Good := ⟨le_trans hT_ge' hT'.le, γ', hγ', hEq0⟩
    exact not_lt_of_ge (le_csSup hGood_bdd hmem) hT'
  obtain ⟨z', -, -, -, -⟩ := exists_terminal_ray_of_maximal hq (W := W) (V := ∅)
    (by rw [hemp]) (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    (fun z ↦ absurd z.2 (Finset.notMem_empty _))
    hT_pos hγT_reg hγT_max
  exact Finset.notMem_empty _ z'.2

end EndpointTermination

end TauCeti.RiemannSurface
