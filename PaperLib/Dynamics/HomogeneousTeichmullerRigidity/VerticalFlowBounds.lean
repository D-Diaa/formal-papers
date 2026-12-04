module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VerticalFlow

/-!
# Vertical Flow Radial Bounds, Singularity Measure Bounds, and No Vertical Saddle Connections

Under standard Lean axioms, geometric bounds for the maximal vertical flow `Dynamics.verticalFlow`
on a compact
connected translation surface `(S₀, p₀, κ)`:

1. **Radial primitive along vertical trajectories** (`Dynamics.radialPrimitive_verticalFlow_sub`):
   `radialPrimitive α c z₀` grows linearly by `((b - a : ℝ) : ℂ) * Complex.I` along any vertical
   trajectory staying inside `c.source ∩ c ⁻¹' Metric.ball z₀ r`.
2. **Boundary cluster points** (`Dynamics.mem_range_of_clusterPt_verticalFlow`,
   `Dynamics.exists_clusterPt_in_closed_verticalFlow`): every cluster point of a vertical trajectory
   approaching a finite boundary point of `verticalFlowDomain α` lies in `Set.range p₀`.
3. **Uniform singularity measure bound**
   (`Dynamics.exists_uniform_singularity_bound_of_continuousFamily`): near any marked point `p₀ i`
   and parameter `t₀` of a continuous family `β`, for any `ε > 0` there are open neighborhoods
   `U_T ∋ t₀` and `V ∋ p₀ i` such that `σ V ≤ ENNReal.ofReal ε * σ Set.univ` for every locally
   vertical-flow-invariant measure `σ` of `β t` (`t ∈ U_T`) with `σ (Set.range p₀) = 0`.
4. **Geodesic recurrence rules out vertical saddle connections**
   (`Dynamics.IsGeodesicRecurrentTo`,
   `Dynamics.no_vertical_saddle_connection_of_geodesic_recurrent`).
-/

@[expose] public section

noncomputable section

open scoped Manifold Topology ENNReal
open Filter MeasureTheory Topology

namespace Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### 1. Radial primitive along vertical trajectories -/

/-- Along any vertical trajectory staying inside `c.source ∩ c ⁻¹' Metric.ball z₀ r` on
`Set.uIcc a b`, `radialPrimitive α c z₀` increases by `((b - a : ℝ) : ℂ) * Complex.I`. -/
theorem radialPrimitive_verticalFlow_sub (α : TranslationStructure S₀ p₀ κ)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z₀ : ℂ} {r : ℝ}
    (hball : Metric.ball z₀ r ⊆ c.target) {x : S₀} {a b : ℝ}
    (hdom : ∀ w ∈ Set.uIcc a b, (w, x) ∈ verticalFlowDomain α)
    (hmem : ∀ w ∈ Set.uIcc a b,
      verticalFlow α w x ∈ c.source ∧ c (verticalFlow α w x) ∈ Metric.ball z₀ r) :
    radialPrimitive α c z₀ (c (verticalFlow α b x)) -
        radialPrimitive α c z₀ (c (verticalFlow α a x)) =
      ((b - a : ℝ) : ℂ) * Complex.I := by
  let γ : ℝ → S₀ := fun w ↦ verticalFlow α w x
  let g : ℝ → ℂ := fun w ↦ c (γ w)
  have hderiv : ∀ w ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ radialPrimitive α c z₀ (g s)) Complex.I w := by
    intro w hw
    obtain ⟨hsrc, hbal⟩ := hmem w hw
    have hγ_cd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ w :=
      ((contMDiffOn_verticalFlow α).contMDiffAt
        ((isOpen_verticalFlowDomain α).mem_nhds (hdom w hw))).comp w
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c (γ w) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ w) hsrc).contMDiffAt
        (c.open_source.mem_nhds hsrc)
    have hg_cd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 g w := hc_cd.comp w hγ_cd
    have hg_diff : DifferentiableAt ℝ g w :=
      (contMDiffAt_iff_contDiffAt.mp hg_cd).differentiableAt one_ne_zero
    have hcomp := (hasFDerivAt_radialPrimitive α hc hball hbal).comp_hasDerivAt w
      hg_diff.hasDerivAt
    have hval : chartComplexCovector α c (g w) (deriv g w) = Complex.I := by
      rw [chartComplexCovector_apply, c.left_inv hsrc]
      have hvel : α.complexCovector (γ w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (g w)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g w)).symm (deriv g w))) =
          α.complexCovector (γ w) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ w) := by
        congr 1
        have hsymm_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm (g w) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
            (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (g w) (hball hbal)).contMDiffAt
            (c.open_target.mem_nhds (hball hbal))
        have hev : c.symm ∘ g =ᶠ[𝓝 w] γ := by
          filter_upwards [hγ_cd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsrc)]
            with s hs
          exact c.left_inv hs
        have hch := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) w
          (hsymm_cd.mdifferentiableAt one_ne_zero) (hg_cd.mdifferentiableAt one_ne_zero)
        have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace w).symm 1))
          (hev.mfderiv_eq.symm.trans hch)
        have hg_mf : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) g w ((NormedSpace.fromTangentSpace w).symm 1) =
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g w)).symm (deriv g w) := by
          rw [mfderiv_eq_fderiv]
          simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.apply_symm_apply]
          exact congrArg _ fderiv_apply_one_eq_deriv
        simp only [ContinuousLinearMap.comp_apply, hg_mf] at h1
        rw [TauCeti.Manifold.curveVelocity_apply]
        exact h1.symm
      exact hvel.trans (complexCovector_curveVelocity_verticalFlow α (hdom w hw))
    have hcomp' : HasDerivAt (fun s ↦ radialPrimitive α c z₀ (g s))
        (chartComplexCovector α c (g w) (deriv g w)) w := hcomp
    rwa [hval] at hcomp'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simpa [intervalIntegral.integral_const, Complex.real_smul] using hint.symm

/-! ### 2. Boundary cluster points of finite vertical trajectories -/

/-- Every cluster point of `verticalFlow α · x` along a filter `f ≤ 𝓝 t` converging to a time `t`
outside the vertical flow domain must belong to `Set.range p₀`. -/
theorem mem_range_of_clusterPt_verticalFlow (α : TranslationStructure S₀ p₀ κ) {x y : S₀} {t : ℝ}
    {f : Filter ℝ} (hf_le : f ≤ 𝓝 t) (ht : (t, x) ∉ verticalFlowDomain α)
    (hf_dom : ∀ᶠ s in f, (s, x) ∈ verticalFlowDomain α)
    (hy : ClusterPt y (Filter.map (fun s ↦ verticalFlow α s x) f)) :
    y ∈ Set.range p₀ := by
  by_contra hy_reg
  have h0y : ((0 : ℝ), y) ∈ verticalFlowDomain α := zero_mem_verticalFlowDomain α hy_reg
  have hnhds : verticalFlowDomain α ∈ 𝓝 ((0 : ℝ), y) :=
    (isOpen_verticalFlowDomain α).mem_nhds h0y
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
  have hsubU : ∀ᶠ s in f, t - s ∈ U := by
    have hcont : Tendsto (fun s : ℝ ↦ t - s) (𝓝 t) (𝓝 (0 : ℝ)) := by
      have h1 : ContinuousAt (fun s : ℝ ↦ t - s) t := continuousAt_const.sub continuousAt_id
      simpa [sub_self] using h1.tendsto
    exact (hcont.mono_left hf_le).eventually hU
  have hfreq : ∃ᶠ s in f, verticalFlow α s x ∈ V := by
    intro hnot
    have hcompl : Vᶜ ∈ Filter.map (fun s ↦ verticalFlow α s x) f := hnot
    have hemp : (∅ : Set S₀) ∈ 𝓝 y ⊓ Filter.map (fun s ↦ verticalFlow α s x) f := by
      rw [← Set.inter_compl_self V]
      exact Filter.inter_mem_inf hV hcompl
    exact hy.neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  obtain ⟨s, hsV, hs_dom, htsU⟩ := (hfreq.and_eventually (hf_dom.and hsubU)).exists
  have hrem : (t - s, verticalFlow α s x) ∈ verticalFlowDomain α := hUV ⟨htsU, hsV⟩
  have hadd := (verticalFlow_add α hs_dom hrem).1
  rw [add_sub_cancel] at hadd
  exact ht hadd

/-- Along any proper filter `f ≤ 𝓝 t` on which `verticalFlow α · x` is defined and stays inside a
closed set `K`, if `(t, x) ∉ verticalFlowDomain α`, then there exists a cluster point in
`K ∩ Set.range p₀`. -/
theorem exists_clusterPt_in_closed_verticalFlow (α : TranslationStructure S₀ p₀ κ) {x : S₀} {t : ℝ}
    {f : Filter ℝ} [NeBot f] (hf_le : f ≤ 𝓝 t) (ht : (t, x) ∉ verticalFlowDomain α)
    (hf_dom : ∀ᶠ s in f, (s, x) ∈ verticalFlowDomain α)
    {K : Set S₀} (hK : IsClosed K) (hf_K : ∀ᶠ s in f, verticalFlow α s x ∈ K) :
    ∃ y ∈ K ∩ Set.range p₀, ClusterPt y (Filter.map (fun s ↦ verticalFlow α s x) f) := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (Filter.map (fun s ↦ verticalFlow α s x) f)
  have hyK : y ∈ K := by
    by_contra hyK
    have hKc : Kᶜ ∈ 𝓝 y := hK.isOpen_compl.mem_nhds hyK
    have hKm : K ∈ Filter.map (fun s ↦ verticalFlow α s x) f := hf_K
    have hemp : (∅ : Set S₀) ∈ 𝓝 y ⊓ Filter.map (fun s ↦ verticalFlow α s x) f := by
      rw [← Set.compl_inter_self K]
      exact Filter.inter_mem_inf hKc hKm
    exact hy.neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  exact ⟨y, ⟨hyK, mem_range_of_clusterPt_verticalFlow α hf_le ht hf_dom hy⟩, hy⟩

/-! ### 3. Uniform singularity measure bound for continuous families -/

omit [CompactSpace S₀] [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Helper: isolate a marked point `p₀ i` inside a chart ball `Metric.ball (chartAt ℂ (p₀ i) (p₀ i))
r_max` containing no other marked point `p₀ j` (`j ≠ i`). -/
private lemma exists_isolated_marked_ball (hp₀ : Function.Injective p₀) (i : Fin m) :
    let c := chartAt ℂ (p₀ i)
    ∃ r_max > 0, Metric.ball (c (p₀ i)) r_max ⊆ c.target ∧
      ∀ j : Fin m, j ≠ i → p₀ j ∉ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_max := by
  intro c
  let others : Set S₀ := {y : S₀ | ∃ j : Fin m, j ≠ i ∧ p₀ j = y}
  have hothers_fin : others.Finite :=
    (Set.finite_range p₀).subset fun y ⟨j, _, hj⟩ ↦ ⟨j, hj⟩
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' othersᶜ) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hothers_fin.isClosed.isOpen_compl
  have hmem : c (p₀ i) ∈ c.target ∩ c.symm ⁻¹' othersᶜ := by
    refine ⟨c.map_source (mem_chart_source ℂ (p₀ i)), ?_⟩
    rw [Set.mem_preimage, Set.mem_compl_iff, c.left_inv (mem_chart_source ℂ (p₀ i))]
    rintro ⟨j, hji, hjeq⟩
    exact hji (hp₀ hjeq)
  obtain ⟨r_max, hr_max, hball⟩ := Metric.isOpen_iff.mp hopen (c (p₀ i)) hmem
  refine ⟨r_max, hr_max, hball.trans Set.inter_subset_left, fun j hji hmemj ↦ ?_⟩
  have hnot := (hball hmemj.2).2
  rw [Set.mem_preimage, Set.mem_compl_iff, c.left_inv hmemj.1] at hnot
  exact hnot ⟨j, hji, rfl⟩

private lemma sgn_mul_mem_Icc_of_mem_uIcc {sgn u w : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hu : 0 ≤ u) (hw : w ∈ Set.uIcc (0 : ℝ) (sgn * u)) :
    sgn * w ∈ Set.Icc (0 : ℝ) u := by
  rcases hsgn with rfl | rfl
  · rw [one_mul] at hw ⊢; rwa [Set.uIcc_of_le hu] at hw
  · rw [neg_one_mul] at hw ⊢; rw [Set.uIcc_of_ge (by linarith)] at hw
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩

/-- Signed stay-in-ball lemma for a single translation structure near a marked point `p₀ i`:
points in `V \ {p₀ i}` with `0 ≤ sgn * (P x).im` and `‖P x‖ < R₀ / 8` flow in direction `sgn`
for all times `u ∈ [0, R₀ / 4]` inside the chart ball `B` of radius `r₀`, with linear increment
in `radialPrimitive`. -/
private lemma verticalFlow_stay_in_ball_of_im_sign
    (α : TranslationStructure S₀ p₀ κ) (i : Fin m)
    {r₀ r_max R₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_lt : r₀ < r_max) (_hR₀ : 0 < R₀)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) (hsrc_i : p₀ i ∈ c.source)
    (hball_max : Metric.ball (c (p₀ i)) r_max ⊆ c.target)
    (hisol : ∀ j : Fin m, j ≠ i → p₀ j ∉ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_max)
    (hsph : ∀ z ∈ Metric.sphere (c (p₀ i)) r₀, R₀ ≤ ‖radialPrimitive α c (c (p₀ i)) z‖)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {x : S₀} (hx_src : x ∈ c.source) (hx_bal : c x ∈ Metric.ball (c (p₀ i)) r₀) (hx_ne : x ≠ p₀ i)
    (hx_norm : ‖radialPrimitive α c (c (p₀ i)) (c x)‖ < R₀ / 8)
    (hx_im : 0 ≤ sgn * (radialPrimitive α c (c (p₀ i)) (c x)).im) :
    ∀ u ∈ Set.Icc (0 : ℝ) (R₀ / 4),
      (sgn * u, x) ∈ verticalFlowDomain α ∧
      verticalFlow α (sgn * u) x ∈ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r₀ ∧
      radialPrimitive α c (c (p₀ i)) (c (verticalFlow α (sgn * u) x)) =
        radialPrimitive α c (c (p₀ i)) (c x) + ((sgn * u : ℝ) : ℂ) * Complex.I := by
  set z₀ : ℂ := c (p₀ i)
  let B : Set S₀ := c.source ∩ c ⁻¹' Metric.ball z₀ r₀
  let K : Set S₀ := c.symm '' Metric.closedBall z₀ r₀
  let P : S₀ → ℂ := fun y ↦ radialPrimitive α c z₀ (c y)
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hB_open : IsOpen B := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hcl_sub : Metric.closedBall z₀ r₀ ⊆ Metric.ball z₀ r_max :=
    Metric.closedBall_subset_ball hr₀_lt
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall z₀ r₀).image_of_continuousOn
      (c.continuousOn_symm.mono (hcl_sub.trans hball_max))).isClosed
  have hB_sub_K : B ⊆ K := fun y hy ↦
    ⟨c y, Metric.ball_subset_closedBall hy.2, c.left_inv hy.1⟩
  have hK_char : ∀ y ∈ K, y ∈ c.source ∧ c y ∈ Metric.closedBall z₀ r₀ := by
    rintro y ⟨z, hz, rfl⟩
    have hzt : z ∈ c.target := hball_max (hcl_sub hz)
    exact ⟨c.map_target hzt, by rwa [c.right_inv hzt]⟩
  have hK_range : ∀ y ∈ K, y ∈ Set.range p₀ → y = p₀ i := by
    intro y hyK ⟨j, hj⟩
    by_contra hne
    have hji : j ≠ i := fun h ↦ hne (hj ▸ congrArg p₀ h)
    have ⟨hys, hyc⟩ := hK_char y hyK
    exact hisol j hji ⟨hj ▸ hys, hj ▸ hcl_sub hyc⟩
  have hx_reg : x ∉ Set.range p₀ := fun h ↦ hx_ne (hK_range x (hB_sub_K ⟨hx_src, hx_bal⟩) h)
  have hstay : ∀ u ∈ Set.Icc (0 : ℝ) (R₀ / 4),
      (sgn * u, x) ∈ verticalFlowDomain α ∧ verticalFlow α (sgn * u) x ∈ B := by
    by_contra hnot
    push Not at hnot
    let E : Set ℝ :=
      {u ∈ Set.Icc (0 : ℝ) (R₀ / 4) |
        ¬ ((sgn * u, x) ∈ verticalFlowDomain α ∧ verticalFlow α (sgn * u) x ∈ B)}
    have hE_ne : E.Nonempty := by
      obtain ⟨u, huI, hu_bad⟩ := hnot
      exact ⟨u, huI, fun h ↦ hu_bad h.1 h.2⟩
    have hE_bdd : BddBelow E := ⟨0, fun u hu ↦ hu.1.1⟩
    let u₁ : ℝ := sInf E
    have hgood0 : (0 : ℝ) ∈ {u : ℝ | (sgn * u, x) ∈ verticalFlowDomain α ∧
        verticalFlow α (sgn * u) x ∈ B} := by
      simp only [Set.mem_ofPred_eq, mul_zero, verticalFlow_zero]
      exact ⟨zero_mem_verticalFlowDomain α hx_reg, hx_src, hx_bal⟩
    have hgood_open : IsOpen {u : ℝ | (sgn * u, x) ∈ verticalFlowDomain α ∧
        verticalFlow α (sgn * u) x ∈ B} := by
      let Udom : Set ℝ := {u : ℝ | (sgn * u, x) ∈ verticalFlowDomain α}
      have hUdom : IsOpen Udom :=
        (isOpen_verticalFlowDomain α).preimage
          ((continuous_const.mul continuous_id).prodMk continuous_const)
      have hcont : ContinuousOn (fun u : ℝ ↦ verticalFlow α (sgn * u) x) Udom :=
        (continuousOn_verticalFlow α).comp
          ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
          fun _ hu ↦ hu
      exact hcont.isOpen_inter_preimage hUdom hB_open
    have hu₁_pos : 0 < u₁ := by
      obtain ⟨η, hη, hballη⟩ := Metric.isOpen_iff.mp hgood_open 0 hgood0
      have hle : η ≤ u₁ := le_csInf hE_ne fun u hu ↦ by
        by_contra hlt
        push Not at hlt
        have hmemη : u ∈ Metric.ball (0 : ℝ) η := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1.1]; exact hlt
        exact hu.2 (hballη hmemη)
      linarith
    have hu₁_le : u₁ ≤ R₀ / 4 := by
      obtain ⟨e, he⟩ := hE_ne
      exact (csInf_le hE_bdd he).trans he.1.2
    have hIco_good : ∀ u ∈ Set.Ico (0 : ℝ) u₁,
        (sgn * u, x) ∈ verticalFlowDomain α ∧ verticalFlow α (sgn * u) x ∈ B := by
      intro u hu
      by_contra hbad
      have huE : u ∈ E := ⟨⟨hu.1, hu.2.le.trans hu₁_le⟩, hbad⟩
      exact hu.2.not_ge (csInf_le hE_bdd huE)
    have hP_Ico : ∀ u ∈ Set.Ico (0 : ℝ) u₁,
        P (verticalFlow α (sgn * u) x) = P x + ((sgn * u : ℝ) : ℂ) * Complex.I := by
      intro u hu
      have hsub := radialPrimitive_verticalFlow_sub α hc hball_max (x := x) (a := 0) (b := sgn * u)
        (fun w hw ↦ by
          have hv := sgn_mul_mem_Icc_of_mem_uIcc hsgn hu.1 hw
          have hmul : sgn * (sgn * w) = w := by rw [← mul_assoc, hsgn_sq, one_mul]
          simpa [hmul] using (hIco_good (sgn * w) ⟨hv.1, hv.2.trans_lt hu.2⟩).1)
        (fun w hw ↦ by
          have hv := sgn_mul_mem_Icc_of_mem_uIcc hsgn hu.1 hw
          have hmul : sgn * (sgn * w) = w := by rw [← mul_assoc, hsgn_sq, one_mul]
          have hB := (hIco_good (sgn * w) ⟨hv.1, hv.2.trans_lt hu.2⟩).2
          rw [hmul] at hB
          exact ⟨hB.1, Metric.ball_subset_ball hr₀_lt.le hB.2⟩)
      rw [verticalFlow_zero, sub_zero] at hsub
      exact eq_add_of_sub_eq' hsub
    by_cases hdom1 : (sgn * u₁, x) ∈ verticalFlowDomain α
    · have hcont1 : ContinuousAt (fun u : ℝ ↦ verticalFlow α (sgn * u) x) u₁ :=
        ContinuousAt.comp (g := fun p : ℝ × S₀ ↦ verticalFlow α p.1 p.2)
          (f := fun u : ℝ ↦ (sgn * u, x))
          ((continuousOn_verticalFlow α).continuousAt
            ((isOpen_verticalFlowDomain α).mem_nhds hdom1))
          (((continuous_const : Continuous fun _ : ℝ ↦ sgn).mul
            continuous_id).continuousAt.prodMk continuousAt_const)
      have hu₁K : verticalFlow α (sgn * u₁) x ∈ K := by
        have htend : Tendsto (fun u : ℝ ↦ verticalFlow α (sgn * u) x) (𝓝[<] u₁)
            (𝓝 (verticalFlow α (sgn * u₁) x)) :=
          hcont1.tendsto.mono_left nhdsWithin_le_nhds
        refine hK_closed.mem_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT hu₁_pos] with u hu
        exact hB_sub_K (hIco_good u ⟨hu.1.le, hu.2⟩).2
      have hnotB : verticalFlow α (sgn * u₁) x ∉ B := by
        intro hB1
        obtain ⟨η, hη, hballη⟩ := Metric.isOpen_iff.mp hgood_open u₁ ⟨hdom1, hB1⟩
        have hle : u₁ + η / 2 ≤ u₁ := le_csInf hE_ne fun u hu ↦ by
          by_contra hlt
          push Not at hlt
          by_cases hlt1 : u < u₁
          · exact hu.2 (hIco_good u ⟨hu.1.1, hlt1⟩)
          · push Not at hlt1
            have hmemη : u ∈ Metric.ball u₁ η := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlt1)]
              linarith
            exact hu.2 (hballη hmemη)
        linarith
      obtain ⟨hsrc1, hcl1⟩ := hK_char _ hu₁K
      have hsph1 : c (verticalFlow α (sgn * u₁) x) ∈ Metric.sphere z₀ r₀ := by
        rw [Metric.mem_sphere]
        refine le_antisymm (by simpa [Metric.mem_closedBall] using hcl1) ?_
        by_contra hlt
        push Not at hlt
        exact hnotB ⟨hsrc1, hlt⟩
      have hR_le : R₀ ≤ ‖P (verticalFlow α (sgn * u₁) x)‖ := hsph _ hsph1
      have hP1 : P (verticalFlow α (sgn * u₁) x) = P x + ((sgn * u₁ : ℝ) : ℂ) * Complex.I := by
        have hsub := radialPrimitive_verticalFlow_sub α hc hball_max (x := x) (a := 0)
          (b := sgn * u₁)
          (fun w hw ↦ by
            have hv := sgn_mul_mem_Icc_of_mem_uIcc hsgn hu₁_pos.le hw
            have hmul : sgn * (sgn * w) = w := by rw [← mul_assoc, hsgn_sq, one_mul]
            rcases eq_or_lt_of_le hv.2 with heq | hlt
            · rw [← hmul, heq]; exact hdom1
            · simpa [hmul] using (hIco_good (sgn * w) ⟨hv.1, hlt⟩).1)
          (fun w hw ↦ by
            have hv := sgn_mul_mem_Icc_of_mem_uIcc hsgn hu₁_pos.le hw
            have hmul : sgn * (sgn * w) = w := by rw [← mul_assoc, hsgn_sq, one_mul]
            rcases eq_or_lt_of_le hv.2 with heq | hlt
            · rw [← hmul, heq]; exact ⟨hsrc1, hcl_sub hcl1⟩
            · have hB := (hIco_good (sgn * w) ⟨hv.1, hlt⟩).2
              rw [hmul] at hB
              exact ⟨hB.1, Metric.ball_subset_ball hr₀_lt.le hB.2⟩)
        rw [verticalFlow_zero, sub_zero] at hsub
        exact eq_add_of_sub_eq' hsub
      have hnorm1 : ‖P (verticalFlow α (sgn * u₁) x)‖ ≤ ‖P x‖ + u₁ := by
        rw [hP1]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
          hsgn_abs, one_mul, abs_of_pos hu₁_pos]
      linarith
    · let f : Filter ℝ := Filter.map (fun u : ℝ ↦ sgn * u) (𝓝[<] u₁)
      have hf_le : f ≤ 𝓝 (sgn * u₁) :=
        (((continuous_const : Continuous fun _ : ℝ ↦ sgn).mul
          continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hf_dom : ∀ᶠ w in f, (w, x) ∈ verticalFlowDomain α := by
        rw [Filter.eventually_map]
        filter_upwards [Ioo_mem_nhdsLT hu₁_pos] with u hu
        exact (hIco_good u ⟨hu.1.le, hu.2⟩).1
      have hf_K : ∀ᶠ w in f, verticalFlow α w x ∈ K := by
        rw [Filter.eventually_map]
        filter_upwards [Ioo_mem_nhdsLT hu₁_pos] with u hu
        exact hB_sub_K (hIco_good u ⟨hu.1.le, hu.2⟩).2
      obtain ⟨y, ⟨hyK, hyRange⟩, hyCl⟩ :=
        exists_clusterPt_in_closed_verticalFlow α hf_le hdom1 hf_dom hK_closed hf_K
      have hy_eq : y = p₀ i := hK_range y hyK hyRange
      subst hy_eq
      have hP_cont : ContinuousAt P (p₀ i) := by
        have hrad := (hasFDerivAt_radialPrimitive α hc hball_max
          (Metric.mem_ball_self (hr₀.trans hr₀_lt))).continuousAt
        exact hrad.comp (c.continuousAt hsrc_i)
      have hP_i : P (p₀ i) = 0 := radialPrimitive_self α c z₀
      have hV_nhds : {y : S₀ | sgn * (P y).im < u₁ / 2} ∈ 𝓝 (p₀ i) := by
        have hcont : ContinuousAt (fun y : S₀ ↦ sgn * (P y).im) (p₀ i) :=
          continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hP_cont)
        exact hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [hP_i, half_pos hu₁_pos]))
      have hge_ev : {z : S₀ | u₁ / 2 < sgn * (P z).im} ∈
          Filter.map (fun w ↦ verticalFlow α w x) f := by
        rw [Filter.mem_map, Filter.mem_map]
        filter_upwards [Ioo_mem_nhdsLT (half_lt_self hu₁_pos)] with u hu
        change u₁ / 2 < sgn * (P (verticalFlow α (sgn * u) x)).im
        rw [hP_Ico u ⟨(half_pos hu₁_pos).le.trans hu.1.le, hu.2⟩]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, mul_add, ← mul_assoc,
          hsgn_sq, one_mul]
        linarith [hu.1]
      have hemp : (∅ : Set S₀) ∈ 𝓝 (p₀ i) ⊓ Filter.map (fun w ↦ verticalFlow α w x) f := by
        refine Filter.mem_of_superset (Filter.inter_mem_inf hV_nhds hge_ev) ?_
        rintro z ⟨hz1, hz2⟩
        have h1 : sgn * (P z).im < u₁ / 2 := hz1
        have h2 : u₁ / 2 < sgn * (P z).im := hz2
        linarith
      exact hyCl.neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  intro u hu
  refine ⟨(hstay u hu).1, (hstay u hu).2, ?_⟩
  have hsub := radialPrimitive_verticalFlow_sub α hc hball_max (x := x) (a := 0) (b := sgn * u)
    (fun w hw ↦ by
      have hv := sgn_mul_mem_Icc_of_mem_uIcc hsgn hu.1 hw
      have hmul : sgn * (sgn * w) = w := by rw [← mul_assoc, hsgn_sq, one_mul]
      simpa [hmul] using (hstay (sgn * w) ⟨hv.1, hv.2.trans hu.2⟩).1)
    (fun w hw ↦ by
      have hv := sgn_mul_mem_Icc_of_mem_uIcc hsgn hu.1 hw
      have hmul : sgn * (sgn * w) = w := by rw [← mul_assoc, hsgn_sq, one_mul]
      have hB := (hstay (sgn * w) ⟨hv.1, hv.2.trans hu.2⟩).2
      rw [hmul] at hB
      exact ⟨hB.1, Metric.ball_subset_ball hr₀_lt.le hB.2⟩)
  rw [verticalFlow_zero, sub_zero] at hsub
  exact eq_add_of_sub_eq' hsub

/-- Disjointness packing bound for one imaginary-part half-neighborhood around `p₀ i`. -/
private lemma singularity_half_measure_bound [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (i : Fin m)
    {r_V r₀ r_max R₀ : ℝ} (hr_V_le : r_V ≤ r₀) (hr₀ : 0 < r₀) (hr₀_lt : r₀ < r_max) (hR₀ : 0 < R₀)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) (hsrc_i : p₀ i ∈ c.source)
    (hball_max : Metric.ball (c (p₀ i)) r_max ⊆ c.target)
    (hisol : ∀ j : Fin m, j ≠ i → p₀ j ∉ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_max)
    (hsph : ∀ z ∈ Metric.sphere (c (p₀ i)) r₀, R₀ ≤ ‖radialPrimitive α c (c (p₀ i)) z‖)
    {N : ℕ} (hN_ge1 : 1 ≤ N)
    {σ : Measure S₀} (hσ : IsLocalVerticalFlowInvariant α σ)
    (hP_small : ∀ x ∈ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_V,
      ‖radialPrimitive α c (c (p₀ i)) (c x)‖ < (R₀ / (4 * (N : ℝ))) / 2)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {W : Set S₀} (hW_meas : MeasurableSet W)
    (hW_sub : W ⊆ {x ∈ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_V |
      x ≠ p₀ i ∧ 0 ≤ sgn * (radialPrimitive α c (c (p₀ i)) (c x)).im}) :
    (N : ℝ≥0∞) * σ W ≤ σ Set.univ := by
  let P : S₀ → ℂ := fun y ↦ radialPrimitive α c (c (p₀ i)) (c y)
  let δ : ℝ := R₀ / (4 * (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hN_ge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hδ_pos : 0 < δ := by positivity
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hstay_W : ∀ x ∈ W, ∀ k : Fin N,
      (sgn * ((k : ℝ) * δ), x) ∈ verticalFlowDomain α ∧
      P (verticalFlow α (sgn * ((k : ℝ) * δ)) x) =
        P x + ((sgn * ((k : ℝ) * δ) : ℝ) : ℂ) * Complex.I := by
    intro x hxW k
    obtain ⟨hxV, hxne, hxim⟩ := hW_sub hxW
    have hxnorm : ‖P x‖ < R₀ / 8 := by
      have h1 := hP_small x hxV
      have h2 : δ / 2 ≤ R₀ / 8 := by
        dsimp only [δ]
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact h1.trans_le h2
    have hk_le : (k : ℝ) * δ ≤ R₀ / 4 := by
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
      dsimp only [δ]
      calc (k : ℝ) * (R₀ / (4 * (N : ℝ)))
          ≤ (N : ℝ) * (R₀ / (4 * (N : ℝ))) := mul_le_mul_of_nonneg_right hkN (by positivity)
        _ = R₀ / 4 := by field_simp [hN_pos.ne']
    have hres := verticalFlow_stay_in_ball_of_im_sign α i hr₀ hr₀_lt hR₀ hc hsrc_i
      hball_max hisol hsph hsgn hxV.1 (Metric.ball_subset_ball hr_V_le hxV.2) hxne hxnorm hxim
      ((k : ℝ) * δ) ⟨mul_nonneg (Nat.cast_nonneg _) hδ_pos.le, hk_le⟩
    exact ⟨hres.1, hres.2.2⟩
  let S : Fin N → Set S₀ := fun k ↦ verticalFlow α (sgn * ((k : ℝ) * δ)) '' W
  have hS_meas : ∀ k : Fin N, MeasurableSet (S k) := fun k ↦
    measurableSet_image_verticalFlow α (sgn * ((k : ℝ) * δ)) hW_meas
      fun x hx ↦ (hstay_W x hx k).1
  have hS_eq : ∀ k : Fin N, σ (S k) = σ W := fun k ↦
    hσ (sgn * ((k : ℝ) * δ)) hW_meas fun x hx ↦ (hstay_W x hx k).1
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro j k hjk
    wlog hlt : (j : ℕ) < (k : ℕ) generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hjk.symm))).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁W, rfl⟩ ⟨x₂, hx₂W, heq⟩
    have h1 := (hstay_W x₁ hx₁W j).2
    have h2 := (hstay_W x₂ hx₂W k).2
    rw [heq] at h2
    have him1 : sgn * (P (verticalFlow α (sgn * ((j : ℝ) * δ)) x₁)).im < ((j : ℝ) + 1) * δ := by
      rw [h1]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, mul_add, ← mul_assoc,
        hsgn_sq, one_mul]
      have habs : |sgn * (P x₁).im| < δ / 2 := by
        rw [abs_mul, hsgn_abs, one_mul]
        exact (Complex.abs_im_le_norm (P x₁)).trans_lt (hP_small x₁ (hW_sub hx₁W).1)
      have hlt_x₁ : sgn * (P x₁).im < δ / 2 := (le_abs_self _).trans_lt habs
      nlinarith
    have him2 : (k : ℝ) * δ ≤ sgn * (P (verticalFlow α (sgn * ((j : ℝ) * δ)) x₁)).im := by
      rw [h2]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, mul_add, ← mul_assoc,
        hsgn_sq, one_mul]
      linarith [(hW_sub hx₂W).2.2]
    have hjk_le : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith
  have hsum : (∑ k : Fin N, σ (S k)) = σ (⋃ k : Fin N, S k) := by
    rw [measure_iUnion hS_disj hS_meas, tsum_fintype]
  calc (N : ℝ≥0∞) * σ W
      = ∑ _k : Fin N, σ W := by simp
    _ = ∑ k : Fin N, σ (S k) := Finset.sum_congr rfl fun k _ ↦ (hS_eq k).symm
    _ = σ (⋃ k : Fin N, S k) := hsum
    _ ≤ σ Set.univ := measure_mono (Set.subset_univ _)

/-- Single-structure measure bound around `p₀ i` obtained by combining the two signed
half-neighborhoods `Wpos` and `Wneg`. -/
private lemma singularity_measure_bound_single [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (i : Fin m)
    {r_V r₀ r_max R₀ ε : ℝ} (hr_V_le : r_V ≤ r₀) (hr₀ : 0 < r₀) (hr₀_lt : r₀ < r_max)
    (hR₀ : 0 < R₀)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) (hsrc_i : p₀ i ∈ c.source)
    (hball_max : Metric.ball (c (p₀ i)) r_max ⊆ c.target)
    (hisol : ∀ j : Fin m, j ≠ i → p₀ j ∉ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_max)
    (hsph : ∀ z ∈ Metric.sphere (c (p₀ i)) r₀, R₀ ≤ ‖radialPrimitive α c (c (p₀ i)) z‖)
    {N : ℕ} (hN_ge1 : 1 ≤ N) (h2N_lt : 2 / (N : ℝ) < ε)
    {σ : Measure S₀} (hσ : IsLocalVerticalFlowInvariant α σ) (hsing : σ (Set.range p₀) = 0)
    (hP_small : ∀ x ∈ c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_V,
      ‖radialPrimitive α c (c (p₀ i)) (c x)‖ < (R₀ / (4 * (N : ℝ))) / 2) :
    σ (c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_V) ≤ ENNReal.ofReal ε * σ Set.univ := by
  let V : Set S₀ := c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_V
  let P : S₀ → ℂ := fun y ↦ radialPrimitive α c (c (p₀ i)) (c y)
  have hV_open : IsOpen V :=
    c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hP_contV : ContinuousOn P V := fun x hx ↦
    ((hasFDerivAt_radialPrimitive α hc hball_max
      (Metric.ball_subset_ball (hr_V_le.trans hr₀_lt.le) hx.2)).continuousAt.comp
      (c.continuousAt hx.1)).continuousWithinAt
  let Wpos : Set S₀ := V ∩ {x : S₀ | x ≠ p₀ i} ∩ (V ∩ (fun x ↦ (P x).im) ⁻¹' Set.Ici 0)
  let Wneg : Set S₀ := V ∩ {x : S₀ | x ≠ p₀ i} ∩ (V ∩ (fun x ↦ (P x).im) ⁻¹' Set.Iio 0)
  have hopen_neg : IsOpen (V ∩ (fun x ↦ (P x).im) ⁻¹' Set.Iio 0) :=
    (Complex.continuous_im.comp_continuousOn hP_contV).isOpen_inter_preimage hV_open isOpen_Iio
  have hWpos_meas : MeasurableSet Wpos := by
    have hci : MeasurableSet (V ∩ (fun x ↦ (P x).im) ⁻¹' Set.Ici 0) := by
      have heq : V ∩ (fun x ↦ (P x).im) ⁻¹' Set.Ici 0 =
          V \ (V ∩ (fun x ↦ (P x).im) ⁻¹' Set.Iio 0) := by
        ext x; simp [not_lt]
      rw [heq]
      exact hV_open.measurableSet.diff hopen_neg.measurableSet
    exact (hV_open.measurableSet.inter isClosed_singleton.isOpen_compl.measurableSet).inter hci
  have hWneg_meas : MeasurableSet Wneg :=
    (hV_open.measurableSet.inter isClosed_singleton.isOpen_compl.measurableSet).inter
      hopen_neg.measurableSet
  have hNpos : (N : ℝ≥0∞) * σ Wpos ≤ σ Set.univ :=
    singularity_half_measure_bound α i hr_V_le hr₀ hr₀_lt hR₀ hc hsrc_i hball_max
      hisol hsph hN_ge1 hσ hP_small (Or.inl rfl) hWpos_meas
      fun x hx ↦ ⟨hx.1.1, hx.1.2, by simpa using hx.2.2⟩
  have hNneg : (N : ℝ≥0∞) * σ Wneg ≤ σ Set.univ :=
    singularity_half_measure_bound α i hr_V_le hr₀ hr₀_lt hR₀ hc hsrc_i hball_max
      hisol hsph hN_ge1 hσ hP_small (Or.inr rfl) hWneg_meas
      fun x hx ↦ ⟨hx.1.1, hx.1.2, by have hlt : (P x).im < 0 := hx.2.2; linarith⟩
  have hV_sub : V ⊆ {p₀ i} ∪ (Wpos ∪ Wneg) := by
    intro x hxV
    by_cases hxi : x = p₀ i
    · exact Or.inl hxi
    · rcases le_or_gt 0 (P x).im with him | him
      · exact Or.inr (Or.inl ⟨⟨hxV, hxi⟩, ⟨hxV, him⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨hxV, hxi⟩, ⟨hxV, him⟩⟩)
  have hσ_sing : σ {p₀ i} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_range_self i)) hsing
  have hσV_le : σ V ≤ σ Wpos + σ Wneg :=
    (measure_mono hV_sub).trans ((measure_union_le _ _).trans (by
      rw [hσ_sing, zero_add]; exact measure_union_le _ _))
  have hNV_le : (N : ℝ≥0∞) * σ V ≤ 2 * σ Set.univ := calc
    (N : ℝ≥0∞) * σ V ≤ (N : ℝ≥0∞) * (σ Wpos + σ Wneg) := by gcongr
    _ = (N : ℝ≥0∞) * σ Wpos + (N : ℝ≥0∞) * σ Wneg := mul_add _ _ _
    _ ≤ σ Set.univ + σ Set.univ := add_le_add hNpos hNneg
    _ = 2 * σ Set.univ := by rw [two_mul]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1))
  have hN_neTop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hdiv_le : (N : ℝ≥0∞)⁻¹ * 2 ≤ ENNReal.ofReal ε := by
    have hEq : (N : ℝ≥0∞)⁻¹ * 2 = ENNReal.ofReal (2 / (N : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    rw [hEq]
    exact ENNReal.ofReal_le_ofReal h2N_lt.le
  calc σ V
      = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * σ V) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN_ne0 hN_neTop, one_mul]
    _ ≤ (N : ℝ≥0∞)⁻¹ * (2 * σ Set.univ) := by gcongr
    _ = ((N : ℝ≥0∞)⁻¹ * 2) * σ Set.univ := by rw [mul_assoc]
    _ ≤ ENNReal.ofReal ε * σ Set.univ := by gcongr

/-- **Uniform Singularity Measure Bound**: for any continuous family `β` of translation structures,
parameter `t₀`, marked point `p₀ i`, and `ε > 0`, there exist open neighborhoods `U_T ∋ t₀` and
`V ∋ p₀ i` such that `σ V ≤ ENNReal.ofReal ε * σ Set.univ` for every `t ∈ U_T` and every locally
vertical-flow-invariant measure `σ` of `β t` giving zero mass to `Set.range p₀`. -/
theorem exists_uniform_singularity_bound_of_continuousFamily [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    (t₀ : T) (i : Fin m) {ε : ℝ} (hε : 0 < ε) :
    ∃ U_T : Set T, IsOpen U_T ∧ t₀ ∈ U_T ∧
    ∃ V : Set S₀, IsOpen V ∧ p₀ i ∈ V ∧
      ∀ t ∈ U_T, ∀ σ : Measure S₀,
        IsLocalVerticalFlowInvariant (β t) σ →
        σ (Set.range p₀) = 0 →
        σ V ≤ ENNReal.ofReal ε * σ Set.univ := by
  let c := chartAt ℂ (p₀ i)
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ (p₀ i)
  have hsrc_i : p₀ i ∈ c.source := mem_chart_source ℂ (p₀ i)
  obtain ⟨r_max, hr_max, hball_max, hisol⟩ := exists_isolated_marked_ball hp₀ i
  obtain ⟨r₀, hr₀, hr₀_lt, _, U_T, hU_T, ht₀U, R₀, hR₀, hsph⟩ :=
    exists_uniform_radialPrimitive_sphere_pos_of_continuousFamily hp₀ hβ t₀ (p₀ i) hr_max
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
  let N : ℕ := max 1 N₀
  have hN_ge1 : 1 ≤ N := le_max_left 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1)
  have h2N_lt : 2 / (N : ℝ) < ε := by
    have hNgt : 2 / ε < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_right 1 N₀)
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hε] at hNgt
    linarith
  have hδ_pos : 0 < (R₀ / (4 * (N : ℝ))) / 2 := by positivity
  have hjoint := continuousOn_radialPrimitive_of_continuousFamily hβ hc hr_max hball_max
  have hopen_good :
      IsOpen (Set.univ ×ˢ Metric.ball (c (p₀ i)) r_max ∩
        {p : T × ℂ | ‖radialPrimitive (β p.1) c (c (p₀ i)) p.2‖ <
          (R₀ / (4 * (N : ℝ))) / 2}) :=
    (continuous_norm.comp_continuousOn hjoint).isOpen_inter_preimage
      (isOpen_univ.prod Metric.isOpen_ball) isOpen_Iio
  have hmem_good : (t₀, c (p₀ i)) ∈ Set.univ ×ˢ Metric.ball (c (p₀ i)) r_max ∩
      {p : T × ℂ | ‖radialPrimitive (β p.1) c (c (p₀ i)) p.2‖ <
        (R₀ / (4 * (N : ℝ))) / 2} := by
    refine ⟨⟨trivial, Metric.mem_ball_self hr_max⟩, ?_⟩
    change ‖radialPrimitive (β t₀) c (c (p₀ i)) (c (p₀ i))‖ < (R₀ / (4 * (N : ℝ))) / 2
    rw [radialPrimitive_self, norm_zero]
    exact hδ_pos
  obtain ⟨U₂, W₂, hU₂_open, hW₂_open, ht₀U₂, hciW₂, hUW⟩ :=
    isOpen_prod_iff.mp hopen_good t₀ (c (p₀ i)) hmem_good
  obtain ⟨r_V', hr_V', hball_W₂⟩ := Metric.isOpen_iff.mp hW₂_open (c (p₀ i)) hciW₂
  let r_V : ℝ := min r_V' r₀
  have hr_V : 0 < r_V := lt_min hr_V' hr₀
  refine ⟨U_T ∩ U₂, hU_T.inter hU₂_open, ⟨ht₀U, ht₀U₂⟩,
    c.source ∩ c ⁻¹' Metric.ball (c (p₀ i)) r_V,
    c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball,
    ⟨hsrc_i, Metric.mem_ball_self hr_V⟩, fun t ht σ hσ hsing ↦ ?_⟩
  exact singularity_measure_bound_single (β t) i (min_le_right _ _) hr₀ hr₀_lt hR₀ hc hsrc_i
    hball_max hisol (hsph t ht.1) hN_ge1 h2N_lt hσ hsing fun x hx ↦
      (hUW (Set.mk_mem_prod ht.2 (hball_W₂ (Metric.ball_subset_ball (min_le_left _ _) hx.2)))).2

/-! ### 4. Geodesic recurrence implies no vertical saddle connection -/

/-- Geodesic recurrence of a translation structure `α₁` relative to a continuous family `β` at
parameter `t₀`: there exist sequences `t k → +∞`, `τ k → t₀`, and `sl2Geodesic (t k)`-deformed
structures `α_def k` marked `C^1`-diffeomorphic to `β (τ k)`. -/
def IsGeodesicRecurrentTo {T : Type*} [TopologicalSpace T]
    (α₁ : TranslationStructure S₀ p₀ κ) (β : T → TranslationStructure S₀ p₀ κ) (t₀ : T) : Prop :=
  ∃ (t : ℕ → ℝ) (τ : ℕ → T) (α_def : ℕ → TranslationStructure S₀ p₀ κ),
    Tendsto t atTop atTop ∧ Tendsto τ atTop (𝓝 t₀) ∧
    ∀ k : ℕ, α₁.IsLinearlyDeformedBy (sl2Geodesic (t k)).1 (α_def k) ∧
      (α_def k).IsMarkedDiffeoEquiv (β (τ k))

/-- **No Vertical Saddle Connection from Geodesic Recurrence**: any translation structure `α₁`
recurrent along the forward Teichmüller geodesic flow to a continuous family `β` at `t₀` has no
vertical saddle connection (`NoVerticalSaddleConnection α₁`). -/
theorem no_vertical_saddle_connection_of_geodesic_recurrent
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {α₁ : TranslationStructure S₀ p₀ κ} {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {t₀ : T}
    (hrec : IsGeodesicRecurrentTo α₁ β t₀) :
    NoVerticalSaddleConnection α₁ := by
  intro x hx
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨b₁, hb₁_nn, hb₁_out⟩, ⟨a₁, ha₁_np, ha₁_out⟩⟩ := hnot
  let I : Set ℝ := {s : ℝ | (s, x) ∈ verticalFlowDomain α₁}
  have hI_open : IsOpen I :=
    (isOpen_verticalFlowDomain α₁).preimage (continuous_id.prodMk continuous_const)
  have hI_ord : I.OrdConnected := ordConnected_verticalFlowDomain_slice α₁ x
  have h0_I : (0 : ℝ) ∈ I := zero_mem_verticalFlowDomain α₁ hx
  have hI_bddAbove : BddAbove I := ⟨b₁, fun s hs ↦ by
    by_contra hlt; push Not at hlt
    exact hb₁_out (hI_ord.out h0_I hs ⟨hb₁_nn, hlt.le⟩)⟩
  have hI_bddBelow : BddBelow I := ⟨a₁, fun s hs ↦ by
    by_contra hlt; push Not at hlt
    exact ha₁_out (hI_ord.out hs h0_I ⟨hlt.le, ha₁_np⟩)⟩
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have ha_lt0 : a < 0 := by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hI_open 0 h0_I
    have hmem : -(η / 2) ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hη)]
      exact half_lt_self hη)
    exact (csInf_le hI_bddBelow hmem).trans_lt (neg_lt_zero.mpr (half_pos hη))
  have hb_pos : 0 < b := by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hI_open 0 h0_I
    have hmem : η / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
      exact half_lt_self hη)
    exact (half_pos hη).trans_le (le_csSup hI_bddAbove hmem)
  have hI_eq : I = Set.Ioo a b := by
    ext s
    constructor
    · intro hs
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hI_open s hs
      have hm1 : s - η / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hη)]
        exact half_lt_self hη)
      have hm2 : s + η / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]
        exact half_lt_self hη)
      exact ⟨(csInf_le hI_bddBelow hm1).trans_lt (by linarith),
        (by linarith : s < s + η / 2).trans_le (le_csSup hI_bddAbove hm2)⟩
    · rintro ⟨has, hsb⟩
      obtain ⟨s₁, hs₁I, hs₁_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0_I⟩ has
      obtain ⟨s₂, hs₂I, hs₂_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_I⟩ hsb
      exact hI_ord.out hs₁I hs₂I ⟨hs₁_lt.le, hs₂_gt.le⟩
  have hb_out : (b, x) ∉ verticalFlowDomain α₁ := by
    intro hb; have : b ∈ Set.Ioo a b := hI_eq ▸ hb; exact lt_irrefl b this.2
  have hf_dom_b : ∀ᶠ s in 𝓝[<] b, (s, x) ∈ verticalFlowDomain α₁ := by
    filter_upwards [Ioo_mem_nhdsLT (ha_lt0.trans hb_pos)] with s hs
    change s ∈ I; rwa [hI_eq]
  obtain ⟨y_init, ⟨_, ⟨i_init, _⟩⟩, _⟩ := exists_clusterPt_in_closed_verticalFlow α₁
    nhdsWithin_le_nhds hb_out hf_dom_b isClosed_univ (Eventually.of_forall fun _ ↦ trivial)
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i_init, Finset.mem_univ _⟩
  have hdata : ∀ i : Fin m,
      ∃ (r_max r₀ R₀ : ℝ) (U_T : Set T),
        0 < r₀ ∧ r₀ < r_max ∧
        Metric.ball (chartAt ℂ (p₀ i) (p₀ i)) r_max ⊆ (chartAt ℂ (p₀ i)).target ∧
        (∀ j : Fin m, j ≠ i →
          p₀ j ∉ (chartAt ℂ (p₀ i)).source ∩
            (chartAt ℂ (p₀ i)) ⁻¹' Metric.ball (chartAt ℂ (p₀ i) (p₀ i)) r_max) ∧
        IsOpen U_T ∧ t₀ ∈ U_T ∧ 0 < R₀ ∧
        ∀ t ∈ U_T, ∀ z ∈ Metric.sphere (chartAt ℂ (p₀ i) (p₀ i)) r₀,
          R₀ ≤ ‖radialPrimitive (β t) (chartAt ℂ (p₀ i)) (chartAt ℂ (p₀ i) (p₀ i)) z‖ := by
    intro i
    obtain ⟨r_max, hr_max, hball_max, hisol⟩ := exists_isolated_marked_ball hp₀ i
    obtain ⟨r₀, hr₀, hr₀_lt, _, U_T, hU_T, ht₀U, R₀, hR₀, hsph⟩ :=
      exists_uniform_radialPrimitive_sphere_pos_of_continuousFamily hp₀ hβ t₀ (p₀ i) hr_max
    exact ⟨r_max, r₀, R₀, U_T, hr₀, hr₀_lt, hball_max, hisol, hU_T, ht₀U, hR₀, hsph⟩
  choose r_max r₀ R₀ U_T hr₀ hr₀_lt hball_max hisol hU_T ht₀U hR₀ hsph using hdata
  let U_all : Set T := ⋂ i : Fin m, U_T i
  have hU_all_open : IsOpen U_all := isOpen_iInter_of_finite hU_T
  have ht₀_all : t₀ ∈ U_all := Set.mem_iInter.mpr ht₀U
  let R_min : ℝ := Finset.univ.inf' hfin_ne R₀
  have hR_min_pos : 0 < R_min := (Finset.lt_inf'_iff hfin_ne).mpr fun i _ ↦ hR₀ i
  have hR_min_le : ∀ i : Fin m, R_min ≤ R₀ i := fun i ↦ Finset.inf'_le R₀ (Finset.mem_univ i)
  obtain ⟨t, τ, α_def, ht_top, hτ_t₀, hstep⟩ := hrec
  have hev_τ : ∀ᶠ k in atTop, τ k ∈ U_all := hτ_t₀.eventually (hU_all_open.mem_nhds ht₀_all)
  have hev_len : ∀ᶠ k in atTop, Real.exp (-t k) * (b - a) < R_min / 2 := by
    have hzero : Tendsto (fun k ↦ Real.exp (-t k) * (b - a)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_top)).mul_const
        (b - a)
    exact hzero.eventually (isOpen_Iio.mem_nhds (half_pos hR_min_pos))
  obtain ⟨k, hk_τ, hk_len⟩ := (hev_τ.and hev_len).exists
  obtain ⟨hdef_k, ⟨f, hfp, hfω⟩⟩ := hstep k
  let βk := β (τ k)
  let y : S₀ := f x
  let a' : ℝ := Real.exp (-t k) * a
  let b' : ℝ := Real.exp (-t k) * b
  have ha'_lt0 : a' < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) ha_lt0
  have hb'_pos : 0 < b' := mul_pos (Real.exp_pos _) hb_pos
  have hlen' : b' - a' < R_min / 2 := by
    have : b' - a' = Real.exp (-t k) * (b - a) := by dsimp only [a', b']; ring
    rwa [this]
  have hdom_y : ∀ u : ℝ, (u, y) ∈ verticalFlowDomain βk ↔ u ∈ Set.Ioo a' b' := fun u ↦ by
    rw [(verticalFlow_diffeo_equivariant f hfp hfω u x).1,
      (verticalFlow_linearDeform_diag hdef_k u x).1]
    change Real.exp (t k) * u ∈ I ↔ u ∈ Set.Ioo a' b'
    rw [hI_eq]
    have hexp_a : Real.exp (t k) * a' = a := by
      dsimp only [a']; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hexp_b : Real.exp (t k) * b' = b := by
      dsimp only [b']; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_mul_lt_mul_left (hexp_a.symm ▸ h1) (Real.exp_pos (t k)).le,
        lt_of_mul_lt_mul_left (hexp_b.symm ▸ h2) (Real.exp_pos (t k)).le⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hexp_a ▸ mul_lt_mul_of_pos_left h1 (Real.exp_pos (t k)),
        hexp_b ▸ mul_lt_mul_of_pos_left h2 (Real.exp_pos (t k))⟩
  have hb'_out : (b', y) ∉ verticalFlowDomain βk := by
    rw [hdom_y]; exact fun h ↦ lt_irrefl b' h.2
  have ha'_out : (a', y) ∉ verticalFlowDomain βk := by
    rw [hdom_y]; exact fun h ↦ lt_irrefl a' h.1
  have hdom_b' : ∀ᶠ u in 𝓝[<] b', (u, y) ∈ verticalFlowDomain βk := by
    filter_upwards [Ioo_mem_nhdsLT (ha'_lt0.trans hb'_pos)] with u hu
    exact (hdom_y u).mpr hu
  obtain ⟨pstar, ⟨_, ⟨i, rfl⟩⟩, hi_cl⟩ := exists_clusterPt_in_closed_verticalFlow βk
    nhdsWithin_le_nhds hb'_out hdom_b' isClosed_univ (Eventually.of_forall fun _ ↦ trivial)
  let c := chartAt ℂ (p₀ i)
  set z₀ : ℂ := c (p₀ i)
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ (p₀ i)
  have hsrc_i : p₀ i ∈ c.source := mem_chart_source ℂ (p₀ i)
  let P : S₀ → ℂ := fun w ↦ radialPrimitive βk c z₀ (c w)
  let B : Set S₀ := c.source ∩ c ⁻¹' Metric.ball z₀ (r₀ i)
  let K : Set S₀ := c.symm '' Metric.closedBall z₀ (r₀ i)
  have hB_open : IsOpen B := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hcl_sub : Metric.closedBall z₀ (r₀ i) ⊆ Metric.ball z₀ (r_max i) :=
    Metric.closedBall_subset_ball (hr₀_lt i)
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall z₀ (r₀ i)).image_of_continuousOn
      (c.continuousOn_symm.mono (hcl_sub.trans (hball_max i)))).isClosed
  have hB_sub_K : B ⊆ K := fun w hw ↦
    ⟨c w, Metric.ball_subset_closedBall hw.2, c.left_inv hw.1⟩
  have hK_char : ∀ w ∈ K, w ∈ c.source ∧ c w ∈ Metric.closedBall z₀ (r₀ i) := by
    rintro w ⟨z, hz, rfl⟩
    have hzt : z ∈ c.target := hball_max i (hcl_sub hz)
    exact ⟨c.map_target hzt, by rwa [c.right_inv hzt]⟩
  have hK_range : ∀ w ∈ K, w ∈ Set.range p₀ → w = p₀ i := by
    intro w hwK ⟨j, hj⟩
    by_contra hne
    have hji : j ≠ i := fun h ↦ hne (hj ▸ congrArg p₀ h)
    obtain ⟨hws, hwc⟩ := hK_char w hwK
    exact hisol i j hji ⟨hj ▸ hws, hj ▸ hcl_sub hwc⟩
  have hP_cont : ContinuousAt P (p₀ i) :=
    ((hasFDerivAt_radialPrimitive βk hc (hball_max i)
      (Metric.mem_ball_self ((hr₀ i).trans (hr₀_lt i)))).continuousAt).comp
      (c.continuousAt hsrc_i)
  have hP_i : P (p₀ i) = 0 := radialPrimitive_self βk c z₀
  let δ₀ : ℝ := min (R_min / 2) (b' / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hR_min_pos) (by positivity)
  have hW₀_nhds : B ∩ {w : S₀ | ‖P w‖ < δ₀} ∈ 𝓝 (p₀ i) := by
    refine Filter.inter_mem (hB_open.mem_nhds ⟨hsrc_i, Metric.mem_ball_self (hr₀ i)⟩) ?_
    exact (continuous_norm.continuousAt.comp hP_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by change ‖P (p₀ i)‖ < δ₀; rw [hP_i, norm_zero]; exact hδ₀_pos))
  have hfreq_b' : ∃ᶠ u in 𝓝[<] b', verticalFlow βk u y ∈ B ∩ {w : S₀ | ‖P w‖ < δ₀} := by
    intro hnot
    have hemp : (∅ : Set S₀) ∈ 𝓝 (p₀ i) ⊓ Filter.map (fun u ↦ verticalFlow βk u y) (𝓝[<] b') := by
      rw [← Set.inter_compl_self (B ∩ {w : S₀ | ‖P w‖ < δ₀})]
      exact Filter.inter_mem_inf hW₀_nhds hnot
    exact hi_cl.neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  obtain ⟨u₀, ⟨hu₀B, hu₀_norm⟩, hu₀_Ioo⟩ :=
    (hfreq_b'.and_eventually (Ioo_mem_nhdsLT (half_lt_self hb'_pos))).exists
  have hstay_left : ∀ u ∈ Set.Ioo a' u₀, verticalFlow βk u y ∈ B := by
    by_contra hnot
    push Not at hnot
    let E : Set ℝ := {u ∈ Set.Ioo a' u₀ | verticalFlow βk u y ∉ B}
    have hE_ne : E.Nonempty := by obtain ⟨u, huI, huB⟩ := hnot; exact ⟨u, huI, huB⟩
    have hE_bdd : BddAbove E := ⟨u₀, fun u hu ↦ hu.1.2.le⟩
    let u₁ : ℝ := sSup E
    have hu₁_gt : a' < u₁ := by
      obtain ⟨e, he⟩ := hE_ne
      exact he.1.1.trans_le (le_csSup hE_bdd he)
    have hcont_u₀ : ContinuousAt (fun u : ℝ ↦ verticalFlow βk u y) u₀ :=
      ContinuousAt.comp (g := fun p : ℝ × S₀ ↦ verticalFlow βk p.1 p.2)
        (f := fun u : ℝ ↦ (u, y))
        ((continuousOn_verticalFlow βk).continuousAt
          ((isOpen_verticalFlowDomain βk).mem_nhds
            ((hdom_y u₀).mpr ⟨ha'_lt0.trans ((half_pos hb'_pos).trans hu₀_Ioo.1), hu₀_Ioo.2⟩)))
        ((continuous_id : Continuous fun u : ℝ ↦ u).continuousAt.prodMk continuousAt_const)
    have hu₁_lt : u₁ < u₀ := by
      obtain ⟨η, hη, hballη⟩ := Metric.mem_nhds_iff.mp
        (hcont_u₀.preimage_mem_nhds (hB_open.mem_nhds hu₀B))
      have hle : u₁ ≤ u₀ - η := csSup_le hE_ne fun u hu ↦ by
        by_contra hgt
        push Not at hgt
        have hmemη : u ∈ Metric.ball u₀ η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu.1.2)]; linarith
        exact hu.2 (hballη hmemη)
      linarith
    have hu₁_dom : (u₁, y) ∈ verticalFlowDomain βk :=
      (hdom_y u₁).mpr ⟨hu₁_gt, hu₁_lt.trans hu₀_Ioo.2⟩
    have hcont_u₁ : ContinuousAt (fun u : ℝ ↦ verticalFlow βk u y) u₁ :=
      ContinuousAt.comp (g := fun p : ℝ × S₀ ↦ verticalFlow βk p.1 p.2)
        (f := fun u : ℝ ↦ (u, y))
        ((continuousOn_verticalFlow βk).continuousAt
          ((isOpen_verticalFlowDomain βk).mem_nhds hu₁_dom))
        ((continuous_id : Continuous fun u : ℝ ↦ u).continuousAt.prodMk continuousAt_const)
    have hIoc_B : ∀ u ∈ Set.Ioc u₁ u₀, verticalFlow βk u y ∈ B := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hu₀B
      · by_contra hnotB
        exact hu.1.not_ge (le_csSup hE_bdd ⟨⟨hu₁_gt.trans hu.1, hlt⟩, hnotB⟩)
    have hu₁K : verticalFlow βk u₁ y ∈ K := by
      have htend : Tendsto (fun u : ℝ ↦ verticalFlow βk u y) (𝓝[>] u₁)
          (𝓝 (verticalFlow βk u₁ y)) :=
        hcont_u₁.tendsto.mono_left nhdsWithin_le_nhds
      refine hK_closed.mem_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hu₁_lt] with u hu
      exact hB_sub_K (hIoc_B u ⟨hu.1, hu.2.le⟩)
    have hu₁_notB : verticalFlow βk u₁ y ∉ B := by
      intro hB1
      obtain ⟨η, hη, hballη⟩ := Metric.mem_nhds_iff.mp
        (hcont_u₁.preimage_mem_nhds (hB_open.mem_nhds hB1))
      have hle : u₁ ≤ u₁ - η := csSup_le hE_ne fun u hu ↦ by
        by_contra hgt
        push Not at hgt
        by_cases hgt1 : u₁ < u
        · exact hu.2 (hIoc_B u ⟨hgt1, hu.1.2.le⟩)
        · push Not at hgt1
          have hmemη : u ∈ Metric.ball u₁ η := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hgt1)]; linarith
          exact hu.2 (hballη hmemη)
      linarith
    obtain ⟨hsrc1, hcl1⟩ := hK_char _ hu₁K
    have hsph1 : c (verticalFlow βk u₁ y) ∈ Metric.sphere z₀ (r₀ i) := by
      rw [Metric.mem_sphere]
      refine le_antisymm (by simpa [Metric.mem_closedBall] using hcl1) ?_
      by_contra hlt; push Not at hlt; exact hu₁_notB ⟨hsrc1, hlt⟩
    have hR_le : R_min ≤ ‖P (verticalFlow βk u₁ y)‖ :=
      (hR_min_le i).trans (hsph i (τ k) (Set.mem_iInter.mp hk_τ i) _ hsph1)
    have hsub := radialPrimitive_verticalFlow_sub βk hc (hball_max i) (x := y) (a := u₁) (b := u₀)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hu₁_lt.le] at hu
        exact (hdom_y u).mpr ⟨hu₁_gt.trans_le hu.1, hu.2.trans_lt hu₀_Ioo.2⟩)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hu₁_lt.le] at hu
        rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · exact ⟨hsrc1, hcl_sub hcl1⟩
        · have hB := hIoc_B u ⟨hlt, hu.2⟩
          exact ⟨hB.1, Metric.ball_subset_ball (hr₀_lt i).le hB.2⟩)
    have hnorm1 : ‖P (verticalFlow βk u₁ y)‖ ≤ ‖P (verticalFlow βk u₀ y)‖ + (u₀ - u₁) := by
      have heq : P (verticalFlow βk u₁ y) =
          P (verticalFlow βk u₀ y) - ((u₀ - u₁ : ℝ) : ℂ) * Complex.I := by
        linear_combination -hsub
      rw [heq]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hu₁_lt)]
    have hu₀_norm_R : ‖P (verticalFlow βk u₀ y)‖ < R_min / 2 :=
      hu₀_norm.trans_le (min_le_left _ _)
    have hdiff_lt : u₀ - u₁ < b' - a' := by linarith [hu₀_Ioo.2]
    linarith
  have hdom_a' : ∀ᶠ u in 𝓝[>] a', (u, y) ∈ verticalFlowDomain βk := by
    filter_upwards [Ioo_mem_nhdsGT (ha'_lt0.trans ((half_pos hb'_pos).trans hu₀_Ioo.1))] with u hu
    exact (hdom_y u).mpr ⟨hu.1, hu.2.trans hu₀_Ioo.2⟩
  have hK_a' : ∀ᶠ u in 𝓝[>] a', verticalFlow βk u y ∈ K := by
    filter_upwards [Ioo_mem_nhdsGT (ha'_lt0.trans ((half_pos hb'_pos).trans hu₀_Ioo.1))] with u hu
    exact hB_sub_K (hstay_left u hu)
  obtain ⟨qstar, ⟨hqK, hqRange⟩, hq_cl⟩ := exists_clusterPt_in_closed_verticalFlow βk
    nhdsWithin_le_nhds ha'_out hdom_a' hK_closed hK_a'
  have hq_eq : qstar = p₀ i := hK_range qstar hqK hqRange
  subst hq_eq
  have hW₁_nhds : {w : S₀ | ‖P w‖ < b' / 4} ∈ 𝓝 (p₀ i) :=
    (continuous_norm.continuousAt.comp hP_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by change ‖P (p₀ i)‖ < b' / 4; rw [hP_i, norm_zero]; positivity))
  have hfreq_a' : ∃ᶠ u in 𝓝[>] a', ‖P (verticalFlow βk u y)‖ < b' / 4 := by
    intro hnot
    have hemp : (∅ : Set S₀) ∈ 𝓝 (p₀ i) ⊓ Filter.map (fun u ↦ verticalFlow βk u y) (𝓝[>] a') := by
      rw [← Set.inter_compl_self {w : S₀ | ‖P w‖ < b' / 4}]
      exact Filter.inter_mem_inf hW₁_nhds hnot
    exact hq_cl.neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  obtain ⟨v₀, hv₀_norm, hv₀_Ioo⟩ :=
    (hfreq_a'.and_eventually (Ioo_mem_nhdsGT ha'_lt0)).exists
  have hv₀_lt_u₀ : v₀ < u₀ := hv₀_Ioo.2.trans ((half_pos hb'_pos).trans hu₀_Ioo.1)
  have hsub_fin := radialPrimitive_verticalFlow_sub βk hc (hball_max i) (x := y) (a := v₀) (b := u₀)
    (fun u hu ↦ by
      rw [Set.uIcc_of_le hv₀_lt_u₀.le] at hu
      exact (hdom_y u).mpr ⟨hv₀_Ioo.1.trans_le hu.1, hu.2.trans_lt hu₀_Ioo.2⟩)
    (fun u hu ↦ by
      rw [Set.uIcc_of_le hv₀_lt_u₀.le] at hu
      have hB : verticalFlow βk u y ∈ B := by
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · exact hu₀B
        · exact hstay_left u ⟨hv₀_Ioo.1.trans_le hu.1, hlt⟩
      exact ⟨hB.1, Metric.ball_subset_ball (hr₀_lt i).le hB.2⟩)
  have hnorm_fin : u₀ - v₀ = ‖P (verticalFlow βk u₀ y) - P (verticalFlow βk v₀ y)‖ := by
    rw [hsub_fin, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hv₀_lt_u₀)]
  have hu₀_norm_b : ‖P (verticalFlow βk u₀ y)‖ < b' / 4 := hu₀_norm.trans_le (min_le_right _ _)
  have htri : u₀ - v₀ ≤ ‖P (verticalFlow βk u₀ y)‖ + ‖P (verticalFlow βk v₀ y)‖ :=
    hnorm_fin.le.trans (norm_sub_le _ _)
  linarith [hv₀_Ioo.2, hu₀_Ioo.1]

end Dynamics
