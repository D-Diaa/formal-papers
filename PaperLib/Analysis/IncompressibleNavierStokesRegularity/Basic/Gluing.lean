module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Regular-Point Gluing and Slab Smoothness

Under standard Lean axioms, regular-point gluing and slab smoothness upgrades for
three-dimensional incompressible
Navier–Stokes weak solutions:
1. Unconditional slice-regularity upgrade from weak-$L^2_{\mathrm{loc}}$ time-continuity
   (`ae_eq_slice_of_ae_eq_parabolicCyl_of_weakL2ContinuousOn`).
2. Joint space-time smoothness implies a global spatial-$C^\infty$ slab representative
   (`IsSmoothOnSlab.hasSpatialSmoothRepOnSlab`).
3. Global spatial slab gluing from pointwise regularity on $\mathbb{R}^3 \times (0, T]$
   (`hasSpatialSmoothRepOnSlab_of_forall_isRegularPointAt`).
4. Literal slice-by-slice smoothness for continuous solutions with all points regular
   (`contDiff_slice_of_continuousOn_of_forall_isRegularPointAt`).

## Main declarations
* `IncompressibleNavierStokes.ae_eq_slice_of_ae_eq_parabolicCyl_of_weakL2ContinuousOn`
* `IncompressibleNavierStokes.IsSmoothOnSlab.hasSpatialSmoothRepOnSlab`
* `IncompressibleNavierStokes.hasSpatialSmoothRepOnSlab_of_forall_isRegularPointAt`
* `IncompressibleNavierStokes.contDiff_slice_of_continuousOn_of_forall_isRegularPointAt`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Pointwise RealInnerProductSpace Topology

private lemma le_of_continuousOn_Icc_of_ae_Ioo {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) : f t ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp
    (hf.continuousWithinAt ht (Ioi_mem_nhds hlt))
  rcases Metric.nhds_basis_ball.mem_iff.mp (hU_open.mem_nhds htU) with ⟨r, hr, hrU⟩
  let l := max a (t - r / 2); let u := min b (t + r / 2)
  have hlu : l < u := max_lt_iff.mpr
    ⟨lt_min hab (by linarith [ht.1]), lt_min (by linarith [ht.2]) (by linarith)⟩
  have hsub : Ioo l u ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hvol : 0 < volume (Ioo l u) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  have : NeBot (ae (volume.restrict (Ioo l u))) :=
    ae_neBot.mpr fun h0 ↦ hvol.ne' (by simpa using congr_arg (fun μ : Measure ℝ ↦ μ univ) h0)
  obtain ⟨s, hs_mem, hs_le⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae_restrict_of_subset hsub hae)).exists
  have hs_ball : s ∈ ball t r := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right a (t - r / 2)).trans_lt hs_mem.1],
      by linarith [hs_mem.2.trans_le (min_le_right b (t + r / 2))]⟩
  have hgt : C < f s := hU_sub ⟨hrU hs_ball, ⟨(hsub hs_mem).1.le, (hsub hs_mem).2.le⟩⟩
  linarith

private lemma eqOn_Ioc_of_continuousOn_of_ae_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc a b)) (hg : ContinuousOn g (Ioc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a b), f t = g t) : EqOn f g (Ioc a b) := fun t₀ ht₀ ↦ by
  let a' := (a + t₀) / 2
  have ha'_gt : a < a' := by dsimp [a']; linarith [ht₀.1]
  have ha'_lt : a' < t₀ := by dsimp [a']; linarith [ht₀.1]
  have hsub_Icc : Icc a' t₀ ⊆ Ioc a b := fun s hs ↦ ⟨ha'_gt.trans_le hs.1, hs.2.trans ht₀.2⟩
  have hsub_Ioo : Ioo a' t₀ ⊆ Ioo a b := Ioo_subset_Ioo ha'_gt.le ht₀.2
  have hle := le_of_continuousOn_Icc_of_ae_Ioo (C := 0) ha'_lt
    ((continuous_abs.comp_continuousOn (hf.sub hg)).mono hsub_Icc)
    ((ae_restrict_of_ae_restrict_of_subset hsub_Ioo hae).mono fun s hs ↦ by simp [hs])
    ⟨ha'_lt.le, le_rfl⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma integrableOn_mul_of_locallyIntegrableOn {Ω : Set Vec3} {φ f : Vec3 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hφ : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ φ x * f x) Ω volume := by
  obtain ⟨Cφ, hCφ⟩ := hφ_cs.exists_bound_of_continuous hφ.continuous
  have hfK := hf.integrableOn_compact_subset hφ_sub hφ_cs
  have hK : IntegrableOn (fun x ↦ φ x * f x) (tsupport φ) volume :=
    (hfK.norm.const_mul (max Cφ 0)).mono'
      (hφ.continuous.aestronglyMeasurable.restrict.mul hfK.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hCφ x).trans (le_max_left _ _)) (abs_nonneg _))
  have hind : ((tsupport φ).indicator fun x ↦ φ x * f x) = fun x ↦ φ x * f x := funext fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hi : Integrable (fun x ↦ φ x * f x) volume := by
    rw [← hind]; exact (integrable_indicator_iff hφ_cs.isClosed.measurableSet).mpr hK
  exact hi.integrableOn

/-- Unconditional slice-regularity upgrade from weak-$L^2_{\mathrm{loc}}$ time-continuity: if
$u$ and $U$ agree almost everywhere on the open backward parabolic cylinder $Q(z_0, \delta)$,
$U$ is continuous on $\widehat{Q}(z_0, \delta)$, and $u$ is locally integrable and weakly
$L^2_{\mathrm{loc}}$-continuous in time on $(t_0 - \delta^2, t_0]$, then
$u(\cdot, t) =^{\mathrm{a.e.}} U(\cdot, t)$ on $B(x_0, \delta)$ at every time
$t \in (t_0 - \delta^2, t_0]$ (including the terminal slice $t = t_0$). -/
theorem ae_eq_slice_of_ae_eq_parabolicCyl_of_weakL2ContinuousOn
    {u U : Spacetime3 → Vec3} {z₀ : Spacetime3} {δ : ℝ}
    (hU_cont : ContinuousOn U (closedTopParabolicCyl z₀ δ))
    (hu_loc : ∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2,
      LocallyIntegrableOn (fun x ↦ u (x, t)) (euclidBall z₀.1 δ) volume)
    (hu_wcont : ∀ ψ : Vec3 → Vec3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ euclidBall z₀.1 δ →
      ContinuousOn (fun t ↦ ∫ x in euclidBall z₀.1 δ, ⟪u (x, t), ψ x⟫)
        (Ioc (z₀.2 - δ ^ 2) z₀.2))
    (hae_open : u =ᵐ[volume.restrict (parabolicCyl z₀ δ)] U) :
    ∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2,
      (fun x ↦ u (x, t)) =ᵐ[volume.restrict (euclidBall z₀.1 δ)] (fun x ↦ U (x, t)) := by
  let B := euclidBall z₀.1 δ
  let I_open := Ioo (z₀.2 - δ ^ 2) z₀.2
  let I_closed := Ioc (z₀.2 - δ ^ 2) z₀.2
  have hB_open : IsOpen B := isOpen_euclidBall z₀.1 δ
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by dsimp only [B]; rw [Measure.restrict_apply_univ, euclidBall_def]; exact measure_ball_lt_top⟩
  have hprod_eq : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ δ) =
      (volume.restrict B).prod (volume.restrict I_open) := by
    dsimp only [B, I_open]
    rw [parabolicCyl_def, euclidBall_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hae_slices : ∀ᵐ t ∂volume.restrict I_open,
      (fun x ↦ u (x, t)) =ᵐ[volume.restrict B] (fun x ↦ U (x, t)) := by
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hae_open
    rw [hprod_eq, ← Measure.prod_swap, Measure.map_apply measurable_swap hN_meas] at hN_null
    refine Measure.ae_ae_of_ae_prod <|
      (ae_iff.mpr (by convert hN_null using 2; ext p; simp) :
        ∀ᵐ p : ℝ × Vec3 ∂(volume.restrict I_open).prod (volume.restrict B), Prod.swap p ∉ N).mono
      fun p hp ↦ Classical.not_not.mp fun hne ↦ hp (hN_sub hne)
  intro t ht
  have hU_loc_t : LocallyIntegrableOn (fun x ↦ U (x, t)) B volume :=
    (hU_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      (closedTopParabolicCyl_def z₀ δ).symm ▸ ⟨euclidBall_def z₀.1 δ ▸ hx, ht⟩)
      |>.locallyIntegrableOn hB_open.measurableSet
  have hcoord : ∀ i : Fin 3,
      (fun x ↦ u (x, t) i) =ᵐ[volume.restrict B] (fun x ↦ U (x, t) i) := fun i ↦ by
    have hloc_i : ∀ {V : Vec3 → Vec3}, LocallyIntegrableOn V B volume →
        LocallyIntegrableOn (fun x ↦ V x i) B volume := fun hV ↦
      (locallyIntegrableOn_iff hB_open.isLocallyClosed).mpr fun K hKB hKc ↦
        (proj i : Vec3 →L[ℝ] ℝ).integrable_comp (hV.integrableOn_compact_subset hKB hKc)
    have hu_i_loc := hloc_i (hu_loc t ht)
    have hU_i_loc := hloc_i hU_loc_t
    have hae0 := hB_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu_i_loc.sub hU_i_loc)
      fun φ hφ hφ_cs hφ_sub ↦ ?_
    · exact (ae_restrict_iff' hB_open.measurableSet).mpr
        (hae0.mono fun x hx hxB ↦ sub_eq_zero.mp (hx hxB))
    · let ψ : Vec3 → Vec3 := fun x ↦ φ x • single i (1 : ℝ)
      have hψ_cd : ContDiff ℝ ∞ ψ := hφ.smul contDiff_const
      have hψ_zero : ∀ x ∉ tsupport φ, ψ x = 0 := fun x hx ↦ by
        simp [ψ, image_eq_zero_of_notMem_tsupport hx]
      have hψ_sub : tsupport ψ ⊆ B :=
        (closure_minimal (Function.support_subset_iff'.mpr hψ_zero) (isClosed_tsupport φ)).trans
          hφ_sub
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact hφ_cs
          (Function.support_subset_iff'.mpr hψ_zero)
      have hfU_cont : ContinuousOn (fun s ↦ ∫ x in B, ⟪U (x, s), ψ x⟫) I_closed := by
        intro s₀ hs₀
        let s_low := (z₀.2 - δ ^ 2 + s₀) / 2
        have hs_low_gt : z₀.2 - δ ^ 2 < s_low := by dsimp [s_low]; linarith [hs₀.1]
        have hs_low_lt : s_low < s₀ := by dsimp [s_low]; linarith [hs₀.1]
        let J := Icc s_low z₀.2
        have hJ_sub : J ⊆ I_closed := fun s hs ↦ ⟨hs_low_gt.trans_le hs.1, hs.2⟩
        have hKJ_sub : tsupport φ ×ˢ J ⊆ closedTopParabolicCyl z₀ δ := by
          rw [closedTopParabolicCyl_def, ← euclidBall_def]; exact prod_mono hφ_sub hJ_sub
        obtain ⟨C_U, hC_U⟩ := (hφ_cs.prod isCompact_Icc).exists_bound_of_continuousOn
          (hU_cont.mono hKJ_sub)
        obtain ⟨C_ψ, hC_ψ⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
        let M : ℝ := max (|C_U| * |C_ψ|) 0
        have hcont_J : ContinuousOn (fun s ↦ ∫ x in B, ⟪U (x, s), ψ x⟫) J := by
          refine continuousOn_of_dominated (bound := fun _ ↦ M)
            (fun s hs ↦ ((hU_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
              mem_closedTopParabolicCyl_iff.mpr
                ⟨mem_euclidBall_iff.mp hx, hJ_sub hs⟩).inner hψ_cd.continuous.continuousOn
              |>.aestronglyMeasurable hB_open.measurableSet))
            (fun s hs ↦ (ae_restrict_mem hB_open.measurableSet).mono fun x _ ↦ ?_)
            (integrable_const M)
            ((ae_restrict_mem hB_open.measurableSet).mono fun x hxB ↦
              (hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
                mem_closedTopParabolicCyl_iff.mpr
                  ⟨mem_euclidBall_iff.mp hxB, hJ_sub hs⟩).inner continuousOn_const)
          by_cases hxφ : x ∈ tsupport φ
          · rw [Real.norm_eq_abs]
            exact ((abs_real_inner_le_norm _ _).trans <| mul_le_mul
              ((hC_U (x, s) ⟨hxφ, hs⟩).trans (le_abs_self _))
              ((hC_ψ x).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)).trans
              (le_max_left _ _)
          · simp only [hψ_zero x hxφ, inner_zero_right, norm_zero]; exact le_max_right _ _
        exact (hcont_J s₀ ⟨hs_low_lt.le, hs₀.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi s_low, isOpen_Ioi, hs_low_lt,
            fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.2⟩⟩)
      have h_eq_t := eqOn_Ioc_of_continuousOn_of_ae_Ioo (hu_wcont ψ hψ_cd hψ_cs hψ_sub) hfU_cont
        (hae_slices.mono fun s hs ↦ integral_congr_ae (hs.mono fun x hx ↦
          congr_arg (fun v ↦ ⟪v, ψ x⟫) hx)) ht
      have hinner : ∀ (V : Vec3 → Vec3) (x : Vec3), ⟪V x, ψ x⟫ = φ x * V x i := fun V x ↦ by
        simp [ψ, inner_smul_right, PiLp.inner_apply]
      dsimp only at h_eq_t
      rw [setIntegral_congr_fun hB_open.measurableSet fun x _ ↦ hinner (fun y ↦ u (y, t)) x,
        setIntegral_congr_fun hB_open.measurableSet fun x _ ↦ hinner (fun y ↦ U (y, t)) x]
        at h_eq_t
      change ∫ x, φ x • (u (x, t) i - U (x, t) i) = 0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), zero_smul],
        show (fun x ↦ φ x • (u (x, t) i - U (x, t) i)) =
          fun x ↦ φ x * u (x, t) i - φ x * U (x, t) i from funext fun _ ↦ mul_sub _ _ _,
        integral_sub (integrableOn_mul_of_locallyIntegrableOn hu_i_loc hφ hφ_cs hφ_sub)
          (integrableOn_mul_of_locallyIntegrableOn hU_i_loc hφ hφ_cs hφ_sub)]
      exact sub_eq_zero.mpr h_eq_t
  exact (ae_all_iff.mpr hcoord).mono fun x hx ↦ by ext i; exact hx i

/-- Joint space-time slab smoothness `IsSmoothOnSlab u T` implies the backward-cylinder spatial
representative property `HasSpatialSmoothRepOnSlab u T`. -/
theorem IsSmoothOnSlab.hasSpatialSmoothRepOnSlab {u : Spacetime3 → Vec3} {T : ℝ}
    (h : IsSmoothOnSlab u T) : HasSpatialSmoothRepOnSlab u T := by
  obtain ⟨hT, U, hU, hae_slab, hae_slice⟩ := isSmoothOnSlab_iff.mp h
  have hs : UniqueDiffOn ℝ (closedTopSlab T) := by
    rw [closedTopSlab_def]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ioc 0 T)
  let L : Vec3 →L[ℝ] Spacetime3 := ContinuousLinearMap.inl ℝ Vec3 ℝ
  have hiter : ∀ z ∈ closedTopSlab T, ∀ k : ℕ,
      iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1 =
        (iteratedFDerivWithin ℝ k U (closedTopSlab T) z).compContinuousLinearMap fun _ ↦ L := by
    intro z hz k
    let S_sh : Set Spacetime3 := univ ×ˢ Ioc (-z.2) (T - z.2)
    have hvadd : ((0 : Vec3), z.2) +ᵥ S_sh = closedTopSlab T := by
      ext w; simp only [S_sh, closedTopSlab_def, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        Prod.neg_mk, neg_zero, Prod.snd_add, mem_prod, mem_univ, true_and, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hpre : L ⁻¹' S_sh = univ := by ext x; simp [L, S_sh, mem_closedTopSlab_iff.mp hz]
    have hU_sh : ContDiffOn ℝ ∞ (fun w ↦ U (w + (0, z.2))) S_sh :=
      hU.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw ↦
        hvadd ▸ ⟨w, hw, by simp [vadd_eq_add, add_comm]⟩
    have h1 := L.iteratedFDerivWithin_comp_right hU_sh
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Ioc (-z.2) (T - z.2)))
      (by rw [hpre]; exact uniqueDiffOn_univ)
      (x := z.1) (by simp [L, S_sh, mem_closedTopSlab_iff.mp hz]) (i := k)
      (WithTop.coe_le_coe.mpr le_top)
    rw [hpre, iteratedFDerivWithin_univ] at h1
    rw [show (fun x ↦ U (x, z.2)) = (fun w ↦ U (w + (0, z.2))) ∘ L by ext x; simp [L], h1,
      iteratedFDerivWithin_comp_add_right, hvadd, show L z.1 + (0, z.2) = z by ext <;> simp [L]]
  refine hasSpatialSmoothRepOnSlab_iff.mpr ⟨hT, U, fun t ht ↦ ?_, fun z₀ hz₀ ↦ ?_, hae_slab,
    hae_slice⟩
  · rw [← contDiffOn_univ]
    exact hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ _ ↦ mem_closedTopSlab_iff.mpr ht
  · have hz_pos : 0 < z₀.2 := (mem_closedTopSlab_iff.mp hz₀).1
    let δ : ℝ := √(z₀.2 / 2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hz_pos)
    let K : Set Spacetime3 := closedBall z₀.1 δ ×ˢ Icc (z₀.2 - δ ^ 2) z₀.2
    have hδ_sq : δ ^ 2 = z₀.2 / 2 := Real.sq_sqrt (half_pos hz_pos).le
    have hK_sub : K ⊆ closedTopSlab T := fun z hz ↦
      mem_closedTopSlab_iff.mpr
        ⟨by linarith [hz.2.1], hz.2.2.trans (mem_closedTopSlab_iff.mp hz₀).2⟩
    have hcyl_K : closedTopParabolicCyl z₀ δ ⊆ K := by
      rw [closedTopParabolicCyl_def]
      exact prod_mono ball_subset_closedBall fun _ hs ↦ ⟨hs.1.le, hs.2⟩
    refine ⟨δ, hδ, hU.continuousOn.mono (hcyl_K.trans hK_sub), fun k ↦ ?_⟩
    let Φ := ContinuousMultilinearMap.compContinuousLinearMapL (F := Vec3) (fun _ : Fin k ↦ L)
    have hcont_K : ContinuousOn (fun z ↦ Φ (iteratedFDerivWithin ℝ k U (closedTopSlab T) z)) K :=
      Φ.continuous.comp_continuousOn
        ((hU.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hs).mono hK_sub)
    have hK_cpt : IsCompact K := (isCompact_closedBall z₀.1 δ).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hcont_K
    exact ⟨(hcont_K.mono hcyl_K).congr fun z hz ↦ hiter z (hK_sub (hcyl_K hz)) k, B,
      fun z hz ↦ (hiter z (hK_sub (hcyl_K hz)) k).symm ▸ hB z (hcyl_K hz)⟩

/-- Unconditional global spatial slab gluing: if $T > 0$ and every space-time point
$z_0 \in \mathbb{R}^3 \times (0, T]$ is a regular point of $u$, then $u$ satisfies
`HasSpatialSmoothRepOnSlab u T`. -/
theorem hasSpatialSmoothRepOnSlab_of_forall_isRegularPointAt {u : Spacetime3 → Vec3} {T : ℝ}
    (hT : 0 < T) (hreg : ∀ z₀ ∈ closedTopSlab T, IsRegularPointAt u z₀) :
    HasSpatialSmoothRepOnSlab u T := by
  classical
  let zSubtype := {z : Spacetime3 // z ∈ closedTopSlab T}
  choose δ_raw U_loc hδ_pos hU_cont hU_cd hU_iter hae_cyl hae_slice using
    fun z : zSubtype ↦ isRegularPointAt_iff.mp (hreg z.1 z.2)
  let U : Spacetime3 → Vec3 := fun z ↦
    if hz : z ∈ closedTopSlab T then U_loc ⟨z, hz⟩ z else 0
  have hz_pos : ∀ z₀ : zSubtype, 0 < z₀.1.2 := fun z₀ ↦ (mem_closedTopSlab_iff.mp z₀.2).1
  let δ' : zSubtype → ℝ := fun z₀ ↦ min (δ_raw z₀) (√(z₀.1.2 / 2))
  have hδ'_pos : ∀ z₀ : zSubtype, 0 < δ' z₀ := fun z₀ ↦
    lt_min (hδ_pos z₀) (Real.sqrt_pos.mpr (half_pos (hz_pos z₀)))
  have hsub_slab : ∀ z₀ : zSubtype, closedTopParabolicCyl z₀.1 (δ' z₀) ⊆ closedTopSlab T := by
    intro z₀ z hz
    rw [mem_closedTopParabolicCyl_iff] at hz; rw [mem_closedTopSlab_iff]
    have hsq : (δ' z₀) ^ 2 ≤ z₀.1.2 / 2 :=
      (pow_le_pow_left₀ (hδ'_pos z₀).le (min_le_right _ _) 2).trans_eq
        (Real.sq_sqrt (half_pos (hz_pos z₀)).le)
    exact ⟨by linarith [hz_pos z₀, hz.2.1], hz.2.2.trans (mem_closedTopSlab_iff.mp z₀.2).2⟩
  have hsub_raw : ∀ z₀ : zSubtype,
      closedTopParabolicCyl z₀.1 (δ' z₀) ⊆ closedTopParabolicCyl z₀.1 (δ_raw z₀) := fun z₀ ↦
    closedTopParabolicCyl_mono z₀.1 (hδ'_pos z₀).le (min_le_left _ _)
  have heq_on : ∀ z₀ : zSubtype, EqOn U (U_loc z₀) (closedTopParabolicCyl z₀.1 (δ' z₀)) := by
    intro z₀ z hz
    have hz_slab : z ∈ closedTopSlab T := hsub_slab z₀ hz
    have hz_raw' := mem_closedTopParabolicCyl_iff.mp (hsub_raw z₀ hz)
    dsimp only [U]; simp only [hz_slab, ↓reduceDIte]
    let z_sub : zSubtype := ⟨z, hz_slab⟩
    let W : Set Vec3 := euclidBall z.1 (δ_raw z_sub) ∩ euclidBall z₀.1.1 (δ_raw z₀)
    have hz_t_self : z.2 ∈ Ioc (z.2 - (δ_raw z_sub) ^ 2) z.2 :=
      ⟨by linarith [sq_pos_of_pos (hδ_pos z_sub)], le_rfl⟩
    have hae1 : (fun x ↦ u (x, z.2)) =ᵐ[volume.restrict W] (fun x ↦ U_loc z_sub (x, z.2)) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae_slice z_sub z.2 hz_t_self)
    have hae2 : (fun x ↦ u (x, z.2)) =ᵐ[volume.restrict W] (fun x ↦ U_loc z₀ (x, z.2)) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae_slice z₀ z.2 hz_raw'.2)
    exact Measure.eqOn_open_of_ae_eq (hae1.symm.trans hae2)
      ((isOpen_euclidBall _ _).inter (isOpen_euclidBall _ _))
      ((hU_cd z_sub z.2 hz_t_self).continuousOn.mono inter_subset_left)
      ((hU_cd z₀ z.2 hz_raw'.2).continuousOn.mono inter_subset_right)
      ⟨mem_euclidBall_iff.mpr (by rw [dist_self]; exact hδ_pos z_sub),
        mem_euclidBall_iff.mpr hz_raw'.1⟩
  refine hasSpatialSmoothRepOnSlab_iff.mpr ⟨hT, U, ?_, ?_, ?_, ?_⟩
  · intro t ht; rw [contDiff_iff_contDiffAt]; intro x₀
    let z₀ : zSubtype := ⟨(x₀, t), mem_closedTopSlab_iff.mpr ht⟩
    have hball_mem : euclidBall x₀ (δ' z₀) ∈ 𝓝 x₀ :=
      euclidBall_def x₀ (δ' z₀) ▸ ball_mem_nhds x₀ (hδ'_pos z₀)
    have hev : (fun x ↦ U (x, t)) =ᶠ[𝓝 x₀] (fun x ↦ U_loc z₀ (x, t)) := by
      filter_upwards [hball_mem] with x hx
      exact heq_on z₀ (mem_closedTopParabolicCyl_iff.mpr
        ⟨mem_euclidBall_iff.mp hx, by linarith [sq_pos_of_pos (hδ'_pos z₀)], le_rfl⟩)
    exact ((hU_cd z₀ t ⟨by linarith [sq_pos_of_pos (hδ_pos z₀)], le_rfl⟩).contDiffAt
      (euclidBall_def x₀ (δ_raw z₀) ▸ ball_mem_nhds x₀ (hδ_pos z₀))).congr_of_eventuallyEq hev
  · intro z₀ hz₀; let z_sub : zSubtype := ⟨z₀, hz₀⟩
    refine ⟨δ' z_sub, hδ'_pos z_sub,
      (hU_cont z_sub).mono (hsub_raw z_sub) |>.congr fun z hz ↦ heq_on z_sub hz, fun k ↦ ?_⟩
    have hiter_eq : ∀ z ∈ closedTopParabolicCyl z₀ (δ' z_sub),
        iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1 =
          iteratedFDeriv ℝ k (fun x ↦ U_loc z_sub (x, z.2)) z.1 := fun z hz ↦ by
      have hz' := mem_closedTopParabolicCyl_iff.mp hz
      have hev : (fun x ↦ U (x, z.2)) =ᶠ[𝓝 z.1] (fun x ↦ U_loc z_sub (x, z.2)) := by
        filter_upwards [isOpen_ball.mem_nhds hz'.1] with x hx
        exact heq_on z_sub (mem_closedTopParabolicCyl_iff.mpr ⟨hx, hz'.2⟩)
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
    obtain ⟨hcont_k, B, hB⟩ := hU_iter z_sub k
    exact ⟨(hcont_k.mono (hsub_raw z_sub)).congr fun z hz ↦ hiter_eq z hz, B,
      fun z hz ↦ (hiter_eq z hz).symm ▸ hB z (hsub_raw z_sub hz)⟩
  · let O : Set Spacetime3 := ⋃ z₀ : zSubtype, parabolicCyl z₀.1 (δ' z₀)
    have hO_open : IsOpen O := isOpen_iUnion fun z₀ ↦ isOpen_parabolicCyl z₀.1 (δ' z₀)
    obtain ⟨S, hS_cnt, hS_eq⟩ := isOpen_iUnion_countable
      (fun z₀ : zSubtype ↦ parabolicCyl z₀.1 (δ' z₀)) fun z₀ ↦ isOpen_parabolicCyl z₀.1 (δ' z₀)
    have hae_O : u =ᵐ[volume.restrict O] U := by
      rw [show O = ⋃ z₀ ∈ S, parabolicCyl z₀.1 (δ' z₀) from hS_eq.symm]
      refine (ae_restrict_biUnion_iff _ hS_cnt (fun z ↦ u z = U z)).mpr fun z₀ _ ↦ ?_
      have hsub1 := parabolicCyl_subset_closedTopParabolicCyl z₀.1 (δ' z₀)
      have hae_loc : u =ᵐ[volume.restrict (parabolicCyl z₀.1 (δ' z₀))] U_loc z₀ :=
        ae_restrict_of_ae_restrict_of_subset (hsub1.trans (hsub_raw z₀)) (hae_cyl z₀)
      exact hae_loc.trans ((ae_restrict_mem (measurableSet_parabolicCyl _ _)).mono fun z hz ↦
        (heq_on z₀ (hsub1 hz)).symm)
    let D := (univ ×ˢ Ioo (0 : ℝ) T) \ O
    have hD_meas : MeasurableSet D :=
      (MeasurableSet.univ.prod measurableSet_Ioo).diff hO_open.measurableSet
    have hD_null : volume D = 0 := by
      have hae_compl : ∀ᵐ z : Spacetime3 ∂volume, z ∉ D := by
        rw [Measure.volume_eq_prod]
        refine (Measure.ae_prod_iff_ae_ae hD_meas.compl).mpr (Eventually.of_forall fun x ↦ ?_)
        let E_x : Set ℝ := Prod.mk x ⁻¹' D
        let Iv : ℝ → Set ℝ := fun t ↦
          if ht : (x, t) ∈ closedTopSlab T then Ioo (t - (δ' ⟨(x, t), ht⟩) ^ 2) t else ∅
        have hdisj : E_x.PairwiseDisjoint Iv := by
          intro t₁ ht₁ t₂ ht₂ hne
          wlog hlt : t₁ < t₂ generalizing t₁ t₂
          · exact (this ht₂ ht₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
          have hs₁ : (x, t₁) ∈ closedTopSlab T :=
            mem_closedTopSlab_iff.mpr ⟨ht₁.1.2.1, ht₁.1.2.2.le⟩
          have hs₂ : (x, t₂) ∈ closedTopSlab T :=
            mem_closedTopSlab_iff.mpr ⟨ht₂.1.2.1, ht₂.1.2.2.le⟩
          change Disjoint (Iv t₁) (Iv t₂); simp only [Iv, hs₁, hs₂, ↓reduceDIte]
          exact disjoint_left.mpr fun s hsA hsB ↦ ht₁.2 <| mem_iUnion.mpr ⟨⟨(x, t₂), hs₂⟩,
            mem_parabolicCyl_iff.mpr
              ⟨by rw [dist_self]; exact hδ'_pos _, by linarith [hsA.2, hsB.1], hlt⟩⟩
        have hE_cnt : E_x.Countable := hdisj.countable_of_isOpen
          (fun t ht ↦ by
            have hs : (x, t) ∈ closedTopSlab T := mem_closedTopSlab_iff.mpr ⟨ht.1.2.1, ht.1.2.2.le⟩
            simp only [Iv, hs, ↓reduceDIte]; exact isOpen_Ioo)
          (fun t ht ↦ by
            have hs : (x, t) ∈ closedTopSlab T := mem_closedTopSlab_iff.mpr ⟨ht.1.2.1, ht.1.2.2.le⟩
            simp only [Iv, hs, ↓reduceDIte]
            exact nonempty_Ioo.mpr (by linarith [sq_pos_of_pos (hδ'_pos ⟨(x, t), hs⟩)]))
        rw [ae_iff]; convert hE_cnt.measure_zero volume using 2; ext y; simp [E_x]
      rwa [ae_iff, show {z : Spacetime3 | ¬ z ∉ D} = D from Set.ext fun _ ↦ Classical.not_not]
        at hae_compl
    have hae_D : u =ᵐ[volume.restrict D] U := by
      simp [Filter.EventuallyEq, Measure.restrict_eq_zero.mpr hD_null]
    have hsub_union : univ ×ˢ Ioo (0 : ℝ) T ⊆ O ∪ D := fun z hz ↦ by
      by_cases hzO : z ∈ O
      · exact Or.inl hzO
      · exact Or.inr ⟨hz, hzO⟩
    have hae_union : u =ᵐ[volume.restrict (O ∪ D)] U := by
      rw [Filter.EventuallyEq, ae_restrict_union_eq]
      exact Filter.mem_sup.mpr ⟨hae_O, hae_D⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub_union hae_union
  · intro t ht
    let B_fam : Vec3 → Set Vec3 :=
      fun x₀ ↦ euclidBall x₀ (δ' ⟨(x₀, t), mem_closedTopSlab_iff.mpr ht⟩)
    obtain ⟨S_x, hSx_cnt, hSx_eq⟩ := isOpen_iUnion_countable B_fam (fun _ ↦ isOpen_euclidBall _ _)
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ⋃ x₀ ∈ S_x, {x : Vec3 | x ∈ B_fam x₀ ∧ u (x, t) ≠ U (x, t)})
      (fun x hx ↦ by
        have hx' : x ∈ ⋃ x₀ ∈ S_x, B_fam x₀ :=
          hSx_eq ▸ mem_iUnion.mpr ⟨x, mem_euclidBall_iff.mpr (by rw [dist_self]; exact hδ'_pos _)⟩
        rcases mem_iUnion₂.mp hx' with ⟨x₀, hx₀S, hxB⟩
        exact mem_iUnion₂.mpr ⟨x₀, hx₀S, hxB, hx⟩)
      ((measure_biUnion_null_iff hSx_cnt).mpr fun x₀ _ ↦ ?_)
    let z₀ : zSubtype := ⟨(x₀, t), mem_closedTopSlab_iff.mpr ht⟩
    have hsub_b : B_fam x₀ ⊆ euclidBall x₀ (δ_raw z₀) := by
      dsimp only [B_fam]; rw [euclidBall_def, euclidBall_def]
      exact ball_subset_ball (min_le_left _ _)
    have hae_b : (fun x ↦ u (x, t)) =ᵐ[volume.restrict (B_fam x₀)] (fun x ↦ U (x, t)) :=
      Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset hsub_b
          (hae_slice z₀ t ⟨by linarith [sq_pos_of_pos (hδ_pos z₀)], le_rfl⟩))
        ((ae_restrict_mem (isOpen_euclidBall _ _).measurableSet).mono fun x hx ↦
          (heq_on z₀ (x := (x, t)) (mem_closedTopParabolicCyl_iff.mpr
            ⟨mem_euclidBall_iff.mp hx, by linarith [sq_pos_of_pos (hδ'_pos z₀)], le_rfl⟩)).symm)
    rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_euclidBall _ _).measurableSet, ae_iff]
      at hae_b
    rwa [show {x : Vec3 | x ∈ B_fam x₀ ∧ u (x, t) ≠ U (x, t)} =
      {x : Vec3 | ¬ (x ∈ B_fam x₀ → u (x, t) = U (x, t))} from Set.ext fun _ ↦ by
        simp [Classical.not_imp]]

/-- If $u$ is continuous on $\mathbb{R}^3 \times (0, T]$ and every point of
$\mathbb{R}^3 \times (0, T]$ is a regular point of $u$, then $x \mapsto u(x, t)$ is literally
$C^\infty$ on $\mathbb{R}^3$ at every time $t \in (0, T]$ (including $t = T$). -/
theorem contDiff_slice_of_continuousOn_of_forall_isRegularPointAt {u : Spacetime3 → Vec3} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn u (closedTopSlab T))
    (hreg : ∀ z₀ ∈ closedTopSlab T, IsRegularPointAt u z₀) :
    ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (fun x ↦ u (x, t)) := by
  obtain ⟨_, U, hU_cd, _, _, hae_slice⟩ :=
    hasSpatialSmoothRepOnSlab_iff.mp (hasSpatialSmoothRepOnSlab_of_forall_isRegularPointAt hT hreg)
  intro t ht
  have hu_t : Continuous (fun x ↦ u (x, t)) :=
    hcont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ mem_closedTopSlab_iff.mpr ht
  have heq : (fun x ↦ u (x, t)) = (fun x ↦ U (x, t)) := funext fun x ↦
    Measure.eqOn_open_of_ae_eq (by simpa using hae_slice t ht) isOpen_univ
      hu_t.continuousOn (hU_cd t ht).continuous.continuousOn (mem_univ x)
  rw [heq]; exact hU_cd t ht

end IncompressibleNavierStokes

end
