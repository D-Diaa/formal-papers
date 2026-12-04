/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.RegularConv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leibniz Rule, Frame 2-Jets, and Spatial Parametrix Heat Equation

Provides the analytic infrastructure for differentiating parametrix Volterra convolutions:
a general Leibniz rule for shifted upper-limit integrals, frame-coordinate 2-jet helpers for
`roughMidLaplacian`, and the exact heat equation for spatial composition
`spatialKernelComp (parametrix C N τ) (H s)`.

Main results:
- `TauCeti.hasDerivAt_setIntegral_Ioo_sub_right`: general Leibniz rule for integrals
  `t ↦ ∫ s in Set.Ioo 0 (t - ε), F t s` with shifted upper limit.
- `TauCeti.tendsto_roughMidLaplacian_of_tendsto_kernelInFrame`: convergence of `roughMidLaplacian`
  from 2-jet convergence of `kernelInFrame`.
- `TauCeti.exists_bound_roughMidLaplacian_of_iteratedFDeriv`: 2-jet norm bound for
  `roughMidLaplacian` applied to a kernel family.
- `TauCeti.hasDerivAt_spatialKernelComp_parametrix_add_roughMidLaplacian`: exact heat equation
  `(∂_τ + Δ_x) (parametrix C N τ ∘_M H s) = parametrixRemainder C N τ ∘_M H s`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (IsRegularKernelFamily NormalFramePatch
  aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  continuous_comp_regular_of_kernelInFrame_continuousOn integrable_parametrix_comp_regular
  spatialKernelComp spatialKernelComp_apply)

/-! ### 1. General Leibniz rule for shifted upper-limit integrals -/

section GeneralLeibniz

/-- General Leibniz rule for a Bochner integral with shifted upper limit
`t ↦ ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s`. Assumes a uniform bound on the partial `t`-derivative
`F' t s` over the rectangle `Ioo (t₀ - δ) (t₀ + δ) × Ioo 0 (t₀ - ε + δ)`. -/
theorem hasDerivAt_setIntegral_Ioo_sub_right {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F F' : ℝ → ℝ → W} {t₀ ε δ M : ℝ} (hδ : 0 < δ) (hb₀ : δ < t₀ - ε) (hM : 0 ≤ M)
    (hF_cont_t₀ : ContinuousOn (F t₀) (Set.Ioo (0 : ℝ) (t₀ - ε + δ)))
    (hF_int : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      IntegrableOn (F t) (Set.Ioo (0 : ℝ) (t₀ - ε + δ)))
    (hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F τ s) (F' t s) t)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      ‖F' t s‖ ≤ M) :
    IntegrableOn (F' t₀) (Set.Ioo (0 : ℝ) (t₀ - ε)) ∧
    HasDerivAt (fun t ↦ ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s)
      ((∫ s in Set.Ioo (0 : ℝ) (t₀ - ε), F' t₀ s) + F t₀ (t₀ - ε)) t₀ := by
  let b₀ : ℝ := t₀ - ε
  let bmax : ℝ := b₀ + δ
  let I : Set ℝ := Set.Ioo (t₀ - δ) (t₀ + δ)
  have hb₀_pos : 0 < b₀ := lt_trans hδ hb₀
  have hI_mem : I ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub_b₀ : Set.Ioo (0 : ℝ) b₀ ⊆ Set.Ioo (0 : ℝ) bmax :=
    Set.Ioo_subset_Ioo_right (by linarith)
  -- Measurability of `F' t₀` on `Ioo 0 b₀` from difference quotients
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.Ioo (0 : ℝ) b₀)) := by
    let hn : ℕ → ℝ := fun n ↦ (δ / 2) / ((n : ℝ) + 1)
    have hn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by dsimp only [hn]; positivity
    have hn_lt : ∀ n : ℕ, hn n < δ := fun n ↦ by
      have h1 : (δ / 2) / ((n : ℝ) + 1) ≤ δ / 2 :=
        div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hn_tend : Tendsto hn atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hn_pos⟩
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hn, div_eq_mul_inv] using h0.const_mul (δ / 2)
    have hstep_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun s ↦ (hn n)⁻¹ • (F (t₀ + hn n) s - F t₀ s))
        (volume.restrict (Set.Ioo (0 : ℝ) b₀)) := fun n ↦ by
      have hm1 := ((hF_int (t₀ + hn n) ⟨by linarith [hn_pos n], by linarith [hn_lt n]⟩).mono_set
        hsub_b₀).aestronglyMeasurable
      have hm0 := ((hF_int t₀ ⟨by linarith, by linarith⟩).mono_set hsub_b₀).aestronglyMeasurable
      exact (hm1.sub hm0).const_smul (hn n)⁻¹
    refine aestronglyMeasurable_of_tendsto_ae atTop hstep_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hd := hdiff s (hsub_b₀ hs) t₀ ⟨by linarith, by linarith⟩
    simpa [Function.comp_def, slope_def_module, smul_eq_mul] using
      hd.tendsto_slope_zero_right.comp hn_tend
  -- Part 1: fixed interval `[0, b₀]`
  have h1 : IntegrableOn (F' t₀) (Set.Ioo (0 : ℝ) b₀) ∧
      HasDerivAt (fun t ↦ ∫ s in Set.Ioo (0 : ℝ) b₀, F t s)
        (∫ s in Set.Ioo (0 : ℝ) b₀, F' t₀ s) t₀ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := I) hI_mem
      (by
        filter_upwards [hI_mem] with t ht
        exact ((hF_int t ht).mono_set hsub_b₀).aestronglyMeasurable)
      ((hF_int t₀ ⟨by linarith, by linarith⟩).mono_set hsub_b₀)
      hF'_meas
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs t ht
        exact hbound s (hsub_b₀ hs) t ht)
      (integrableOn_const (by simp [Real.volume_Ioo]))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs t ht
        exact hdiff s (hsub_b₀ hs) t ht)
  -- Part 2: `t ↦ ∫ s in b₀..(t - ε), F t₀ s`
  have h2 : HasDerivAt (fun t ↦ ∫ s in b₀..(t - ε), F t₀ s) (F t₀ b₀) t₀ := by
    have hb₀_mem : b₀ ∈ Set.Ioo (0 : ℝ) bmax := ⟨hb₀_pos, by linarith⟩
    have hcont_at : ContinuousAt (F t₀) b₀ :=
      hF_cont_t₀.continuousAt (isOpen_Ioo.mem_nhds hb₀_mem)
    have hmeas_at : StronglyMeasurableAtFilter (F t₀) (𝓝 b₀) :=
      ⟨Set.Ioo (0 : ℝ) bmax, isOpen_Ioo.mem_nhds hb₀_mem,
        hF_cont_t₀.aestronglyMeasurable measurableSet_Ioo⟩
    have hright : HasDerivAt (fun u ↦ ∫ s in b₀..u, F t₀ s) (F t₀ b₀) b₀ :=
      intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hmeas_at hcont_at
    have hshift : HasDerivAt (fun t : ℝ ↦ t - ε) (1 : ℝ) t₀ :=
      (hasDerivAt_id t₀).sub_const ε
    simpa [Function.comp_def, one_smul] using hright.scomp t₀ hshift
  -- Part 3: `t ↦ ∫ s in b₀..(t - ε), (F t s - F t₀ s)` has derivative `0` at `t₀`
  have h3 : HasDerivAt (fun t ↦ ∫ s in b₀..(t - ε), (F t s - F t₀ s)) 0 t₀ := by
    rw [hasDerivAt_iff_isLittleO]
    have hval0 : (∫ s in b₀..(t₀ - ε), (F t₀ s - F t₀ s)) = 0 := by
      simp [b₀]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hI_mem, Metric.ball_mem_nhds t₀ (div_pos hc (by positivity : 0 < M + 1))]
      with t ht hball
    rw [hval0, sub_zero, smul_zero, sub_zero]
    have hts_sub : Set.uIoc b₀ (t - ε) ⊆ Set.Ioo (0 : ℝ) bmax := fun s hs ↦ by
      rw [Set.uIoc] at hs
      have h1' : min b₀ (t - ε) < s := hs.1
      have h2' : s ≤ max b₀ (t - ε) := hs.2
      have hlo : 0 < min b₀ (t - ε) := lt_min hb₀_pos (by linarith [ht.1, hb₀])
      have hhi : max b₀ (t - ε) < bmax := max_lt (by linarith) (by linarith [ht.2])
      exact ⟨lt_trans hlo h1', lt_of_le_of_lt h2' hhi⟩
    have ht₀_I : t₀ ∈ I := ⟨by linarith, by linarith⟩
    have hpt_bd : ∀ s ∈ Set.uIoc b₀ (t - ε), ‖F t s - F t₀ s‖ ≤ M * |t - t₀| := fun s hs ↦ by
      have hs' := hts_sub hs
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ F τ s) (f' := fun τ ↦ F' τ s) (s := I) (C := M)
        (fun τ hτ ↦ (hdiff s hs' τ hτ).hasDerivWithinAt)
        (fun τ hτ ↦ hbound s hs' τ hτ)
        (convex_Ioo _ _) ht₀_I ht
      simpa [Real.norm_eq_abs] using hmv
    have hnorm_int : ‖∫ s in b₀..(t - ε), (F t s - F t₀ s)‖ ≤
        (M * |t - t₀|) * |(t - ε) - b₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ hpt_bd s hs)
    have hdiff_eq : (t - ε) - b₀ = t - t₀ := by dsimp only [b₀]; ring
    rw [hdiff_eq] at hnorm_int
    have hlt_ball : |t - t₀| < c / (M + 1) := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball
    calc ‖∫ s in b₀..(t - ε), (F t s - F t₀ s)‖
        ≤ M * |t - t₀| * |t - t₀| := hnorm_int
      _ ≤ (M + 1) * |t - t₀| * |t - t₀| := by
          gcongr; linarith
      _ ≤ (M + 1) * (c / (M + 1)) * |t - t₀| := by
          gcongr
      _ = c * ‖t - t₀‖ := by
          rw [mul_div_cancel₀ _ (by positivity : (M + 1 : ℝ) ≠ 0), Real.norm_eq_abs]
  -- Combine `h1`, `h2`, `h3`
  refine ⟨h1.1, ?_⟩
  have hsum := (h1.2.add h2).add h3
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hI_mem] with t ht
  have hte_pos : 0 < t - ε := by linarith [ht.1, hb₀]
  have hte_lt : t - ε < bmax := by linarith [ht.2]
  have hint_t_Ioo : ∀ c d : ℝ, 0 ≤ c → d ≤ bmax → c ≤ d →
      IntervalIntegrable (F t) volume c d := fun c d hc hd hcd ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr
      ((hF_int t ht).mono_set (Set.Ioo_subset_Ioo hc hd))
  have hint_t_uIoo : ∀ c d : ℝ, 0 < c → c < bmax → 0 < d → d < bmax →
      IntervalIntegrable (F t) volume c d := fun c d hc1 hc2 hd1 hd2 ↦ by
    rcases le_total c d with hle | hle
    · exact hint_t_Ioo c d hc1.le hd2.le hle
    · exact (hint_t_Ioo d c hd1.le hc2.le hle).symm
  have hint_t₀_uIoo : ∀ c d : ℝ, 0 < c → c < bmax → 0 < d → d < bmax →
      IntervalIntegrable (F t₀) volume c d := fun c d hc1 hc2 hd1 hd2 ↦ by
    have ht₀_mem : t₀ ∈ I := ⟨by linarith, by linarith⟩
    rcases le_total c d with hle | hle
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
        ((hF_int t₀ ht₀_mem).mono_set (Set.Ioo_subset_Ioo hc1.le hd2.le))
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
        ((hF_int t₀ ht₀_mem).mono_set (Set.Ioo_subset_Ioo hd1.le hc2.le))).symm
  have hI1 : ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s = ∫ s in (0 : ℝ)..(t - ε), F t s := by
    rw [intervalIntegral.integral_of_le hte_pos.le, integral_Ioc_eq_integral_Ioo]
  have hI2 : ∫ s in Set.Ioo (0 : ℝ) b₀, F t s = ∫ s in (0 : ℝ)..b₀, F t s := by
    rw [intervalIntegral.integral_of_le hb₀_pos.le, integral_Ioc_eq_integral_Ioo]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_t_Ioo 0 b₀ le_rfl (by linarith) hb₀_pos.le)
    (hint_t_uIoo b₀ (t - ε) hb₀_pos (by linarith) hte_pos hte_lt)
  have hsub_int := intervalIntegral.integral_sub
    (hint_t_uIoo b₀ (t - ε) hb₀_pos (by linarith) hte_pos hte_lt)
    (hint_t₀_uIoo b₀ (t - ε) hb₀_pos (by linarith) hte_pos hte_lt)
  dsimp only [Pi.add_apply]
  rw [hI1, ← hsplit, hI2, hsub_int]
  abel

end GeneralLeibniz

/-! ### 2. Frame-coordinate 2-jet helpers for `roughMidLaplacian` -/

section FrameJetHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Relates `formToExtFrame` of `x' ↦ A x' y v_y` composed with `Qx.chartFromV` to
`kernelInFrame Qx Py A u y` applied to `formToExt (Py.frameBasisAt hy) (2 * k) v_y`. -/
theorem formToExtFrame_kernel_apply_eq
    (Qx Py : NormalFramePatch hdim o)
    (A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y')
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {y : M} (hy : y ∈ Py.frameSet)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    formToExtFrame Qx.frame (2 * k) (fun x' ↦ A x' y v_y) (Qx.chartFromV u) =
      kernelInFrame Qx Py A u y (formToExt (Py.frameBasisAt hy) (2 * k) v_y) := by
  have hx : Qx.chartFromV u ∈ Qx.frameSet := Qx.chartFromV_mem_frameSet hu
  rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx,
    kernelInFrame_of_mem Qx Py A hu hy]
  exact frameKernelCoord_comp_apply Qx Py hx hy (A (Qx.chartFromV u) y) v_y

/-- Continuous linear map extracting `fderiv ℝ g u` from `iteratedFDeriv ℝ 1 g u`. -/
def curry1CLM (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (V [×1]→L[ℝ] W) →L[ℝ] (V →L[ℝ] W) :=
  (continuousMultilinearCurryFin1 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap

theorem curry1CLM_iteratedFDeriv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : V → W) (u : V) :
    curry1CLM V W (iteratedFDeriv ℝ 1 g u) = fderiv ℝ g u := by
  ext v
  change iteratedFDeriv ℝ 1 g u (fun _ ↦ v) = fderiv ℝ g u v
  rw [iteratedFDeriv_one_apply]

/-- Continuous linear map extracting `fderiv ℝ (fderiv ℝ g) u` from `iteratedFDeriv ℝ 2 g u`. -/
def curry2CLM (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (V [×2]→L[ℝ] W) →L[ℝ] (V →L[ℝ] V →L[ℝ] W) :=
  let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ V) W).toContinuousLinearEquiv
  (ContinuousLinearMap.compL ℝ V (V [×1]→L[ℝ] W) (V →L[ℝ] W) (curry1CLM V W)).comp
    e.toContinuousLinearMap

theorem curry2CLM_iteratedFDeriv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : V → W) (u : V) :
    curry2CLM V W (iteratedFDeriv ℝ 2 g u) = fderiv ℝ (fderiv ℝ g) u := by
  ext v w
  change iteratedFDeriv ℝ 2 g u (Fin.cons v (fun _ ↦ w)) = (fderiv ℝ (fderiv ℝ g) u v) w
  rw [iteratedFDeriv_two_apply]
  congr 1

/-- Post-composition by a CLM `e : F →L[ℝ] G` on `V [×j]→L[ℝ] F` as a CLM. -/
def postCompMultilinearCLM {V F G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F →L[ℝ] G) (j : ℕ) : (V [×j]→L[ℝ] F) →L[ℝ] (V [×j]→L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ e.compContinuousMultilinearMap T
      map_add' := fun T₁ T₂ ↦ by ext m; simp
      map_smul' := fun c T ↦ by ext m; simp }
    ‖e‖ fun T ↦ e.norm_compContinuousMultilinearMap_le T

@[simp]
theorem curry1CLM_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V [×1]→L[ℝ] W) (v : V) :
    curry1CLM V W T v = T (fun _ ↦ v) := by rfl

@[simp]
theorem curry2CLM_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V [×2]→L[ℝ] W) (v w : V) :
    curry2CLM V W T v w = T (Fin.cons v (fun _ ↦ w)) := by rfl

@[simp]
theorem postCompMultilinearCLM_apply {V F G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F →L[ℝ] G) (j : ℕ) (T : V [×j]→L[ℝ] F) (m : Fin j → V) :
    postCompMultilinearCLM e j T m = e (T m) := by rfl

/-- Convergence of `roughMidLaplacian` for kernels from convergence of `iteratedFDeriv ℝ j`
(`j = 0, 1, 2`) of `kernelInFrame`. -/
theorem tendsto_roughMidLaplacian_of_tendsto_kernelInFrame
    {ι : Type*} {l : Filter ι} (hk : 1 ≤ k)
    (Qx Py : NormalFramePatch hdim o)
    {x₀ y : M} (hx₀ : x₀ ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ)
    {K : ι → ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y'}
    {K₀ : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y'}
    (hK_sm : ∀ᶠ i in l, IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ K i z y v_y))
    (hK₀_sm : IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ K₀ z y v_y))
    (hK_cd : ∀ᶠ i in l, ContDiffAt ℝ 2 (fun u ↦ kernelInFrame Qx Py (K i) u y) (Qx.chartToV x₀))
    (hK₀_cd : ContDiffAt ℝ 2 (fun u ↦ kernelInFrame Qx Py K₀ u y) (Qx.chartToV x₀))
    (hjet : ∀ j ≤ 2,
      Tendsto (fun i ↦ iteratedFDeriv ℝ j (fun u ↦ kernelInFrame Qx Py (K i) u y)
          (Qx.chartToV x₀)) l
        (𝓝 (iteratedFDeriv ℝ j (fun u ↦ kernelInFrame Qx Py K₀ u y) (Qx.chartToV x₀)))) :
    Tendsto (fun i ↦ roughMidLaplacian hk o (fun z ↦ K i z y v_y) x₀) l
      (𝓝 (roughMidLaplacian hk o (fun z ↦ K₀ z y v_y) x₀)) := by
  let u₀ := Qx.chartToV x₀
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx₀
  let w_y : ExteriorSpace (4 * k) := formToExt (Py.frameBasisAt hy) (2 * k) v_y
  let ev : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ] ExteriorSpace (4 * k) :=
    ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_y
  have hEv_K : ∀ A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y',
      (formToExtFrame Qx.frame (2 * k) (fun z ↦ A z y v_y) ∘ Qx.chartFromV) =ᶠ[𝓝 u₀]
        ev ∘ (fun u ↦ kernelInFrame Qx Py A u y) := fun A ↦ by
    filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u hu
    exact formToExtFrame_kernel_apply_eq Qx Py A hu hy v_y
  have h0 : Tendsto (fun i ↦ formToExtFrame Qx.frame (2 * k) (fun z ↦ K i z y v_y) x₀) l
      (𝓝 (formToExtFrame Qx.frame (2 * k) (fun z ↦ K₀ z y v_y) x₀)) := by
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (4 * k)))
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))).toContinuousLinearEquiv
      |>.toContinuousLinearMap
    have htend : Tendsto (fun i ↦ (ev.comp e0)
        (iteratedFDeriv ℝ 0 (fun u ↦ kernelInFrame Qx Py (K i) u y) u₀)) l
        (𝓝 ((ev.comp e0) (iteratedFDeriv ℝ 0 (fun u ↦ kernelInFrame Qx Py K₀ u y) u₀))) :=
      ((ev.comp e0).continuous.tendsto _).comp (hjet 0 (by omega))
    have hval : ∀ A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y',
        (ev.comp e0) (iteratedFDeriv ℝ 0 (fun u ↦ kernelInFrame Qx Py A u y) u₀) =
          formToExtFrame Qx.frame (2 * k) (fun z ↦ A z y v_y) x₀ := fun A ↦ by
      have h1 := formToExtFrame_kernel_apply_eq Qx Py A hu₀ hy v_y
      rw [Qx.chartFromV_chartToV hx₀] at h1
      simpa [e0, ev, ContinuousLinearMap.comp_apply] using h1.symm
    rw [hval K₀] at htend
    exact htend.congr fun i ↦ hval (K i)
  have h1 : Tendsto (fun i ↦ fderiv ℝ (formToExtFrame Qx.frame (2 * k) (fun z ↦ K i z y v_y) ∘
        Qx.chartFromV) u₀) l
      (𝓝 (fderiv ℝ (formToExtFrame Qx.frame (2 * k) (fun z ↦ K₀ z y v_y) ∘
        Qx.chartFromV) u₀)) := by
    let L1 := (curry1CLM (EuclideanSpace ℝ (Fin (4 * k))) (ExteriorSpace (4 * k))).comp
      (postCompMultilinearCLM ev 1)
    have htend := (L1.continuous.tendsto _).comp (hjet 1 (by omega))
    have hval_cd : ∀ (A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y'),
        ContDiffAt ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) u₀ →
        L1 (iteratedFDeriv ℝ 1 (fun u ↦ kernelInFrame Qx Py A u y) u₀) =
          fderiv ℝ (formToExtFrame Qx.frame (2 * k) (fun z ↦ A z y v_y) ∘ Qx.chartFromV) u₀ := by
      intro A hAcd
      rw [(hEv_K A).fderiv_eq, ← curry1CLM_iteratedFDeriv]
      change curry1CLM _ _ (ev.compContinuousMultilinearMap
        (iteratedFDeriv ℝ 1 (fun u ↦ kernelInFrame Qx Py A u y) u₀)) = _
      rw [← ev.iteratedFDeriv_comp_left hAcd (by norm_num)]
    rw [hval_cd K₀ hK₀_cd] at htend
    exact htend.congr' (hK_cd.mono fun i hi ↦ hval_cd (K i) hi)
  have h2 : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k)
        (fun z ↦ K i z y v_y) ∘ Qx.chartFromV)) u₀) l
      (𝓝 (fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k)
        (fun z ↦ K₀ z y v_y) ∘ Qx.chartFromV)) u₀)) := by
    let L2 := (curry2CLM (EuclideanSpace ℝ (Fin (4 * k))) (ExteriorSpace (4 * k))).comp
      (postCompMultilinearCLM ev 2)
    have htend := (L2.continuous.tendsto _).comp (hjet 2 le_rfl)
    have hval_cd : ∀ (A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y'),
        ContDiffAt ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) u₀ →
        L2 (iteratedFDeriv ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) u₀) =
          fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k) (fun z ↦ A z y v_y) ∘
            Qx.chartFromV)) u₀ := by
      intro A hAcd
      rw [((hEv_K A).fderiv (𝕜 := ℝ)).fderiv_eq, ← curry2CLM_iteratedFDeriv]
      change curry2CLM _ _ (ev.compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) u₀)) = _
      rw [← ev.iteratedFDeriv_comp_left hAcd (by norm_num)]
    rw [hval_cd K₀ hK₀_cd] at htend
    exact htend.congr' (hK_cd.mono fun i hi ↦ hval_cd (K i) hi)
  exact PaperLib.tendsto_roughMidLaplacian_of_tendsto_jet hk Qx hx₀ hK_sm hK₀_sm h0 h1 h2

/-- Constant-multiple bound on `‖roughMidLaplacian hk o (fun z ↦ A z y v_y) x₀‖` in terms of
`‖iteratedFDeriv ℝ j (fun u ↦ kernelInFrame Qx Py A u y) (Qx.chartToV x₀)‖` for `j = 0, 1, 2`. -/
theorem exists_bound_roughMidLaplacian_of_iteratedFDeriv (hk : 1 ≤ k)
    (Qx Py : NormalFramePatch hdim o)
    {x₀ y : M} (hx₀ : x₀ ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    ∃ C_lap : ℝ, 0 ≤ C_lap ∧
      ∀ (A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y'),
        IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ A z y v_y) →
        ContDiffAt ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) (Qx.chartToV x₀) →
        ‖roughMidLaplacian hk o (fun z ↦ A z y v_y) x₀‖ ≤
          C_lap * (‖iteratedFDeriv ℝ 0 (fun u ↦ kernelInFrame Qx Py A u y) (Qx.chartToV x₀)‖ +
            ‖iteratedFDeriv ℝ 1 (fun u ↦ kernelInFrame Qx Py A u y) (Qx.chartToV x₀)‖ +
            ‖iteratedFDeriv ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) (Qx.chartToV x₀)‖) := by
  let u₀ := Qx.chartToV x₀
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx₀
  let w_y : ExteriorSpace (4 * k) := formToExt (Py.frameBasisAt hy) (2 * k) v_y
  let ev : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ] ExteriorSpace (4 * k) :=
    ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_y
  let back : ExteriorSpace (4 * k) →L[ℝ] (TangentSpace 𝓘(ℝ, E) x₀ [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    (extToForm (Qx.frameBasisAt hx₀) (2 * k)).toContinuousLinearMap
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  let c0 := ‖frameLapJet0 Qx u₀‖ * ‖ev‖
  let c1 := ‖frameLapJet1 Qx u₀‖ * (‖curry1CLM V W‖ * ‖ev‖)
  let c2 := ‖frameLapJet2 Qx u₀‖ * (‖curry2CLM V W‖ * ‖ev‖)
  let cmax := max c0 (max c1 c2)
  refine ⟨‖back‖ * cmax, mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (le_max_of_le_left (by positivity)), fun A hAsm hAcd ↦ ?_⟩
  let g : V → W := ev ∘ (fun u ↦ kernelInFrame Qx Py A u y)
  have hg_cd : ContDiffAt ℝ 2 g u₀ := ev.contDiff.contDiffAt.comp u₀ hAcd
  have hlap_ext : formToExtFrame Qx.frame (2 * k) (roughMidLaplacian hk o (fun z ↦ A z y v_y)) x₀ =
      frameLapJet0 Qx u₀ (g u₀) + frameLapJet1 Qx u₀ (fderiv ℝ g u₀) +
        frameLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀) := by
    rw [PaperLib.formToExtFrame_roughMidLaplacian_of_isSmoothForm_two hk Qx hAsm hx₀]
    have hcongr : formToExtFrame Qx.frame (2 * k) (fun z ↦ A z y v_y) =ᶠ[𝓝 x₀] g ∘ Qx.chartToV := by
      filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
      have h1 := formToExtFrame_kernel_apply_eq Qx Py A (Qx.chartToV_mem_frameCoord hx) hy v_y
      rw [Qx.chartFromV_chartToV hx] at h1
      exact h1
    rw [frameHodgeLaplacian_congr Qx.frame hcongr, ← Qx.chartFromV_chartToV hx₀]
    exact frameHodgeLaplacian_eq_clm_jet Qx hu₀ hg_cd
  have hback_eq : roughMidLaplacian hk o (fun z ↦ A z y v_y) x₀ =
      back (formToExtFrame Qx.frame (2 * k) (roughMidLaplacian hk o (fun z ↦ A z y v_y)) x₀) := by
    change _ = extToForm (Qx.frameBasisAt hx₀) (2 * k) _
    rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx₀,
      frameOrthonormalBasis_eq_frameBasisAt Qx hx₀, extToForm_formToExt]
  have h0 : ‖frameLapJet0 Qx u₀ (g u₀)‖ ≤
      c0 * ‖iteratedFDeriv ℝ 0 (fun u ↦ kernelInFrame Qx Py A u y) u₀‖ := by
    rw [norm_iteratedFDeriv_zero]
    calc ‖frameLapJet0 Qx u₀ (ev (kernelInFrame Qx Py A u₀ y))‖
        ≤ ‖frameLapJet0 Qx u₀‖ * ‖ev (kernelInFrame Qx Py A u₀ y)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖frameLapJet0 Qx u₀‖ * (‖ev‖ * ‖kernelInFrame Qx Py A u₀ y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = c0 * ‖kernelInFrame Qx Py A u₀ y‖ := by ring
  have h1 : ‖frameLapJet1 Qx u₀ (fderiv ℝ g u₀)‖ ≤
      c1 * ‖iteratedFDeriv ℝ 1 (fun u ↦ kernelInFrame Qx Py A u y) u₀‖ := by
    rw [← curry1CLM_iteratedFDeriv g u₀, ev.iteratedFDeriv_comp_left hAcd (by norm_num)]
    calc ‖frameLapJet1 Qx u₀ (curry1CLM V W (ev.compContinuousMultilinearMap _))‖
        ≤ ‖frameLapJet1 Qx u₀‖ * ‖curry1CLM V W (ev.compContinuousMultilinearMap _)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖frameLapJet1 Qx u₀‖ * (‖curry1CLM V W‖ * ‖ev.compContinuousMultilinearMap _‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖frameLapJet1 Qx u₀‖ * (‖curry1CLM V W‖ * (‖ev‖ * ‖iteratedFDeriv ℝ 1 _ u₀‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ev.norm_compContinuousMultilinearMap_le _)
              (ContinuousLinearMap.opNorm_nonneg _))
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = c1 * ‖iteratedFDeriv ℝ 1 _ u₀‖ := by ring
  have h2 : ‖frameLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖ ≤
      c2 * ‖iteratedFDeriv ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) u₀‖ := by
    rw [← curry2CLM_iteratedFDeriv g u₀, ev.iteratedFDeriv_comp_left hAcd (by norm_num)]
    calc ‖frameLapJet2 Qx u₀ (curry2CLM V W (ev.compContinuousMultilinearMap _))‖
        ≤ ‖frameLapJet2 Qx u₀‖ * ‖curry2CLM V W (ev.compContinuousMultilinearMap _)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖frameLapJet2 Qx u₀‖ * (‖curry2CLM V W‖ * ‖ev.compContinuousMultilinearMap _‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖frameLapJet2 Qx u₀‖ * (‖curry2CLM V W‖ * (‖ev‖ * ‖iteratedFDeriv ℝ 2 _ u₀‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ev.norm_compContinuousMultilinearMap_le _)
              (ContinuousLinearMap.opNorm_nonneg _))
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = c2 * ‖iteratedFDeriv ℝ 2 _ u₀‖ := by ring
  have hc0 : c0 ≤ cmax := le_max_left _ _
  have hc1 : c1 ≤ cmax := (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : c2 ≤ cmax := (le_max_right _ _).trans (le_max_right _ _)
  have hsum_le : ‖frameLapJet0 Qx u₀ (g u₀) + frameLapJet1 Qx u₀ (fderiv ℝ g u₀) +
        frameLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖ ≤
      cmax * (‖iteratedFDeriv ℝ 0 (fun u ↦ kernelInFrame Qx Py A u y) u₀‖ +
        ‖iteratedFDeriv ℝ 1 (fun u ↦ kernelInFrame Qx Py A u y) u₀‖ +
        ‖iteratedFDeriv ℝ 2 (fun u ↦ kernelInFrame Qx Py A u y) u₀‖) := by
    calc ‖frameLapJet0 Qx u₀ (g u₀) + frameLapJet1 Qx u₀ (fderiv ℝ g u₀) +
            frameLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖
        ≤ ‖frameLapJet0 Qx u₀ (g u₀)‖ + ‖frameLapJet1 Qx u₀ (fderiv ℝ g u₀)‖ +
            ‖frameLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ c0 * ‖iteratedFDeriv ℝ 0 _ u₀‖ + c1 * ‖iteratedFDeriv ℝ 1 _ u₀‖ +
            c2 * ‖iteratedFDeriv ℝ 2 _ u₀‖ :=
          add_le_add (add_le_add h0 h1) h2
      _ ≤ cmax * ‖iteratedFDeriv ℝ 0 _ u₀‖ + cmax * ‖iteratedFDeriv ℝ 1 _ u₀‖ +
            cmax * ‖iteratedFDeriv ℝ 2 _ u₀‖ :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right hc0 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
      _ = cmax * (‖iteratedFDeriv ℝ 0 _ u₀‖ + ‖iteratedFDeriv ℝ 1 _ u₀‖ +
            ‖iteratedFDeriv ℝ 2 _ u₀‖) := by ring
  rw [hback_eq, hlap_ext]
  calc ‖back _‖ ≤ ‖back‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖back‖ * (cmax * _) :=
        mul_le_mul_of_nonneg_left hsum_le (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖back‖ * cmax * _ := by ring

end FrameJetHelpers

/-! ### 3. Exact heat equation for `spatialKernelComp (parametrix C N τ) (H s)` -/

section SpatialHeatEq

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Smoothness (`IsSmoothForm 𝓘(ℝ, E) ∞`) in `x` of
`spatialKernelComp (parametrix C N τ) (H s) · y v_y` for `τ > 0` and `s ∈ (0, T]`. -/
theorem isSmoothForm_spatialKernelComp_parametrix
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞
      (fun x ↦ spatialKernelComp (parametrix C N τ) (H s) x y v_y) := by
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Py := C.patch iy
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) (by simp) fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  let w_y : ExteriorSpace (4 * k) := formToExt (Py.frameBasisAt hy) (2 * k) v_y
  have hcd_u : ContDiffOn ℝ ∞
      (fun u ↦ kernelInFrame Qx Py (spatialKernelComp (parametrix C N τ) (H s)) u y)
      Qx.frameCoord :=
    (contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py hs hy).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hτ, hu⟩
  have hcd_coord : ContDiffOn ℝ ∞
      (fun u ↦ kernelInFrame Qx Py (spatialKernelComp (parametrix C N τ) (H s)) u y w_y)
      Qx.frameCoord :=
    (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_y).contDiff.comp_contDiffOn hcd_u
  have hcd_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
      (fun x ↦ kernelInFrame Qx Py (spatialKernelComp (parametrix C N τ) (H s))
        (Qx.chartToV x) y w_y) Qx.frameSet :=
    hcd_coord.contMDiffOn.comp Qx.contMDiffOn_chartToV
      fun _ hx ↦ Qx.chartToV_mem_frameCoord hx
  refine (hcd_M.contMDiffAt (Qx.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
  have h1 := formToExtFrame_kernel_apply_eq Qx Py
    (spatialKernelComp (parametrix C N τ) (H s)) (Qx.chartToV_mem_frameCoord hx) hy v_y
  rw [Qx.chartFromV_chartToV hx] at h1
  exact h1

private theorem hasDerivAt_spatialKernelComp_parametrix_aux (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    Integrable (fun z ↦ deriv (fun r ↦ parametrix C N r x z (H s z y v_y)) τ)
        (riemannianVolume 𝓘(ℝ, E) M) ∧
      HasDerivAt
        (fun τ' ↦ spatialKernelComp (parametrix C N τ') (H s) x y v_y)
        (∫ z, deriv (fun r ↦ parametrix C N r x z (H s z y v_y)) τ
          ∂riemannianVolume 𝓘(ℝ, E) M) τ := by
  classical
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  let F : ℝ → M → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun τ' z ↦ parametrix C N τ' x z (H s z y v_y)
  let F' : ℝ → M → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun τ' z ↦ deriv (fun r ↦ F r z) τ'
  have hpt_deriv : ∀ τ' > 0, ∀ z : M, HasDerivAt (fun r ↦ F r z) (F' τ' z) τ' := fun τ' hτ' z ↦ by
    obtain ⟨dt, hdt, _⟩ :=
      hasDerivAt_parametrix_add_roughMidLaplacian hk C N hτ' x z (H s z y v_y)
    have hEq : F' τ' z = dt := hdt.deriv
    rwa [hEq]
  let back : ExteriorSpace (4 * k) →L[ℝ] (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  have hbd_r : ∀ r : Fin C.numPatches, ∃ M_r : ℝ, 0 ≤ M_r ∧
      ∀ τ' ∈ Set.Icc (τ / 2) (2 * τ), ∀ z ∈ tsupport (C.pou r),
        ‖F' τ' z‖ ≤ M_r := fun r ↦ by
    let Pr := C.patch r
    let Kv : Set (EuclideanSpace ℝ (Fin (4 * k))) := Pr.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.isCompact_tsupport r).image_of_continuousOn
        (Pr.contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet r).trans Pr.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.chartToV_mem_frameCoord
        (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz))
    have hcd_r : ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ↦
          kernelInFrame Qx Pr (parametrix C N p.1) u₀ (Pr.chartFromV p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Pr.frameCoord) :=
      (contDiffOn_kernelInFrame_parametrix_joint C N Qx Pr).comp
        (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
        fun _ hp ↦ ⟨hp.1, hu₀, hp.2⟩
    obtain ⟨B_r, hBr_nn, hBr_le⟩ := exists_bound_iteratedFDeriv_on_compact (j := 1)
      (isOpen_Ioi.prod Pr.isOpen_frameCoord)
      ((isCompact_Icc (a := τ / 2) (b := 2 * τ)).prod hKv_comp)
      (Set.prod_mono (fun _ h ↦ Set.mem_Ioi.mpr (by linarith [h.1])) hKv_sub) hcd_r (by simp)
    refine ⟨‖back‖ * B_r * (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y),
      mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hBr_nn)
        (mul_nonneg (by positivity) (formNorm_nonneg _ _)),
      fun τ' hτ' z hz ↦ ?_⟩
    have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
    let w_z : ExteriorSpace (4 * k) := formToExt (Pr.frameBasisAt hz_fr) (2 * k) (H s z y v_y)
    let ev_z : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
        (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
      back.comp (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_z)
    let g_r : ℝ → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun r' ↦ kernelInFrame Qx Pr (parametrix C N r') u₀ (Pr.chartFromV (Pr.chartToV z))
    have hF_eq : (fun r' ↦ F r' z) = ev_z ∘ g_r := funext fun r' ↦ by
      simp only [F, g_r, Function.comp_apply, ev_z, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Pr.chartFromV_chartToV hz_fr]
      rw [kernelInFrame_of_mem Qx Pr _ hu₀ hz_fr]
      have h1 : frameKernelCoord Qx Pr (Qx.chartFromV_mem_frameSet hu₀) hz_fr
          (parametrix C N r' (Qx.chartFromV u₀) z) w_z =
          formToExt (Qx.frameBasisAt hx) (2 * k) (parametrix C N r' x z (H s z y v_y)) := by
        have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
            frameKernelCoord Qx Pr hx' hz_fr (parametrix C N r' x' z) w_z =
            formToExt (Qx.frameBasisAt hx) (2 * k) (parametrix C N r' x z (H s z y v_y)) := by
          rintro _ _ rfl
          exact (frameKernelCoord_comp_apply Qx Pr hx hz_fr _ _).symm
        exact hcongr _ (Qx.chartFromV_chartToV hx)
      rw [h1]
      exact (extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _).symm
    have hτ'_pos : (0 : ℝ) < τ' := by linarith [hτ'.1]
    have hg_cd : ContDiffAt ℝ ∞ g_r τ' :=
      (hcd_r.comp (s := Set.Ioi (0 : ℝ)) (contDiffOn_id.prodMk contDiffOn_const)
        fun r' hr' ↦ ⟨hr', Pr.chartToV_mem_frameCoord hz_fr⟩).contDiffAt
        (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hτ'_pos))
    have hhd := ev_z.hasFDerivAt.comp_hasDerivAt τ' (hg_cd.differentiableAt (by simp)).hasDerivAt
    have hderiv_eq : F' τ' z = ev_z (deriv g_r τ') := by
      dsimp only [F']
      rw [hF_eq]
      exact hhd.deriv
    have hw_norm : ‖w_z‖ ≤ BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y := by
      dsimp only [w_z]
      rw [← formNorm_eq_norm_formToExt Pr hz_fr]
      exact (formNorm_apply_le (H s z y) v_y).trans
        (mul_le_mul_of_nonneg_right (hBH_le s hs z y) (formNorm_nonneg _ _))
    have hnorm_d : ‖deriv g_r τ'‖ ≤ B_r := by
      have h1 : ‖deriv g_r τ'‖ = ‖iteratedFDeriv ℝ 1 g_r τ'‖ := by
        rw [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv]
      rw [h1]
      exact (norm_iteratedFDeriv_curry_left_le (isOpen_Ioi.prod Pr.isOpen_frameCoord)
        hcd_r ⟨Set.mem_Ioi.mpr hτ'_pos, Pr.chartToV_mem_frameCoord hz_fr⟩ 1).trans
        (hBr_le (τ', Pr.chartToV z) ⟨hτ', ⟨z, hz, rfl⟩⟩)
    rw [hderiv_eq]
    calc ‖back ((deriv g_r τ') w_z)‖
        ≤ ‖back‖ * ‖(deriv g_r τ') w_z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖back‖ * (‖deriv g_r τ'‖ * ‖w_z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖back‖ * (B_r * (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_d hw_norm (norm_nonneg _) hBr_nn)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖back‖ * B_r * (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y) := by ring
  choose M_r hMr_nn hMr_le using hbd_r
  let M_all : ℝ := ∑ r : Fin C.numPatches, M_r r
  have hF'_bd : ∀ z : M, ∀ τ' ∈ Set.Ioo (τ / 2) (2 * τ), ‖F' τ' z‖ ≤ M_all := fun z τ' hτ' ↦ by
    obtain ⟨r, hr⟩ := C.exists_mem_support z
    exact (hMr_le r τ' ⟨hτ'.1.le, hτ'.2.le⟩ z (subset_tsupport _ hr)).trans
      (Finset.single_le_sum (fun i _ ↦ hMr_nn i) (Finset.mem_univ r))
  have hF_int : ∀ τ' > 0, Integrable (F τ') (riemannianVolume 𝓘(ℝ, E) M) := fun τ' hτ' ↦ by
    let ev_y : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y →L[ℝ]
        (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ _ v_y
    exact ev_y.integrable_comp (integrable_parametrix_comp_regular C N hH hτ' hs x y)
  have hF'_meas : AEStronglyMeasurable (F' τ) (riemannianVolume 𝓘(ℝ, E) M) := by
    let hn : ℕ → ℝ := fun n ↦ (τ / 2) / ((n : ℝ) + 1)
    have hn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by dsimp only [hn]; positivity
    have hn_tend : Tendsto hn atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hn_pos⟩
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hn, div_eq_mul_inv] using h0.const_mul (τ / 2)
    have hstep : ∀ n : ℕ, AEStronglyMeasurable (fun z ↦ (hn n)⁻¹ • (F (τ + hn n) z - F τ z))
        (riemannianVolume 𝓘(ℝ, E) M) := fun n ↦
      (((hF_int (τ + hn n) (by linarith [hn_pos n])).aestronglyMeasurable).sub
        (hF_int τ hτ).aestronglyMeasurable).const_smul (hn n)⁻¹
    refine aestronglyMeasurable_of_tendsto_ae atTop hstep (ae_of_all _ fun z ↦ ?_)
    simpa [Function.comp_def, slope_def_module, smul_eq_mul] using
      (hpt_deriv τ hτ z).tendsto_slope_zero_right.comp hn_tend
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (τ / 2) (2 * τ)) (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioo_mem_nhds (by linarith : τ / 2 < τ) (by linarith : τ < 2 * τ)] with τ' hτ'
      exact (hF_int τ' (by linarith [hτ'.1])).aestronglyMeasurable)
    (hF_int τ hτ) hF'_meas
    (ae_of_all _ hF'_bd) (integrable_const M_all)
    (ae_of_all _ fun z τ' hτ' ↦ hpt_deriv τ' (by linarith [hτ'.1]) z)
  refine ⟨hdiff_int.1, hdiff_int.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioi.mem_nhds hτ] with τ' hτ'
  exact spatialKernelComp_apply (integrable_parametrix_comp_regular C N hH hτ' hs x y) v_y

private theorem roughMidLaplacian_spatialKernelComp_parametrix_eq (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    roughMidLaplacian hk o
        (fun x' ↦ spatialKernelComp (parametrix C N τ) (H s) x' y v_y) x =
      ∫ z, roughMidLaplacian hk o (fun x' ↦ parametrix C N τ x' z (H s z y v_y)) x
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  classical
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hfun_eq : (fun x' ↦ spatialKernelComp (parametrix C N τ) (H s) x' y v_y) =
      fun x' ↦ ∫ z, parametrix C N τ x' z (H s z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M :=
    funext fun x' ↦
      spatialKernelComp_apply (integrable_parametrix_comp_regular C N hH hτ hs x' y) v_y
  rw [hfun_eq]
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
  have hcb : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
    hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  let G : V → M → W := fun u z ↦
    formToExtFrame Qx.frame (2 * k) (fun x' ↦ parametrix C N τ x' z (H s z y v_y))
      (Qx.chartFromV u)
  have hG_diff : ∀ z : M, ContDiffOn ℝ (2 : WithTop ℕ∞) (G · z) (Metric.ball u₀ (ρ / 2)) :=
    fun z ↦ by
      have hsm := (isSmoothForm_parametrix C N τ z (H s z y v_y)).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)
      have hcd := contMDiffOn_iff_contDiffOn.mp
        ((PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Qx (by simp) hsm).comp
          (Qx.contMDiffOn_chartFromV_frameCoord.of_le (by simp))
          fun _ hu ↦ Qx.chartFromV_mem_frameSet hu)
      exact hcd.mono (Metric.ball_subset_closedBall.trans hcb)
  have hG_meas0 : ∀ u ∈ Metric.ball u₀ (ρ / 2),
      AEStronglyMeasurable (G u) (riemannianVolume 𝓘(ℝ, E) M) := fun u hu ↦ by
    have hu_fr := hcb (Metric.ball_subset_closedBall hu)
    let hx_u := Qx.chartFromV_mem_frameSet hu_fr
    have hEq : G u = fun z ↦ formToExt (Qx.frameBasisAt hx_u) (2 * k)
        (parametrix C N τ (Qx.chartFromV u) z (H s z y v_y)) := funext fun z ↦ by
      dsimp only [G]
      rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx_u,
        frameOrthonormalBasis_eq_frameBasisAt Qx hx_u]
    rw [hEq]
    let L_u : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV u) y →L[ℝ] W :=
      (formToExt (Qx.frameBasisAt hx_u) (2 * k)).toContinuousLinearMap.comp
        (ContinuousLinearMap.apply ℝ _ v_y)
    exact (L_u.integrable_comp (integrable_parametrix_comp_regular C N hH hτ hs
      (Qx.chartFromV u) y)).aestronglyMeasurable
  have hG_meas : ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (2 : ℕ∞) →
      AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ j (G · z) u)
        (riemannianVolume 𝓘(ℝ, E) M) := fun u hu j hj ↦
    aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Metric.isOpen_ball
      hG_meas0 (ae_of_all _ hG_diff) j (by exact_mod_cast hj) u hu
  have hS_nn : 0 ≤ BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y :=
    mul_nonneg (by positivity) (formNorm_nonneg _ _)
  have hbd_u_r : ∀ r : Fin C.numPatches, ∃ B_r : ℝ, 0 ≤ B_r ∧
      ∀ z ∈ tsupport (C.pou r), ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (G · z) u‖ ≤ B_r := fun r ↦ by
    let Pr := C.patch r
    let Kv : Set V := Pr.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.isCompact_tsupport r).image_of_continuousOn
        (Pr.contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet r).trans Pr.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.chartToV_mem_frameCoord
        (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz))
    have hcd_p : ContDiffOn ℝ ∞
        (fun p : V × V ↦ kernelInFrame Qx Pr (parametrix C N τ) p.1 (Pr.chartFromV p.2))
        (Qx.frameCoord ×ˢ Pr.frameCoord) :=
      (contDiffOn_kernelInFrame_parametrix_joint C N Qx Pr).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩
    have hbj : ∀ j : Fin 3, ∃ M_j : ℝ, 0 ≤ M_j ∧
        ∀ q ∈ Metric.closedBall u₀ (ρ / 2) ×ˢ Kv,
          ‖iteratedFDeriv ℝ j.1
            (fun p : V × V ↦ kernelInFrame Qx Pr (parametrix C N τ) p.1 (Pr.chartFromV p.2))
            q‖ ≤ M_j :=
      fun j ↦ exists_bound_iteratedFDeriv_on_compact
        (Qx.isOpen_frameCoord.prod Pr.isOpen_frameCoord)
        ((isCompact_closedBall _ _).prod hKv_comp) (Set.prod_mono hcb hKv_sub) hcd_p (by simp)
    choose M_j hMj_nn hMj_le using hbj
    let Bmax := ∑ j : Fin 3, M_j j
    refine ⟨Bmax * (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y),
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ hMj_nn j) hS_nn,
      fun z hz u hu j hj ↦ ?_⟩
    have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
    let w_z : W := formToExt (Pr.frameBasisAt hz_fr) (2 * k) (H s z y v_y)
    let ev_z := ContinuousLinearMap.apply ℝ W w_z
    have hEv_z : (G · z) =ᶠ[𝓝 u] ev_z ∘
        (fun u' ↦ kernelInFrame Qx Pr (parametrix C N τ) u' (Pr.chartFromV (Pr.chartToV z))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
      have hu'_fr := hcb (Metric.ball_subset_closedBall hu')
      dsimp only [G, Function.comp_apply, ev_z]
      rw [Pr.chartFromV_chartToV hz_fr]
      exact formToExtFrame_kernel_apply_eq Qx Pr (parametrix C N τ) hu'_fr hz_fr (H s z y v_y)
    have hA_cd : ContDiffAt ℝ ∞
        (fun u' ↦ kernelInFrame Qx Pr (parametrix C N τ) u' (Pr.chartFromV (Pr.chartToV z))) u :=
      (hcd_p.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun _ hu' ↦ ⟨hu', Pr.chartToV_mem_frameCoord hz_fr⟩).contDiffAt
        (Qx.isOpen_frameCoord.mem_nhds (hcb (Metric.ball_subset_closedBall hu)))
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv_z j).eq_of_nhds]
    have h1 := ev_z.norm_iteratedFDeriv_comp_left hA_cd (by simp : (j : WithTop ℕ∞) ≤ ∞)
    have h2 : ‖ev_z‖ ≤ BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y := by
      refine ContinuousLinearMap.opNorm_le_bound _ hS_nn fun L ↦ ?_
      calc ‖L w_z‖ ≤ ‖L‖ * ‖w_z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y) := by
            refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
            dsimp only [w_z]
            rw [← formNorm_eq_norm_formToExt Pr hz_fr]
            exact (formNorm_apply_le (H s z y) v_y).trans
              (mul_le_mul_of_nonneg_right (hBH_le s hs z y) (formNorm_nonneg _ _))
        _ = (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y) * ‖L‖ := by ring
    have h3 : ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Pr (parametrix C N τ) u'
          (Pr.chartFromV (Pr.chartToV z))) u‖ ≤ Bmax := by
      have hlt : j < 3 := by omega
      exact (norm_iteratedFDeriv_curry_left_le
        (Qx.isOpen_frameCoord.prod Pr.isOpen_frameCoord) hcd_p
        ⟨hcb (Metric.ball_subset_closedBall hu), Pr.chartToV_mem_frameCoord hz_fr⟩ j).trans
        ((hMj_le ⟨j, hlt⟩ (u, Pr.chartToV z)
          ⟨Metric.ball_subset_closedBall hu, ⟨z, hz, rfl⟩⟩).trans
          (Finset.single_le_sum (fun i _ ↦ hMj_nn i) (Finset.mem_univ (⟨j, hlt⟩ : Fin 3))))
    calc ‖iteratedFDeriv ℝ j _ u‖
        ≤ ‖ev_z‖ * ‖iteratedFDeriv ℝ j _ u‖ := h1
      _ ≤ (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y) * Bmax :=
          mul_le_mul h2 h3 (norm_nonneg _) hS_nn
      _ = Bmax * (BH * s ^ 2 * formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) v_y) := by ring
  choose B_r hBr_nn hBr_le using hbd_u_r
  let B_all := ∑ r : Fin C.numPatches, B_r r
  have hG_bd : ∀ᵐ z ∂riemannianVolume 𝓘(ℝ, E) M,
      ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (2 : ℕ∞) →
        ‖iteratedFDeriv ℝ j (G · z) u‖ ≤ B_all := ae_of_all _ fun z u hu j hj ↦ by
    obtain ⟨r, hr⟩ := C.exists_mem_support z
    exact (hBr_le r z (subset_tsupport _ hr) u hu j (by exact_mod_cast hj)).trans
      (Finset.single_le_sum (fun i _ ↦ hBr_nn i) (Finset.mem_univ r))
  obtain ⟨_, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (2 : ℕ∞))
    Metric.isOpen_ball (ae_of_all _ hG_diff) hG_meas hG_bd (fun _ _ ↦ integrable_const B_all)
  have hu₀_ball : u₀ ∈ Metric.ball u₀ (ρ / 2) := Metric.mem_ball_self (by linarith)
  have hint_j : ∀ j ≤ 2, Integrable (fun z ↦ iteratedFDeriv ℝ j (G · z) u₀)
      (riemannianVolume 𝓘(ℝ, E) M) := fun j hj ↦
    (integrable_const B_all).mono' (hG_meas u₀ hu₀_ball j (by exact_mod_cast hj))
      (ae_of_all _ fun z ↦ by
        obtain ⟨r, hr⟩ := C.exists_mem_support z
        exact (hBr_le r z (subset_tsupport _ hr) u₀ hu₀_ball j hj).trans
          (Finset.single_le_sum (fun i _ ↦ hBr_nn i) (Finset.mem_univ r)))
  have hder1 := fderiv_integral_of_iteratedFDeriv_eq
    (hder u₀ hu₀_ball 1 (by norm_num)) (hint_j 1 (by omega))
  have hder2 := fderiv_fderiv_integral_of_iteratedFDeriv_eq
    (hder u₀ hu₀_ball 2 (by norm_num)) (hint_j 2 le_rfl)
  refine PaperLib.roughMidLaplacian_integral_eq hk Qx hx
    (fun x' _ ↦ (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp
      (integrable_parametrix_comp_regular C N hH hτ hs x' y))
    (ae_of_all _ fun z ↦ (isSmoothForm_parametrix C N τ z (H s z y v_y)).of_le (by simp))
    (by
      have hsm := (isSmoothForm_spatialKernelComp_parametrix C N hH hτ hs y v_y).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)
      rwa [hfun_eq] at hsm)
    ?_ ?_ ?_ hder1 hder2
  · have h0 : (fun z ↦ formToExtFrame Qx.frame (2 * k)
          (fun x' ↦ parametrix C N τ x' z (H s z y v_y)) x) = fun z ↦ G u₀ z :=
      funext fun z ↦ by simp only [G, u₀, Qx.chartFromV_chartToV hx]
    rw [h0]
    let e0 := (continuousMultilinearCurryFin0 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap
    have hEq : (fun z ↦ G u₀ z) = fun z ↦ e0 (iteratedFDeriv ℝ 0 (G · z) u₀) :=
      funext fun z ↦ by simp [e0]
    rw [hEq]
    exact e0.integrable_comp (hint_j 0 (by omega))
  · have hEq : (fun z ↦ fderiv ℝ (G · z) u₀) =
        fun z ↦ curry1CLM V W (iteratedFDeriv ℝ 1 (G · z) u₀) :=
      funext fun z ↦ (curry1CLM_iteratedFDeriv (G · z) u₀).symm
    have hi1 : Integrable (fun z ↦ curry1CLM V W (iteratedFDeriv ℝ 1 (G · z) u₀))
        (riemannianVolume 𝓘(ℝ, E) M) := (curry1CLM V W).integrable_comp (hint_j 1 (by omega))
    rwa [← hEq] at hi1
  · have hEq : (fun z ↦ fderiv ℝ (fderiv ℝ (G · z)) u₀) =
        fun z ↦ curry2CLM V W (iteratedFDeriv ℝ 2 (G · z) u₀) :=
      funext fun z ↦ (curry2CLM_iteratedFDeriv (G · z) u₀).symm
    have hi2 : Integrable (fun z ↦ curry2CLM V W (iteratedFDeriv ℝ 2 (G · z) u₀))
        (riemannianVolume 𝓘(ℝ, E) M) := (curry2CLM V W).integrable_comp (hint_j 2 le_rfl)
    rwa [← hEq] at hi2

/-- **Exact heat equation for spatial composition `parametrix C N τ ∘_M H s`**:
for `τ > 0`, `s ∈ (0, T]`, `x, y : M`, and `v_y`,
`∂_τ (k_N τ ∘_M H s) + Δ_x (k_N τ ∘_M H s) = r_N τ ∘_M H s`. -/
theorem hasDerivAt_spatialKernelComp_parametrix_add_roughMidLaplacian (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    HasDerivAt
      (fun τ' ↦ spatialKernelComp (parametrix C N τ') (H s) x y v_y)
      (spatialKernelComp (parametrixRemainder C N τ) (H s) x y v_y -
        roughMidLaplacian hk o
          (fun x' ↦ spatialKernelComp (parametrix C N τ) (H s) x' y v_y) x) τ := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨hF'_int, hcomp_deriv⟩ :=
    hasDerivAt_spatialKernelComp_parametrix_aux hk C N hH hτ hs x y v_y
  have hlap_comm := roughMidLaplacian_spatialKernelComp_parametrix_eq hk C N hH hτ hs x y v_y
  have hpt_pde : ∀ z : M,
      deriv (fun r ↦ parametrix C N r x z (H s z y v_y)) τ +
        roughMidLaplacian hk o (fun x' ↦ parametrix C N τ x' z (H s z y v_y)) x =
        parametrixRemainder C N τ x z (H s z y v_y) := fun z ↦ by
    obtain ⟨dt, hdt, hpde⟩ :=
      hasDerivAt_parametrix_add_roughMidLaplacian hk C N hτ x z (H s z y v_y)
    rwa [hdt.deriv]
  have hcont := continuous_comp_regular_of_kernelInFrame_continuousOn C hH
    (A := parametrixRemainder C N τ)
    (fun a b ↦ (contDiffOn_kernelInFrame_parametrixRemainder_joint C N
      (C.patch a) (C.patch b)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  have hrem_int_ker : Integrable (fun z ↦ (parametrixRemainder C N τ x z).comp (H s z y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrem_int : Integrable (fun z ↦ parametrixRemainder C N τ x z (H s z y v_y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp hrem_int_ker
  have hrem_eq : spatialKernelComp (parametrixRemainder C N τ) (H s) x y v_y =
      ∫ z, parametrixRemainder C N τ x z (H s z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M :=
    spatialKernelComp_apply hrem_int_ker v_y
  have hEq_val : (∫ z, deriv (fun r ↦ parametrix C N r x z (H s z y v_y)) τ
        ∂riemannianVolume 𝓘(ℝ, E) M) =
      spatialKernelComp (parametrixRemainder C N τ) (H s) x y v_y -
        roughMidLaplacian hk o
          (fun x' ↦ spatialKernelComp (parametrix C N τ) (H s) x' y v_y) x := by
    rw [hrem_eq, hlap_comm]
    have hlap_int : Integrable
        (fun z ↦ roughMidLaplacian hk o (fun x' ↦ parametrix C N τ x' z (H s z y v_y)) x)
        (riemannianVolume 𝓘(ℝ, E) M) := by
      have hsub : (fun z ↦ roughMidLaplacian hk o
            (fun x' ↦ parametrix C N τ x' z (H s z y v_y)) x) =
          fun z ↦ parametrixRemainder C N τ x z (H s z y v_y) -
            deriv (fun r ↦ parametrix C N r x z (H s z y v_y)) τ :=
        funext fun z ↦ eq_sub_of_add_eq' (hpt_pde z)
      rw [hsub]
      exact hrem_int.sub hF'_int
    rw [← integral_sub hrem_int hlap_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ eq_sub_of_add_eq (hpt_pde z))
  rwa [hEq_val] at hcomp_deriv

end SpatialHeatEq

end TauCeti

end
