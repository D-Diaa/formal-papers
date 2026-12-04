module

public import PaperLib.Analysis.CompressibleNavierStokes.BreschDesjardins
public import PaperLib.Analysis.CompressibleNavierStokes.ViscousShock.Wave

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Admissible Cauchy Closure, Viscous Shock Solutions, Cavitation, and Hyperbolic Rescaling

This module establishes closure laws, global smooth Cauchy-problem witnesses, inviscid cavitation
obstructions, and hyperbolic spacetime rescaling for the one-dimensional barotropic compressible
Navier–Stokes system in Lagrangian mass coordinates with polytropic pressure
$p_\gamma(v) = v^{-\gamma}$ and degenerate viscosity $b_{\gamma,\alpha}(v) = \gamma v^{-\alpha}$.

We prove that admissible smooth non-vacuum initial data (`IsAdmissibleLagrangianNSInitialData`) is
closed under composite-wave superpositions, compactly supported smooth perturbations, and positive
spatial dilations $y \mapsto \mu y$ ($\mu > 0$). We construct unconditional global smooth Cauchy
solutions (`IsGlobalSmoothLagrangianNSSolution`) from constant positive equilibria across all
$(\gamma, \alpha, \nu) \in \mathbb{R}^3$ and from non-constant smooth viscous $1$-shock waves across
$\gamma > 1, \alpha > 0, \nu > 0$, while refuting global regularity at $(\gamma, \alpha, \nu) =
(0, \alpha, 0)$ via finite-time cavitation from compactly supported smooth velocity data. Finally,
we prove hyperbolic spacetime rescaling $(\tau, y) \mapsto (\mu \tau, \mu y)$ of global smooth
Cauchy solutions and deduce two-way equivalence between viscosity $\nu > 0$ and unit viscosity
$\nu = 1$ for `LagrangianNSGlobalRegularityAt`.

## Main declarations

- `CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_superposition`,
  `CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_of_hasCompactSupport_sub`,
  `CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_comp_mul`
- `CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_const`,
  `CompressibleNavierStokes.isGlobalSmoothLagrangianNSSolution_const`,
  `CompressibleNavierStokes.hasGlobalSmoothLagrangianNSSolutionAt_const`
- `CompressibleNavierStokes.satisfiesLagrangianNavierStokes_viscousShockWave`,
  `CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_viscousShockWave`,
  `CompressibleNavierStokes.isGlobalSmoothLagrangianNSSolution_viscousShockWave`,
  `CompressibleNavierStokes.hasGlobalSmoothLagrangianNSSolutionAt_viscousShockWave`,
  `CompressibleNavierStokes.exists_nonconst_viscousShock_hasGlobalSmoothSolutionAt`
- `CompressibleNavierStokes.not_lagrangianNSGlobalRegularityAt_zero_visc`,
  `CompressibleNavierStokes.exists_not_lagrangianNSGlobalRegularityAt`
- `CompressibleNavierStokes.isGlobalSmoothLagrangianNSSolution_comp_mul`,
  `CompressibleNavierStokes.isGlobalSmoothLagrangianNSSolution_rescale_unit_visc`,
  `CompressibleNavierStokes.hasGlobalSmoothLagrangianNSSolutionAt_comp_mul`,
  `CompressibleNavierStokes.lagrangianNSGlobalRegularityAt_iff_one`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section AdmissibleDataClosure

/-- Composite-wave superposition closure: if $(v_1, u_1)$ is admissible smooth non-vacuum initial
data connecting $(v_-, u_-)$ to $(v_m, u_m)$, $(v_2, u_2)$ is admissible smooth non-vacuum initial
data connecting $(v_m, u_m)$ to $(v_+, u_+)$, and $v_1 + v_2 - v_m$ is uniformly bounded away from
vacuum, then $(v_1 + v_2 - v_m, u_1 + u_2 - u_m)$ is admissible smooth non-vacuum initial data
connecting $(v_-, u_-)$ to $(v_+, u_+)$. -/
theorem isAdmissibleLagrangianNSInitialData_superposition
    {v_minus u_minus v_m u_m v_plus u_plus : ℝ} {v₁ u₁ v₂ u₂ : ℝ → ℝ}
    (h₁ : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_m u_m v₁ u₁)
    (h₂ : IsAdmissibleLagrangianNSInitialData v_m u_m v_plus u_plus v₂ u₂)
    (hpos : ∃ c₀ > 0, ∀ x : ℝ, c₀ ≤ v₁ x + v₂ x - v_m) :
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus
      (fun x ↦ v₁ x + v₂ x - v_m) (fun x ↦ u₁ x + u₂ x - u_m) := by
  rw [isAdmissibleLagrangianNSInitialData_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hv_minus, _, hv₁_cd, hu₁_cd, ⟨_, _, C₁, hC₁, hbd₁⟩, hv₁_m, hu₁_m, hderiv₁⟩
  rcases h₂ with ⟨_, hv_plus, hv₂_cd, hu₂_cd, ⟨_, _, C₂, hC₂, hbd₂⟩, hv₂_m, hu₂_m, hderiv₂⟩
  obtain ⟨c₀, hc₀, hlow⟩ := hpos
  refine ⟨hv_minus, hv_plus, (hv₁_cd.add hv₂_cd).sub contDiff_const,
    (hu₁_cd.add hu₂_cd).sub contDiff_const,
    ⟨c₀, hc₀, C₁ + C₂ + |v_m|, by positivity,
      fun x ↦ ⟨hlow x, by linarith [(hbd₁ x).2, (hbd₂ x).2, neg_abs_le v_m]⟩⟩,
    matchesHalfLineLp_superposition hv₁_m hv₂_m,
    matchesHalfLineLp_superposition hu₁_m hu₂_m, fun k hk ↦ ?_⟩
  obtain ⟨hv₁_2, hv₁_top, hu₁_2, hu₁_top⟩ := hderiv₁ k hk
  obtain ⟨hv₂_2, hv₂_top, hu₂_2, hu₂_top⟩ := hderiv₂ k hk
  have hid : ∀ {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ),
      iteratedDeriv k (fun x ↦ f x + g x - c) = iteratedDeriv k f + iteratedDeriv k g := by
    intro f g hf hg c
    ext x
    rw [iteratedDeriv_fun_sub ((hf.add hg).of_le (by simp)).contDiffAt contDiffAt_const,
      iteratedDeriv_fun_add (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,
      iteratedDeriv_const]
    simp only [Nat.ne_zero_of_lt hk, ite_false, sub_zero]; rfl
  rw [hid hv₁_cd hv₂_cd v_m, hid hu₁_cd hu₂_cd u_m]
  exact ⟨hv₁_2.add hv₂_2, hv₁_top.add hv₂_top, hu₁_2.add hu₂_2, hu₁_top.add hu₂_top⟩

/-- Smooth compact-perturbation closure: if $(v_{\mathrm{ref}}, u_{\mathrm{ref}})$ is admissible
smooth non-vacuum initial data connecting $(v_-, u_-)$ to $(v_+, u_+)$ and $(v_0, u_0)$ is a smooth
uniformly positive modification such that $v_0 - v_{\mathrm{ref}}$ and $u_0 - u_{\mathrm{ref}}$ are
compactly supported, then $(v_0, u_0)$ is also admissible smooth non-vacuum initial data connecting
$(v_-, u_-)$ to $(v_+, u_+)$. -/
theorem isAdmissibleLagrangianNSInitialData_of_hasCompactSupport_sub
    {v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ v_ref u_ref : ℝ → ℝ}
    (href : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v_ref u_ref)
    (hv₀_cd : ContDiff ℝ ∞ v₀) (hu₀_cd : ContDiff ℝ ∞ u₀)
    (hpos : ∃ c₀ > 0, ∀ x : ℝ, c₀ ≤ v₀ x)
    (hv_cs : HasCompactSupport (fun x ↦ v₀ x - v_ref x))
    (hu_cs : HasCompactSupport (fun x ↦ u₀ x - u_ref x)) :
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ := by
  rw [isAdmissibleLagrangianNSInitialData_iff] at href ⊢
  rcases href with ⟨hv_minus, hv_plus, hvr_cd, hur_cd, ⟨_, _, Cr, hCr, hbdr⟩,
    hvr_m, hur_m, hderivr⟩
  obtain ⟨c₀, hc₀, hlow⟩ := hpos
  let dv : ℝ → ℝ := fun x ↦ v₀ x - v_ref x
  let du : ℝ → ℝ := fun x ↦ u₀ x - u_ref x
  have hdv_cd : ContDiff ℝ ∞ dv := hv₀_cd.sub hvr_cd
  have hdu_cd : ContDiff ℝ ∞ du := hu₀_cd.sub hur_cd
  obtain ⟨B_dv, hB_dv⟩ := hdv_cd.continuous.bounded_above_of_compact_support hv_cs
  refine ⟨hv_minus, hv_plus, hv₀_cd, hu₀_cd,
    ⟨c₀, hc₀, Cr + max B_dv 0, by linarith [le_max_right B_dv 0], fun x ↦ ⟨hlow x, ?_⟩⟩,
    matchesHalfLineLp_of_hasCompactSupport_sub hvr_m hdv_cd.continuous hv_cs,
    matchesHalfLineLp_of_hasCompactSupport_sub hur_m hdu_cd.continuous hu_cs, fun k hk ↦ ?_⟩
  · have hnx := hB_dv x
    rw [Real.norm_eq_abs] at hnx
    have hv_eq : v₀ x = v_ref x + dv x := by dsimp only [dv]; ring
    rw [hv_eq]
    linarith [(hbdr x).2, le_abs_self (dv x), le_max_left B_dv 0]
  · obtain ⟨hvr_2, hvr_top, hur_2, hur_top⟩ := hderivr k hk
    have hdvk_cont : Continuous (iteratedDeriv k dv) := hdv_cd.continuous_iteratedDeriv k (by simp)
    have hduk_cont : Continuous (iteratedDeriv k du) := hdu_cd.continuous_iteratedDeriv k (by simp)
    have hdvk_cs := hasCompactSupport_iteratedDeriv hv_cs k
    have hduk_cs := hasCompactSupport_iteratedDeriv hu_cs k
    have hv_id : iteratedDeriv k v₀ = iteratedDeriv k v_ref + iteratedDeriv k dv := by
      have hv_sum : v₀ = fun x ↦ v_ref x + dv x := by ext x; dsimp only [dv]; ring
      ext x
      rw [hv_sum, iteratedDeriv_fun_add (hvr_cd.of_le (by simp)).contDiffAt
        (hdv_cd.of_le (by simp)).contDiffAt]; rfl
    have hu_id : iteratedDeriv k u₀ = iteratedDeriv k u_ref + iteratedDeriv k du := by
      have hu_sum : u₀ = fun x ↦ u_ref x + du x := by ext x; dsimp only [du]; ring
      ext x
      rw [hu_sum, iteratedDeriv_fun_add (hur_cd.of_le (by simp)).contDiffAt
        (hdu_cd.of_le (by simp)).contDiffAt]; rfl
    rw [hv_id, hu_id]
    exact ⟨hvr_2.add (hdvk_cont.memLp_of_hasCompactSupport hdvk_cs),
      hvr_top.add (hdvk_cont.memLp_top_of_hasCompactSupport hdvk_cs volume),
      hur_2.add (hduk_cont.memLp_of_hasCompactSupport hduk_cs),
      hur_top.add (hduk_cont.memLp_top_of_hasCompactSupport hduk_cs volume)⟩

end AdmissibleDataClosure

section HyperbolicRescaling

/-- Spatial dilation invariance of `IsAdmissibleLagrangianNSInitialData` under $y \mapsto \mu y$ for
$\mu > 0$. -/
theorem isAdmissibleLagrangianNSInitialData_comp_mul
    {μ v_minus u_minus v_plus u_plus : ℝ} (hμ : 0 < μ) {v₀ u₀ : ℝ → ℝ}
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus
      (fun y ↦ v₀ (μ * y)) (fun y ↦ u₀ (μ * y)) := by
  rw [isAdmissibleLagrangianNSInitialData_iff] at hadm ⊢
  rcases hadm with ⟨hv_minus, hv_plus, hv₀_cd, hu₀_cd, ⟨c₀, hc₀, C₀, hC₀, hbd⟩,
    hv_m, hu_m, hderiv⟩
  refine ⟨hv_minus, hv_plus, hv₀_cd.comp (contDiff_const.mul contDiff_id),
    hu₀_cd.comp (contDiff_const.mul contDiff_id), ⟨c₀, hc₀, C₀, hC₀, fun y ↦ hbd (μ * y)⟩,
    matchesHalfLineLp_comp_mul hμ hv_m, matchesHalfLineLp_comp_mul hμ hu_m, fun k hk ↦ ?_⟩
  obtain ⟨hv_2, hv_top, hu_2, hu_top⟩ := hderiv k hk
  rw [iteratedDeriv_comp_const_mul (hv₀_cd.of_le (by simp)) μ,
    iteratedDeriv_comp_const_mul (hu₀_cd.of_le (by simp)) μ]
  have hsc : ∀ {g : ℝ → ℝ} {p : ℝ≥0∞}, MemLp g p volume →
      MemLp (fun y ↦ μ ^ k * g (μ * y)) p volume := fun {g p} hg ↦ by
    have hg' : MemLp (fun y ↦ g (μ * y)) p volume := by
      simpa using memLp_comp_mul_left_restrict hμ MeasurableSet.univ (fun _ ↦ Iff.rfl)
        (hg.restrict univ)
    exact hg'.const_mul (μ ^ k)
  exact ⟨hsc hv_2, hsc hv_top, hsc hu_2, hsc hu_top⟩

/-- Hyperbolic spacetime rescaling $(\tau, y) \mapsto (\mu \tau, \mu y)$ ($\mu > 0$) preserves
`IsGlobalSmoothLagrangianNSSolution` while mapping viscosity $\nu$ to $\nu / \mu$. -/
theorem isGlobalSmoothLagrangianNSSolution_comp_mul
    {γ α ν μ v_minus u_minus v_plus u_plus : ℝ} (hμ : 0 < μ) {v₀ u₀ : ℝ → ℝ}
    {v u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u) :
    IsGlobalSmoothLagrangianNSSolution γ α (ν / μ) v_minus u_minus v_plus u_plus
      (fun y ↦ v₀ (μ * y)) (fun y ↦ u₀ (μ * y))
      (fun p ↦ v (μ * p.1, μ * p.2)) (fun p ↦ u (μ * p.1, μ * p.2)) := by
  rw [isGlobalSmoothLagrangianNSSolution_iff] at hsol ⊢
  rcases hsol with ⟨hv_sm, hu_sm, hpde, hv0, hu0, hslab, hl2, hderiv⟩
  let scale : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ * p.1, μ * p.2)
  have hscale_cd : ContDiff ℝ ∞ scale :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hmaps_cl : MapsTo scale closedUpperHalfPlane closedUpperHalfPlane := fun p hp ↦
    mem_closedUpperHalfPlane_iff.mpr (mul_nonneg hμ.le (mem_closedUpperHalfPlane_iff.mp hp))
  let S := (ENNReal.ofReal μ⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal).toReal + 1
  have hS1 : 1 ≤ S := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hfac_lt : ENNReal.ofReal μ⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hfac_le : ENNReal.ofReal μ⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal ≤ ENNReal.ofReal S := by
    rw [ENNReal.le_ofReal_iff_toReal_le hfac_lt.ne hS_pos.le]; dsimp only [S]; linarith
  refine ⟨hv_sm.comp hscale_cd.contDiffOn hmaps_cl, hu_sm.comp hscale_cd.contDiffOn hmaps_cl,
    satisfiesLagrangianNavierStokes_comp_mul hμ hpde,
    fun y ↦ by simp only [mul_zero]; exact hv0 (μ * y),
    fun y ↦ by simp only [mul_zero]; exact hu0 (μ * y),
    fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT k hk ↦ ?_⟩
  · obtain ⟨c_T, hc_T, C_T, hC_T, hbd⟩ := hslab (μ * T) (mul_nonneg hμ.le hT)
    exact ⟨c_T, hc_T, C_T, hC_T, fun τ hτ y ↦
      hbd (μ * τ) ⟨mul_nonneg hμ.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hμ.le⟩ (μ * y)⟩
  · obtain ⟨M_T, hM_T, hbd_l2⟩ := hl2 (μ * T) (mul_nonneg hμ.le hT)
    refine ⟨S * M_T, mul_pos hS_pos hM_T, fun τ hτ ↦ ?_⟩
    obtain ⟨hvm, hvln, hvrn, hum, huln, hurn⟩ :=
      hbd_l2 (μ * τ) ⟨mul_nonneg hμ.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hμ.le⟩
    have hbound_scale : ∀ {s : Set ℝ} (hs : MeasurableSet s)
        (hpre : ∀ y : ℝ, μ * y ∈ s ↔ y ∈ s) {g : ℝ → ℝ},
        eLpNorm g 2 (volume.restrict s) ≤ ENNReal.ofReal M_T →
        eLpNorm (fun y ↦ g (μ * y)) 2 (volume.restrict s) ≤ ENNReal.ofReal (S * M_T) := by
      intro s hs hpre g hgn
      rw [eLpNorm_comp_mul_left_restrict_eq hμ hs hpre g 2, ENNReal.ofReal_mul hS_pos.le]
      exact mul_le_mul' hfac_le hgn
    have hIic : ∀ y : ℝ, μ * y ∈ Iic (0 : ℝ) ↔ y ∈ Iic (0 : ℝ) := fun y ↦ by
      simpa only [mem_Iic, mul_zero] using mul_le_mul_iff_right₀ hμ (b := y) (c := 0)
    exact ⟨matchesHalfLineLp_comp_mul hμ hvm,
      hbound_scale measurableSet_Iic hIic hvln,
      hbound_scale measurableSet_Ici (fun _ ↦ mul_nonneg_iff_of_pos_left hμ) hvrn,
      matchesHalfLineLp_comp_mul hμ hum,
      hbound_scale measurableSet_Iic hIic huln,
      hbound_scale measurableSet_Ici (fun _ ↦ mul_nonneg_iff_of_pos_left hμ) hurn⟩
  · obtain ⟨M_Tk, hM_Tk, hdk⟩ := hderiv (μ * T) (mul_nonneg hμ.le hT) k hk
    refine ⟨μ ^ k * (S * M_Tk), mul_pos (pow_pos hμ k) (mul_pos hS_pos hM_Tk), fun τ hτ ↦ ?_⟩
    have ht_mem : μ * τ ∈ Icc 0 (μ * T) :=
      ⟨mul_nonneg hμ.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hμ.le⟩
    obtain ⟨_, hv_2n, hv_sup, _, hu_2n, hu_sup⟩ := hdk (μ * τ) ht_mem
    rw [iteratedDeriv_comp_const_mul
        ((contDiff_snd_slice_closedUpperHalfPlane hv_sm ht_mem.1).of_le (by simp)) μ,
      iteratedDeriv_comp_const_mul
        ((contDiff_snd_slice_closedUpperHalfPlane hu_sm ht_mem.1).of_le (by simp)) μ]
    have hscale_univ : ∀ {g : ℝ → ℝ}, eLpNorm g 2 volume ≤ ENNReal.ofReal M_Tk →
        eLpNorm (fun y ↦ μ ^ k * g (μ * y)) 2 volume ≤ ENNReal.ofReal (μ ^ k * (S * M_Tk)) := by
      intro g hgn
      have hsmul : (fun y ↦ μ ^ k * g (μ * y)) = (μ ^ k) • (fun y ↦ g (μ * y)) := rfl
      rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (pow_pos hμ k),
        ENNReal.ofReal_mul (pow_pos hμ k).le]
      have heq := eLpNorm_comp_mul_left_restrict_eq hμ MeasurableSet.univ (fun _ ↦ Iff.rfl) g 2
      rw [Measure.restrict_univ] at heq
      rw [heq, ENNReal.ofReal_mul hS_pos.le]
      exact mul_le_mul' le_rfl (mul_le_mul' hfac_le hgn)
    have hsup_scale {g : ℝ → ℝ} (hsup : ∀ y : ℝ, |g y| ≤ M_Tk) (y : ℝ) :
        |μ ^ k * g (μ * y)| ≤ μ ^ k * (S * M_Tk) := by
      rw [abs_mul, abs_of_pos (pow_pos hμ k)]
      exact mul_le_mul_of_nonneg_left
        ((hsup (μ * y)).trans (le_mul_of_one_le_left hM_Tk.le hS1)) (pow_pos hμ k).le
    have hv_2sn := hscale_univ hv_2n
    have hu_2sn := hscale_univ hu_2n
    exact ⟨lt_of_le_of_lt hv_2sn ENNReal.ofReal_lt_top, hv_2sn, hsup_scale hv_sup,
      lt_of_le_of_lt hu_2sn ENNReal.ofReal_lt_top, hu_2sn, hsup_scale hu_sup⟩

/-- Unit-viscosity normalization under hyperbolic rescaling $(\tau, y) = (t/\nu, x/\nu)$ for
$\nu > 0$: every viscosity-$\nu$ global smooth Cauchy solution $(v, u)$ induces a unit-viscosity
($\nu = 1$) global smooth Cauchy solution $(\tau, y) \mapsto (v(\nu \tau, \nu y), u(\nu \tau,
\nu y))$. -/
theorem isGlobalSmoothLagrangianNSSolution_rescale_unit_visc
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} (hν : 0 < ν) {v₀ u₀ : ℝ → ℝ}
    {v u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u) :
    IsGlobalSmoothLagrangianNSSolution γ α 1 v_minus u_minus v_plus u_plus
      (fun y ↦ v₀ (ν * y)) (fun y ↦ u₀ (ν * y))
      (fun p ↦ v (ν * p.1, ν * p.2)) (fun p ↦ u (ν * p.1, ν * p.2)) := by
  simpa only [div_self hν.ne'] using isGlobalSmoothLagrangianNSSolution_comp_mul hν hsol

/-- Hyperbolic spacetime rescaling $(\tau, y) \mapsto (\mu \tau, \mu y)$ ($\mu > 0$) maps Cauchy
solvability at viscosity $\nu$ for $(v_0, u_0)$ to Cauchy solvability at viscosity $\nu / \mu$ for
$(v_0(\mu \cdot), u_0(\mu \cdot))$. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_comp_mul
    {γ α ν μ v_minus u_minus v_plus u_plus : ℝ} (hμ : 0 < μ) {v₀ u₀ : ℝ → ℝ}
    (hsol : HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α (ν / μ) v_minus u_minus v_plus u_plus
      (fun y ↦ v₀ (μ * y)) (fun y ↦ u₀ (μ * y)) := by
  rw [hasGlobalSmoothLagrangianNSSolutionAt_iff] at hsol ⊢
  obtain ⟨v, u, hvu⟩ := hsol
  exact ⟨fun p ↦ v (μ * p.1, μ * p.2), fun p ↦ u (μ * p.1, μ * p.2),
    isGlobalSmoothLagrangianNSSolution_comp_mul hμ hvu⟩

/-- Equivalence with unit viscosity: for every $\nu > 0$, parameterized global Lagrangian regularity
holds at $(\gamma, \alpha, \nu)$ if and only if it holds at $(\gamma, \alpha, 1)$. -/
theorem lagrangianNSGlobalRegularityAt_iff_one {γ α ν : ℝ} (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt γ α ν ↔ LagrangianNSGlobalRegularityAt γ α 1 := by
  rw [lagrangianNSGlobalRegularityAt_iff, lagrangianNSGlobalRegularityAt_iff]
  constructor
  · intro hReg v_minus u_minus v_plus u_plus v₀ u₀ hadm
    have hsol := hReg v_minus u_minus v_plus u_plus (fun x ↦ v₀ (ν⁻¹ * x)) (fun x ↦ u₀ (ν⁻¹ * x))
      (isAdmissibleLagrangianNSInitialData_comp_mul (inv_pos.mpr hν) hadm)
    simpa only [div_self hν.ne', inv_mul_cancel_left₀ hν.ne'] using
      hasGlobalSmoothLagrangianNSSolutionAt_comp_mul hν hsol
  · intro hReg1 v_minus u_minus v_plus u_plus v₀ u₀ hadm
    have hsol := hReg1 v_minus u_minus v_plus u_plus (fun y ↦ v₀ (ν * y)) (fun y ↦ u₀ (ν * y))
      (isAdmissibleLagrangianNSInitialData_comp_mul hν hadm)
    simpa only [div_inv_eq_mul, one_mul, mul_inv_cancel_left₀ hν.ne'] using
      hasGlobalSmoothLagrangianNSSolutionAt_comp_mul (inv_pos.mpr hν) hsol

end HyperbolicRescaling

section EquilibriaViscousShocksAndCavitation

/-- Every constant positive equilibrium state $(v_*, u_*)$ with $v_* > 0$ defines admissible smooth
non-vacuum initial data connecting $(v_*, u_*)$ to itself. -/
theorem isAdmissibleLagrangianNSInitialData_const {v_star : ℝ} (hv : 0 < v_star) (u_star : ℝ) :
    IsAdmissibleLagrangianNSInitialData v_star u_star v_star u_star
      (fun _ ↦ v_star) (fun _ ↦ u_star) := by
  rw [isAdmissibleLagrangianNSInitialData_iff]
  refine ⟨hv, hv, contDiff_const, contDiff_const,
    ⟨v_star, hv, v_star, hv, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    matchesHalfLineLp_const 2 v_star, matchesHalfLineLp_const 2 u_star, fun k hk ↦ ?_⟩
  have hck (c : ℝ) : iteratedDeriv k (fun _ : ℝ ↦ c) = 0 :=
    funext fun _ ↦ by simp only [iteratedDeriv_const, Nat.ne_zero_of_lt hk, ite_false]; rfl
  rw [hck v_star, hck u_star]
  exact ⟨MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero⟩

/-- Every constant positive state $(v_*, u_*)$ ($v_* > 0$) is a global smooth positive Cauchy
solution on $\overline{\mathbb{R}_+^2}$ for all $(\gamma, \alpha, \nu) \in \mathbb{R}^3$. -/
theorem isGlobalSmoothLagrangianNSSolution_const (γ α ν : ℝ) {v_star : ℝ} (hv : 0 < v_star)
    (u_star : ℝ) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_star u_star v_star u_star
      (fun _ ↦ v_star) (fun _ ↦ u_star) (fun _ ↦ v_star) (fun _ ↦ u_star) := by
  rw [isGlobalSmoothLagrangianNSSolution_iff]
  refine ⟨contDiffOn_const, contDiffOn_const,
    satisfiesLagrangianNavierStokes_const γ α ν hv u_star, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ ↦ ⟨v_star, hv, max v_star (|u_star| + 1), lt_of_lt_of_le hv (le_max_left _ _),
      fun _ _ _ ↦ ⟨le_rfl, le_max_left _ _, (by linarith : |u_star| ≤ |u_star| + 1).trans
        (le_max_right _ _)⟩⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ ⟨matchesHalfLineLp_const 2 v_star, by simp, by simp,
      matchesHalfLineLp_const 2 u_star, by simp, by simp⟩⟩,
    fun _ _ k hk ↦ ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩⟩
  have hck (c : ℝ) : iteratedDeriv k (fun _ : ℝ ↦ c) = 0 :=
    funext fun _ ↦ by simp only [iteratedDeriv_const, Nat.ne_zero_of_lt hk, ite_false]; rfl
  rw [hck v_star, hck u_star]
  exact ⟨MemLp.zero, by simp, fun _ ↦ by simp, MemLp.zero, by simp, fun _ ↦ by simp⟩

/-- Unconditional Cauchy solvability for every constant positive equilibrium state $(v_*, u_*)$. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_const (γ α ν : ℝ) {v_star : ℝ} (hv : 0 < v_star)
    (u_star : ℝ) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_star u_star v_star u_star
      (fun _ ↦ v_star) (fun _ ↦ u_star) :=
  (hasGlobalSmoothLagrangianNSSolutionAt_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨_, _, isGlobalSmoothLagrangianNSSolution_const γ α ν hv u_star⟩

/-- The spacetime viscous $1$-shock travelling wave $(v_{\mathrm{sh}}, u_{\mathrm{sh}})$ solves the
physical Lagrangian Navier–Stokes system on $\mathbb{R}_+^2$ for $\gamma > 0, \alpha > 0, \nu > 0$,
and $0 < v_+ < v_-$. -/
theorem satisfiesLagrangianNavierStokes_viscousShockWave {γ α ν v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hν : 0 < ν) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν
      (viscousShockWaveVolume γ α ν v_minus v_plus)
      (viscousShockWaveVelocity γ α ν v_minus u_minus v_plus) := by
  rw [satisfiesLagrangianNavierStokes_iff]
  exact ⟨(contDiff_viscousShockWaveVolume hγ hα hvp hvm ν).contDiffOn,
    (contDiff_viscousShockWaveVelocity hγ hα hvp hvm ν u_minus).contDiffOn,
    fun p _ ↦ hvp.trans (viscousShockWaveVolume_mem_Ioo hγ hα hvp hvm ν p).1,
    fun p _ ↦ viscousShockWave_mass_pde hγ hα hvp hvm ν u_minus p,
    fun p _ ↦ viscousShockWave_momentum_pde hγ hα hν hvp hvm u_minus p⟩

/-- Along the compressive $1$-shock curve ($\gamma > 1, \alpha > 0, \nu > 0$), the initial trace of
the viscous $1$-shock travelling wave is admissible smooth non-vacuum initial data connecting
$(v_-, u_-)$ and $(v_+, u_+)$. -/
theorem isAdmissibleLagrangianNSInitialData_viscousShockWave
    {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    (hshock : IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus)
    (hα : 0 < α) (hν : 0 < ν) :
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus
      (fun x ↦ viscousShockWaveVolume γ α ν v_minus v_plus (0, x))
      (fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (0, x)) := by
  rw [isOnLagrangianShockCurve1_iff] at hshock
  rcases hshock with ⟨hγ1, hvp, hvm, rfl⟩
  have hγ : 0 < γ := zero_lt_one.trans hγ1
  have hadm1 : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus
      (lagrangianShockVelocity1 γ v_minus u_minus v_plus)
      (viscousShockVolume γ α v_minus v_plus)
      (viscousShockVelocity γ α v_minus u_minus v_plus) := by
    rw [isAdmissibleLagrangianNSInitialData_iff]
    refine ⟨hvp.trans hvm, hvp, contDiff_viscousShockVolume hγ hα hvp hvm,
      contDiff_viscousShockVelocity hγ hα hvp hvm u_minus,
      ⟨v_plus, hvp, v_minus, hvp.trans hvm, fun ξ ↦
        ⟨(viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).1.le,
          (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).2.le⟩⟩,
      matchesHalfLineLp_two_viscousShockVolume hγ hα hvp hvm,
      matchesHalfLineLp_two_viscousShockVelocity hγ hα hvp hvm u_minus, fun k hk ↦ ?_⟩
    obtain ⟨hv2, hvtop⟩ := memLp_iteratedDeriv_viscousShockVolume hγ hα hvp hvm hk
    obtain ⟨hu2, hutop⟩ := memLp_iteratedDeriv_viscousShockVelocity hγ hα hvp hvm u_minus hk
    exact ⟨hv2, hvtop, hu2, hutop⟩
  have hdil := isAdmissibleLagrangianNSInitialData_comp_mul (inv_pos.mpr hν) hadm1
  have hv_eq : (fun y ↦ viscousShockVolume γ α v_minus v_plus (ν⁻¹ * y)) =
      fun x ↦ viscousShockWaveVolume γ α ν v_minus v_plus (0, x) := by
    ext x
    simp only [viscousShockWaveVolume_apply, mul_zero, sub_zero, div_eq_inv_mul]
  have hu_eq : (fun y ↦ viscousShockVelocity γ α v_minus u_minus v_plus (ν⁻¹ * y)) =
      fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (0, x) := by
    ext x
    simp only [viscousShockWaveVelocity_apply, mul_zero, sub_zero, div_eq_inv_mul]
  rwa [hv_eq, hu_eq] at hdil

/-- Along the compressive $1$-shock curve ($\gamma > 1, \alpha > 0, \nu > 0$), the spacetime viscous
$1$-shock travelling wave $(v_{\mathrm{sh}}, u_{\mathrm{sh}})$ is a global smooth positive Cauchy
solution on $\overline{\mathbb{R}_+^2}$. -/
theorem isGlobalSmoothLagrangianNSSolution_viscousShockWave
    {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    (hshock : IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus)
    (hα : 0 < α) (hν : 0 < ν) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus
      (fun x ↦ viscousShockWaveVolume γ α ν v_minus v_plus (0, x))
      (fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (0, x))
      (viscousShockWaveVolume γ α ν v_minus v_plus)
      (viscousShockWaveVelocity γ α ν v_minus u_minus v_plus) := by
  have hadm := isAdmissibleLagrangianNSInitialData_viscousShockWave hshock hα hν
  rw [isAdmissibleLagrangianNSInitialData_iff] at hadm
  rcases hadm with ⟨hvm_pos, _, hv₀_cd, hu₀_cd, _, hv₀_m, hu₀_m, hderiv₀⟩
  have hshock' := hshock
  rw [isOnLagrangianShockCurve1_iff] at hshock'
  rcases hshock' with ⟨hγ1, hvp, hvm, _⟩
  have hγ : 0 < γ := zero_lt_one.trans hγ1
  let σ₁ := lagrangianShockSpeed1 γ v_minus v_plus
  let v₀ : ℝ → ℝ := fun x ↦ viscousShockWaveVolume γ α ν v_minus v_plus (0, x)
  let u₀ : ℝ → ℝ := fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (0, x)
  let C_amp := max v_minus (|u_minus| + |σ₁| * (v_minus - v_plus))
  have hC_amp_pos : 0 < C_amp := lt_of_lt_of_le hvm_pos (le_max_left _ _)
  have hv_shift : ∀ t x : ℝ, viscousShockWaveVolume γ α ν v_minus v_plus (t, x) =
      v₀ (x - σ₁ * t) := fun t x ↦ by
    simp only [v₀, σ₁, viscousShockWaveVolume_apply, mul_zero, sub_zero]
  have hu_shift : ∀ t x : ℝ, viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, x) =
      u₀ (x - σ₁ * t) := fun t x ↦ by
    simp only [u₀, σ₁, viscousShockWaveVelocity_apply, mul_zero, sub_zero]
  have hv_abs : ∀ t x : ℝ, |viscousShockWaveVolume γ α ν v_minus v_plus (t, x)| ≤ C_amp := by
    intro t x
    have hmem := viscousShockWaveVolume_mem_Ioo hγ hα hvp hvm ν (t, x)
    rw [abs_of_pos (hvp.trans hmem.1)]
    exact hmem.2.le.trans (le_max_left _ _)
  have hu_abs : ∀ t x : ℝ,
      |viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, x)| ≤ C_amp := by
    intro t x
    have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ((x - σ₁ * t) / ν)
    have hsub_abs : |viscousShockVolume γ α v_minus v_plus ((x - σ₁ * t) / ν) - v_minus| ≤
        v_minus - v_plus := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hmem.2)]; linarith [hmem.1]
    have hle : |viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, x)| ≤
        |u_minus| + |σ₁| * (v_minus - v_plus) := by
      rw [viscousShockWaveVelocity_apply, viscousShockVelocity_apply]
      calc
        |u_minus - σ₁ * (viscousShockVolume γ α v_minus v_plus ((x - σ₁ * t) / ν) - v_minus)|
          ≤ |u_minus| +
              |σ₁ * (viscousShockVolume γ α v_minus v_plus ((x - σ₁ * t) / ν) - v_minus)| :=
            abs_sub _ _
        _ = |u_minus| +
              |σ₁| * |viscousShockVolume γ α v_minus v_plus ((x - σ₁ * t) / ν) - v_minus| := by
            rw [abs_mul]
        _ ≤ |u_minus| + |σ₁| * (v_minus - v_plus) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_abs (abs_nonneg _))
    exact hle.trans (le_max_right _ _)
  rw [isGlobalSmoothLagrangianNSSolution_iff]
  refine ⟨(contDiff_viscousShockWaveVolume hγ hα hvp hvm ν).contDiffOn,
    (contDiff_viscousShockWaveVelocity hγ hα hvp hvm ν u_minus).contDiffOn,
    satisfiesLagrangianNavierStokes_viscousShockWave hγ hα hν hvp hvm u_minus,
    fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ ↦ ⟨v_plus, hvp, C_amp, hC_amp_pos, fun t _ x ↦
      ⟨(viscousShockWaveVolume_mem_Ioo hγ hα hvp hvm ν (t, x)).1.le,
        (viscousShockWaveVolume_mem_Ioo hγ hα hvp hvm ν (t, x)).2.le.trans (le_max_left _ _),
        hu_abs t x⟩⟩,
    fun T hT ↦ ?_, fun T _ k hk ↦ ?_⟩
  · have hR : 0 ≤ |σ₁| * T := mul_nonneg (abs_nonneg _) hT
    obtain ⟨Mv, hMv_pos, hMv⟩ := exists_eLpNorm_two_comp_sub_halfLine_le hv₀_m hv₀_cd.continuous
      (hv_abs 0) hR
    obtain ⟨Mu, hMu_pos, hMu⟩ := exists_eLpNorm_two_comp_sub_halfLine_le hu₀_m hu₀_cd.continuous
      (hu_abs 0) hR
    refine ⟨max Mv Mu, lt_max_of_lt_left hMv_pos, fun t ht ↦ ?_⟩
    have hs : |σ₁ * t| ≤ |σ₁| * T := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    obtain ⟨hvm_s, hv_l, hv_r⟩ := hMv (σ₁ * t) hs
    obtain ⟨hum_s, hu_l, hu_r⟩ := hMu (σ₁ * t) hs
    simp_rw [hv_shift t, hu_shift t]
    exact ⟨hvm_s, hv_l.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      hv_r.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      hum_s, hu_l.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
      hu_r.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · obtain ⟨hv₀_2, _, hu₀_2, _⟩ := hderiv₀ k hk
    obtain ⟨Bv, hBv_pos, hBv⟩ := exists_abs_iteratedDeriv_viscousShockVolume_le hγ hα hvp hvm hk
    obtain ⟨Bu, hBu_pos, hBu⟩ :=
      exists_abs_iteratedDeriv_viscousShockVelocity_le hγ hα hvp hvm u_minus hk
    have hv₀_def : v₀ = fun y ↦ viscousShockVolume γ α v_minus v_plus (ν⁻¹ * y) := by
      ext y; simp only [v₀, viscousShockWaveVolume_apply, mul_zero, sub_zero, div_eq_inv_mul]
    have hu₀_def : u₀ = fun y ↦ viscousShockVelocity γ α v_minus u_minus v_plus (ν⁻¹ * y) := by
      ext y; simp only [u₀, viscousShockWaveVelocity_apply, mul_zero, sub_zero, div_eq_inv_mul]
    have hv₀_sup : ∀ z : ℝ, |iteratedDeriv k v₀ z| ≤ (ν⁻¹) ^ k * Bv := fun z ↦ by
      rw [hv₀_def, iteratedDeriv_comp_const_mul
          ((contDiff_viscousShockVolume hγ hα hvp hvm).of_le (by simp)) ν⁻¹,
        abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hν) k)]
      exact mul_le_mul_of_nonneg_left (hBv _) (pow_pos (inv_pos.mpr hν) k).le
    have hu₀_sup : ∀ z : ℝ, |iteratedDeriv k u₀ z| ≤ (ν⁻¹) ^ k * Bu := fun z ↦ by
      rw [hu₀_def, iteratedDeriv_comp_const_mul
          ((contDiff_viscousShockVelocity hγ hα hvp hvm u_minus).of_le (by simp)) ν⁻¹,
        abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hν) k)]
      exact mul_le_mul_of_nonneg_left (hBu _) (pow_pos (inv_pos.mpr hν) k).le
    let Nv := (eLpNorm (iteratedDeriv k v₀) 2 volume).toReal
    let Nu := (eLpNorm (iteratedDeriv k u₀) 2 volume).toReal
    let M_Tk := Nv + Nu + (ν⁻¹) ^ k * Bv + (ν⁻¹) ^ k * Bu + 1
    have hNv : 0 ≤ Nv := ENNReal.toReal_nonneg
    have hNu : 0 ≤ Nu := ENNReal.toReal_nonneg
    have h1 : 0 < (ν⁻¹) ^ k * Bv := mul_pos (pow_pos (inv_pos.mpr hν) k) hBv_pos
    have h2 : 0 < (ν⁻¹) ^ k * Bu := mul_pos (pow_pos (inv_pos.mpr hν) k) hBu_pos
    have hM_pos : 0 < M_Tk := by dsimp only [M_Tk]; linarith
    refine ⟨M_Tk, hM_pos, fun t _ ↦ ?_⟩
    have hv_id : iteratedDeriv k (fun y ↦ viscousShockWaveVolume γ α ν v_minus v_plus (t, y)) =
        (iteratedDeriv k v₀) ∘ (· - σ₁ * t) := by
      simp_rw [hv_shift t, iteratedDeriv_comp_sub_const]; rfl
    have hu_id : iteratedDeriv k
        (fun y ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, y)) =
        (iteratedDeriv k u₀) ∘ (· - σ₁ * t) := by
      simp_rw [hu_shift t, iteratedDeriv_comp_sub_const]; rfl
    have hv_norm : eLpNorm (iteratedDeriv k
        (fun y ↦ viscousShockWaveVolume γ α ν v_minus v_plus (t, y))) 2 volume =
        ENNReal.ofReal Nv := by
      rw [hv_id, eLpNorm_comp_measurePreserving hv₀_2.aestronglyMeasurable
        (measurePreserving_sub_right volume (σ₁ * t))]
      exact (ENNReal.ofReal_toReal hv₀_2.eLpNorm_ne_top).symm
    have hu_norm : eLpNorm (iteratedDeriv k
        (fun y ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, y))) 2 volume =
        ENNReal.ofReal Nu := by
      rw [hu_id, eLpNorm_comp_measurePreserving hu₀_2.aestronglyMeasurable
        (measurePreserving_sub_right volume (σ₁ * t))]
      exact (ENNReal.ofReal_toReal hu₀_2.eLpNorm_ne_top).symm
    have hv_le : ENNReal.ofReal Nv ≤ ENNReal.ofReal M_Tk :=
      ENNReal.ofReal_le_ofReal (by dsimp only [M_Tk]; linarith)
    have hu_le : ENNReal.ofReal Nu ≤ ENNReal.ofReal M_Tk :=
      ENNReal.ofReal_le_ofReal (by dsimp only [M_Tk]; linarith)
    refine ⟨?_, hv_norm.trans_le hv_le, fun x ↦ ?_, ?_, hu_norm.trans_le hu_le, fun x ↦ ?_⟩
    · rw [memLp_iff, hv_norm]; exact ENNReal.ofReal_lt_top
    · rw [hv_id]; exact (hv₀_sup (x - σ₁ * t)).trans (by dsimp only [M_Tk]; linarith)
    · rw [memLp_iff, hu_norm]; exact ENNReal.ofReal_lt_top
    · rw [hu_id]; exact (hu₀_sup (x - σ₁ * t)).trans (by dsimp only [M_Tk]; linarith)

/-- Cauchy solvability for viscous $1$-shock initial data along the compressive $1$-shock curve when
$\gamma > 1, \alpha > 0$, and $\nu > 0$. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_viscousShockWave
    {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    (hshock : IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus)
    (hα : 0 < α) (hν : 0 < ν) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus
      (fun x ↦ viscousShockWaveVolume γ α ν v_minus v_plus (0, x))
      (fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (0, x)) :=
  (hasGlobalSmoothLagrangianNSSolutionAt_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨_, _, isGlobalSmoothLagrangianNSSolution_viscousShockWave hshock hα hν⟩

/-- Non-constant viscous $1$-shock Cauchy witness across all $\gamma > 1, \alpha > 0$, and
$\nu > 0$: there exist distinct positive asymptotic end states and genuinely non-constant smooth
admissible initial data admitting a global smooth Lagrangian Navier–Stokes solution. -/
theorem exists_nonconst_viscousShock_hasGlobalSmoothSolutionAt {γ α ν : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ (v_minus u_minus v_plus u_plus : ℝ) (v₀ u₀ : ℝ → ℝ),
      v_plus ≠ v_minus ∧ v₀ 0 ≠ v₀ ν ∧
      IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ ∧
      HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ := by
  have hshock : IsOnLagrangianShockCurve1 γ 2 0 1 (lagrangianShockVelocity1 γ 2 0 1) :=
    (isOnLagrangianShockCurve1_iff γ 2 0 1 _).mpr ⟨hγ, zero_lt_one, one_lt_two, rfl⟩
  refine ⟨2, 0, 1, lagrangianShockVelocity1 γ 2 0 1,
    fun x ↦ viscousShockWaveVolume γ α ν 2 1 (0, x),
    fun x ↦ viscousShockWaveVelocity γ α ν 2 0 1 (0, x), by norm_num, ?_,
    isAdmissibleLagrangianNSInitialData_viscousShockWave hshock hα hν,
    hasGlobalSmoothLagrangianNSSolutionAt_viscousShockWave hshock hα hν⟩
  simp only [viscousShockWaveVolume_apply, mul_zero, sub_zero, zero_div, div_self hν.ne']
  exact (strictAnti_viscousShockVolume (zero_lt_one.trans hγ) hα zero_lt_one one_lt_two
    zero_lt_one).ne'

/-- Inviscid pressureless cavitation obstruction: at $(\gamma, \alpha, \nu) = (0, \alpha, 0)$,
smooth compactly supported velocity perturbations of $v_0 \equiv 1$ violate global positivity in
finite time, refuting `LagrangianNSGlobalRegularityAt 0 α 0` for every $\alpha \in \mathbb{R}$. -/
theorem not_lagrangianNSGlobalRegularityAt_zero_visc (α : ℝ) :
    ¬ LagrangianNSGlobalRegularityAt 0 α 0 := by
  intro hReg
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 2, by positivity, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hadm : IsAdmissibleLagrangianNSInitialData 1 0 1 0 (fun _ ↦ 1) b :=
    isAdmissibleLagrangianNSInitialData_of_hasCompactSupport_sub
      (isAdmissibleLagrangianNSInitialData_const zero_lt_one 0)
      contDiff_const hb_cd ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
      (by simp only [sub_self, ← Pi.zero_def]; exact HasCompactSupport.zero)
      (by simpa only [sub_zero] using b.hasCompactSupport)
  obtain ⟨v, u, hsol⟩ := hReg.exists_solution hadm
  rw [isGlobalSmoothLagrangianNSSolution_iff] at hsol
  rcases hsol with ⟨hv_sm, hu_sm, hpde, hv0, hu0, _⟩
  rw [satisfiesLagrangianNavierStokes_iff] at hpde
  rcases hpde with ⟨_, _, hv_pos, hmass, hmom⟩
  have hslice_cont {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w closedUpperHalfPlane) (x t : ℝ) :
      ContinuousOn (fun s ↦ w (s, x)) (Icc 0 t) :=
    hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ mem_closedUpperHalfPlane_iff.mpr hs.1
  have hslice_diff {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w closedUpperHalfPlane)
      (x : ℝ) {t s : ℝ} (hs : s ∈ Ioo 0 t) : DifferentiableAt ℝ (fun τ ↦ w (τ, x)) s :=
    ((hw.contDiffAt (Filter.mem_of_superset
      (isOpen_upperHalfPlane.mem_nhds (mem_upperHalfPlane_iff.mpr hs.1))
      fun _ hq ↦ mem_closedUpperHalfPlane_iff.mpr (mem_upperHalfPlane_iff.mp hq).le))
      |>.differentiableAt (by simp)).comp s (differentiableAt_id.prodMk (differentiableAt_const x))
  have hu_eq : ∀ t > 0, ∀ x : ℝ, u (t, x) = b x := fun t ht x ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s ↦ u (s, x)) ht (hslice_cont hu_sm x t)
      fun s hs ↦ (hslice_diff hu_sm x hs).differentiableWithinAt
    have hm := hmom (c, x) (mem_upperHalfPlane_iff.mpr hc.1)
    simp only [polytropicPressure_apply, neg_zero, Real.rpow_zero, deriv_const, add_zero,
      zero_mul] at hm
    rw [hm, hu0 x, sub_zero, eq_div_iff ht.ne', zero_mul, eq_comm, sub_eq_zero] at hslope
    exact hslope
  obtain ⟨x₁, _, hbslope⟩ := exists_deriv_eq_slope b (zero_lt_two : (0 : ℝ) < 2)
    hb_cd.continuous.continuousOn
    fun x _ ↦ (hb_cd.differentiable (by simp) x).differentiableWithinAt
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hb2 : b 2 = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; norm_num)
  have hdb : deriv b x₁ = -(1 / 2 : ℝ) := by rw [hbslope, hb0, hb2]; norm_num
  obtain ⟨c, hc, hvslope⟩ := exists_deriv_eq_slope (fun s ↦ v (s, x₁)) (by norm_num : (0 : ℝ) < 4)
    (hslice_cont hv_sm x₁ 4) fun s hs ↦ (hslice_diff hv_sm x₁ hs).differentiableWithinAt
  have hm := hmass (c, x₁) (mem_upperHalfPlane_iff.mpr hc.1)
  rw [funext (hu_eq c hc.1), hdb, sub_eq_zero] at hm
  rw [hm, hv0 x₁] at hvslope
  linarith [hv_pos (4, x₁) (mem_upperHalfPlane_iff.mpr (by norm_num : (0 : ℝ) < 4))]

/-- Non-tautology witness refuting `LagrangianNSGlobalRegularityAt` outside the viscous polytropic
regime. -/
theorem exists_not_lagrangianNSGlobalRegularityAt :
    ∃ γ α ν : ℝ, ¬ LagrangianNSGlobalRegularityAt γ α ν :=
  ⟨0, 1, 0, not_lagrangianNSGlobalRegularityAt_zero_visc 1⟩

end EquilibriaViscousShocksAndCavitation

end CompressibleNavierStokes
