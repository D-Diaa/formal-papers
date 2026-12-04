/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletSemigroup.CommutatorPotential

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Compactly Supported Cutoff Localization for the Heat Equation

This module proves the exact compactly supported smooth cutoff localization identity for classical
solutions of the heat equation on an open subset $\Omega$ of a finite-dimensional real inner
product space $E$: for $\eta \in C_c^\infty(\Omega)$ and a classical $C^{1,2}$ solution $v$ of
$\partial_t v = \Delta v$ on $(t_0, T) \times \Omega$ continuous up to $[t_0, T] \times \Omega$,
the localized function $\eta v$ satisfies
$$\eta(x) v(t, x) = (K_{t - t_0} \star (\eta v(t_0, \cdot)))(x) + P(\eta, v, t_0, t, x),$$
where $P$ is `TauCeti.PDE.cutoffCommutatorPotential` (imported from
`PaperLib.Analysis.PDE.DirichletSemigroup.CommutatorPotential` together with its off-support
$C^{1,3}$ regularity and caloric property).

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.PDE.cutoff_heat_identity`: exact cutoff localization identity for $\eta v$ on
  $[t_0, T] \times E$.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, Providence, RI, 2010, Section 2.3.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Ch. I; Ch. III,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), Springer, New
  York, Ch. 3; Ch. 6, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1, MR2744150.

## Tags

heat equation, cutoff localization, Green's identity, commutator potential, Cauchy potential
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Module Real Set TauCeti.PDE Topology
open scoped ContDiff Distributions Interval

section CutoffLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Private Helpers for Cutoff Support, Heat Kernel Derivatives, and Green's Identity -/

/-- The spatial commutator slice at elapsed time `τ` and integration time `s`. -/
private def commutatorIntegrand (η : E → ℝ) (v : ℝ → E → ℝ) (τ s : ℝ) (x : E) : ℝ :=
  (∫ y : E, TauCeti.heatKernel τ (x - y) * (Laplacian.laplacian η y * v s y)) -
    2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel τ) (x - y)) (gradient η y) * v s y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The heat kernel `(τ, z) ↦ K_τ(z)` is jointly continuous on `(0, ∞) × E`. -/
private lemma continuousOn_heatKernel_prod :
    ContinuousOn (fun q : ℝ × E ↦ TauCeti.heatKernel q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  simp_rw [TauCeti.heatKernel_apply]
  refine ContinuousOn.mul ?_ ?_
  · exact (continuousOn_const.mul continuousOn_fst).rpow_const fun q hq ↦
      Or.inl (mul_pos (by positivity) hq.1).ne'
  · exact Real.continuous_exp.comp_continuousOn
      (((continuousOn_snd.norm.pow 2).neg).div (continuousOn_const.mul continuousOn_fst)
        fun q hq ↦ (mul_pos (by positivity) hq.1).ne')

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of `y ↦ heatKernel τ (x - y)` at `y` equals `-gradient (heatKernel τ) (x - y)`. -/
private lemma gradient_heatKernel_sub {τ : ℝ} (x y : E) :
    gradient (fun z ↦ TauCeti.heatKernel τ (x - z)) y =
      -gradient (TauCeti.heatKernel τ) (x - y) := by
  have hd := ((TauCeti.contDiff_heatKernel (k := 1) τ).differentiable one_ne_zero
    (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  have hfd : fderiv ℝ (fun z ↦ TauCeti.heatKernel τ (x - z)) y =
      -fderiv ℝ (TauCeti.heatKernel τ) (x - y) := by
    change fderiv ℝ ((TauCeti.heatKernel τ : E → ℝ) ∘ fun z ↦ x - z) y = _
    rw [hd.fderiv]
    ext v
    simp
  rw [_root_.gradient, _root_.gradient, hfd, map_neg]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Explicit formula for the spatial gradient of the heat kernel:
`∇ K_τ(z) = -(2 τ)⁻¹ K_τ(z) • z`. -/
private lemma gradient_heatKernel_eq (τ : ℝ) (z : E) :
    gradient (TauCeti.heatKernel τ) z = (-(2 * τ)⁻¹ * TauCeti.heatKernel τ z) • z := by
  have hK : TauCeti.heatKernel τ = ((4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2)) •
      (exp ∘ fun w : E ↦ -(4 * τ)⁻¹ * ‖w‖ ^ 2) := funext fun w ↦ by
    rw [TauCeti.heatKernel_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    congr 2
    ring
  have hlin : HasGradientAt (fun w : E ↦ -(4 * τ)⁻¹ * ‖w‖ ^ 2)
      ((-(4 * τ)⁻¹) • ((2 : ℝ) • z)) z := by
    change HasFDerivAt _ (InnerProductSpace.toDual ℝ E _) z
    rw [map_smul]
    have hns : HasGradientAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • z) z := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) z
    exact hns.hasFDerivAt.const_mul _
  rw [hK, TauCeti.gradient_const_smul, ((Real.hasDerivAt_exp _).comp_hasGradientAt hlin).gradient]
  simp only [starRingEnd_apply, star_trivial, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    smul_smul]
  congr 1
  ring

/-- Spatial Green's second identity between `K_τ(x - ·)` and `η * v` when `η ∈ C_c^∞(Ω)` and
`v ∈ C²(Ω)`. -/
private lemma integral_laplacian_heatKernel_mul_cutoff {Ω : Set E} (hΩ : IsOpen Ω)
    {η v : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Ω) (hv : ContDiffOn ℝ 2 v Ω) {τ : ℝ} (x : E) :
    (∫ y : E, TauCeti.heatKernel τ (x - y) * (η y * Laplacian.laplacian v y)) -
      (∫ y : E, Laplacian.laplacian (TauCeti.heatKernel τ : E → ℝ) (x - y) * (η y * v y)) =
      (∫ y : E, TauCeti.heatKernel τ (x - y) * (Laplacian.laplacian η y * v y)) -
      2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel τ) (x - y)) (gradient η y) * v y := by
  let Kx : E → ℝ := fun y ↦ TauCeti.heatKernel τ (x - y)
  have hKx_inf : ContDiff ℝ ∞ Kx :=
    (TauCeti.contDiff_heatKernel (k := ∞) τ).comp (contDiff_const.sub contDiff_id)
  have hKx_cd : ContDiff ℝ 2 Kx := hKx_inf.of_le (by simp)
  have hη_cd : ContDiff ℝ 2 η := hη.of_le (by simp)
  let φ : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨fun y ↦ Kx y * η y, (hKx_inf.mul hη).of_le (by simp), hηc.mul_left,
    (tsupport_mul_subset_right (f := Kx) (g := η)).trans hη_supp⟩
  have hgreen := hv.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  have hL : ∫ y : E, Laplacian.laplacian (φ : E → ℝ) y * v y =
      ∫ y : E, (Kx y * (Laplacian.laplacian η y * v y) +
        2 * (inner ℝ (gradient Kx y) (gradient η y) * v y)) +
        Laplacian.laplacian Kx y * (η y * v y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      change Laplacian.laplacian (fun z ↦ Kx z * η z) y * v y = _
      rw [(hKx_cd.contDiffAt (x := y)).laplacian_fun_mul (hη_cd.contDiffAt (x := y))]
      ring)
  have hLap_int : Integrable (fun y : E ↦ Kx y * (Laplacian.laplacian η y * v y)) volume := by
    have hts : tsupport (fun y : E ↦ Kx y * (Laplacian.laplacian η y * v y)) ⊆ tsupport η :=
      closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦
          hy (TauCeti.tsupport_laplacian_subset η h)]) (isClosed_tsupport η)
    exact ((hKx_cd.continuous.continuousOn.mul
      (hη_cd.continuous_laplacian.continuousOn.mul hv.continuousOn)).continuous_of_tsupport_subset
        hΩ (hts.trans hη_supp)).integrable_of_hasCompactSupport
        ((HasCompactSupport.laplacian hηc).mul_right.mul_left)
  have hGrad_int : Integrable
      (fun y : E ↦ inner ℝ (gradient Kx y) (gradient η y) * v y) volume := by
    have hts : tsupport (fun y : E ↦ inner ℝ (gradient Kx y) (gradient η y) * v y) ⊆ tsupport η :=
      closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport hy, inner_zero_right, zero_mul])
        (isClosed_tsupport η)
    exact (((((hKx_cd.of_le one_le_two).continuous_gradient one_ne_zero).inner
      ((hη_cd.of_le one_le_two).continuous_gradient one_ne_zero)).continuousOn.mul
        hv.continuousOn).continuous_of_tsupport_subset hΩ (hts.trans hη_supp)
        ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηc ((subset_tsupport _).trans hts))
  have hKernelLap_int : Integrable (fun y : E ↦ Laplacian.laplacian Kx y * (η y * v y)) volume :=
    (hKx_cd.continuous_laplacian.mul (by simpa [smul_eq_mul] using
      (hv.contDiff_smul_of_tsupport_subset hΩ hη_cd.contDiffOn hη_supp).continuous)
      ).integrable_of_hasCompactSupport hηc.mul_right.mul_left
  have hLapGrad_int : Integrable (fun y : E ↦
      Kx y * (Laplacian.laplacian η y * v y) +
        2 * (inner ℝ (gradient Kx y) (gradient η y) * v y)) volume :=
    hLap_int.add (hGrad_int.const_mul 2)
  simp only [smul_eq_mul] at hgreen
  rw [hL, integral_add hLapGrad_int hKernelLap_int, integral_add hLap_int (hGrad_int.const_mul 2),
    integral_const_mul] at hgreen
  have hKernelLap_eq : ∫ y : E, Laplacian.laplacian Kx y * (η y * v y) =
      ∫ y : E, Laplacian.laplacian (TauCeti.heatKernel τ : E → ℝ) (x - y) * (η y * v y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [Kx]
      rw [congrFun (TauCeti.laplacian_comp_sub_left (TauCeti.heatKernel τ : E → ℝ) x) y])
  have hGrad_eq : ∫ y : E, inner ℝ (gradient Kx y) (gradient η y) * v y =
      -∫ y : E, inner ℝ (gradient (TauCeti.heatKernel τ) (x - y)) (gradient η y) * v y := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [Kx]
      rw [gradient_heatKernel_sub x y, inner_neg_left, neg_mul])
  have hRHS_eq : ∫ y : E, (φ : E → ℝ) y * Laplacian.laplacian v y =
      ∫ y : E, TauCeti.heatKernel τ (x - y) * (η y * Laplacian.laplacian v y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by simp [φ, Kx, mul_assoc])
  rw [hKernelLap_eq, hGrad_eq, hRHS_eq] at hgreen
  linarith

/-- For `η ∈ C_c^∞(Ω)` and `v ∈ C²(Ω)`, the heat convolution of `Δ(η v) - η Δv` equals
`commutatorIntegrand η v τ 0 x` (applied to the slice `v`). -/
private lemma heatCauchyPotential_commutator_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Ω) {v : ℝ → E → ℝ} {s : ℝ} (hv : ContDiffOn ℝ 2 (v s) Ω)
    {τ : ℝ} (hτ : 0 < τ) (x : E) :
    TauCeti.heatCauchyPotential
        (fun y ↦ -(Laplacian.laplacian η y * v s y + 2 * inner ℝ (gradient η y) (gradient (v s) y)))
        τ x = commutatorIntegrand η v τ s x := by
  have hη_cd : ContDiff ℝ 2 η := hη.of_le (by simp)
  let w : E → ℝ := fun y ↦ η y * v s y
  have hw_cd : ContDiff ℝ 2 w := by
    simpa [w, smul_eq_mul] using hv.contDiff_smul_of_tsupport_subset hΩ hη_cd.contDiffOn hη_supp
  let Kx : E → ℝ := fun y ↦ TauCeti.heatKernel τ (x - y)
  have hKx_inf : ContDiff ℝ ∞ Kx :=
    (TauCeti.contDiff_heatKernel (k := ∞) τ).comp (contDiff_const.sub contDiff_id)
  have hgreen_w : ∫ y : E, Laplacian.laplacian (TauCeti.heatKernel τ : E → ℝ) (x - y) * w y =
      ∫ y : E, TauCeti.heatKernel τ (x - y) * Laplacian.laplacian w y := by
    obtain ⟨χ, hχ_inf, -, hχ_one, hχ_cs, -⟩ :=
      hηc.mul_right.exists_contDiff_cutoff isOpen_univ (subset_univ _)
    let φ : 𝓓(⟨univ, isOpen_univ⟩, ℝ) := ⟨fun y ↦ χ y * Kx y,
      (hχ_inf.mul hKx_inf).of_le (by simp), hχ_cs.mul_right, subset_univ _⟩
    have hgw := hw_cd.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have hL_eq : ∀ y : E, Laplacian.laplacian (φ : E → ℝ) y * w y =
        Laplacian.laplacian (TauCeti.heatKernel τ : E → ℝ) (x - y) * w y := fun y ↦ by
      by_cases hy : y ∈ tsupport w
      · have hnhd : (φ : E → ℝ) =ᶠ[𝓝 y] Kx :=
          Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp (hχ_one hy)) fun z hz ↦ by
            have hχz : χ z = 1 := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hz)
            change χ z * Kx z = Kx z
            rw [hχz, one_mul]
        rw [(InnerProductSpace.laplacian_congr_nhds hnhd).self_of_nhds]
        exact congrArg (· * w y)
          (congrFun (TauCeti.laplacian_comp_sub_left (TauCeti.heatKernel τ : E → ℝ) x) y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hR_eq : ∀ y : E, (φ : E → ℝ) y * Laplacian.laplacian w y =
        TauCeti.heatKernel τ (x - y) * Laplacian.laplacian w y := fun y ↦ by
      by_cases hy : y ∈ tsupport w
      · have hχy : χ y = 1 :=
          Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ_one hy)))
        change χ y * Kx y * Laplacian.laplacian w y = _
        rw [hχy, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (TauCeti.tsupport_laplacian_subset w h)]
    simp only [smul_eq_mul] at hgw
    rwa [integral_congr_ae (ae_of_all _ hL_eq), integral_congr_ae (ae_of_all _ hR_eq)] at hgw
  have hg_eq : ∀ y : E,
      -(Laplacian.laplacian η y * v s y + 2 * inner ℝ (gradient η y) (gradient (v s) y)) =
        η y * Laplacian.laplacian (v s) y - Laplacian.laplacian w y := fun y ↦ by
    by_cases hy : y ∈ Ω
    · have hleib := (hη_cd.contDiffAt (x := y)).laplacian_fun_mul (hv.contDiffAt (hΩ.mem_nhds hy))
      dsimp only [w]
      rw [hleib, mul_comm (v s y)]
      ring
    · have hy_not : y ∉ tsupport η := fun h ↦ hy (hη_supp h)
      simp [w, image_eq_zero_of_notMem_tsupport hy_not, TauCeti.gradient_of_notMem_tsupport hy_not,
        image_eq_zero_of_notMem_tsupport fun h ↦ hy_not (TauCeti.tsupport_laplacian_subset η h),
        image_eq_zero_of_notMem_tsupport fun h ↦
          hy_not (tsupport_mul_subset_left (f := η) (g := v s)
            (TauCeti.tsupport_laplacian_subset (fun z ↦ η z * v s z) h))]
  have hSource_int : Integrable (fun y : E ↦ TauCeti.heatKernel τ (x - y) *
      (η y * Laplacian.laplacian (v s) y)) volume := by
    have hts : tsupport (fun y : E ↦ TauCeti.heatKernel τ (x - y) *
        (η y * Laplacian.laplacian (v s) y)) ⊆ tsupport η :=
      closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]) (isClosed_tsupport η)
    exact ((hKx_inf.continuous.continuousOn.mul (hη_cd.continuous.continuousOn.mul
      (hv.continuousOn_laplacian hΩ))).continuous_of_tsupport_subset hΩ
        (hts.trans hη_supp)).integrable_of_hasCompactSupport hηc.mul_right.mul_left
  have hLapW_int : Integrable (fun y : E ↦ TauCeti.heatKernel τ (x - y) *
      Laplacian.laplacian w y) volume :=
    (hKx_inf.continuous.mul hw_cd.continuous_laplacian).integrable_of_hasCompactSupport
      ((HasCompactSupport.laplacian hηc.mul_right).mul_left)
  rw [TauCeti.heatCauchyPotential_eq_convolution _ hτ x, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  rw [show (fun y : E ↦ TauCeti.heatKernel τ (x - y) *
      -(Laplacian.laplacian η y * v s y + 2 * inner ℝ (gradient η y) (gradient (v s) y))) =
      fun y : E ↦ TauCeti.heatKernel τ (x - y) * (η y * Laplacian.laplacian (v s) y) -
        TauCeti.heatKernel τ (x - y) * Laplacian.laplacian w y from
      funext fun y ↦ by rw [hg_eq y, mul_sub],
    integral_sub hSource_int hLapW_int, ← hgreen_w]
  exact integral_laplacian_heatKernel_mul_cutoff hΩ hη hηc hη_supp hv x

/-- Joint continuity in `(τ, s) ∈ (0, ∞) × [t₀, T]` of `commutatorIntegrand η v τ s x`. -/
private lemma continuousOn_commutator_kernel {t₀ T : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Ω)
    {v : ℝ → E → ℝ} (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    {M_v M_Δη M_grad : ℝ} (hM_Δη_nn : 0 ≤ M_Δη) (hM_grad_nn : 0 ≤ M_grad)
    (hM_v : ∀ s ∈ Icc t₀ T, ∀ y ∈ tsupport η, |v s y| ≤ M_v)
    (hM_Δη : ∀ y : E, |Laplacian.laplacian η y| ≤ M_Δη)
    (hM_grad : ∀ y : E, ‖gradient η y‖ ≤ M_grad) (x : E) :
    ContinuousOn (fun p : ℝ × ℝ ↦ commutatorIntegrand η v p.1 p.2 x)
      (Ioi (0 : ℝ) ×ˢ Icc t₀ T) := by
  have hη_cd : ContDiff ℝ 2 η := hη.of_le (by simp)
  have hK_ind : ∀ c : ℝ, Integrable ((tsupport η).indicator (fun _ : E ↦ c)) volume := fun c ↦
    (integrableOn_const hηc.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport η).measurableSet
  intro ⟨τ₀, s₀⟩ ⟨hτ₀, hs₀⟩
  let δ₀ : ℝ := τ₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hτ₀
  let S : Set (ℝ × ℝ) := Ioi δ₀ ×ˢ Icc t₀ T
  have hnhds : 𝓝[Ioi (0 : ℝ) ×ˢ Icc t₀ T] (τ₀, s₀) ≤ 𝓝[S] (τ₀, s₀) := by
    rw [nhdsWithin_le_iff, mem_nhdsWithin]
    exact ⟨Ioi δ₀ ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨half_lt_self hτ₀, trivial⟩,
      fun p hp ↦ ⟨hp.1.1, hp.2.2⟩⟩
  have hv_slice : ∀ s ∈ Icc t₀ T, ContinuousOn (v s) Ω := fun s hs ↦
    hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hs, hy⟩
  have hK_c : ∀ y : E, ContinuousOn (fun p : ℝ × ℝ ↦ TauCeti.heatKernel p.1 (x - y)) S := fun y ↦
    continuousOn_heatKernel_prod.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hδ₀.trans hp.1, trivial⟩
  have hv_c : ∀ y ∈ tsupport η, ContinuousOn (fun p : ℝ × ℝ ↦ v p.2 y) S := fun y hy ↦
    hv_cont.comp (continuous_snd.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp.2, hη_supp hy⟩
  have hCont_lapTerm : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y : E, TauCeti.heatKernel p.1 (x - y) *
      (Laplacian.laplacian η y * v p.2 y)) S := by
    let B_K : ℝ := (4 * π * δ₀) ^ (-(finrank ℝ E : ℝ) / 2)
    have hts : ∀ p : ℝ × ℝ,
        tsupport (fun y : E ↦ TauCeti.heatKernel p.1 (x - y) *
          (Laplacian.laplacian η y * v p.2 y)) ⊆ tsupport η := fun p ↦
      closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦
          hy (TauCeti.tsupport_laplacian_subset η h)]) (isClosed_tsupport η)
    refine continuousOn_of_dominated (bound := (tsupport η).indicator fun _ ↦ B_K * (M_Δη * M_v))
      (fun p hp ↦ ((((TauCeti.contDiff_heatKernel (k := 0) p.1).continuous.comp
        (continuous_const.sub continuous_id)).continuousOn.mul
          (hη_cd.continuous_laplacian.continuousOn.mul (hv_slice p.2 hp.2))
        ).continuous_of_tsupport_subset hΩ ((hts p).trans hη_supp)).aestronglyMeasurable)
      (fun p hp ↦ ae_of_all _ fun y ↦ ?_) (hK_ind _) (ae_of_all _ fun y ↦ ?_)
    · by_cases hy : y ∈ tsupport η
      · have hp1 : δ₀ < p.1 := hp.1
        rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (TauCeti.heatKernel_pos (hδ₀.trans hp1) _).le, abs_mul]
        have hKle : TauCeti.heatKernel p.1 (x - y) ≤ B_K :=
          (TauCeti.heatKernel_le (hδ₀.trans hp1) _).trans
            (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) two_pos.le))
        exact mul_le_mul hKle
          (mul_le_mul (hM_Δη y) (hM_v p.2 hp.2 y hy) (abs_nonneg _) hM_Δη_nn)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      · simp [indicator_of_notMem hy,
          image_eq_zero_of_notMem_tsupport fun h ↦ hy (TauCeti.tsupport_laplacian_subset η h)]
    · by_cases hy : y ∈ tsupport η
      · exact (hK_c y).mul (continuousOn_const.mul (hv_c y hy))
      · simp only [image_eq_zero_of_notMem_tsupport fun h ↦
          hy (TauCeti.tsupport_laplacian_subset η h), zero_mul, mul_zero]
        exact continuousOn_const
  have hCont_gradTerm : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y : E,
      inner ℝ (gradient (TauCeti.heatKernel p.1) (x - y)) (gradient η y) * v p.2 y) S := by
    obtain ⟨C_g, hC_g⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) 1
    let B_G : ℝ := max C_g 0 * δ₀ ^ (-(finrank ℝ E + 1 : ℝ) / 2)
    have hts : ∀ p : ℝ × ℝ,
        tsupport (fun y : E ↦
          inner ℝ (gradient (TauCeti.heatKernel p.1) (x - y)) (gradient η y) * v p.2 y) ⊆
          tsupport η := fun p ↦
      closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport hy, inner_zero_right, zero_mul])
        (isClosed_tsupport η)
    refine continuousOn_of_dominated (bound := (tsupport η).indicator fun _ ↦ B_G * M_grad * M_v)
      (fun p hp ↦ ((((((TauCeti.contDiff_heatKernel (k := 1) p.1).continuous_gradient
        one_ne_zero).comp (continuous_const.sub continuous_id)).inner
          ((hη_cd.of_le one_le_two).continuous_gradient one_ne_zero)).continuousOn.mul
            (hv_slice p.2 hp.2)).continuous_of_tsupport_subset hΩ
              ((hts p).trans hη_supp)).aestronglyMeasurable)
      (fun p hp ↦ ae_of_all _ fun y ↦ ?_) (hK_ind _) (ae_of_all _ fun y ↦ ?_)
    · by_cases hy : y ∈ tsupport η
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
        have hgle : ‖gradient (TauCeti.heatKernel p.1) (x - y)‖ ≤ B_G := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
          have hb := hC_g p.1 (hδ₀.trans hp.1) (x - y)
          simp only [Nat.cast_one] at hb
          have hexp : exp (-‖x - y‖ ^ 2 / (8 * p.1)) ≤ 1 := exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity [hδ₀.trans hp.1]))
          have hpow : p.1 ^ (-(finrank ℝ E + 1 : ℝ) / 2) ≤ δ₀ ^ (-(finrank ℝ E + 1 : ℝ) / 2) :=
            rpow_le_rpow_of_nonpos hδ₀ hp.1.le
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) two_pos.le)
          exact hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (rpow_nonneg (hδ₀.trans hp.1).le _)) hexp (exp_pos _).le
            (mul_nonneg (le_max_right _ _) (rpow_nonneg (hδ₀.trans hp.1).le _))).trans
            (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)))
        exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans
          (by have := hM_grad y; have := hM_v p.2 hp.2 y hy; gcongr)
      · simp [indicator_of_notMem hy, TauCeti.gradient_of_notMem_tsupport hy]
    · by_cases hy : y ∈ tsupport η
      · have hgK : ContinuousOn (fun p : ℝ × ℝ ↦ gradient (TauCeti.heatKernel p.1) (x - y)) S := by
          simp_rw [gradient_heatKernel_eq]
          exact (((continuousOn_const.mul continuousOn_fst).inv₀ fun p (hp : p ∈ S) ↦
            (mul_pos two_pos (hδ₀.trans hp.1)).ne').neg.mul (hK_c y)).smul continuousOn_const
        exact (hgK.inner continuousOn_const).mul (hv_c y hy)
      · simp only [TauCeti.gradient_of_notMem_tsupport hy, inner_zero_right, zero_mul]
        exact continuousOn_const
  exact ((hCont_lapTerm.sub (continuousOn_const.mul hCont_gradTerm)) (τ₀, s₀)
    ⟨half_lt_self hτ₀, hs₀⟩).mono_left hnhds

/-- Pointwise `τ^{-1/2}` integrable envelope for `|commutatorIntegrand η v τ s x|`. -/
private lemma abs_commutatorIntegrand_le {t₀ T : ℝ} {η : E → ℝ} {v : ℝ → E → ℝ}
    {M_v M_Δη M_grad K₁ : ℝ} (hM_v_nn : 0 ≤ M_v) (hM_Δη_nn : 0 ≤ M_Δη)
    (hM_grad_nn : 0 ≤ M_grad) (hM_v : ∀ s ∈ Icc t₀ T, ∀ y ∈ tsupport η, |v s y| ≤ M_v)
    (hM_Δη : ∀ y : E, |Laplacian.laplacian η y| ≤ M_Δη)
    (hM_grad : ∀ y : E, ‖gradient η y‖ ≤ M_grad)
    (hK₁ : ∀ τ : ℝ, 0 < τ →
      ∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : E → ℝ) z‖ ≤ K₁ * τ ^ (-1 / 2 : ℝ))
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Icc t₀ T) (x : E) :
    |commutatorIntegrand η v τ s x| ≤ M_Δη * M_v + 2 * K₁ * M_grad * M_v * τ ^ (-1 / 2 : ℝ) := by
  have hBound_lapTerm :
      |∫ y : E, TauCeti.heatKernel τ (x - y) * (Laplacian.laplacian η y * v s y)| ≤
        M_Δη * M_v := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (((TauCeti.integrable_heatKernel (E := E) hτ).comp_sub_left x).mul_const (M_Δη * M_v))
      (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hτ _).le]
      refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hτ _).le
      by_cases hy : y ∈ tsupport η
      · rw [abs_mul]
        exact mul_le_mul (hM_Δη y) (hM_v s hs y hy) (abs_nonneg _) hM_Δη_nn
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦
          hy (TauCeti.tsupport_laplacian_subset η h), zero_mul, abs_zero]
        exact mul_nonneg hM_Δη_nn hM_v_nn
    · rw [integral_mul_const, integral_sub_left_eq_self (TauCeti.heatKernel τ) volume x,
        TauCeti.integral_heatKernel hτ, one_mul]
  have hBound_gradTerm :
      |∫ y : E, inner ℝ (gradient (TauCeti.heatKernel τ) (x - y)) (gradient η y) * v s y| ≤
        K₁ * M_grad * M_v * τ ^ (-1 / 2 : ℝ) := by
    have hgi : Integrable (fun z : E ↦ ‖gradient (TauCeti.heatKernel τ) z‖) volume :=
      (TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) hτ 1 (α := 0)
        le_rfl).congr (ae_of_all _ fun _ ↦ by
          simp [TauCeti.norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one])
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hgi.comp_sub_left x).mul_const (M_grad * M_v))
      (ae_of_all _ fun y ↦ ?_)).trans ?_
    · by_cases hy : y ∈ tsupport η
      · rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans
          (by have := hM_grad y; have := hM_v s hs y hy; gcongr)
      · rw [TauCeti.gradient_of_notMem_tsupport hy, inner_zero_right, zero_mul, norm_zero]
        exact mul_nonneg (norm_nonneg _) (mul_nonneg hM_grad_nn hM_v_nn)
    · rw [integral_mul_const, integral_sub_left_eq_self
          (fun z : E ↦ ‖gradient (TauCeti.heatKernel τ) z‖) volume x,
        show (∫ z : E, ‖gradient (TauCeti.heatKernel τ) z‖) =
          ∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : E → ℝ) z‖ from
          integral_congr_ae (ae_of_all _ fun _ ↦ by
            dsimp only
            rw [TauCeti.norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one])]
      exact (mul_le_mul_of_nonneg_right (hK₁ τ hτ)
        (mul_nonneg hM_grad_nn hM_v_nn)).trans_eq (by ring)
  exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)

/-- Exact localization identity on any strictly interior subinterval `[t₁, t] ⊂ (t₀, T)`. -/
private lemma cutoff_heat_identity_subinterval {t₀ T t₁ t : ℝ} (ht₁_gt : t₀ < t₁) (ht₁t : t₁ < t)
    (ht_lt : t < T) {Ω : Set E} (hΩ : IsOpen Ω) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Ω) {v : ℝ → E → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    (hv_grad : ContinuousOn (fun p : ℝ × E ↦ gradient (v p.1) p.2) (Ioo t₀ T ×ˢ Ω))
    (hv_diff : ∀ s ∈ Ioo t₀ T, ∀ y ∈ Ω, DifferentiableAt ℝ (fun r ↦ v r y) s)
    (hv_cd2 : ∀ s ∈ Ioo t₀ T, ContDiffOn ℝ 2 (v s) Ω)
    (hv_pde : ∀ s ∈ Ioo t₀ T, ∀ y ∈ Ω,
      deriv (fun r ↦ v r y) s = Laplacian.laplacian (v s) y)
    {M_w : ℝ} (hw_cont : ContinuousOn (fun p : ℝ × E ↦ η p.2 * v p.1 p.2) (Icc t₀ T ×ˢ univ))
    (hw_bd : ∀ s ∈ Icc t₀ T, ∀ y : E, |η y * v s y| ≤ M_w) (x : E) :
    η x * v t x =
      TauCeti.heatCauchyPotential (fun y ↦ η y * v t₁ y) (t - t₁) x +
        ∫ s in t₁..t, commutatorIntegrand η v (t - s) s x := by
  have hη_cd : ContDiff ℝ 2 η := hη.of_le (by simp)
  let w : ℝ → E → ℝ := fun s y ↦ η y * v s y
  let g : ℝ → E → ℝ := fun s y ↦
    -(Laplacian.laplacian η y * v s y + 2 * inner ℝ (gradient η y) (gradient (v s) y))
  have hg_zero : ∀ s : ℝ, ∀ y ∉ tsupport η, g s y = 0 := fun s y hy ↦ by
    simp [g, image_eq_zero_of_notMem_tsupport fun h ↦
      hy (TauCeti.tsupport_laplacian_subset η h), TauCeti.gradient_of_notMem_tsupport hy]
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc t₁ t ×ˢ univ) := fun p hp ↦ by
    by_cases hy : p.2 ∈ Ω
    · have hv_c : ContinuousWithinAt (Function.uncurry v) (Icc t₁ t ×ˢ univ) p := by
        have h1 := hv_cont p ⟨⟨ht₁_gt.le.trans hp.1.1, hp.1.2.trans ht_lt.le⟩, hy⟩
        rw [ContinuousWithinAt, nhdsWithin_prod_eq, hΩ.nhdsWithin_eq hy] at h1
        rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ]
        exact h1.mono_left (Filter.prod_mono
          (nhdsWithin_mono _ (Icc_subset_Icc ht₁_gt.le ht_lt.le)) le_rfl)
      have hgr_c : ContinuousWithinAt (fun q : ℝ × E ↦ gradient (v q.1) q.2)
          (Icc t₁ t ×ˢ univ) p :=
        (hv_grad.continuousAt ((isOpen_Ioo.prod hΩ).mem_nhds
          ⟨⟨ht₁_gt.trans_le hp.1.1, hp.1.2.trans_lt ht_lt⟩, hy⟩)).continuousWithinAt
      exact (((hη_cd.continuous_laplacian.comp continuous_snd).continuousWithinAt.mul hv_c).add
        (continuousWithinAt_const.mul
          ((((hη_cd.of_le one_le_two).continuous_gradient one_ne_zero).comp
            continuous_snd).continuousWithinAt.inner hgr_c))).neg
    · have hyη : p.2 ∉ tsupport η := fun h ↦ hy (hη_supp h)
      have hnhd_not : ∀ᶠ z in 𝓝 p.2, z ∉ tsupport η :=
        (isClosed_tsupport η).isOpen_compl.mem_nhds hyη
      have hΔ0 : Laplacian.laplacian η =ᶠ[𝓝 p.2] 0 := hnhd_not.mono fun _ hz ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (TauCeti.tsupport_laplacian_subset η h)
      have hgrad0 : gradient η =ᶠ[𝓝 p.2] 0 := hnhd_not.mono fun _ hz ↦
        TauCeti.gradient_of_notMem_tsupport hz
      exact continuousWithinAt_const.congr_of_eventuallyEq
        ((((continuous_snd.continuousAt.eventually hΔ0).and
          (continuous_snd.continuousAt.eventually hgrad0)).mono fun q ⟨hq1, hq2⟩ ↦ by
            change -(Laplacian.laplacian η q.2 * v q.1 q.2 +
              2 * inner ℝ (gradient η q.2) (gradient (v q.1) q.2)) = 0
            rw [hq1, hq2]
            simp).filter_mono nhdsWithin_le_nhds)
        (hg_zero p.1 p.2 hyη)
  obtain ⟨M_g, hM_g⟩ : ∃ M_g : ℝ, ∀ s ∈ Icc t₁ t, ∀ y : E, |g s y| ≤ M_g := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hηc).exists_bound_of_continuousOn
      (hg_cont.mono (prod_mono Subset.rfl (subset_univ _)))
    exact ⟨max M 0, fun s hs y ↦ by
      by_cases hy : y ∈ tsupport η
      · exact (Real.norm_eq_abs _ ▸ hM (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
      · simp [hg_zero s y hy]⟩
  have hmild := heatMildExpr_of_bounded_classical ht₁t (u := w) (f := g)
    (M := M_w) (M_f := M_g)
    (hw_cont.mono (prod_mono (Icc_subset_Icc ht₁_gt.le ht_lt.le) Subset.rfl))
    (fun s hs y ↦ hw_bd s ⟨ht₁_gt.le.trans hs.1, hs.2.trans ht_lt.le⟩ y) hg_cont hM_g
    (fun s hs y ↦ by
      by_cases hy : y ∈ Ω
      · exact (hv_diff s ⟨ht₁_gt.trans hs.1, hs.2.trans ht_lt⟩ y hy).const_mul (η y)
      · simp only [w, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_supp h), zero_mul]
        exact differentiableAt_const 0)
    (fun s hs y ↦ by
      have hcd : ContDiff ℝ 2 (w s) := by
        simpa [w, smul_eq_mul] using
          (hv_cd2 s ⟨ht₁_gt.trans hs.1, hs.2.trans ht_lt⟩).contDiff_smul_of_tsupport_subset hΩ
            hη_cd.contDiffOn hη_supp
      exact hcd.contDiffAt)
    (fun s hs y ↦ by
      have hs' : s ∈ Ioo t₀ T := ⟨ht₁_gt.trans hs.1, hs.2.trans ht_lt⟩
      by_cases hy : y ∈ Ω
      · have hdt := deriv_const_mul (η y) (hv_diff s hs' y hy)
        have hleib := (hη_cd.contDiffAt (x := y)).laplacian_fun_mul
          ((hv_cd2 s hs').contDiffAt (hΩ.mem_nhds hy))
        dsimp only [w, g] at hdt hleib ⊢
        rw [hdt, hv_pde s hs' y hy, hleib, mul_comm (v s y)]
        ring
      · have hny : y ∉ tsupport η := fun h ↦ hy (hη_supp h)
        have hΔw0 : Laplacian.laplacian (w s) y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hny (tsupport_mul_subset_left (f := η) (g := v s)
            (TauCeti.tsupport_laplacian_subset (w s) h))
        have hdt0 : deriv (fun r ↦ w r y) s = 0 := by
          simp only [w, image_eq_zero_of_notMem_tsupport hny, zero_mul, deriv_const]
        rw [hdt0, hΔw0, hg_zero s y hny, sub_zero])
    t ⟨ht₁t.le, le_rfl⟩ x
  change w t x = _
  rw [hmild, heatMildExpr_def]
  congr 1
  rw [intervalIntegral.integral_of_le ht₁t.le, intervalIntegral.integral_of_le ht₁t.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    heatCauchyPotential_commutator_eq hΩ hη hηc hη_supp
      (hv_cd2 s ⟨ht₁_gt.trans hs.1, hs.2.trans ht_lt⟩) (sub_pos.mpr hs.2) x

/-- Left-hand limit of `cutoffCommutatorPotential η v t₀ t' x` as `t' ↑ T`. -/
private lemma tendsto_cutoffCommutatorPotential_nhdsLT {t₀ T : ℝ} (ht₀T : t₀ < T)
    {η : E → ℝ} {v : ℝ → E → ℝ} {M_v M_Δη M_grad K₁ : ℝ}
    (hM_v_nn : 0 ≤ M_v) (hM_Δη_nn : 0 ≤ M_Δη) (hM_grad_nn : 0 ≤ M_grad) (hK₁_nn : 0 ≤ K₁)
    (hker_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ commutatorIntegrand η v p.1 p.2 x)
      (Ioi (0 : ℝ) ×ˢ Icc t₀ T))
    (hΦ_bound : ∀ {t s : ℝ}, s < t → s ∈ Icc t₀ T → ∀ x : E,
      |commutatorIntegrand η v (t - s) s x| ≤
        M_Δη * M_v + 2 * K₁ * M_grad * M_v * (t - s) ^ (-1 / 2 : ℝ))
    (x : E) :
    Tendsto (fun t' : ℝ ↦ cutoffCommutatorPotential η v t₀ t' x) (𝓝[<] T)
      (𝓝 (cutoffCommutatorPotential η v t₀ T x)) := by
  let Ψ : ℝ → ℝ → ℝ := fun t' τ ↦
    if τ ≤ t' - t₀ then commutatorIntegrand η v τ (t' - τ) x else 0
  have hchg : ∀ t' ∈ Icc t₀ T,
      cutoffCommutatorPotential η v t₀ t' x = ∫ τ in Ioo 0 (T - t₀), Ψ t' τ := fun t' ht' ↦ by
    have hsub : ∫ s in t₀..t', commutatorIntegrand η v (t' - s) s x =
        ∫ τ in (0 : ℝ)..(t' - t₀), commutatorIntegrand η v τ (t' - τ) x := by
      simpa only [sub_zero, sub_sub_cancel] using
        (intervalIntegral.integral_comp_sub_left
          (fun s ↦ commutatorIntegrand η v (t' - s) s x) t' (a := 0) (b := t' - t₀)).symm
    rw [cutoffCommutatorPotential_def]
    change ∫ s in t₀..t', commutatorIntegrand η v (t' - s) s x = _
    rw [hsub, intervalIntegral.integral_of_le (sub_nonneg.mpr ht'.1), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(countable_singleton (t' - t₀)).ae_notMem volume] with τ hτ
    by_cases h1 : τ ∈ Ioo 0 (t' - t₀)
    · rw [indicator_of_mem h1, indicator_of_mem (Ioo_subset_Ioo_right (sub_le_sub_right ht'.2 t₀)
        h1)]
      simp [Ψ, h1.2.le]
    · rw [indicator_of_notMem h1]
      by_cases h2 : τ ∈ Ioo 0 (T - t₀)
      · rw [indicator_of_mem h2]
        simp [Ψ, show ¬ τ ≤ t' - t₀ from fun hle ↦ h1 ⟨h2.1, lt_of_le_of_ne hle hτ⟩]
      · rw [indicator_of_notMem h2]
  rw [hchg T ⟨ht₀T.le, le_rfl⟩]
  refine Filter.Tendsto.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀T) fun t' ht' ↦
    (hchg t' ⟨ht'.1.le, ht'.2.le⟩).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ ↦ M_Δη * M_v + 2 * K₁ * M_grad * M_v * τ ^ (-1 / 2 : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT ht₀T] with t' ht'
    have hΦ_cont : ContinuousOn (fun τ : ℝ ↦ commutatorIntegrand η v τ (t' - τ) x)
        (Ioo 0 (t' - t₀)) :=
      (hker_cont x).comp ((continuous_id).prodMk
        (continuous_const.sub continuous_id)).continuousOn fun τ (hτ : τ ∈ Ioo 0 (t' - t₀)) ↦
          ⟨hτ.1, show t₀ ≤ t' - τ by linarith [hτ.2], show t' - τ ≤ T by linarith [hτ.1, ht'.2]⟩
    have hΦ_m : AEStronglyMeasurable (fun τ ↦ commutatorIntegrand η v τ (t' - τ) x)
        (volume.restrict (Ioo 0 (t' - t₀))) := hΦ_cont.aestronglyMeasurable measurableSet_Ioo
    refine (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hΦ_m).restrict).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ((countable_singleton (t' - t₀)).ae_notMem volume)] with τ hτ hne
    by_cases h1 : τ ∈ Ioo 0 (t' - t₀)
    · rw [indicator_of_mem h1]
      simp [Ψ, h1.2.le]
    · rw [indicator_of_notMem h1]
      simp [Ψ, show ¬ τ ≤ t' - t₀ from fun hle ↦ h1 ⟨hτ.1, lt_of_le_of_ne hle hne⟩]
  · filter_upwards [Ioo_mem_nhdsLT ht₀T] with t' ht'
    refine (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_
    by_cases hle : τ ≤ t' - t₀
    · simp only [Ψ, hle, ↓reduceIte, Real.norm_eq_abs]
      simpa only [sub_sub_cancel] using
        hΦ_bound (t := t') (s := t' - τ) (by linarith [hτ.1])
          ⟨by linarith, by linarith [hτ.1, ht'.2]⟩ x
    · simp only [Ψ, hle, ↓reduceIte, norm_zero]
      exact add_nonneg (mul_nonneg hM_Δη_nn hM_v_nn)
        (mul_nonneg (by positivity) (rpow_nonneg hτ.1.le _))
  · exact (integrableOn_const (by simp)).add
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr ht₀T).le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_
    have hpair : Tendsto (fun t' : ℝ ↦ (τ, t' - τ)) (𝓝[<] T)
        (𝓝[Ioi (0 : ℝ) ×ˢ Icc t₀ T] (τ, T - τ)) := tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.prodMk (continuous_id.sub continuous_const)
        ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith [hτ.2] : t₀ + τ < T)) fun t' ht' ↦
          ⟨hτ.1, by linarith [ht'.1], by linarith [hτ.1, ht'.2]⟩⟩
    have hlim := ((hker_cont x) (τ, T - τ) ⟨hτ.1, by linarith [hτ.2], by linarith [hτ.1]⟩
      ).tendsto.comp hpair
    have hev_Ψ : (fun t' : ℝ ↦ Ψ t' τ) =ᶠ[𝓝[<] T]
        fun t' : ℝ ↦ commutatorIntegrand η v τ (t' - τ) x :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith [hτ.2] : t₀ + τ < T)) fun t' ht' ↦
        by simp only [Ψ, show τ ≤ t' - t₀ by linarith [ht'.1], ↓reduceIte]
    simpa only [Ψ, hτ.2.le, ↓reduceIte] using hlim.congr' hev_Ψ.symm

/-! ### Exact Cutoff Localization Identity -/

/-- **Compactly supported cutoff localization identity.**
If `η` is smooth and compactly supported inside an open set `Ω`, and `v` is continuous on
`[t₀, T] × Ω`, `C^{1,2}` on `(t₀, T) × Ω` with continuous spatial gradient on `(t₀, T) × Ω`, and
solves $\partial_t v = \Delta v$ on `(t₀, T) × Ω`, then for all `t ∈ [t₀, T]` and `x : E`,
`η x * v t x = heatCauchyPotential (fun y ↦ η y * v t₀ y) (t - t₀) x +`
`cutoffCommutatorPotential η v t₀ t x`. -/
theorem cutoff_heat_identity {t₀ T : ℝ} (ht₀T : t₀ < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Ω)
    {v : ℝ → E → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    (hv_grad : ContinuousOn (fun p : ℝ × E ↦ gradient (v p.1) p.2) (Ioo t₀ T ×ˢ Ω))
    (hv_diff : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hv_cd2 : ∀ t ∈ Ioo t₀ T, ContDiffOn ℝ 2 (v t) Ω)
    (hv_pde : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω,
      deriv (fun s ↦ v s x) t = Laplacian.laplacian (v t) x) :
    ∀ t ∈ Icc t₀ T, ∀ x : E,
      η x * v t x =
        TauCeti.heatCauchyPotential (fun y ↦ η y * v t₀ y) (t - t₀) x +
          cutoffCommutatorPotential η v t₀ t x := by
  -- Step 1: Extract uniform bounds on `η`, `∇η`, `Δη`, and `v` on `[t₀, T] × tsupport η`, and
  -- extend `w(s, y) = η(y) v(s, y)` continuously to `[t₀, T] × E`.
  have hη_cd : ContDiff ℝ 2 η := hη.of_le (by simp)
  obtain ⟨M_v, hM_v_nn, hM_v⟩ : ∃ M_v ≥ 0, ∀ s ∈ Icc t₀ T, ∀ y ∈ tsupport η, |v s y| ≤ M_v := by
    by_cases hne : (Icc t₀ T ×ˢ tsupport η).Nonempty
    · obtain ⟨p₀, -, hmax⟩ := (isCompact_Icc.prod hηc).exists_isMaxOn hne
        ((hv_cont.mono (prod_mono Subset.rfl hη_supp)).norm)
      exact ⟨max ‖v p₀.1 p₀.2‖ 0, le_max_right _ _, fun s hs y hy ↦
        (isMaxOn_iff.mp hmax (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun s hs y hy ↦ False.elim (hne ⟨(s, y), hs, hy⟩)⟩
  obtain ⟨Cη, hCη⟩ := hη_cd.continuous.bounded_above_of_compact_support hηc
  obtain ⟨CΔ, hCΔ⟩ := hη_cd.continuous_laplacian.bounded_above_of_compact_support hηc.laplacian
  obtain ⟨Cg, hCg⟩ := ((hη_cd.of_le one_le_two).continuous_gradient
    one_ne_zero).bounded_above_of_compact_support hηc.gradient
  let M_η := max Cη 0
  let M_Δη := max CΔ 0
  let M_grad := max Cg 0
  have hM_η_nn : 0 ≤ M_η := le_max_right _ _
  have hM_Δη_nn : 0 ≤ M_Δη := le_max_right _ _
  have hM_grad_nn : 0 ≤ M_grad := le_max_right _ _
  have hM_η : ∀ y, |η y| ≤ M_η := fun y ↦ (Real.norm_eq_abs _ ▸ hCη y).trans (le_max_left _ _)
  have hM_Δη : ∀ y, |Laplacian.laplacian η y| ≤ M_Δη :=
    fun y ↦ (Real.norm_eq_abs _ ▸ hCΔ y).trans (le_max_left _ _)
  have hM_grad : ∀ y, ‖gradient η y‖ ≤ M_grad := fun y ↦ (hCg y).trans (le_max_left _ _)
  let w : ℝ → E → ℝ := fun s y ↦ η y * v s y
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ univ) := fun p hp ↦ by
    by_cases hy : p.2 ∈ Ω
    · have h2 : ContinuousWithinAt (Function.uncurry v) (Icc t₀ T ×ˢ univ) p := by
        have h1 := hv_cont p ⟨hp.1, hy⟩
        rw [ContinuousWithinAt, nhdsWithin_prod_eq, hΩ.nhdsWithin_eq hy] at h1
        rwa [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ]
      exact (hη_cd.continuous.comp continuous_snd).continuousWithinAt.mul h2
    · have hη0 : η =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hy (hη_supp h)
      exact continuousWithinAt_const.congr_of_eventuallyEq
        (((continuous_snd.continuousAt.eventually hη0).mono fun q hq ↦ by
          change η q.2 * v q.1 q.2 = 0
          simp [hq]).filter_mono nhdsWithin_le_nhds)
        (by
          change η p.2 * v p.1 p.2 = 0
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_supp h), zero_mul])
  have hw_bd : ∀ s ∈ Icc t₀ T, ∀ y : E, |w s y| ≤ M_η * M_v := fun s hs y ↦ by
    by_cases hy : y ∈ tsupport η
    · rw [abs_mul]
      exact mul_le_mul (hM_η y) (hM_v s hs y hy) (abs_nonneg _) hM_η_nn
    · simp only [w, image_eq_zero_of_notMem_tsupport hy, zero_mul, abs_zero]
      exact mul_nonneg hM_η_nn hM_v_nn
  have hker_cont := fun x ↦ continuousOn_commutator_kernel hΩ hη hηc hη_supp hv_cont
    hM_Δη_nn hM_grad_nn hM_v hM_Δη hM_grad x
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 1 le_rfl
  have hK₁_sc : ∀ τ : ℝ, 0 < τ →
      ∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : E → ℝ) z‖ ≤ K₁ * τ ^ (-1 / 2 : ℝ) :=
    fun τ hτ ↦ by simpa only [rpow_zero, mul_one, zero_sub, Nat.cast_one] using hK₁ τ hτ
  have hΦ_bound : ∀ {t s : ℝ}, s < t → s ∈ Icc t₀ T → ∀ x : E,
      |commutatorIntegrand η v (t - s) s x| ≤
        M_Δη * M_v + 2 * K₁ * M_grad * M_v * (t - s) ^ (-1 / 2 : ℝ) :=
    fun {t s} hst hs x ↦ abs_commutatorIntegrand_le hM_v_nn hM_Δη_nn hM_grad_nn
      hM_v hM_Δη hM_grad hK₁_sc (sub_pos.mpr hst) hs x
  -- Step 2: Prove the identity for interior times `t ∈ Ioo t₀ T` via `[t₁, t]` and `t₁ ↓ t₀`.
  have h_Ioo : ∀ t ∈ Ioo t₀ T, ∀ x : E,
      η x * v t x =
        TauCeti.heatCauchyPotential (fun y ↦ η y * v t₀ y) (t - t₀) x +
          cutoffCommutatorPotential η v t₀ t x := by
    intro t ht x
    have h_sub : ∀ t₁ ∈ Ioo t₀ t,
        η x * v t x =
          TauCeti.heatCauchyPotential (fun y ↦ η y * v t₁ y) (t - t₁) x +
            ∫ s in t₁..t, commutatorIntegrand η v (t - s) s x := fun t₁ ht₁ ↦
      cutoff_heat_identity_subinterval ht₁.1 ht₁.2 ht.2 hΩ hη hηc hη_supp
        hv_cont hv_grad hv_diff hv_cd2 hv_pde hw_cont hw_bd x
    have hRHS_lim : Tendsto (fun t₁ : ℝ ↦
        TauCeti.heatCauchyPotential (fun y ↦ η y * v t₁ y) (t - t₁) x +
          ∫ s in t₁..t, commutatorIntegrand η v (t - s) s x) (𝓝[>] t₀)
        (𝓝 (TauCeti.heatCauchyPotential (fun y ↦ η y * v t₀ y) (t - t₀) x +
          cutoffCommutatorPotential η v t₀ t x)) := by
      refine Tendsto.add ?_ ?_
      · simp_rw [show ∀ t₁, TauCeti.heatCauchyPotential (fun y ↦ η y * v t₁ y) (t - t₁) x =
            ∫ y : E, TauCeti.heatKernel 1 y * w t₁ (x - √(t - t₁) • y) from fun t₁ ↦ by
          simpa [w, smul_eq_mul] using TauCeti.heatCauchyPotential_def (w t₁) (t - t₁) x]
        refine tendsto_integral_filter_of_dominated_convergence
          (fun y : E ↦ TauCeti.heatKernel 1 y * (M_η * M_v)) ?_ ?_
          ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const _) ?_
        · filter_upwards [Ioo_mem_nhdsGT ht.1] with t₁ ht₁
          exact ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
            ((hw_cont.comp_continuous (continuous_const.prodMk continuous_id)
              fun _ ↦ ⟨⟨ht₁.1.le, ht₁.2.le.trans ht.2.le⟩, trivial⟩).comp
              (continuous_const.sub (continuous_const.smul continuous_id)))).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsGT ht.1] with t₁ ht₁
          exact ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
            exact mul_le_mul_of_nonneg_left
              (hw_bd t₁ ⟨ht₁.1.le, ht₁.2.le.trans ht.2.le⟩ _) (TauCeti.heatKernel_pos one_pos y).le
        · exact ae_of_all _ fun y ↦ tendsto_const_nhds.mul
            ((hw_cont (t₀, x - √(t - t₀) • y) ⟨⟨le_rfl, ht₀T.le⟩, trivial⟩).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk (continuous_const.sub
                ((continuous_sqrt.comp (continuous_const.sub continuous_id)).smul
                  continuous_const))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
                Filter.eventually_of_mem (Ioo_mem_nhdsGT ht.1) fun t₁ ht₁ ↦
                  ⟨⟨ht₁.1.le, ht₁.2.le.trans ht.2.le⟩, trivial⟩⟩))
      · have hΦ_int : IntervalIntegrable (fun s ↦ commutatorIntegrand η v (t - s) s x)
            volume t₀ t := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
          have hpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) volume t₀ t := by
            simpa [sub_self] using
              ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t₀)
                (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_left t).symm
          have hcont_Φ : ContinuousOn (fun s ↦ commutatorIntegrand η v (t - s) s x)
              (Ioo t₀ t) :=
            (hker_cont x).comp ((continuous_const.sub continuous_id).prodMk
              continuous_id).continuousOn fun s hs ↦
                ⟨sub_pos.mpr hs.2, hs.1.le, hs.2.le.trans ht.2.le⟩
          exact ((integrableOn_const (C := M_Δη * M_v) (s := Ioo t₀ t) (by simp)).add
            (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp hpow).const_mul _)).mono'
            (hcont_Φ.aestronglyMeasurable measurableSet_Ioo)
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
              hΦ_bound hs.2 ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ x)
        have hlim := ((intervalIntegral.continuousOn_primitive_interval_left
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le |>.mp hΦ_int
            |> fun hi ↦ by rwa [uIcc_of_le ht.1.le])) t₀ left_mem_uIcc).tendsto
        rw [uIcc_of_le ht.1.le] at hlim
        rw [cutoffCommutatorPotential_def]
        exact hlim.mono_left (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.1) Ioo_subset_Icc_self))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht.1) h_sub)) hRHS_lim
  -- Step 3: Conclude at `t = t₀`, `t ∈ Ioo t₀ T`, and `t = T` via `t' ↑ T`.
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [cutoffCommutatorPotential_self]
  rcases ht.2.lt_or_eq with htT | htT
  · exact h_Ioo t ⟨ht0, htT⟩ x
  rw [htT]
  have hL_lim : Tendsto (fun t' : ℝ ↦ η x * v t' x) (𝓝[<] T) (𝓝 (η x * v T x)) :=
    (hw_cont (T, x) ⟨⟨ht₀T.le, le_rfl⟩, trivial⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀T) fun _ ht' ↦ ⟨⟨ht'.1.le, ht'.2.le⟩, trivial⟩⟩)
  have hC_lim : Tendsto (fun t' : ℝ ↦ TauCeti.heatCauchyPotential (fun y ↦ η y * v t₀ y)
      (t' - t₀) x) (𝓝[<] T)
      (𝓝 (TauCeti.heatCauchyPotential (fun y ↦ η y * v t₀ y) (T - t₀) x)) :=
    ((TauCeti.continuous_heatCauchyPotential
      (hw_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨le_rfl, ht₀T.le⟩, trivial⟩)
      (fun y ↦ by simpa [Real.norm_eq_abs] using hw_bd t₀ ⟨le_rfl, ht₀T.le⟩ y)).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hP_lim : Tendsto (fun t' : ℝ ↦ cutoffCommutatorPotential η v t₀ t' x) (𝓝[<] T)
      (𝓝 (cutoffCommutatorPotential η v t₀ T x)) :=
    tendsto_cutoffCommutatorPotential_nhdsLT ht₀T hM_v_nn hM_Δη_nn hM_grad_nn hK₁_pos.le
      hker_cont hΦ_bound x
  exact tendsto_nhds_unique (hL_lim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀T)
    fun t' ht' ↦ h_Ioo t' ht' x)) (hC_lim.add hP_lim)

end CutoffLocalization

end PaperLib.PDE
