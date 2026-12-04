module

public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import PaperLib.Analysis.PDE.DirichletSemigroup.CommutatorPotential

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Weak-Duality Cutoff Localization for Homogeneous and Mild Dirichlet Solutions

Establishes exact whole-space heat-potential cutoff localization identities for homogeneous
$C_0(\overline{\Omega})$ Dirichlet semigroup evolutions and inhomogeneous Duhamel mild solutions on
any bounded $C^{2,\alpha}$ domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$, $0 < \alpha < 1$),
without assuming any interior spatial or temporal differentiability of the solution.

Testing the $L^2(\Omega)$ Dirichlet semigroup against the smooth compactly supported backward heat
test function $\psi(s, y) = K_{t - s}(x - y) \eta(y)$ ($\eta \in C_c^\infty(\Omega)$,
$t_0 \le s \le t - \varepsilon$) via density of $\mathrm{dom}(\Delta_{D,2})$, symmetry of
$\Delta_{D,2}$, 1D Fubini on the Duhamel triangle, and passing $\varepsilon \downarrow 0$ yields the
exact whole-space representation
$\eta u(t) = \mathrm{heatMildExpr}(\eta u(t_0), \eta g, t_0, t) + P_\eta[u](t_0, t)$.

## Main declarations

* `TauCeti.PDE.cutoff_dirichletSemigroupC0_identity`: exact cutoff heat localization identity for
  any homogeneous $C_0(\overline{\Omega})$ Dirichlet evolution.
* `TauCeti.PDE.cutoff_dirichletMild_identity`: exact cutoff heat localization identity for any
  continuous $C_0(\overline{\Omega})$ trajectory solving the $L^2(\Omega)$ mild Duhamel equation
  with continuous forcing on $[t_0, T_1]$.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module NormedSpace Real Set
  TopologicalSpace TauCeti.Semigroups
open scoped BoundedContinuousFunction ContDiff Convolution Distributions ENNReal Gradient
  InnerProductSpace Interval Laplacian NNReal Real Topology

section WeakCutoffLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_L2_le_of_ae_bound_mild {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {g : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfg : (f : E → ℝ) =ᵐ[volume.restrict Ω] g) (hbdd : ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ M) :
    ‖f‖ ≤ (volume Ω).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * M := by
  rw [Lp.norm_def, eLpNorm_congr_ae hfg]
  have h1 := eLpNorm_le_of_ae_bound (p := 2) (C := M) ((Lp.aestronglyMeasurable f).congr hfg)
    (hbdd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hfin : (volume.restrict Ω Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M ≠
      (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        hΩ.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM] at h2

private lemma inner_gradient_eq_neg_inner_laplacian_mild {Ω : Opens E}
    {u : E → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω) {uW : W1p volume Ω 2}
    (hu_grad : W1p.gradient uW =ᵐ[volume.restrict (Ω : Set E)] ∇ u)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : (f : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Δ u) (v : W1p0 volume Ω 2) :
    ⟪W1p.gradient uW, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      -⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  have hweak := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
    (hu_cd.of_le one_le_two)
  have hclosed : IsClosed {w : W1p volume Ω 2 |
      ⟪W1p.gradient uW, W1p.gradientL w⟫_ℝ = -⟪f, W1p.valueL w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner W1p.gradientL.continuous)
      (continuous_const.inner W1p.valueL.continuous).neg
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) v.2
  · simpa only [Set.mem_ofPred_eq, W1p.gradientL_apply, W1p.valueL_apply] using hmem
  · simp only [Set.mem_ofPred_eq, W1p.gradientL_apply, W1p.valueL_apply, L2.inner_def]
    have hL : ∫ x in (Ω : Set E), ⟪W1p.gradient uW x,
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
        ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ := by
      rw [integral_congr_ae (by
          filter_upwards [hu_grad,
            W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) ψ ▸
              gradientTestFunctionLp_apply_ae 2 ψ] with x h1 h2
          rw [h1, h2, real_inner_comm]), ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hx]
      · have hev : (ψ : _ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (ψ.tsupport_subset h)
        rw [Set.indicator_of_notMem hx]; dsimp only
        rw [inner_gradient_left, hev.fderiv_eq, fderiv_const_apply]; rfl
    have hR : ∫ x in (Ω : Set E),
        ⟪f x, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
        ∫ x, (ψ : _ → ℝ) x * Δ u x := by
      rw [integral_congr_ae (by
          filter_upwards [hf, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with
            x h1 h2
          rw [RCLike.inner_apply, conj_trivial, h1, h2]),
        ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, ψ.zero_on_compl hx]
    have h3 := hweak.integral_laplacian_smul_eq_neg_integral_inner ψ
    have h4 := hu_cd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    rw [hL, hR]; simp only [smul_eq_mul] at h3 h4; linarith

/-- Every `C²` function supported inside a compact subset `K ⊆ Ω` defines an element of
`(dirichletLaplacianL2 Ω).domain` whose generator image represents `Δ φ`. -/
private lemma mem_dirichletLaplacianL2_domain_of_hasCompactSupport {Ω : Opens E} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) {φ : E → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    (hsupp : tsupport φ ⊆ K) :
    ∃ (φ₂ Δφ₂ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
      (hmem : φ₂ ∈ (dirichletLaplacianL2 Ω).domain),
      ((φ₂ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] φ) ∧
      ((Δφ₂ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Δ φ) ∧
      dirichletLaplacianL2 Ω ⟨φ₂, hmem⟩ = Δφ₂ := by
  have hcs : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hsupp
  have hφ_m : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hcs).restrict _
  have hΔ_m : MemLp (Δ φ) 2 (volume.restrict (Ω : Set E)) :=
    (hφ_cd.continuous_laplacian.memLp_of_hasCompactSupport hcs.laplacian).restrict _
  have hgrad_m : MemLp (∇ φ) 2 (volume.restrict (Ω : Set E)) :=
    (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hφ_cd.continuous_fderiv two_ne_zero)).memLp_of_hasCompactSupport
      ((HasCompactSupport.fderiv (𝕜 := ℝ) hcs).comp_left
        (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _))).restrict _
  let φ₂ := hφ_m.toLp φ
  let Δφ₂ := hΔ_m.toLp (Δ φ)
  let wW : W1p volume Ω 2 := W1p.mk φ₂ (hgrad_m.toLp (∇ φ))
    (((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
      (hφ_cd.of_le one_le_two).contDiffOn).congr_ae hφ_m.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_m.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]))
  have hwW_grad : W1p.gradient wW =ᵐ[volume.restrict (Ω : Set E)] ∇ φ := by
    rw [show W1p.gradient wW = hgrad_m.toLp (∇ φ) from W1p.gradient_mk _ _ _]
    exact hgrad_m.coeFn_toLp
  let wW0 : W1p0 volume Ω 2 := ⟨wW, W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top
    hK hKΩ (by
      rw [show W1p.value wW = φ₂ from W1p.value_mk _ _ _]
      filter_upwards [hφ_m.coeFn_toLp] with x hx hnx
      rw [hx]; exact image_eq_zero_of_notMem_tsupport fun h ↦ hnx (hsupp h))⟩
  have hsol : wW0 = dirichletResolventW1p0 Ω one_pos (φ₂ - Δφ₂) :=
    eq_dirichletResolventW1p0 Ω one_pos fun v ↦ by
      rw [dirichletForm_apply, one_mul,
        inner_gradient_eq_neg_inner_laplacian_mild hφ_cd.contDiffOn hwW_grad hΔ_m.coeFn_toLp v,
        inner_sub_left]; change -⟪Δφ₂, _⟫_ℝ + ⟪W1p.value wW, _⟫_ℝ = _
      rw [show W1p.value wW = φ₂ from W1p.value_mk _ _ _]; ring
  have hφ₂_eq : dirichletResolventL2 Ω one_pos (φ₂ - Δφ₂) = φ₂ := by
    rw [dirichletResolventL2_apply, ← hsol]; exact W1p.value_mk _ _ _
  exact ⟨φ₂, Δφ₂, by rw [dirichletLaplacianL2_domain_def]; exact ⟨φ₂ - Δφ₂, hφ₂_eq⟩,
    hφ_m.coeFn_toLp, hΔ_m.coeFn_toLp, by rw [dirichletLaplacianL2_def Ω hφ₂_eq]; abel⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_heatKernel_prod_mild :
    ContinuousOn (fun q : ℝ × E ↦ TauCeti.heatKernel q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  simp_rw [TauCeti.heatKernel_apply]
  refine ContinuousOn.mul ?_ ?_
  · exact (continuousOn_const.mul continuousOn_fst).rpow_const fun q hq ↦
      Or.inl (mul_pos (by positivity) hq.1).ne'
  · exact Real.continuous_exp.comp_continuousOn
      (((continuousOn_snd.norm.pow 2).neg).div (continuousOn_const.mul continuousOn_fst)
        fun q hq ↦ (mul_pos (by positivity) hq.1).ne')

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_heatKernel_sub_mild {τ : ℝ} (x y : E) :
    gradient (fun z ↦ TauCeti.heatKernel τ (x - z)) y =
      -gradient (TauCeti.heatKernel τ) (x - y) := by
  have hd := ((TauCeti.contDiff_heatKernel (k := 1) τ).differentiable one_ne_zero
    (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  have hfd : fderiv ℝ (fun z ↦ TauCeti.heatKernel τ (x - z)) y =
      -fderiv ℝ (TauCeti.heatKernel τ) (x - y) := by
    change fderiv ℝ ((TauCeti.heatKernel τ : E → ℝ) ∘ fun z ↦ x - z) y = _
    rw [hd.fderiv]; ext v; simp
  rw [_root_.gradient, _root_.gradient, hfd, map_neg]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_heatKernel_eq_mild (τ : ℝ) (z : E) :
    gradient (TauCeti.heatKernel τ) z = (-(2 * τ)⁻¹ * TauCeti.heatKernel τ z) • z := by
  have hK : TauCeti.heatKernel τ = ((4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2)) •
      (Real.exp ∘ fun w : E ↦ -(4 * τ)⁻¹ * ‖w‖ ^ 2) := funext fun w ↦ by
    rw [TauCeti.heatKernel_apply]; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    congr 2; ring
  have hlin : HasGradientAt (fun w : E ↦ -(4 * τ)⁻¹ * ‖w‖ ^ 2)
      ((-(4 * τ)⁻¹) • ((2 : ℝ) • z)) z := by
    change HasFDerivAt _ (InnerProductSpace.toDual ℝ E _) z; rw [map_smul]
    have hns : HasGradientAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • z) z := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) z
    exact hns.hasFDerivAt.const_mul _
  rw [hK, TauCeti.gradient_const_smul, ((Real.hasDerivAt_exp _).comp_hasGradientAt hlin).gradient]
  simp only [starRingEnd_apply, star_trivial, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    smul_smul]; congr 1; ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_heatKernel_sub_mild {τ : ℝ} (x y : E) :
    Laplacian.laplacian (fun z ↦ TauCeti.heatKernel τ (x - z)) y =
      Laplacian.laplacian (TauCeti.heatKernel τ : E → ℝ) (x - y) := by
  have heq : (fun z : E ↦ TauCeti.heatKernel τ (x - z)) =
      (fun w ↦ TauCeti.heatKernel τ (w + x)) ∘ (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) :=
    funext fun z ↦ by simp [sub_eq_add_neg, add_comm]
  rw [heq, congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) (fun w ↦ TauCeti.heatKernel τ (w + x))) y]
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_neg,
    congrFun (TauCeti.laplacian_comp_add_right (TauCeti.heatKernel τ : E → ℝ) x) (-y)]
  simp [sub_eq_add_neg, add_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise backward heat-commutator identity for `ψ(s, y) = K_{t-s}(x - y) * η y` (`s < t`):
`∂_s ψ(s, y) + Δ_y ψ(s, y) = K_{t-s}(x - y) * Δ η y - 2 ⟪∇ K_{t-s}(x - y), ∇ η y⟫`. -/
private lemma hasDerivAt_add_laplacian_backward_heat_cutoff {η : E → ℝ} (hη : ContDiff ℝ 2 η)
    {s t : ℝ} (hst : s < t) (x y : E) :
    HasDerivAt (fun r ↦ TauCeti.heatKernel (t - r) (x - y) * η y)
      (-Laplacian.laplacian (TauCeti.heatKernel (t - s) : E → ℝ) (x - y) * η y) s ∧
    (-Laplacian.laplacian (TauCeti.heatKernel (t - s) : E → ℝ) (x - y) * η y) +
      Laplacian.laplacian (fun z ↦ TauCeti.heatKernel (t - s) (x - z) * η z) y =
      TauCeti.heatKernel (t - s) (x - y) * Laplacian.laplacian η y -
        2 * inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hdt_K : HasDerivAt (fun r ↦ TauCeti.heatKernel (t - r) (x - y))
      (-Laplacian.laplacian (TauCeti.heatKernel (t - s) : E → ℝ) (x - y)) s := by
    simpa using (TauCeti.hasDerivAt_heatKernel hτ (x - y)).comp_const_sub t s
  have hKx_cd : ContDiff ℝ 2 (fun z ↦ TauCeti.heatKernel (t - s) (x - z)) :=
    (TauCeti.contDiff_heatKernel (k := 2) (t - s)).comp (contDiff_const.sub contDiff_id)
  have hleib := (hKx_cd.contDiffAt (x := y)).laplacian_fun_mul (hη.contDiffAt (x := y))
  refine ⟨hdt_K.mul_const (η y), ?_⟩
  rw [hleib, laplacian_heatKernel_sub_mild x y, gradient_heatKernel_sub_mild x y, inner_neg_left]
  ring

private lemma heatKernel_convolution_eq_integral_sub_mild {τ : ℝ} {g : E → ℝ} (x : E) :
    (TauCeti.heatKernel τ ⋆ g) x = ∫ y : E, TauCeti.heatKernel τ (x - y) * g y := by
  rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : E ↦ TauCeti.heatKernel τ z * g (x - z)) volume x).symm

/-- Backward heat-cutoff test function `y ↦ K_{t - s}(x - y) * η y` in `L²(Ω)`. -/
private def heatCutoffLp (Ω : Opens E) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (t : ℝ) (x : E) (s : ℝ) : Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (((TauCeti.contDiff_heatKernel (k := 0) (t - s)).continuous.comp
    (continuous_const.sub continuous_id) |>.mul hη.continuous
    |>.memLp_of_hasCompactSupport hηc.mul_left).restrict _).toLp
    (fun y ↦ TauCeti.heatKernel (t - s) (x - y) * η y)

private lemma coeFn_heatCutoffLp (Ω : Opens E) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (t : ℝ) (x : E) (s : ℝ) :
    (heatCutoffLp Ω hη hηc t x s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun y ↦ TauCeti.heatKernel (t - s) (x - y) * η y := MemLp.coeFn_toLp _

/-- Spatial commutator kernel `y ↦ K_{t-s}(x-y) * Δ η y - 2 ⟪∇ K_{t-s}(x-y), ∇ η y⟫` in `L²(Ω)`. -/
private def commutatorKernelLp (Ω : Opens E) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (t : ℝ) (x : E) (s : ℝ) : Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  ((((TauCeti.contDiff_heatKernel (k := 0) (t - s)).continuous.comp
    (continuous_const.sub continuous_id) |>.mul (hη.of_le (by simp)).continuous_laplacian).sub
    (continuous_const.mul
      ((((TauCeti.contDiff_heatKernel (k := 1) (t - s)).continuous_gradient one_ne_zero).comp
        (continuous_const.sub continuous_id)).inner
        ((hη.of_le (by simp)).continuous_gradient one_ne_zero)))
    |>.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηc fun y hy ↦ by
        by_contra hny; refine hy ?_
        change TauCeti.heatKernel (t - s) (x - y) * Laplacian.laplacian η y -
          2 * inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) = 0
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hny (TauCeti.tsupport_laplacian_subset η h),
          TauCeti.gradient_of_notMem_tsupport hny, mul_zero, inner_zero_right, mul_zero, sub_self])
    ).restrict _).toLp
    (fun y ↦ TauCeti.heatKernel (t - s) (x - y) * Laplacian.laplacian η y -
      2 * inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y))

private lemma coeFn_commutatorKernelLp (Ω : Opens E) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (t : ℝ) (x : E) (s : ℝ) :
    (commutatorKernelLp Ω hη hηc t x s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun y ↦ TauCeti.heatKernel (t - s) (x - y) * Laplacian.laplacian η y -
        2 * inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) :=
  MemLp.coeFn_toLp _

private lemma continuousOn_Lp_of_compact_support {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {K : Set E} (hK : IsCompact K) {a b : ℝ} {g : ℝ → E → ℝ}
    {g_lp : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hg_c : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ))
    (hg_z : ∀ s ∈ Icc a b, ∀ y ∉ K, g s y = 0)
    (hg_ae : ∀ s ∈ Icc a b, (g_lp s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] g s) :
    ContinuousOn g_lp (Icc a b) := by
  have hunif := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    (hg_c.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
  rw [Metric.continuousOn_iff]; intro s hs δ_e hδ_e
  set Cvol : ℝ := (volume (Ω : Set E)).toReal ^ (2 : ℝ≥0∞).toReal⁻¹
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (δ_e / (Cvol + 1)) (by positivity)
  refine ⟨δ, hδ, fun r hr hrs ↦ ?_⟩
  rw [dist_eq_norm]
  have hae : ((g_lp r - g_lp s : Lp ℝ 2 (volume.restrict (Ω : Set E))) : E → ℝ) =ᵐ[volume.restrict
      (Ω : Set E)] fun y ↦ g r y - g s y := by
    filter_upwards [Lp.coeFn_sub (g_lp r) (g_lp s), hg_ae r hr, hg_ae s hs] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine (norm_L2_le_of_ae_bound_mild hΩ (M := δ_e / (Cvol + 1)) (by positivity) hae
    (ae_of_all _ fun y ↦ ?_)).trans_lt ?_
  · by_cases hyK : y ∈ K
    · have hd : dist (r, y) (s, y) < δ := by simpa [Prod.dist_eq] using hrs
      exact le_of_lt (by simpa [Real.dist_eq] using hδ_u (r, y) ⟨hr, hyK⟩ (s, y) ⟨hs, hyK⟩ hd)
    · rw [hg_z r hr y hyK, hg_z s hs y hyK, sub_self, abs_zero]; positivity
  · have hC : 0 ≤ Cvol := by positivity
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

private lemma continuousOn_heatCutoffLp {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {t₀ t ε : ℝ} (hε : 0 < ε) (x : E) :
    ContinuousOn (heatCutoffLp Ω hη hηc t x) (Icc t₀ (t - ε)) := by
  refine continuousOn_Lp_of_compact_support hΩ hηc ?_
    (fun s _ y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
    (fun s _ ↦ coeFn_heatCutoffLp Ω hη hηc t x s)
  exact (continuousOn_heatKernel_prod_mild.comp
    ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd))
    fun p hp ↦ ⟨show 0 < t - p.1 by linarith [hp.1.2, hε], trivial⟩).mul
    (hη.continuous.comp continuous_snd).continuousOn

private lemma continuousOn_commutatorKernelLp {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {t₀ t ε : ℝ} (hε : 0 < ε) (x : E) :
    ContinuousOn (commutatorKernelLp Ω hη hηc t x) (Icc t₀ (t - ε)) := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by simp)
  refine continuousOn_Lp_of_compact_support hΩ hηc ?_
    (fun s _ y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (TauCeti.tsupport_laplacian_subset η h),
        TauCeti.gradient_of_notMem_tsupport hy, mul_zero, inner_zero_right, mul_zero, sub_self])
    (fun s _ ↦ coeFn_commutatorKernelLp Ω hη hηc t x s)
  refine ContinuousOn.sub ?_ ?_
  · exact (continuousOn_heatKernel_prod_mild.comp
      ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd))
      fun p hp ↦ ⟨show 0 < t - p.1 by linarith [hp.1.2, hε], trivial⟩).mul
      (hη2.continuous_laplacian.comp continuous_snd).continuousOn
  · refine continuousOn_const.mul (ContinuousOn.inner ?_
      (((hη2.of_le one_le_two).continuous_gradient one_ne_zero).comp continuous_snd).continuousOn)
    simp_rw [gradient_heatKernel_eq_mild]
    refine ContinuousOn.smul ?_ (continuousOn_const.sub continuousOn_snd)
    exact (((continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).inv₀ fun p hp ↦ by
      have hpos : 0 < t - p.1 := by linarith [hp.1.2, hε]
      exact (mul_pos two_pos hpos).ne').neg).mul
      (continuousOn_heatKernel_prod_mild.comp
        ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd))
        fun p hp ↦ ⟨show 0 < t - p.1 by linarith [hp.1.2, hε], trivial⟩)

/-- Truncated weak localization identity at gap `ε > 0` for any `L²` Dirichlet semigroup orbit:
`⟪S₂(t - ε - t₀) f₀, K_ε(x - ·) η⟫ - ⟪f₀, K_{t - t₀}(x - ·) η⟫` equals the integrated commutator
against `S₂(s - t₀) f₀` over `s ∈ [t₀, t - ε]`. -/
private lemma inner_dirichletSemigroupL2_heatKernel_cutoff_sub {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ (Ω : Set E))
    {t₀ t ε : ℝ} (hε : 0 < ε) (hε_le : t₀ ≤ t - ε) (x : E)
    (f₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪dirichletSemigroupL2 Ω (t - ε - t₀).toNNReal f₀, heatCutoffLp Ω hη hηc t x (t - ε)⟫_ℝ -
      ⟪f₀, heatCutoffLp Ω hη hηc t x t₀⟫_ℝ =
      ∫ s in t₀..(t - ε),
        ⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal f₀, commutatorKernelLp Ω hη hηc t x s⟫_ℝ := by
  let ψ_lp := heatCutoffLp Ω hη hηc t x
  let comm_lp := commutatorKernelLp Ω hη hηc t x
  let K := tsupport η
  have hK : IsCompact K := hηc
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by simp)
  let ψ : ℝ → E → ℝ := fun s y ↦ TauCeti.heatKernel (t - s) (x - y) * η y
  let ψ_t : ℝ → E → ℝ := fun s y ↦
    -Laplacian.laplacian (TauCeti.heatKernel (t - s) : E → ℝ) (x - y) * η y
  let ψ_Δ : ℝ → E → ℝ := fun s y ↦ Laplacian.laplacian (ψ s) y
  let comm : ℝ → E → ℝ := fun s y ↦
    TauCeti.heatKernel (t - s) (x - y) * Laplacian.laplacian η y -
      2 * inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y)
  have hψ_ae : ∀ s : ℝ, (ψ_lp s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] ψ s :=
    coeFn_heatCutoffLp Ω hη hηc t x
  have hcomm_ae : ∀ s : ℝ, (comm_lp s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] comm s :=
    coeFn_commutatorKernelLp Ω hη hηc t x
  have hψt_cont : ContinuousOn (Function.uncurry ψ_t) (Icc t₀ (t - ε) ×ˢ univ) := by
    have hlapK : ContinuousOn (fun p : ℝ × E ↦
        Laplacian.laplacian (TauCeti.heatKernel (t - p.1) : E → ℝ) (x - p.2))
        (Icc t₀ (t - ε) ×ˢ univ) := by
      simp_rw [TauCeti.laplacian_heatKernel]
      refine (ContinuousOn.sub
        (((continuousOn_const.sub continuousOn_snd).norm.pow 2).div
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_fst).pow 2)) fun p hp ↦
            (mul_pos (by norm_num) (pow_pos (show 0 < t - p.1 by linarith [hp.1.2, hε]) 2)).ne')
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))
          fun p hp ↦ (mul_pos (by norm_num) (show 0 < t - p.1 by linarith [hp.1.2, hε])).ne')).mul
        (continuousOn_heatKernel_prod_mild.comp
          ((continuousOn_const.sub continuousOn_fst).prodMk
            (continuousOn_const.sub continuousOn_snd))
          fun p hp ↦ ⟨show 0 < t - p.1 by linarith [hp.1.2, hε], trivial⟩)
    exact hlapK.neg.mul (hη.continuous.comp continuous_snd).continuousOn
  have hψΔ_eq : ∀ s ∈ Icc t₀ (t - ε), ∀ y : E, ψ_Δ s y = comm s y - ψ_t s y := fun s hs y ↦ by
    have hst : s < t := by linarith [hs.2, hε]
    have hid := (hasDerivAt_add_laplacian_backward_heat_cutoff hη2 hst x y).2
    dsimp only [ψ_Δ, ψ, comm, ψ_t]; linarith
  have hψ_zero : ∀ s : ℝ, ∀ y ∉ K, ψ s y = 0 := fun s y hy ↦ by
    simp [ψ, image_eq_zero_of_notMem_tsupport hy]
  have hψt_zero : ∀ s : ℝ, ∀ y ∉ K, ψ_t s y = 0 := fun s y hy ↦ by
    simp [ψ_t, image_eq_zero_of_notMem_tsupport hy]
  have hψ_lp_cont : ContinuousOn ψ_lp (Icc t₀ (t - ε)) :=
    continuousOn_heatCutoffLp hΩ hη hηc hε x
  have hcomm_lp_cont : ContinuousOn comm_lp (Icc t₀ (t - ε)) :=
    continuousOn_commutatorKernelLp hΩ hη hηc hε x
  let S₂ := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  have hclosed : IsClosed {f : Lp ℝ 2 (volume.restrict (Ω : Set E)) |
      ⟪dirichletSemigroupL2 Ω (t - ε - t₀).toNNReal f, ψ_lp (t - ε)⟫_ℝ - ⟪f, ψ_lp t₀⟫_ℝ =
        ∫ s in t₀..(t - ε), ⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal f, comm_lp s⟫_ℝ} := by
    refine isClosed_eq (((dirichletSemigroupL2 Ω (t - ε - t₀).toNNReal).continuous.inner
      continuous_const).sub (continuous_id.inner continuous_const)) ?_
    refine continuous_iff_continuousAt.mpr fun f ↦ ?_
    have hcont_int : ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set E)),
        ContinuousOn (fun s ↦ ⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal g, comm_lp s⟫_ℝ)
          (Icc t₀ (t - ε)) := fun g ↦ by
      have horb : ContinuousOn (fun s ↦ S₂.realOperator (s - t₀) g) (Icc t₀ (t - ε)) :=
        S₂.continuousOn_realOperator_apply (continuousOn_id.sub continuousOn_const)
          continuousOn_const
      exact (horb.congr fun s _ ↦ (congrArg (fun T ↦ T g) (S₂.realOperator_def _)).symm).inner
        hcomm_lp_cont
    rw [Metric.continuousAt_iff]; intro η_e hη_e
    obtain ⟨M_c, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomm_lp_cont
    set B : ℝ := (t - ε - t₀) * max M_c 0 + 1
    have hB_pos : 0 < B := by
      have : 0 ≤ t - ε - t₀ := sub_nonneg.mpr hε_le
      have : 0 ≤ max M_c 0 := le_max_right _ _
      positivity
    refine ⟨η_e / B, div_pos hη_e hB_pos, fun g hgf ↦ ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((hcont_int g).intervalIntegrable_of_Icc hε_le)
      ((hcont_int f).intervalIntegrable_of_Icc hε_le)]
    have hle : ‖∫ s in t₀..(t - ε),
        (⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal g, comm_lp s⟫_ℝ -
          ⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal f, comm_lp s⟫_ℝ)‖ ≤
        ∫ s in t₀..(t - ε), ‖g - f‖ * max M_c 0 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hε_le ?_ intervalIntegrable_const
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [← inner_sub_left, ← map_sub]
      refine (norm_inner_le_norm _ _).trans ?_
      have hnorm : ‖dirichletSemigroupL2 Ω (s - t₀).toNNReal (g - f)‖ ≤ ‖g - f‖ := by
        have h1 := (dirichletSemigroupL2 Ω (s - t₀).toNNReal).le_opNorm (g - f)
        have h2 : ‖dirichletSemigroupL2 Ω (s - t₀).toNNReal‖ ≤ 1 :=
          (dirichletSemigroupL2 Ω).contracting (s - t₀).toNNReal
        nlinarith [norm_nonneg (g - f)]
      exact mul_le_mul hnorm ((hMc s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _))
        (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hle
    refine hle.trans_lt ?_
    rw [dist_eq_norm] at hgf
    have h1 : ‖g - f‖ * ((t - ε - t₀) * max M_c 0) ≤ ‖g - f‖ * B :=
      mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (norm_nonneg _)
    linarith [(lt_div_iff₀ hB_pos).mp hgf]
  refine Dense.induction (dense_dirichletLaplacianL2_domain Ω) (P := fun f ↦ f ∈ {f | _}) ?_
    hclosed f₀
  intro f hf_dom; simp only [Set.mem_ofPred_eq]
  rcases hε_le.eq_or_lt with h_eq | hlt
  · rw [← h_eq, sub_self, Real.toNNReal_zero, intervalIntegral.integral_same,
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply, S₂.map_zero,
      ContinuousLinearMap.id_apply, sub_self]
  let ψt_lp : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦
    (((TauCeti.contDiff_heatKernel (k := 2) (t - s)).continuous_laplacian.comp
      (continuous_const.sub continuous_id) |>.neg.mul hη.continuous
      |>.memLp_of_hasCompactSupport hηc.mul_left).restrict _).toLp (ψ_t s)
  have hψt_ae : ∀ s : ℝ, (ψt_lp s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] ψ_t s := fun _ ↦
    MemLp.coeFn_toLp _
  have hψ_deriv : ∀ s ∈ Ioo t₀ (t - ε), HasDerivAt ψ_lp (ψt_lp s) s := fun s hs ↦ by
    have hunif := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (hψt_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro η_e hη_e
    set Cvol : ℝ := (volume (Ω : Set E)).toReal ^ (2 : ℝ≥0∞).toReal⁻¹
    obtain ⟨δ₁, hδ₁, hδ₁_u⟩ := Metric.uniformContinuousOn_iff.mp hunif
      (η_e / (Cvol + 1)) (by positivity)
    set δ : ℝ := min δ₁ (min (s - t₀) (t - ε - s))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    refine ⟨δ, hδ, fun r hr hrs ↦ ?_⟩
    have hr_Icc : r ∈ Icc t₀ (t - ε) := by
      rw [Real.dist_eq, abs_lt] at hrs
      have h1 : δ ≤ s - t₀ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ t - ε - s := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hs_Icc : s ∈ Icc t₀ (t - ε) := Ioo_subset_Icc_self hs
    rw [dist_eq_norm, slope_def_module]
    have hae : (((r - s)⁻¹ • (ψ_lp r - ψ_lp s) - ψt_lp s :
        Lp ℝ 2 (volume.restrict (Ω : Set E))) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        fun y ↦ (r - s)⁻¹ * (ψ r y - ψ s y) - ψ_t s y := by
      filter_upwards [Lp.coeFn_sub ((r - s)⁻¹ • (ψ_lp r - ψ_lp s)) (ψt_lp s),
        Lp.coeFn_smul (r - s)⁻¹ (ψ_lp r - ψ_lp s), Lp.coeFn_sub (ψ_lp r) (ψ_lp s),
        hψ_ae r, hψ_ae s, hψt_ae s] with y h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
    refine (norm_L2_le_of_ae_bound_mild hΩ (M := η_e / (Cvol + 1)) (by positivity) hae
      (ae_of_all _ fun y ↦ ?_)).trans_lt ?_
    · by_cases hyK : y ∈ K
      · have hne : r ≠ s := Set.mem_compl_singleton_iff.mp hr
        set a := min r s; set b := max r s
        have hab : a < b := lt_of_le_of_ne min_le_max fun h ↦ hne (by
          rcases le_total r s with h1 | h1 <;> simp [a, b, h1] at h <;> linarith)
        have ha_ge : t₀ ≤ a := le_min hr_Icc.1 hs_Icc.1
        have hb_le : b ≤ t - ε := max_le hr_Icc.2 hs_Icc.2
        have hdiff_u : ∀ u ∈ Icc a b, HasDerivAt (fun v ↦ ψ v y) (ψ_t u y) u := fun u hu ↦
          (hasDerivAt_add_laplacian_backward_heat_cutoff hη2 (by linarith [hu.2, hb_le, hε]) x y).1
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun v ↦ ψ v y) (fun v ↦ ψ_t v y) hab
          (fun u hu ↦ (hdiff_u u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ hdiff_u u (Ioo_subset_Icc_self hu))
        have hd : dist (ξ, y) (s, y) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]; dsimp only
          rw [Real.dist_eq, abs_lt] at hrs; have hleδ : δ ≤ δ₁ := min_le_left _ _
          rcases le_total r s with hle | hle
          · simp only [a, b, min_eq_left hle, max_eq_right hle] at hξ
            constructor <;> linarith [hξ.1, hξ.2]
          · simp only [a, b, min_eq_right hle, max_eq_left hle] at hξ
            constructor <;> linarith [hξ.1, hξ.2]
        have hmv : (r - s)⁻¹ * (ψ r y - ψ s y) = ψ_t ξ y := by
          rw [hslope]; rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · simp only [a, b, min_eq_left hlt'.le, max_eq_right hlt'.le]
            field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
          · simp only [a, b, min_eq_right hgt'.le, max_eq_left hgt'.le, inv_mul_eq_div]
        rw [hmv, ← Real.dist_eq]
        exact le_of_lt (hδ₁_u (ξ, y) ⟨⟨ha_ge.trans hξ.1.le, hξ.2.le.trans hb_le⟩, hyK⟩
          (s, y) ⟨hs_Icc, hyK⟩ hd)
      · rw [hψ_zero r y hyK, hψ_zero s y hyK, hψt_zero s y hyK, sub_self, mul_zero, sub_self,
          abs_zero]; positivity
    · have hC : 0 ≤ Cvol := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hfS : f ∈ S₂.domain := by
    rw [← S₂.generator_domain, dirichletSemigroupL2_generator_eq]; exact hf_dom
  have hgen_apply : ∀ {A B : Lp ℝ 2 (volume.restrict (Ω : Set E)) →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set E))} (hAB : A = B) {z} (hA : z ∈ A.domain)
      (hB : z ∈ B.domain), A ⟨z, hA⟩ = B ⟨z, hB⟩ := by rintro A _ rfl _ _ _; rfl
  let Φ : ℝ → ℝ := fun s ↦ ⟪S₂.realOperator (s - t₀) f, ψ_lp s⟫_ℝ
  have hΦ_cont : ContinuousOn Φ (Icc t₀ (t - ε)) :=
    (S₂.continuousOn_realOperator_apply (continuousOn_id.sub continuousOn_const)
      continuousOn_const).inner hψ_lp_cont
  have hΦ_deriv : ∀ s ∈ Ioo t₀ (t - ε),
      HasDerivAt Φ ⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal f, comm_lp s⟫_ℝ s := fun s hs ↦ by
    have horb_deriv : HasDerivAt (fun r ↦ S₂.realOperator (r - t₀) f)
        (S₂.generator ⟨S₂.realOperator (s - t₀) f, by
          rw [S₂.generator_domain]; exact S₂.realOperator_mem_domain hfS⟩) s :=
      ((S₂.realOperator_hasDerivWithinAt_Ici ⟨f, hfS⟩ (sub_pos.mpr hs.1).le).hasDerivAt
        (Ici_mem_nhds (sub_pos.mpr hs.1))).comp_sub_const s t₀
    refine (horb_deriv.inner ℝ (hψ_deriv s hs)).congr_deriv ?_
    have hdom_orb : S₂.realOperator (s - t₀) f ∈ (dirichletLaplacianL2 Ω).domain := by
      rw [← dirichletSemigroupL2_generator_eq, S₂.generator_domain]
      exact S₂.realOperator_mem_domain hfS
    rw [hgen_apply (dirichletSemigroupL2_generator_eq Ω) _ hdom_orb]
    have hψ_cd : ContDiff ℝ 2 (ψ s) :=
      ((TauCeti.contDiff_heatKernel (k := 2) (t - s)).comp
        (contDiff_const.sub contDiff_id)).mul hη2
    obtain ⟨ψ₂, Δψ₂, hψ₂_dom, hψ₂_ae, hΔψ₂_ae, hΔψ₂_act⟩ :=
      mem_dirichletLaplacianL2_domain_of_hasCompactSupport hK hη_supp hψ_cd
        (tsupport_mul_subset_right (f := fun y ↦ TauCeti.heatKernel (t - s) (x - y)) (g := η))
    have hψ₂_eq : ψ₂ = ψ_lp s := Lp.ext (hψ₂_ae.trans (hψ_ae s).symm)
    have hψlp_dom : ψ_lp s ∈ (dirichletLaplacianL2 Ω).domain := hψ₂_eq ▸ hψ₂_dom
    have hsym := dirichletLaplacianL2_symm Ω ⟨S₂.realOperator (s - t₀) f, hdom_orb⟩
      ⟨ψ_lp s, hψlp_dom⟩
    have hΔ_eq : dirichletLaplacianL2 Ω ⟨ψ_lp s, hψlp_dom⟩ = comm_lp s - ψt_lp s := by
      rw [show (⟨ψ_lp s, hψlp_dom⟩ : (dirichletLaplacianL2 Ω).domain) = ⟨ψ₂, hψ₂_dom⟩ from
        Subtype.ext hψ₂_eq.symm, hΔψ₂_act]
      refine Lp.ext ?_
      filter_upwards [hΔψ₂_ae, Lp.coeFn_sub (comm_lp s) (ψt_lp s), hcomm_ae s, hψt_ae s] with
        y ha1 ha2 ha3 ha4
      rw [ha1, ha2, Pi.sub_apply, ha3, ha4]; exact hψΔ_eq s (Ioo_subset_Icc_self hs) y
    dsimp only at hsym ⊢
    rw [hsym, hΔ_eq, ← inner_add_right, add_sub_cancel, S₂.realOperator_def]; rfl
  have hint : IntervalIntegrable
      (fun s ↦ ⟪dirichletSemigroupL2 Ω (s - t₀).toNNReal f, comm_lp s⟫_ℝ) volume t₀ (t - ε) := by
    have horb : ContinuousOn (fun s ↦ S₂.realOperator (s - t₀) f) (Icc t₀ (t - ε)) :=
      S₂.continuousOn_realOperator_apply (continuousOn_id.sub continuousOn_const)
        continuousOn_const
    exact ((horb.congr fun s _ ↦ (congrArg (fun T ↦ T f) (S₂.realOperator_def _)).symm).inner
      hcomm_lp_cont).intervalIntegrable_of_Icc hlt.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hΦ_cont hΦ_deriv hint
  dsimp only [Φ] at hftc
  rw [sub_self, S₂.realOperator_zero_apply, S₂.realOperator_def] at hftc
  exact hftc.symm

private lemma exists_nonneg_integral_norm_fderiv_heatKernel_le_mild :
    ∃ K₁ ≥ 0, ∀ t : ℝ, 0 < t →
      ∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : E → ℝ) z‖ ≤ K₁ * t ^ (-1 / 2 : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  have h1 := hK₁ 1 one_pos
  simp only [Nat.cast_one, one_rpow, mul_one, norm_iteratedFDeriv_one] at h1
  exact ⟨K₁, (integral_nonneg fun _ ↦ norm_nonneg _).trans h1,
    fun t ht ↦ by simpa only [Nat.cast_one] using hK₁ t ht⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma extendZero_continuous_uncurry_mild {S : Set E} {A : Set ℝ}
    {v : ℝ → DirichletC0Space S} (hv : ContinuousOn v A) :
    ContinuousOn (fun p : ℝ × E ↦ (v p.1).extendZero p.2) (A ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_v⟩ := Metric.continuousOn_iff.mp hv t₀ ht₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_x⟩ := Metric.continuousAt_iff.mp
    ((v t₀).continuous_extendZero.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩ hdist
  have hdt : dist t t₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdx : dist x x₀ < δ₂ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hv_lt : ‖v t - v t₀‖ < ε / 2 := by simpa [dist_eq_norm] using hδ₁_v t ht hdt
  have hx_lt : |(v t₀).extendZero x - (v t₀).extendZero x₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₂_x hdx
  have hsub : |(v t).extendZero x - (v t₀).extendZero x| ≤ ‖v t - v t₀‖ := by
    by_cases hx : x ∈ closure S
    · rw [(v t).extendZero_of_mem_closure hx, (v t₀).extendZero_of_mem_closure hx,
        ← DirichletC0Space.sub_apply]
      exact (v t - v t₀).abs_apply_le ⟨x, hx⟩
    · rw [(v t).extendZero_of_notMem_closure hx, (v t₀).extendZero_of_notMem_closure hx,
        sub_self, abs_zero]
      exact norm_nonneg _
  rw [Real.dist_eq]
  exact (abs_sub_le _ ((v t₀).extendZero x) _).trans_lt
    ((add_lt_add (hsub.trans_lt hv_lt) hx_lt).trans_eq (add_halves ε))

private lemma inner_heatCutoffLp_eq_convolution {Ω : Opens E}
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ (Ω : Set E)) {t s : ℝ} (x : E)
    {g_lp : Lp ℝ 2 (volume.restrict (Ω : Set E))} {g_raw : E → ℝ}
    (hgae : (g_lp : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] g_raw) :
    ⟪g_lp, heatCutoffLp Ω hη hηc t x s⟫_ℝ =
      (TauCeti.heatKernel (t - s) ⋆ (fun y ↦ η y * g_raw y)) x := by
  rw [L2.inner_def, heatKernel_convolution_eq_integral_sub_mild]
  have hae : ∀ᵐ y ∂volume.restrict (Ω : Set E),
      ⟪g_lp y, heatCutoffLp Ω hη hηc t x s y⟫_ℝ =
        TauCeti.heatKernel (t - s) (x - y) * (η y * g_raw y) := by
    filter_upwards [hgae, coeFn_heatCutoffLp Ω hη hηc t x s] with y h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [integral_congr_ae hae, ← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ (Ω : Set E)
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_supp h)]

private lemma inner_commutatorKernelLp_eq_commutator {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ (Ω : Set E))
    {t s : ℝ} (x : E) (v₀ : DirichletC0Space (Ω : Set E)) :
    ⟪dirichletC0ToL2 hΩb v₀, commutatorKernelLp Ω hη hηc t x s⟫_ℝ =
      (∫ y : E, TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v₀.extendZero y)) -
        2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
          v₀.extendZero y := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by simp)
  rw [L2.inner_def]
  have hae : ∀ᵐ y ∂volume.restrict (Ω : Set E),
      ⟪dirichletC0ToL2 hΩb v₀ y, commutatorKernelLp Ω hη hηc t x s y⟫_ℝ =
        TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v₀.extendZero y) -
          2 * (inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
            v₀.extendZero y) := by
    filter_upwards [coeFn_dirichletC0ToL2 hΩb v₀, coeFn_commutatorKernelLp Ω hη hηc t x s] with
      y h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have h1_int : Integrable (fun y : E ↦
      TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v₀.extendZero y)) volume :=
    (((TauCeti.contDiff_heatKernel (k := 0) (t - s)).continuous.comp
      (continuous_const.sub continuous_id)).mul
        (hη2.continuous_laplacian.mul v₀.continuous_extendZero)
      ).integrable_of_hasCompactSupport hηc.laplacian.mul_right.mul_left
  have h2_int : Integrable (fun y : E ↦
      inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
        v₀.extendZero y) volume :=
    (((((TauCeti.contDiff_heatKernel (k := 1) (t - s)).continuous_gradient one_ne_zero).comp
      (continuous_const.sub continuous_id)).inner
        ((hη2.of_le one_le_two).continuous_gradient one_ne_zero)).mul
          v₀.continuous_extendZero).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηc fun y hy ↦ by
        by_contra hny; refine hy ?_
        change inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
          v₀.extendZero y = 0
        rw [TauCeti.gradient_of_notMem_tsupport hny, inner_zero_right, zero_mul])
  rw [integral_congr_ae hae, ← integral_indicator Ω.isOpen.measurableSet]
  have hind : (∫ y : E, (Ω : Set E).indicator (fun y ↦
      TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v₀.extendZero y) -
        2 * (inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
          v₀.extendZero y)) y) =
      ∫ y : E, (TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v₀.extendZero y) -
        2 * (inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
          v₀.extendZero y)) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ (Ω : Set E)
    · simp [Set.indicator_of_mem hy]
    · have hny : y ∉ tsupport η := fun h ↦ hy (hη_supp h)
      rw [Set.indicator_of_notMem hy]; dsimp only
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hny (TauCeti.tsupport_laplacian_subset η h),
        TauCeti.gradient_of_notMem_tsupport hny, zero_mul, mul_zero, inner_zero_right, zero_mul,
        mul_zero, sub_self]
  rw [hind, integral_sub h1_int (h2_int.const_mul 2), integral_const_mul]

/-- Shared `ε ↓ 0` limit lemma for both homogeneous and mild cutoff localizations:
for any continuous `v_c0 : ℝ → DirichletC0Space Ω` on `[t₀, t]` (`t₀ < t`), as `ε ↓ 0`:
1. `(K_ε ⋆ (η · v(t - ε)))(x) → η x * v t x`, and
2. the truncated commutator integral over `[t₀, t - ε]` tends to
   `cutoffCommutatorPotential η v t₀ t x`. -/
private lemma tendsto_heatKernel_cutoff_and_commutator {Ω : Set E}
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {t₀ t : ℝ} (hlt : t₀ < t) {v_c0 : ℝ → DirichletC0Space Ω}
    (hv_c0_cont : ContinuousOn v_c0 (Icc t₀ t)) (x : E) :
    let v : ℝ → E → ℝ := fun s y ↦ (v_c0 s).extendZero y
    let Φ : ℝ → ℝ := fun s ↦
      (∫ y : E, TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v s y)) -
        2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) * v s y
    Tendsto (fun ε : ℝ ↦ (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * v (t - ε) y)) x)
      (𝓝[>] 0) (𝓝 (η x * v t x)) ∧
    Tendsto (fun ε : ℝ ↦ ∫ s in t₀..(t - ε), Φ s)
      (𝓝[>] 0) (𝓝 (cutoffCommutatorPotential η v t₀ t x)) := by
  intro v Φ
  let cl : ℝ → ℝ := fun s ↦ max t₀ (min s t)
  have hcl_mem : ∀ s : ℝ, cl s ∈ Icc t₀ t := fun s ↦
    ⟨le_max_left _ _, max_le hlt.le (min_le_right _ _)⟩
  have hcl_eq : ∀ {s : ℝ}, s ∈ Icc t₀ t → cl s = s := fun hs ↦ by
    simp [cl, min_eq_left hs.2, max_eq_right hs.1]
  have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  let vc_c0 : ℝ → DirichletC0Space Ω := fun s ↦ v_c0 (cl s)
  have hvc_c0_cont : Continuous vc_c0 :=
    hv_c0_cont.comp_continuous hcl_cont hcl_mem
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ t ×ˢ univ) :=
    extendZero_continuous_uncurry_mild hv_c0_cont
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_c0_cont
  let M_v : ℝ := max M₀ 0
  have hMv_nn : 0 ≤ M_v := le_max_right _ _
  have hv_bd : ∀ s ∈ Icc t₀ t, ∀ y : E, |v s y| ≤ M_v := fun s hs y ↦
    ((v_c0 s).abs_extendZero_le y).trans ((hM₀ s hs).trans (le_max_left _ _))
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by simp)
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨CΔ, hCΔ⟩ := hη2.continuous_laplacian.bounded_above_of_compact_support hηc.laplacian
  obtain ⟨Cg, hCg⟩ := ((hη2.of_le one_le_two).continuous_gradient
    one_ne_zero).bounded_above_of_compact_support hηc.gradient
  let M_η := max Cη 0; let M_Δη := max CΔ 0; let M_grad := max Cg 0
  have hM_η : ∀ y, |η y| ≤ M_η := fun y ↦ (Real.norm_eq_abs _ ▸ hCη y).trans (le_max_left _ _)
  have hM_Δη : ∀ y, |Laplacian.laplacian η y| ≤ M_Δη :=
    fun y ↦ (Real.norm_eq_abs _ ▸ hCΔ y).trans (le_max_left _ _)
  have hM_grad : ∀ y, ‖gradient η y‖ ≤ M_grad := fun y ↦ (hCg y).trans (le_max_left _ _)
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_nonneg_integral_norm_fderiv_heatKernel_le_mild (E := E)
  refine ⟨?_, ?_⟩
  · have hsplit : ∀ ε ∈ Ioo (0 : ℝ) (t - t₀),
        (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * v (t - ε) y)) x =
          (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * ((vc_c0 (t - ε)).extendZero y - v t y))) x +
            (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * v t y)) x := fun ε hε ↦ by
      have hmem : t - ε ∈ Icc t₀ t := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have heq_cl : vc_c0 (t - ε) = v_c0 (t - ε) := congrArg v_c0 (hcl_eq hmem)
      simp_rw [heatKernel_convolution_eq_integral_sub_mild, heq_cl]
      have h1 : Integrable (fun y : E ↦
          TauCeti.heatKernel ε (x - y) * (η y * ((v_c0 (t - ε)).extendZero y - v t y))) volume :=
        (((TauCeti.contDiff_heatKernel (k := 0) ε).continuous.comp
          (continuous_const.sub continuous_id)).mul
          (hη.continuous.mul ((v_c0 (t - ε)).continuous_extendZero.sub
            (v_c0 t).continuous_extendZero))).integrable_of_hasCompactSupport
          hηc.mul_right.mul_left
      have h2 : Integrable (fun y : E ↦
          TauCeti.heatKernel ε (x - y) * (η y * v t y)) volume :=
        (((TauCeti.contDiff_heatKernel (k := 0) ε).continuous.comp
          (continuous_const.sub continuous_id)).mul
          (hη.continuous.mul (v_c0 t).continuous_extendZero)).integrable_of_hasCompactSupport
          hηc.mul_right.mul_left
      rw [← integral_add h1 h2]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [v]; ring)
    have hdiff_zero : Tendsto (fun ε : ℝ ↦
        (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * ((vc_c0 (t - ε)).extendZero y - v t y))) x)
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun ε : ℝ ↦ M_η * ‖vc_c0 (t - ε) - v_c0 t‖) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ M_η * ‖vc_c0 (t - ε) - v_c0 t‖) 0 :=
          continuousAt_const.mul
            (((hvc_c0_cont.comp (continuous_const.sub continuous_id)).sub
              continuous_const).norm.continuousAt)
        have hval : vc_c0 t = v_c0 t := congrArg v_c0 (hcl_eq ⟨hlt.le, le_rfl⟩)
        have hlim0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [sub_zero, hval, sub_self, norm_zero, mul_zero] at hlim0
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [heatKernel_convolution_eq_integral_sub_mild, Real.norm_eq_abs]
      have hint_K : Integrable (fun y : E ↦
          TauCeti.heatKernel ε (x - y) * (M_η * ‖vc_c0 (t - ε) - v_c0 t‖)) volume :=
        ((TauCeti.integrable_heatKernel hε).comp_sub_left x).mul_const _
      refine abs_integral_le_integral_abs.trans ((integral_mono
        ((((TauCeti.contDiff_heatKernel (k := 0) ε).continuous.comp
          (continuous_const.sub continuous_id)).mul
          (hη.continuous.mul ((vc_c0 (t - ε)).continuous_extendZero.sub
            (v_c0 t).continuous_extendZero))).integrable_of_hasCompactSupport
          hηc.mul_right.mul_left).abs hint_K fun y ↦ ?_).trans_eq ?_)
      · dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, v]
        rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hε _), abs_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hM_η y) ?_ (abs_nonneg _) (le_max_right _ _))
          (TauCeti.heatKernel_pos hε _).le
        by_cases hy : y ∈ closure Ω
        · rw [(vc_c0 (t - ε)).extendZero_of_mem_closure hy, (v_c0 t).extendZero_of_mem_closure hy,
            ← DirichletC0Space.sub_apply]
          exact (vc_c0 (t - ε) - v_c0 t).abs_apply_le ⟨y, hy⟩
        · rw [(vc_c0 (t - ε)).extendZero_of_notMem_closure hy,
            (v_c0 t).extendZero_of_notMem_closure hy, sub_self, abs_zero]
          exact norm_nonneg _
      · rw [integral_mul_const, integral_sub_left_eq_self (TauCeti.heatKernel ε) volume x,
          TauCeti.integral_heatKernel hε, one_mul]
    have happ : Tendsto (fun ε : ℝ ↦ (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * v t y)) x)
        (𝓝[>] 0) (𝓝 (η x * v t x)) := by
      have h1 := TauCeti.tendsto_heatKernel_convolution (E := E) (F := ℝ)
        (g := fun y ↦ η y * v t y)
        (hη.continuous.mul (v_c0 t).continuous_extendZero).aestronglyMeasurable
        (M := M_η * M_v)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM_η y) (hv_bd t ⟨hlt.le, le_rfl⟩ y) (abs_nonneg _) (le_max_right _ _))
        (hη.continuous.mul (v_c0 t).continuous_extendZero).continuousAt (x₀ := x)
      exact h1.comp (Filter.Tendsto.prodMk tendsto_id tendsto_const_nhds)
    have hsum := hdiff_zero.add happ
    rw [zero_add] at hsum
    exact hsum.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun ε hε ↦
      (hsplit ε hε).symm)
  · have hΦ_int : IntervalIntegrable Φ volume t₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
      have hpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) volume t₀ t := by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t₀)
            (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_left t).symm
      have hΦ_cont : ContinuousOn Φ (Ioo t₀ t) := by
        intro s₀ hs₀
        set δ₀ : ℝ := (t - s₀) / 2
        have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hs₀.2)
        let S : Set ℝ := Ioo t₀ (t - δ₀)
        have hs₀S : s₀ ∈ S := ⟨hs₀.1, by dsimp [δ₀]; linarith [hs₀.2]⟩
        have hnhds : 𝓝[S] s₀ ≤ 𝓝[Ioo t₀ t] s₀ :=
          nhdsWithin_mono s₀ fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith [hδ₀])⟩
        have hnhds_eq : 𝓝[Ioo t₀ t] s₀ = 𝓝[S] s₀ := le_antisymm
          (nhdsWithin_le_iff.mpr (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs₀S)))
          hnhds
        have hS_sub : S ⊆ Icc t₀ t := fun s hs ↦ ⟨hs.1.le, (hs.2.trans (by linarith [hδ₀])).le⟩
        have hK_ind : ∀ C : ℝ, Integrable ((tsupport η).indicator fun _ : E ↦ C) volume := fun _ ↦
          (continuousOn_const.integrableOn_compact hηc).integrable_indicator
            (isClosed_tsupport η).measurableSet
        have h1_c : ContinuousOn (fun s : ℝ ↦ ∫ y : E,
            TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v s y)) S := by
          let B_K : ℝ := (4 * π * δ₀) ^ (-(finrank ℝ E : ℝ) / 2)
          refine continuousOn_of_dominated
            (bound := (tsupport η).indicator fun _ ↦ B_K * (M_Δη * M_v))
            (fun s _ ↦ (((TauCeti.contDiff_heatKernel (k := 0) (t - s)).continuous.comp
              (continuous_const.sub continuous_id)).mul
                (hη2.continuous_laplacian.mul (v_c0 s).continuous_extendZero)).aestronglyMeasurable)
            (fun s hs ↦ ae_of_all _ fun y ↦ ?_) (hK_ind _) (ae_of_all _ fun y ↦ ?_)
          · by_cases hy : y ∈ tsupport η
            · have hts : δ₀ < t - s := by linarith [hs.2]
              rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
                abs_of_pos (TauCeti.heatKernel_pos (hδ₀.trans hts) _), abs_mul]
              have hKle : TauCeti.heatKernel (t - s) (x - y) ≤ B_K :=
                (TauCeti.heatKernel_le (hδ₀.trans hts) _).trans
                  (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos, hts])
                    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
                      two_pos.le))
              exact mul_le_mul hKle
                (mul_le_mul (hM_Δη y) (hv_bd s (hS_sub hs) y) (abs_nonneg _) (le_max_right _ _))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
            · simp [indicator_of_notMem hy,
                image_eq_zero_of_notMem_tsupport fun h ↦ hy (TauCeti.tsupport_laplacian_subset η h)]
          · exact (continuousOn_heatKernel_prod_mild.comp
              ((continuousOn_const.sub continuousOn_id).prodMk continuousOn_const)
              fun s hs ↦ ⟨show 0 < t - s by linarith [hs.2, hδ₀], trivial⟩).mul
              (continuousOn_const.mul (hv_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun s hs ↦ ⟨hS_sub hs, trivial⟩))
        have h2_c : ContinuousOn (fun s : ℝ ↦ ∫ y : E,
            inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) * v s y) S := by
          obtain ⟨C_g, hC_g⟩ :=
            TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 0 1
          let B_G : ℝ := max C_g 0 * δ₀ ^ (-(finrank ℝ E + 1 : ℝ) / 2)
          refine continuousOn_of_dominated
            (bound := (tsupport η).indicator fun _ ↦ B_G * M_grad * M_v)
            (fun s _ ↦ (((((TauCeti.contDiff_heatKernel (k := 1) (t - s)).continuous_gradient
              one_ne_zero).comp (continuous_const.sub continuous_id)).inner
                ((hη2.of_le one_le_two).continuous_gradient one_ne_zero)).mul
                  (v_c0 s).continuous_extendZero).aestronglyMeasurable)
            (fun s hs ↦ ae_of_all _ fun y ↦ ?_) (hK_ind _) (ae_of_all _ fun y ↦ ?_)
          · by_cases hy : y ∈ tsupport η
            · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
              have hts : δ₀ < t - s := by linarith [hs.2]
              have hgle : ‖gradient (TauCeti.heatKernel (t - s)) (x - y)‖ ≤ B_G := by
                rw [TauCeti.norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
                have hb := hC_g (t - s) (hδ₀.trans hts) (x - y)
                simp only [iteratedDeriv_zero, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
                  at hb
                have hexp : Real.exp (-‖x - y‖ ^ 2 / (8 * (t - s))) ≤ 1 := Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
                    (by positivity [hδ₀.trans hts]))
                have hpow : (t - s) ^ (-(finrank ℝ E + 1 : ℝ) / 2) ≤
                    δ₀ ^ (-(finrank ℝ E + 1 : ℝ) / 2) :=
                  rpow_le_rpow_of_nonpos hδ₀ hts.le
                    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) two_pos.le)
                exact hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (rpow_nonneg (hδ₀.trans hts).le _)) hexp (Real.exp_pos _).le
                  (mul_nonneg (le_max_right _ _) (rpow_nonneg (hδ₀.trans hts).le _))).trans
                  (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)))
              exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans
                (by have := hM_grad y; have := hv_bd s (hS_sub hs) y; gcongr)
            · simp [indicator_of_notMem hy, TauCeti.gradient_of_notMem_tsupport hy]
          · have hgK : ContinuousOn (fun s : ℝ ↦
                gradient (TauCeti.heatKernel (t - s)) (x - y)) S := by
              simp_rw [gradient_heatKernel_eq_mild]
              exact ((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).inv₀
                fun s hs ↦ by
                  have hpos : 0 < t - s := by linarith [hs.2, hδ₀]
                  exact (mul_pos two_pos hpos).ne').neg).mul
                (continuousOn_heatKernel_prod_mild.comp
                  ((continuousOn_const.sub continuousOn_id).prodMk continuousOn_const)
                  fun s hs ↦ ⟨show 0 < t - s by linarith [hs.2, hδ₀], trivial⟩)).smul
                (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x - y) S)
            exact (hgK.inner continuousOn_const).mul
              (hv_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun s hs ↦ ⟨hS_sub hs, trivial⟩)
        rw [ContinuousWithinAt, hnhds_eq]
        exact (h1_c.sub (continuousOn_const.mul h2_c)) s₀ hs₀S
      refine ((integrableOn_const (C := M_Δη * M_v) (s := Ioo t₀ t) (by simp)).add
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hpow).const_mul
          (2 * K₁ * M_grad * M_v))).mono'
        (hΦ_cont.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      have hτ : 0 < t - s := sub_pos.mpr hs.2
      have hsI : s ∈ Icc t₀ t := Ioo_subset_Icc_self hs
      dsimp only [Φ, Pi.add_apply]
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      have hb1 : |∫ y : E, TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v s y)| ≤
          M_Δη * M_v := by
        refine abs_integral_le_integral_abs.trans ((integral_mono
          ((((TauCeti.contDiff_heatKernel (k := 0) (t - s)).continuous.comp
            (continuous_const.sub continuous_id)).mul
              (hη2.continuous_laplacian.mul (v_c0 s).continuous_extendZero)
            ).integrable_of_hasCompactSupport hηc.laplacian.mul_right.mul_left).abs
          (((TauCeti.integrable_heatKernel hτ).comp_sub_left x).mul_const (M_Δη * M_v))
          fun y ↦ ?_).trans_eq ?_)
        · dsimp only [Pi.mul_apply, Function.comp_apply, v]
          rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ _), abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hM_Δη y) (hv_bd s hsI y) (abs_nonneg _) (le_max_right _ _))
            (TauCeti.heatKernel_pos hτ _).le
        · rw [integral_mul_const, integral_sub_left_eq_self (TauCeti.heatKernel (t - s)) volume x,
            TauCeti.integral_heatKernel hτ, one_mul]
      have hb2 : |2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y))
          (gradient η y) * v s y| ≤
          2 * K₁ * M_grad * M_v * (t - s) ^ (-1 / 2 : ℝ) := by
        rw [abs_mul, abs_of_pos two_pos]
        have hg_int : Integrable (fun y : E ↦
            ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) : E → ℝ) (x - y)‖ *
              (M_grad * M_v)) volume :=
          (((TauCeti.integrable_iteratedFDeriv_heatKernel hτ 1).norm).comp_sub_left x).mul_const _
        have h2_le : |∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y))
            (gradient η y) * v s y| ≤
            (∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) : E → ℝ) z‖) *
              (M_grad * M_v) := by
          refine abs_integral_le_integral_abs.trans ((integral_mono
            ((((((TauCeti.contDiff_heatKernel (k := 1) (t - s)).continuous_gradient
              one_ne_zero).comp (continuous_const.sub continuous_id)).inner
                ((hη2.of_le one_le_two).continuous_gradient one_ne_zero)).mul
                  (v_c0 s).continuous_extendZero).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hηc fun y hy ↦ by
                by_contra hny
                refine hy ?_
                change inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
                  (v_c0 s).extendZero y = 0
                rw [TauCeti.gradient_of_notMem_tsupport hny, inner_zero_right, zero_mul])).abs
            hg_int fun y ↦ ?_).trans_eq ?_)
          · change |inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
                (v_c0 s).extendZero y| ≤
              ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) : E → ℝ) (x - y)‖ * (M_grad * M_v)
            rw [abs_mul]
            have hnorm_eq : ‖gradient (TauCeti.heatKernel (t - s)) (x - y)‖ =
                ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) : E → ℝ) (x - y)‖ := by
              rw [TauCeti.norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one]
            have hcs : |inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y)| *
                |(v_c0 s).extendZero y| ≤
                (‖gradient (TauCeti.heatKernel (t - s)) (x - y)‖ * ‖gradient η y‖) *
                  |(v_c0 s).extendZero y| :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
            refine hcs.trans ?_
            rw [hnorm_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hM_grad y) (hv_bd s hsI y) (abs_nonneg _) (le_max_right _ _))
              (norm_nonneg _)
          · rw [integral_mul_const,
              integral_sub_left_eq_self
                (fun z : E ↦ ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) : E → ℝ) z‖) volume x]
        calc 2 * |∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y))
                (gradient η y) * v s y|
            ≤ 2 * ((∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) : E → ℝ) z‖) *
                (M_grad * M_v)) := mul_le_mul_of_nonneg_left h2_le two_pos.le
          _ ≤ 2 * ((K₁ * (t - s) ^ (-1 / 2 : ℝ)) * (M_grad * M_v)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hK₁ (t - s) hτ) (mul_nonneg (le_max_right _ _) hMv_nn))
                two_pos.le
          _ = 2 * K₁ * M_grad * M_v * (t - s) ^ (-1 / 2 : ℝ) := by ring
      exact add_le_add hb1 hb2
    have hΦ_Icc : IntegrableOn Φ (uIcc t₀ t) volume := by
      rw [uIcc_of_le hlt.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mp hΦ_int
    have hprim := intervalIntegral.continuousOn_primitive_interval hΦ_Icc
    rw [uIcc_of_le hlt.le] at hprim
    have hsub_lim : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝[Icc t₀ t] t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_sub_left t).continuousAt (x := (0 : ℝ))).tendsto
            |>.mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun ε hε ↦
            ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
    have h1 := (hprim t ⟨hlt.le, le_rfl⟩).tendsto.comp hsub_lim
    rwa [cutoffCommutatorPotential_def]

end WeakCutoffLocalization

section MildCutoffIdentities

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- **Exact cutoff heat localization identity for the $C_0(\overline{\Omega})$ Dirichlet
semigroup.** For any bounded $C^{2,\alpha}$ domain $\Omega \subset \mathbb{R}^n$, any smooth
cutoff $\eta \in C_c^\infty(\Omega)$, any initial datum $f_0 \in C_0(\overline{\Omega})$, and
every $t_0 \le t$ and $x \in \mathbb{R}^n$, the zero-extended homogeneous Dirichlet evolution
$v(s) = T_{C_0}(s - t_0) f_0$ satisfies
$\eta(x) v(t, x) = (K_{t - t_0} \star (\eta v(t_0)))(x) + P_\eta[v](t_0, t, x)$
with no interior differentiability hypotheses on $v$. -/
theorem cutoff_dirichletSemigroupC0_identity (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Ω)
    (f₀ : DirichletC0Space Ω) {t₀ t : ℝ} (ht₀t : t₀ ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun s y ↦ (dirichletSemigroupC0 hα hα1 hΩ (s - t₀).toNNReal f₀).extendZero y
    η x * v t x =
      TauCeti.heatCauchyPotential (fun y ↦ η y * f₀.extendZero y) (t - t₀) x +
        cutoffCommutatorPotential η v t₀ t x := by
  intro v
  let S₀ := (dirichletSemigroupC0 hα hα1 hΩ).toStronglyContinuousSemigroup
  rcases ht₀t.eq_or_lt with rfl | hlt
  · simp [v, cutoffCommutatorPotential_self,
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩ.isOpen⟩
  let v_c0 : ℝ → DirichletC0Space Ω := fun s ↦ dirichletSemigroupC0 hα hα1 hΩ (s - t₀).toNNReal f₀
  have hv_c0_cont : Continuous v_c0 := by
    have h := (S₀.continuous_realOperator_apply f₀).comp (continuous_sub_right t₀)
    refine h.congr fun s ↦ ?_
    change S₀.realOperator (s - t₀) f₀ = dirichletSemigroupC0 hα hα1 hΩ (s - t₀).toNNReal f₀
    rw [S₀.realOperator_def]; rfl
  obtain ⟨hlim_lhs, hlim_rhs⟩ := tendsto_heatKernel_cutoff_and_commutator hη hηc hlt
    hv_c0_cont.continuousOn x
  have hstep_ε : ∀ {ε : ℝ}, 0 < ε → ε ≤ t - t₀ →
      (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * v (t - ε) y)) x -
        TauCeti.heatCauchyPotential (fun y ↦ η y * f₀.extendZero y) (t - t₀) x =
        ∫ s in t₀..(t - ε),
          ((∫ y : E, TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * v s y)) -
            2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
              v s y) := by
    intro ε hε hε_le
    have hε_le' : t₀ ≤ t - ε := by linarith
    have hid := inner_dirichletSemigroupL2_heatKernel_cutoff_sub (Ω := Ωo) hΩ.isBounded hη hηc
      hη_supp hε hε_le' x (dirichletC0ToL2 hΩ.isBounded f₀)
    have hterm1 : ⟪dirichletSemigroupL2 Ωo (t - ε - t₀).toNNReal
        (dirichletC0ToL2 hΩ.isBounded f₀), heatCutoffLp Ωo hη hηc t x (t - ε)⟫_ℝ =
        (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * v (t - ε) y)) x := by
      have hae_v : (dirichletC0ToL2 hΩ.isBounded (v_c0 (t - ε)) : E → ℝ) =ᵐ[volume.restrict
          (Ωo : Set E)] (v_c0 (t - ε)).extendZero :=
        coeFn_dirichletC0ToL2 hΩ.isBounded (v_c0 (t - ε))
      rw [← dirichletC0ToL2_dirichletSemigroupC0 hα hα1 hΩ (t - ε - t₀).toNNReal f₀,
        inner_heatCutoffLp_eq_convolution (Ω := Ωo) hη hηc hη_supp x hae_v,
        show t - (t - ε) = ε by ring]
    have hterm2 : ⟪dirichletC0ToL2 hΩ.isBounded f₀, heatCutoffLp Ωo hη hηc t x t₀⟫_ℝ =
        TauCeti.heatCauchyPotential (fun y ↦ η y * f₀.extendZero y) (t - t₀) x := by
      have hae_f : (dirichletC0ToL2 hΩ.isBounded f₀ : E → ℝ) =ᵐ[volume.restrict (Ωo : Set E)]
          f₀.extendZero := coeFn_dirichletC0ToL2 hΩ.isBounded f₀
      rw [inner_heatCutoffLp_eq_convolution (Ω := Ωo) hη hηc hη_supp x hae_f,
        TauCeti.heatCauchyPotential_eq_convolution _ (sub_pos.mpr hlt) x]
    rw [hterm1, hterm2] at hid
    rw [hid]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← dirichletC0ToL2_dirichletSemigroupC0 hα hα1 hΩ (s - t₀).toNNReal f₀]
    exact inner_commutatorKernelLp_eq_commutator (Ω := Ωo) hΩ.isBounded hη hηc hη_supp x (v_c0 s)
  have hlim_diff := hlim_lhs.sub (tendsto_const_nhds
    (x := TauCeti.heatCauchyPotential (fun y ↦ η y * f₀.extendZero y) (t - t₀) x))
  have heq := tendsto_nhds_unique (hlim_diff.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun ε hε ↦
      hstep_ε hε.1 hε.2.le)) hlim_rhs
  linarith

/-- **Exact cutoff heat localization identity for inhomogeneous Duhamel mild solutions.**
Let $\Omega \subset \mathbb{R}^n$ be a bounded open domain, $\eta \in C_c^\infty(\Omega)$,
$u_{C_0} \in C([t_0, T_1]; C_0(\overline{\Omega}))$, and $g : \mathbb{R} \to \mathbb{R}^n \to
\mathbb{R}$ uniformly bounded on $[t_0, T_1] \times \mathrm{tsupport}(\eta)$ and representing
a continuous forcing $G_2 \in C([t_0, T_1]; L^2(\Omega))$ such that $u_{C_0}$ satisfies the
$L^2(\Omega)$ mild Duhamel equation on $[t_0, T_1]$. Then for every $t \in [t_0, T_1]$ and
$x \in \mathbb{R}^n$, the zero-extended profile $u(s, y) = (u_{C_0}(s))^{\mathrm{ext}}(y)$
satisfies
$\eta(x) u(t, x) = \mathrm{heatMildExpr}(\eta u(t_0), \eta g, t_0, t)(x)
+ P_\eta[u](t_0, t, x)$. -/
theorem cutoff_dirichletMild_identity {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Ω)
    {t₀ T₁ M_g : ℝ} {u_c0 : ℝ → DirichletC0Space Ω} (hu_c0_cont : ContinuousOn u_c0 (Icc t₀ T₁))
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_bd : ∀ r ∈ Icc t₀ T₁, ∀ y ∈ tsupport η, |g r y| ≤ M_g)
    {G₂ : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hG₂_cont : ContinuousOn G₂ (Icc t₀ T₁))
    (hG₂_ae : ∀ r ∈ Icc t₀ T₁, (G₂ r : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g r)
    (hmild : ∀ s ∈ Icc t₀ T₁,
      dirichletC0ToL2 hΩb (u_c0 s) =
        dirichletSemigroupL2 ⟨Ω, hΩo⟩ (s - t₀).toNNReal (dirichletC0ToL2 hΩb (u_c0 t₀)) +
          ∫ r in t₀..s, dirichletSemigroupL2 ⟨Ω, hΩo⟩ (s - r).toNNReal (G₂ r))
    {t : ℝ} (ht : t ∈ Icc t₀ T₁) (x : EuclideanSpace ℝ (Fin n)) :
    let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ (u_c0 s).extendZero y
    η x * u t x =
      heatMildExpr (fun y ↦ η y * u t₀ y) (fun s y ↦ η y * g s y) t₀ t x +
        cutoffCommutatorPotential η u t₀ t x := by
  intro u
  rcases ht.1.eq_or_lt with rfl | hlt
  · simp [heatMildExpr_self, cutoffCommutatorPotential_self]
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩo⟩
  let S₂ := (dirichletSemigroupL2 Ωo).toStronglyContinuousSemigroup
  have hIcc_sub : Icc t₀ t ⊆ Icc t₀ T₁ := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨hlim_lhs, hlim_rhs⟩ := tendsto_heatKernel_cutoff_and_commutator hη hηc hlt
    (hu_c0_cont.mono hIcc_sub) x
  have hG₂_t : ContinuousOn G₂ (Icc t₀ t) := hG₂_cont.mono hIcc_sub
  have hinner_int : ∀ {a b : ℝ} {h : ℝ → Lp ℝ 2 (volume.restrict Ω)}
      (hh : IntervalIntegrable h volume a b) (w : Lp ℝ 2 (volume.restrict Ω)),
      ⟪∫ r in a..b, h r, w⟫_ℝ = ∫ r in a..b, ⟪h r, w⟫_ℝ := fun {a b h} hh w ↦ by
    have h1 := (innerSL ℝ w).intervalIntegral_comp_comm hh
    simp only [innerSL_apply_apply] at h1
    rw [real_inner_comm]
    exact h1.symm.trans (intervalIntegral.integral_congr fun r _ ↦ real_inner_comm (h r) w)
  have hstep_ε : ∀ {ε : ℝ}, 0 < ε → ε < t - t₀ →
      (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * u (t - ε) y)) x -
        TauCeti.heatCauchyPotential (fun y ↦ η y * u t₀ y) (t - t₀) x -
        (∫ r in t₀..(t - ε), TauCeti.heatCauchyPotential (fun y ↦ η y * g r y) (t - r) x) =
        ∫ s in t₀..(t - ε),
          ((∫ y : E, TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * u s y)) -
            2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
              u s y) := by
    intro ε hε hε_lt
    have hε_le' : t₀ < t - ε := by linarith
    have htε_mem : t - ε ∈ Icc t₀ T₁ := ⟨hε_le'.le, by linarith [hε, ht.2]⟩
    let ψ_lp := heatCutoffLp Ωo hη hηc t x
    let comm_lp := commutatorKernelLp Ωo hη hηc t x
    have hψ_cont : ContinuousOn ψ_lp (Icc t₀ (t - ε)) :=
      continuousOn_heatCutoffLp hΩb hη hηc hε x
    have hcomm_cont : ContinuousOn comm_lp (Icc t₀ (t - ε)) :=
      continuousOn_commutatorKernelLp hΩb hη hηc hε x
    have horb_G : ContinuousOn (fun p : ℝ × ℝ ↦
        dirichletSemigroupL2 Ωo (p.2 - p.1).toNNReal (G₂ p.1))
        (Icc t₀ (t - ε) ×ˢ Icc t₀ (t - ε)) := by
      have hc := S₂.continuousOn_realOperator_apply
        (continuousOn_snd.sub continuousOn_fst) (hG₂_t.comp continuousOn_fst fun p (hp :
          p ∈ Icc t₀ (t - ε) ×ˢ Icc t₀ (t - ε)) ↦ ⟨hp.1.1, hp.1.2.trans (by linarith [hε])⟩)
      refine hc.congr fun p _ ↦ ?_
      change dirichletSemigroupL2 Ωo (p.2 - p.1).toNNReal (G₂ p.1) =
        S₂.realOperator (p.2 - p.1) (G₂ p.1)
      rw [S₂.realOperator_def]; rfl
    have hint_s : ∀ s ∈ Icc t₀ (t - ε),
        IntervalIntegrable (fun r ↦ dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r))
          volume t₀ s := fun s hs ↦
      ((horb_G.comp (continuousOn_id.prodMk continuousOn_const) fun r (hr : r ∈ Icc t₀ s) ↦
        ⟨⟨hr.1, hr.2.trans hs.2⟩, hs⟩).intervalIntegrable_of_Icc hs.1)
    have hm_tε := congrArg (fun z ↦ ⟪z, ψ_lp (t - ε)⟫_ℝ) (hmild (t - ε) htε_mem)
    rw [inner_add_left, hinner_int (hint_s (t - ε) ⟨hε_le'.le, le_rfl⟩) (ψ_lp (t - ε))] at hm_tε
    have hid_u₀ := inner_dirichletSemigroupL2_heatKernel_cutoff_sub (Ω := Ωo) hΩb hη hηc hη_supp
      hε hε_le'.le x (dirichletC0ToL2 hΩb (u_c0 t₀))
    have hid_G : ∀ r ∈ Icc t₀ (t - ε),
        ⟪dirichletSemigroupL2 Ωo (t - ε - r).toNNReal (G₂ r), ψ_lp (t - ε)⟫_ℝ =
          ⟪G₂ r, ψ_lp r⟫_ℝ +
            ∫ s in r..(t - ε), ⟪dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r), comm_lp s⟫_ℝ :=
      fun r hr ↦ by
        have h := inner_dirichletSemigroupL2_heatKernel_cutoff_sub (Ω := Ωo) hΩb hη hηc hη_supp
          hε hr.2 x (G₂ r)
        dsimp only [ψ_lp, comm_lp]; linarith
    let K_cont : ℝ × ℝ → ℝ := fun p ↦
      ⟪dirichletSemigroupL2 Ωo (p.2 - p.1).toNNReal (G₂ p.1), comm_lp p.2⟫_ℝ
    have hK_cont : ContinuousOn K_cont (Icc t₀ (t - ε) ×ˢ Icc t₀ (t - ε)) :=
      horb_G.inner (hcomm_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
    let F_tri : ℝ → ℝ → ℝ := fun r s ↦ if r ≤ s then K_cont (r, s) else 0
    have hF_tri_int : IntegrableOn (Function.uncurry F_tri)
        (uIoc t₀ (t - ε) ×ˢ uIoc t₀ (t - ε)) (volume.prod volume) := by
      rw [uIoc_of_le hε_le'.le]
      have hmeas_tri : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
        isClosed_le continuous_fst continuous_snd |>.measurableSet
      have heq_ind : Set.EqOn (Function.uncurry F_tri)
          ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator K_cont)
          (Ioc t₀ (t - ε) ×ˢ Ioc t₀ (t - ε)) := fun p _ ↦ by
        simp [Function.uncurry, F_tri, Set.indicator]
      refine IntegrableOn.congr_fun ?_ heq_ind.symm (measurableSet_Ioc.prod measurableSet_Ioc)
      have hsub_Icc : Ioc t₀ (t - ε) ×ˢ Ioc t₀ (t - ε) ⊆ Icc t₀ (t - ε) ×ˢ Icc t₀ (t - ε) :=
        Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
      exact ((hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        hsub_Icc).indicator hmeas_tri
    have hfub := intervalIntegral_intervalIntegral_swap hF_tri_int
    have hfub_lhs_pt : ∀ r ∈ Icc t₀ (t - ε),
        (∫ s in t₀..(t - ε), F_tri r s) = ∫ s in r..(t - ε), K_cont (r, s) := fun r hr ↦ by
      have h1 : IntervalIntegrable (F_tri r) volume t₀ r := by
        have hae : (F_tri r) =ᵐ[volume.restrict (uIoc t₀ r)] 0 := by
          rw [uIoc_of_le hr.1, ← restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          simp [F_tri, not_le.mpr hs.2]
        exact intervalIntegrable_const.congr_ae hae.symm
      have h2 : IntervalIntegrable (F_tri r) volume r (t - ε) := by
        have hc : ContinuousOn (fun s ↦ K_cont (r, s)) (Icc r (t - ε)) :=
          hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
            ⟨hr, ⟨hr.1.trans hs.1, hs.2⟩⟩
        exact (hc.intervalIntegrable_of_Icc hr.2).congr fun s hs ↦ by
          rw [uIoc_of_le hr.2] at hs
          simp [F_tri, hs.1.le]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hz1 : (∫ s in t₀..r, F_tri r s) = 0 := by
        rw [intervalIntegral.integral_of_le hr.1, ← restrict_Ioo_eq_restrict_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        simp [F_tri, not_le.mpr hs.2]
      have hz2 : (∫ s in r..(t - ε), F_tri r s) = ∫ s in r..(t - ε), K_cont (r, s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.2] at hs
        simp [F_tri, hs.1]
      rw [hz1, zero_add, hz2]
    have hfub_lhs : (∫ r in t₀..(t - ε), ∫ s in t₀..(t - ε), F_tri r s) =
        ∫ r in t₀..(t - ε), ∫ s in r..(t - ε), K_cont (r, s) :=
      intervalIntegral.integral_congr fun r hr ↦ hfub_lhs_pt r (uIcc_of_le hε_le'.le ▸ hr)
    have hfub_rhs : (∫ s in t₀..(t - ε), ∫ r in t₀..(t - ε), F_tri r s) =
        ∫ s in t₀..(t - ε),
          ⟪∫ r in t₀..s, dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r), comm_lp s⟫_ℝ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hε_le'.le] at hs
      have h1 : IntervalIntegrable (fun r ↦ F_tri r s) volume t₀ s := by
        have hc : ContinuousOn (fun r ↦ K_cont (r, s)) (Icc t₀ s) :=
          hK_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦
            ⟨⟨hr.1, hr.2.trans hs.2⟩, hs⟩
        exact (hc.intervalIntegrable_of_Icc hs.1).congr fun r hr ↦ by
          rw [uIoc_of_le hs.1] at hr
          simp [F_tri, hr.2]
      have h2 : IntervalIntegrable (fun r ↦ F_tri r s) volume s (t - ε) := by
        have hae : (fun r ↦ F_tri r s) =ᵐ[volume.restrict (uIoc s (t - ε))] 0 := by
          rw [uIoc_of_le hs.2]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          simp [F_tri, not_le.mpr hr.1]
        exact intervalIntegrable_const.congr_ae hae.symm
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hz2 : (∫ r in s..(t - ε), F_tri r s) = 0 := by
        rw [intervalIntegral.integral_of_le hs.2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        simp [F_tri, not_le.mpr hr.1]
      have hz1 : (∫ r in t₀..s, F_tri r s) = ∫ r in t₀..s, K_cont (r, s) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr
        simp [F_tri, hr.2]
      rw [hz2, add_zero, hz1, hinner_int (hint_s s hs) (comm_lp s)]
    have hint_Gr_ψ : IntervalIntegrable (fun r ↦ ⟪G₂ r, ψ_lp r⟫_ℝ) volume t₀ (t - ε) :=
      ((hG₂_t.mono fun _ (hr : _ ∈ Icc t₀ (t - ε)) ↦ ⟨hr.1, hr.2.trans (by linarith [hε])⟩).inner
        hψ_cont).intervalIntegrable_of_Icc hε_le'.le
    have hint_tri_r : IntervalIntegrable (fun r ↦ ∫ s in r..(t - ε), K_cont (r, s))
        volume t₀ (t - ε) := by
      have hprod_int : Integrable (Function.uncurry F_tri)
          ((volume.restrict (uIoc t₀ (t - ε))).prod (volume.restrict (uIoc t₀ (t - ε)))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hleft : IntervalIntegrable (fun r ↦ ∫ s in t₀..(t - ε), F_tri r s)
          volume t₀ (t - ε) := by
        rw [intervalIntegrable_iff]
        refine hprod_int.integral_prod_left.congr (ae_of_all _ fun r ↦ ?_)
        dsimp only [Function.uncurry]
        rw [uIoc_of_le hε_le'.le, ← intervalIntegral.integral_of_le hε_le'.le]
      exact hleft.congr fun r hr ↦ hfub_lhs_pt r (Ioc_subset_Icc_self (uIoc_of_le hε_le'.le ▸ hr))
    have hduh_split :
        (∫ r in t₀..(t - ε), ⟪dirichletSemigroupL2 Ωo (t - ε - r).toNNReal (G₂ r),
          ψ_lp (t - ε)⟫_ℝ) =
          (∫ r in t₀..(t - ε), ⟪G₂ r, ψ_lp r⟫_ℝ) +
            ∫ s in t₀..(t - ε),
              ⟪∫ r in t₀..s, dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r), comm_lp s⟫_ℝ := by
      rw [(intervalIntegral.integral_congr fun r hr ↦ hid_G r (uIcc_of_le hε_le'.le ▸ hr)),
        intervalIntegral.integral_add hint_Gr_ψ hint_tri_r, ← hfub_lhs, hfub, hfub_rhs]
    have hint_hom_comm : IntervalIntegrable
        (fun s ↦ ⟪dirichletSemigroupL2 Ωo (s - t₀).toNNReal (dirichletC0ToL2 hΩb (u_c0 t₀)),
          comm_lp s⟫_ℝ) volume t₀ (t - ε) := by
      have horb : ContinuousOn
          (fun s ↦ S₂.realOperator (s - t₀) (dirichletC0ToL2 hΩb (u_c0 t₀))) (Icc t₀ (t - ε)) :=
        S₂.continuousOn_realOperator_apply (continuousOn_id.sub continuousOn_const)
          continuousOn_const
      refine ((horb.congr fun s _ ↦ ?_).inner hcomm_cont).intervalIntegrable_of_Icc hε_le'.le
      rw [S₂.realOperator_def]; rfl
    have hint_duh_comm : IntervalIntegrable
        (fun s ↦ ⟪∫ r in t₀..s, dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r), comm_lp s⟫_ℝ)
        volume t₀ (t - ε) := by
      have heq_sub : ∀ s ∈ Icc t₀ (t - ε),
          ⟪∫ r in t₀..s, dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r), comm_lp s⟫_ℝ =
            ⟪dirichletC0ToL2 hΩb (u_c0 s), comm_lp s⟫_ℝ -
              ⟪dirichletSemigroupL2 Ωo (s - t₀).toNNReal (dirichletC0ToL2 hΩb (u_c0 t₀)),
                comm_lp s⟫_ℝ := fun s hs ↦ by
        rw [eq_sub_of_add_eq' (hmild s ⟨hs.1, hs.2.trans (by linarith [hε, ht.2])⟩).symm,
          inner_sub_left]
      have htot_cont : ContinuousOn (fun s ↦ ⟪dirichletC0ToL2 hΩb (u_c0 s), comm_lp s⟫_ℝ)
          (Icc t₀ (t - ε)) :=
        ((dirichletC0ToL2 hΩb).continuous.comp_continuousOn
          (hu_c0_cont.mono fun _ (hs : _ ∈ Icc t₀ (t - ε)) ↦
            ⟨hs.1, hs.2.trans (by linarith [hε, ht.2])⟩)).inner hcomm_cont
      exact ((htot_cont.intervalIntegrable_of_Icc hε_le'.le).sub hint_hom_comm).congr fun s hs ↦
        (heq_sub s (Ioc_subset_Icc_self (uIoc_of_le hε_le'.le ▸ hs))).symm
    have hcomb :
        ⟪dirichletC0ToL2 hΩb (u_c0 (t - ε)), ψ_lp (t - ε)⟫_ℝ -
          ⟪dirichletC0ToL2 hΩb (u_c0 t₀), ψ_lp t₀⟫_ℝ -
          (∫ r in t₀..(t - ε), ⟪G₂ r, ψ_lp r⟫_ℝ) =
          ∫ s in t₀..(t - ε), ⟪dirichletC0ToL2 hΩb (u_c0 s), comm_lp s⟫_ℝ := by
      have hsum_comm :
          (∫ s in t₀..(t - ε),
            ⟪dirichletSemigroupL2 Ωo (s - t₀).toNNReal (dirichletC0ToL2 hΩb (u_c0 t₀)),
              comm_lp s⟫_ℝ) +
          (∫ s in t₀..(t - ε),
            ⟪∫ r in t₀..s, dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r), comm_lp s⟫_ℝ) =
          ∫ s in t₀..(t - ε), ⟪dirichletC0ToL2 hΩb (u_c0 s), comm_lp s⟫_ℝ := by
        rw [← intervalIntegral.integral_add hint_hom_comm hint_duh_comm]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hε_le'.le] at hs
        rw [← inner_add_left, ← hmild s ⟨hs.1, hs.2.trans (by linarith [hε, ht.2])⟩]
      linarith [hm_tε, hid_u₀, hduh_split, hsum_comm]
    have hterm1 : ⟪dirichletC0ToL2 hΩb (u_c0 (t - ε)), ψ_lp (t - ε)⟫_ℝ =
        (TauCeti.heatKernel ε ⋆ (fun y ↦ η y * u (t - ε) y)) x := by
      rw [inner_heatCutoffLp_eq_convolution (Ω := Ωo) hη hηc hη_supp x
          (coeFn_dirichletC0ToL2 hΩb (u_c0 (t - ε))), show t - (t - ε) = ε by ring]
    have hterm2 : ⟪dirichletC0ToL2 hΩb (u_c0 t₀), ψ_lp t₀⟫_ℝ =
        TauCeti.heatCauchyPotential (fun y ↦ η y * u t₀ y) (t - t₀) x := by
      rw [inner_heatCutoffLp_eq_convolution (Ω := Ωo) hη hηc hη_supp x
          (coeFn_dirichletC0ToL2 hΩb (u_c0 t₀)),
        TauCeti.heatCauchyPotential_eq_convolution _ (sub_pos.mpr hlt) x]
    have hterm3 : (∫ r in t₀..(t - ε), ⟪G₂ r, ψ_lp r⟫_ℝ) =
        ∫ r in t₀..(t - ε), TauCeti.heatCauchyPotential (fun y ↦ η y * g r y) (t - r) x := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hε_le'.le] at hr
      rw [inner_heatCutoffLp_eq_convolution (Ω := Ωo) hη hηc hη_supp x
          (hG₂_ae r ⟨hr.1, hr.2.trans (by linarith [hε, ht.2])⟩),
        TauCeti.heatCauchyPotential_eq_convolution _ (by linarith [hr.2, hε]) x]
    have hterm4 : (∫ s in t₀..(t - ε), ⟪dirichletC0ToL2 hΩb (u_c0 s), comm_lp s⟫_ℝ) =
        ∫ s in t₀..(t - ε),
          ((∫ y : E, TauCeti.heatKernel (t - s) (x - y) * (Laplacian.laplacian η y * u s y)) -
            2 * ∫ y : E, inner ℝ (gradient (TauCeti.heatKernel (t - s)) (x - y)) (gradient η y) *
              u s y) :=
      intervalIntegral.integral_congr fun s _ ↦
        inner_commutatorKernelLp_eq_commutator (Ω := Ωo) hΩb hη hηc hη_supp x (u_c0 s)
    rwa [hterm1, hterm2, hterm3, hterm4] at hcomb
  let Ψ_G : ℝ → ℝ := fun r ↦ TauCeti.heatCauchyPotential (fun y ↦ η y * g r y) (t - r) x
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  let M_η : ℝ := max Cη 0; let M_g' : ℝ := max M_g 0
  have hΨ_G_cont : ContinuousOn Ψ_G (Ioo t₀ t) := by
    intro r₀ hr₀; set δ₀ : ℝ := (t - r₀) / 2
    have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hr₀.2)
    let S : Set ℝ := Ioo t₀ (t - δ₀)
    have hr₀S : r₀ ∈ S := ⟨hr₀.1, by dsimp [δ₀]; linarith [hr₀.2]⟩
    have hnhds_eq : 𝓝[Ioo t₀ t] r₀ = 𝓝[S] r₀ := le_antisymm
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr₀S)))
      (nhdsWithin_mono r₀ fun r hr ↦ ⟨hr.1, hr.2.trans (by linarith [hδ₀])⟩)
    have hc_S : ContinuousOn (fun r ↦ ⟪G₂ r, heatCutoffLp Ωo hη hηc t x r⟫_ℝ) S :=
      (hG₂_t.mono fun _ (hr : _ ∈ S) ↦ ⟨hr.1.le, (hr.2.trans (by linarith [hδ₀])).le⟩).inner
        ((continuousOn_heatCutoffLp (t₀ := t₀) hΩb hη hηc hδ₀ x).mono fun _ (hr : _ ∈ S) ↦
          ⟨hr.1.le, hr.2.le⟩)
    have heq_S : Set.EqOn Ψ_G (fun r ↦ ⟪G₂ r, heatCutoffLp Ωo hη hηc t x r⟫_ℝ) S := fun r hr ↦ by
      dsimp only [Ψ_G]
      rw [inner_heatCutoffLp_eq_convolution (Ω := Ωo) hη hηc hη_supp x
          (hG₂_ae r ⟨hr.1.le, (hr.2.trans (by linarith [hδ₀])).le.trans ht.2⟩),
        TauCeti.heatCauchyPotential_eq_convolution _ (by linarith [hr.2, hδ₀]) x]
    rw [ContinuousWithinAt, hnhds_eq]; exact (hc_S.congr heq_S) r₀ hr₀S
  have hΨ_G_int : IntegrableOn Ψ_G (uIcc t₀ t) volume := by
    rw [uIcc_of_le hlt.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le,
      intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
    refine (integrableOn_const (C := M_η * M_g') (s := Ioo t₀ t) (by simp)).mono'
      (hΨ_G_cont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        TauCeti.norm_heatCauchyPotential_le (fun y ↦ ?_) (t - r) x)
    by_cases hy : y ∈ tsupport η
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hCη y).trans (le_max_left _ _))
        ((hg_bd r ⟨hr.1.le, hr.2.le.trans ht.2⟩ y hy).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, norm_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hprim_G := intervalIntegral.continuousOn_primitive_interval hΨ_G_int
  rw [uIcc_of_le hlt.le] at hprim_G
  have hsub_lim : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝[Icc t₀ t] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_sub_left t).continuousAt (x := (0 : ℝ))).tendsto
          |>.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun ε hε ↦
          ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
  have hlim_duh : Tendsto (fun ε : ℝ ↦ ∫ r in t₀..(t - ε), Ψ_G r) (𝓝[>] 0)
      (𝓝 (∫ r in t₀..t, Ψ_G r)) := (hprim_G t ⟨hlt.le, le_rfl⟩).tendsto.comp hsub_lim
  have hlim_tot := (hlim_lhs.sub (tendsto_const_nhds
    (x := TauCeti.heatCauchyPotential (fun y ↦ η y * u t₀ y) (t - t₀) x))).sub hlim_duh
  have heq := tendsto_nhds_unique (hlim_tot.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun ε hε ↦
      hstep_ε hε.1 hε.2)) hlim_rhs
  rw [heatMildExpr_def]; linarith

end MildCutoffIdentities
end TauCeti.PDE
end
