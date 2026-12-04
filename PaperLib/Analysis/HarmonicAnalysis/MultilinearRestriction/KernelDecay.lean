module

public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Curved-Surface Multiplier Kernel Decay, Uniform $L^1$ Bounds, and Spatial Localization

Under standard Lean axioms, harmonic-analytic infrastructure for curved hypersurface Fourier
multipliers at thickness
$\delta > 0$: rapid spatial decay weights $\mathfrak{K}_M(x) = (1 + \delta \|x\|)^{-M}$, pointwise
nonstationary-phase kernel decay estimates, uniform $L^1$ kernel bounds
$\|K_\delta\|_{L^1(\mathbb{R}^d)} \le C \delta^{-(d-1)/2}$, and rapid-decay convolution and
off-ball spatial localization estimates.

## Main declarations

* `MeasureTheory.decayWeight`: rapidly decaying spatial weight $(1 + \delta \|x\|)^{-M}$ at scale
  $\delta$, with API lemmas `decayWeight_def`, `decayWeight_apply`, `decayWeight_zero`,
  `decayWeight_pos`, `decayWeight_le_one`, `decayWeight_lt_one`, `decayWeight_anti`,
  `decayWeight_eq_inv_pow`, `decayWeight_eq_comp_smul`.
* `MeasureTheory.integrable_decayWeight`, `MeasureTheory.integral_decayWeight_eq`,
  `MeasureTheory.integral_decayWeight_le`: integrability, scale invariance, and uniform $L^1$
  control for $\delta^d \mathfrak{K}_M$ when $M > d$.
* `MeasureTheory.decayWeight_offBall_le`: off-ball rapid-decay tail gain on $B(z, \delta^{-1})$
  for points outside $B(z, 2 \delta^{-(1+\varepsilon)})$.
* `MeasureTheory.curvedKernel`: curved-surface Fourier multiplier kernel $K_\delta$, with
  `curvedKernel_def`, `curvedKernel_apply`, `curvedKernel_zero_cutoff`, and the non-vanishing
  witness `curvedKernel_const_indicator_zero`.
* `MeasureTheory.norm_curvedKernel_le`: pointwise rapid decay
  $\|K_\delta(x)\| \le C \delta \sigma^{d-1} (1 + \delta \|x\|)^{-M}$ uniform in
  $\delta, \sigma, \xi_0$ and the symbol data.
* `MeasureTheory.lintegral_norm_fourierInv_le`,
  `MeasureTheory.lintegral_norm_curvedKernel_le_of_one_le`,
  `MeasureTheory.lintegral_norm_curvedKernel_le_rpow`: general $C^{d+1}$ inverse Fourier $L^1$
  bound and uniform $L^1$ kernel estimates for $\delta \ge 1$ and $0 < \delta \le 1$.
* `MeasureTheory.eLpNorm_lconvolution_decayWeight_le`,
  `MeasureTheory.enorm_convolution_le_lconvolution_decayWeight`,
  `MeasureTheory.enorm_convolution_offBall_le`: Young $L^p$ convolution bound for `decayWeight` and
  pointwise full-space and off-ball convolution bounds for rapidly decaying kernels.
-/

@[expose] public section

namespace MeasureTheory

open Complex Real
open scoped ContDiff Convolution ENNReal FourierTransform RealInnerProductSpace

/-! ### Section 1: Rapid decay weights -/

section DecayWeight

/-- Rapidly decaying spatial weight $\mathfrak{K}_M(x) = (1 + \delta \|x\|)^{-M}$ at scale
$\delta > 0$. -/
noncomputable def decayWeight {d : ℕ} (δ : ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + δ * ‖x‖) ^ (-(M : ℝ))

lemma decayWeight_def {d : ℕ} (δ : ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    decayWeight δ M x = (1 + δ * ‖x‖) ^ (-(M : ℝ)) := rfl

@[simp, grind =] lemma decayWeight_apply {d : ℕ} (δ : ℝ) (M : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    decayWeight δ M x = (1 + δ * ‖x‖) ^ (-(M : ℝ)) := rfl

lemma decayWeight_zero {d : ℕ} (δ : ℝ) (M : ℕ) :
    decayWeight δ M (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [decayWeight_apply]

lemma decayWeight_pos {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < decayWeight δ M x := Real.rpow_pos_of_pos (by positivity) _

lemma decayWeight_le_one {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    decayWeight δ M x ≤ 1 := by
  rw [decayWeight_apply, Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [mul_nonneg hδ (norm_nonneg x)]))

/-- Strict decay away from the origin (nontriviality witness for `decayWeight`). -/
lemma decayWeight_lt_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    decayWeight δ M x < 1 := by
  rw [decayWeight_apply, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h1 : 1 < 1 + δ * ‖x‖ := lt_add_of_pos_right 1 (mul_pos hδ (norm_pos_iff.2 hx))
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 hM.ne')

lemma decayWeight_anti {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    decayWeight δ M₂ x ≤ decayWeight δ M₁ x := by
  rw [decayWeight_apply, decayWeight_apply]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg hδ (norm_nonneg x)])
    (neg_le_neg (Nat.cast_le.2 hM))

lemma decayWeight_eq_inv_pow {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    decayWeight δ M x = ((1 + δ * ‖x‖) ^ M)⁻¹ := by
  rw [decayWeight_apply, Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma decayWeight_eq_comp_smul {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    decayWeight δ M x = decayWeight 1 M (δ • x) := by
  simp [decayWeight_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]

/-- For $M > d$ and $\delta > 0$, $\mathfrak{K}_M$ is integrable on $\mathbb{R}^d$. -/
theorem integrable_decayWeight {d M : ℕ} {δ : ℝ} (hδ : 0 < δ) (hM : d < M) :
    Integrable (decayWeight δ M : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (M : ℝ) := by
    simpa [finrank_euclideanSpace_fin] using (Nat.cast_lt (α := ℝ)).2 hM
  have h1 : Integrable (decayWeight 1 M : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume) hfr).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [decayWeight_apply])
  exact (h1.comp_smul hδ.ne').congr
    (Filter.Eventually.of_forall fun x ↦ (decayWeight_eq_comp_smul hδ.le M x).symm)

private lemma integral_decayWeight_one_pos {d M : ℕ} (hM : d < M) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 M x :=
  integral_pos_of_integrable_nonneg_ne_zero
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
    (integrable_decayWeight one_pos hM) (fun x ↦ (decayWeight_pos zero_le_one M x).le)
    (x := (0 : EuclideanSpace ℝ (Fin d))) (decayWeight_pos zero_le_one M 0).ne'

/-- Scaling invariance $\int \delta^d \mathfrak{K}_M(x)\,dx = \int (1 + \|x\|)^{-M}\,dx$. -/
theorem integral_decayWeight_eq {d M : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : EuclideanSpace ℝ (Fin d), δ ^ d * decayWeight δ M x =
      ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 M x := by
  rw [integral_const_mul,
    show (decayWeight δ M : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ decayWeight 1 M (δ • x) from
      funext (decayWeight_eq_comp_smul hδ.le M),
    Measure.integral_comp_smul volume (decayWeight 1 M) δ]
  simp only [smul_eq_mul, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hδ d))]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hδ d).ne', one_mul]

/-- Uniform $L^1$ bound for $\delta^d \mathfrak{K}_M$ when $M > d$. -/
theorem integral_decayWeight_le {d M : ℕ} (hM : d < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∫ x : EuclideanSpace ℝ (Fin d), δ ^ d * decayWeight δ M x ≤ C :=
  ⟨∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 M x, integral_decayWeight_one_pos hM,
    fun hδ ↦ (integral_decayWeight_eq hδ).le⟩

/-- Off-ball rapid-decay tail bound: for $x \in B(z, \delta^{-1})$ and
$y \notin B(z, 2 \delta^{-1-\varepsilon})$,
$\mathfrak{K}_M(x - y) \le \delta^{\varepsilon(M - (d + 1))} \mathfrak{K}_{d+1}(x - y)$. -/
theorem decayWeight_offBall_le {d M : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε) (hM : d + 1 ≤ M) {z x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball z δ⁻¹) (hy : y ∉ Metric.ball z (2 * δ ^ (-(1 + ε)))) :
    decayWeight δ M (x - y) ≤
      δ ^ (ε * ((M : ℝ) - (d + 1))) * decayWeight δ (d + 1) (x - y) := by
  have hxz : ‖x - z‖ < δ⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hyz : 2 * δ ^ (-(1 + ε)) ≤ ‖y - z‖ := by
    simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy
  have hinv_le : δ⁻¹ ≤ δ ^ (-(1 + ε)) := by
    rw [← Real.rpow_neg_one δ]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hxy : δ ^ (-(1 + ε)) ≤ ‖x - y‖ := by
    have htri : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - z)
    rw [norm_sub_rev y x] at htri; linarith
  have hδxy : δ ^ (-ε) ≤ 1 + δ * ‖x - y‖ := by
    have hpow : δ * δ ^ (-(1 + ε)) = δ ^ (-ε) := by
      conv_lhs => arg 1; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_left hxy hδ.le]
  have hdiff : 0 ≤ (M : ℝ) - (d + 1) := by
    have : ((d + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 hM; push_cast at this; linarith
  rw [show decayWeight δ M (x - y) =
      (1 + δ * ‖x - y‖) ^ (-((M : ℝ) - (d + 1))) * decayWeight δ (d + 1) (x - y) by
    rw [decayWeight_apply, decayWeight_apply, ← Real.rpow_add (by positivity)]
    congr 1; push_cast; ring]
  refine mul_le_mul_of_nonneg_right ?_ (decayWeight_pos hδ.le (d + 1) (x - y)).le
  calc (1 + δ * ‖x - y‖) ^ (-((M : ℝ) - (d + 1)))
      ≤ (δ ^ (-ε)) ^ (-((M : ℝ) - (d + 1))) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ _) hδxy (by linarith)
    _ = δ ^ (ε * ((M : ℝ) - (d + 1))) := by rw [← Real.rpow_mul hδ.le]; congr 1; ring

end DecayWeight

/-! ### Section 2: Curved-surface multiplier kernel and pointwise rapid decay -/

section CurvedKernel

/-- The curved-surface Fourier multiplier kernel at thickness $\delta > 0$:
$K_\delta(x) = \mathcal{F}^{-1}(\xi \mapsto
  \varphi(\eta(\xi)(\xi_d - \psi(\xi'))/(C_0 \delta)) \chi(\xi))(x)$. -/
noncomputable def curvedKernel {d : ℕ} (φ : ℝ → ℂ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℂ) (C₀ δ : ℝ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
    φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ)

lemma curvedKernel_def {d : ℕ} (φ : ℝ → ℂ) (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℂ) (C₀ δ : ℝ) :
    curvedKernel φ ψ η χ C₀ δ =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ) := rfl

@[simp, grind =] lemma curvedKernel_apply {d : ℕ} (φ : ℝ → ℂ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℂ) (C₀ δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    curvedKernel φ ψ η χ C₀ δ x =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ) x := rfl

lemma curvedKernel_zero_cutoff {d : ℕ} (φ : ℝ → ℂ) (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    curvedKernel φ ψ η 0 C₀ δ x = 0 := by
  simp [curvedKernel_apply, Real.fourierInv_eq]

private lemma euclidSnoc_zero_zero {d : ℕ} : euclidSnoc (d := d) 0 0 = 0 := by
  ext i; rw [euclidSnoc_apply]; split_ifs <;> rfl

private noncomputable def euclidInitCLM {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).comp
    ((WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)).toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp (bourgainDemeterEuclidSnocLIE hd).symm.toContinuousLinearMap)

private noncomputable def euclidLastCLM {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).comp
    ((WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)).toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp (bourgainDemeterEuclidSnocLIE hd).symm.toContinuousLinearMap)

private lemma euclidInitCLM_apply {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    euclidInitCLM hd x = euclidInit x := rfl

private lemma euclidLastCLM_apply {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLastCLM hd x = euclidLast x := rfl

private lemma norm_euclidInitCLM_le_one {d : ℕ} (hd : 0 < d) : ‖euclidInitCLM hd‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have h := bourgainDemeterEuclidSnoc_sub_norm_sq hd x 0 0
  rw [euclidSnoc_zero_zero, sub_zero, sub_zero, sub_zero] at h
  rw [euclidInitCLM_apply, one_mul]; nlinarith [sq_nonneg (euclidLast x), norm_nonneg x]

private lemma norm_euclidLastCLM_le_one {d : ℕ} (hd : 0 < d) : ‖euclidLastCLM hd‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have h := bourgainDemeterEuclidSnoc_sub_norm_sq hd x 0 0
  rw [euclidSnoc_zero_zero, sub_zero, sub_zero, sub_zero] at h
  rw [euclidLastCLM_apply, one_mul, Real.norm_eq_abs]
  nlinarith [sq_nonneg ‖euclidInit x‖, sq_abs (euclidLast x), norm_nonneg x,
    abs_nonneg (euclidLast x)]

private lemma continuous_euclidInit {d : ℕ} (hd : 0 < d) : Continuous (euclidInit (d := d)) :=
  (euclidInitCLM hd).continuous

private lemma continuous_euclidLast {d : ℕ} (hd : 0 < d) : Continuous (euclidLast (d := d)) :=
  (euclidLastCLM hd).continuous

private lemma norm_iteratedFDeriv_comp_clm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) {f : F → G} {U : Set F} {n : ℕ} {x : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hx : L x ∈ U) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hpre hx,
    L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx le_rfl,
    iteratedFDerivWithin_of_isOpen n hU hx]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
    (by simp [Finset.prod_const])

private lemma iteratedFDeriv_clm_of_two_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {n : ℕ} (hn : 2 ≤ n) (x : E) : iteratedFDeriv ℝ n L x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [← norm_eq_zero, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.norm_map, show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp [iteratedFDeriv_succ_const]

private lemma isClosed_euclidBox {m : ℕ} (a b : Fin m → ℝ) :
    IsClosed {ξ : EuclideanSpace ℝ (Fin m) | ∀ i, ξ i ∈ Set.Icc (a i) (b i)} := by
  rw [show {ξ : EuclideanSpace ℝ (Fin m) | ∀ i, ξ i ∈ Set.Icc (a i) (b i)} =
    ⋂ i : Fin m, {ξ | ξ i ∈ Set.Icc (a i) (b i)} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (by fun_prop)

private lemma isClosed_unitFreqCube (m : ℕ) : IsClosed (unitFreqCube m) := by
  convert isClosed_euclidBox (fun _ : Fin m ↦ (-1 : ℝ)) (fun _ ↦ 1) using 1
  ext ξ; simp [mem_unitFreqCube_iff]

private lemma volume_euclidCube {m : ℕ} (a b : Fin m → ℝ) :
    volume {ξ : EuclideanSpace ℝ (Fin m) | ∀ i, ξ i ∈ Set.Icc (a i) (b i)} =
      ∏ i : Fin m, ENNReal.ofReal (b i - a i) := by
  let e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hpre : {ξ : EuclideanSpace ℝ (Fin m) | ∀ i, ξ i ∈ Set.Icc (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl
  rw [hpre, e.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc

private lemma volume_curvedSlab_le {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin d))
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hψc : ContinuousOn ψ {ζ | ∀ i : Fin (d - 1), |ζ i - euclidInit ξ₀ i| ≤ r}) :
    volume {ξ : EuclideanSpace ℝ (Fin d) |
        (∀ i : Fin d, |ξ i - ξ₀ i| ≤ r) ∧ |euclidLast ξ - ψ (euclidInit ξ)| ≤ h} ≤
      ENNReal.ofReal ((2 * r) ^ (d - 1) * (2 * h)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | (∀ i : Fin d, |ξ i - ξ₀ i| ≤ r) ∧ |euclidLast ξ - ψ (euclidInit ξ)| ≤ h}
  let Q' : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
    {ζ | ∀ i : Fin (d - 1), ζ i ∈ Set.Icc (euclidInit ξ₀ i - r) (euclidInit ξ₀ i + r)}
  have hQ'_eq : {ζ | ∀ i : Fin (d - 1), |ζ i - euclidInit ξ₀ i| ≤ r} = Q' := by
    ext ζ; simp only [Set.mem_ofPred_eq, Q', Set.mem_Icc, abs_sub_le_iff]
    exact ⟨fun H i ↦ ⟨by linarith [(H i).2], by linarith [(H i).1]⟩,
      fun H i ↦ ⟨by linarith [(H i).2], by linarith [(H i).1]⟩⟩
  have hQ_closed : IsClosed {ξ : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ r} := by
    rw [show {ξ : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ r} =
      ⋂ i : Fin d, {ξ | |ξ i - ξ₀ i| ≤ r} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hQ'_closed : IsClosed Q' := isClosed_euclidBox _ _
  have hS_closed : IsClosed S :=
    (ContinuousOn.abs (ContinuousOn.sub (continuous_euclidLast hd).continuousOn
      (hψc.comp (continuous_euclidInit hd).continuousOn fun ξ hξ i ↦ by
        simpa [euclidInit_apply] using hξ ⟨i.1, by omega⟩))).preimage_isClosed_of_isClosed
      hQ_closed isClosed_Iic
  have hpre_eq : (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ euclidSnoc p.1 p.2) ⁻¹' S ⊆
      {p | p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)} := fun p hp ↦
    ⟨fun i ↦ by
      have hi := hp.1 ⟨i.1, by omega⟩
      rw [euclidSnoc_apply, dite_eq_left i.2, abs_sub_le_iff] at hi
      exact ⟨by simp [euclidInit_apply]; linarith, by simp [euclidInit_apply]; linarith⟩,
    by
      have h2 := hp.2; rw [euclidLast_euclidSnoc hd, euclidInit_euclidSnoc, abs_sub_le_iff] at h2
      exact ⟨by linarith, by linarith⟩⟩
  have hT_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ |
      p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)} := by
    have hset : {p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ |
        p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)} =
        (Q' ×ˢ Set.univ) ∩ (fun p ↦ |p.2 - ψ p.1|) ⁻¹' Set.Iic h := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_univ, and_true, Set.mem_preimage, Set.mem_Iic, abs_sub_le_iff]
      exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
        fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩
    rw [hset]
    exact ((ContinuousOn.abs (ContinuousOn.sub (by fun_prop)
      ((hQ'_eq ▸ hψc).comp continuousOn_fst fun p hp ↦ hp.1))).preimage_isClosed_of_isClosed
      (hQ'_closed.prod isClosed_univ) isClosed_Iic).measurableSet
  rw [← (bourgainDemeterMeasurePreserving_euclidSnoc hd).measure_preimage
    hS_closed.measurableSet.nullMeasurableSet]
  calc (volume.prod volume)
        ((fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ euclidSnoc p.1 p.2) ⁻¹' S)
      ≤ (volume.prod volume) {p | p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)} :=
        measure_mono hpre_eq
    _ = ∫⁻ ζ, volume (Prod.mk ζ ⁻¹'
          {p | p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)}) := Measure.prod_apply hT_meas
    _ = ∫⁻ ζ, Q'.indicator (fun _ ↦ ENNReal.ofReal (2 * h)) ζ := lintegral_congr fun ζ ↦ by
        by_cases hζ : ζ ∈ Q'
        · simp only [Set.indicator_of_mem hζ]
          rw [show Prod.mk ζ ⁻¹' {p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ |
              p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)} = Set.Icc (ψ ζ - h) (ψ ζ + h) by
            ext τ; simp [hζ], Real.volume_Icc]; congr 1; ring
        · simp only [Set.indicator_of_notMem hζ]
          rw [show Prod.mk ζ ⁻¹' {p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ |
              p.1 ∈ Q' ∧ p.2 ∈ Set.Icc (ψ p.1 - h) (ψ p.1 + h)} = ∅ by ext τ; simp [hζ],
            measure_empty]
    _ = ENNReal.ofReal (2 * h) * volume Q' := lintegral_indicator_const hQ'_closed.measurableSet _
    _ = ENNReal.ofReal ((2 * r) ^ (d - 1) * (2 * h)) := by
        rw [volume_euclidCube]
        simp only [show ∀ i : Fin (d - 1),
          euclidInit ξ₀ i + r - (euclidInit ξ₀ i - r) = 2 * r from fun _ ↦ by ring,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma curvedSymbol_contDiff_and_deriv_le {d M : ℕ} (hd0 : 0 < d)
    {C₀ Bψ Bη Bφ Bχ δ σ : ℝ} (hC₀ : 0 < C₀) (hBψ : 1 ≤ Bψ) (hBη : 1 ≤ Bη)
    (hBφ : 1 ≤ Bφ) (hBχ : 1 ≤ Bχ) (hδ : 0 < δ) (hσ : 0 < σ)
    {φ : ℝ → ℂ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {Uψ : Set (EuclideanSpace ℝ (Fin (d - 1)))} {Uη : Set (EuclideanSpace ℝ (Fin d))}
    (hφ : ContDiff ℝ M φ) (hφ_bdd : ∀ j ≤ M, ∀ t : ℝ, ‖iteratedDeriv j φ t‖ ≤ Bφ)
    (hUψ : IsOpen Uψ) (hUψ_sub : unitFreqCube (d - 1) ⊆ Uψ) (hψ : ContDiffOn ℝ M ψ Uψ)
    (hψ_bdd : ∀ j ≤ M, ∀ ζ ∈ unitFreqCube (d - 1), ‖iteratedFDeriv ℝ j ψ ζ‖ ≤ Bψ)
    (hUη : IsOpen Uη) (hUη_sub : unitFreqCube d ⊆ Uη) (hη : ContDiffOn ℝ M η Uη)
    (hη_bdd : ∀ j ≤ M, ∀ ξ ∈ unitFreqCube d, ‖iteratedFDeriv ℝ j η ξ‖ ≤ Bη)
    (hχ : ContDiff ℝ M χ) (hχ_cube : tsupport χ ⊆ unitFreqCube d)
    (hχ_bdd : ∀ j ≤ M, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j χ ξ‖ ≤ Bχ * σ ^ (-(j : ℝ))) :
    let m : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun ξ ↦ φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ
    let D₀ : ℝ := 2 * Bη * (1 + Bψ) * max 1 C₀⁻¹
    let L : ℝ := max (max 1 δ⁻¹) (max 1 σ⁻¹)
    ContDiff ℝ M m ∧ ∀ n ≤ M, ∀ ξ,
      ‖iteratedFDeriv ℝ n m ξ‖ ≤ 2 ^ n * (n.factorial : ℝ) * Bφ * Bχ * D₀ ^ n * L ^ n := by
  set m : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ
  set D₀ : ℝ := 2 * Bη * (1 + Bψ) * max 1 C₀⁻¹
  set L : ℝ := max (max 1 δ⁻¹) (max 1 σ⁻¹)
  have hD₀_ge : 1 ≤ D₀ := by
    simpa only [D₀, one_mul] using mul_le_mul (by nlinarith : 1 ≤ 2 * Bη * (1 + Bψ))
      (le_max_left 1 C₀⁻¹) zero_le_one (by positivity)
  have hL_ge : 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  set U : Set (EuclideanSpace ℝ (Fin d)) := Uη ∩ euclidInitCLM hd0 ⁻¹' Uψ
  have hU_open : IsOpen U := hUη.inter (hUψ.preimage (euclidInitCLM hd0).continuous)
  have hinit_cube : ∀ ξ ∈ unitFreqCube d, euclidInitCLM hd0 ξ ∈ unitFreqCube (d - 1) :=
    fun ξ hξ i ↦ by simpa [euclidInitCLM_apply, euclidInit_apply] using
      mem_unitFreqCube_iff.1 hξ ⟨i.1, by omega⟩
  have hcube_sub_U : unitFreqCube d ⊆ U := fun ξ hξ ↦ ⟨hUη_sub hξ, hUψ_sub (hinit_cube ξ hξ)⟩
  set u : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ (C₀ * δ)⁻¹ * (η ξ * (euclidLastCLM hd0 ξ - ψ (euclidInitCLM hd0 ξ)))
  have hf₂_cd : ContDiffOn ℝ M (fun ξ ↦ euclidLastCLM hd0 ξ - ψ (euclidInitCLM hd0 ξ)) U :=
    (euclidLastCLM hd0).contDiff.contDiffOn.sub
      (hψ.comp (euclidInitCLM hd0).contDiff.contDiffOn fun _ hξ ↦ hξ.2)
  have hu_cd : ContDiffOn ℝ M u U :=
    contDiffOn_const.mul ((hη.mono Set.inter_subset_left).mul hf₂_cd)
  have hm_eq : m = fun ξ ↦ φ (u ξ) * χ ξ := funext fun ξ ↦ by
    simp only [m, u, euclidLastCLM_apply, euclidInitCLM_apply, div_eq_inv_mul]
  have hm_cd : ContDiff ℝ M m := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hξ : ξ ∈ unitFreqCube d
    · rw [hm_eq]
      exact (hφ.contDiffAt.comp ξ (hu_cd.contDiffAt (hU_open.mem_nhds (hcube_sub_U hξ)))).mul
        hχ.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq <| by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
          (fun h ↦ hξ (hχ_cube h))] with y hy
        simp [m, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨hm_cd, fun n hn ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ unitFreqCube d
  · have hξU := hcube_sub_U hξ
    have hD_f₂ : ∀ k ≤ M,
        ‖iteratedFDeriv ℝ k (fun y ↦ euclidLastCLM hd0 y - ψ (euclidInitCLM hd0 y)) ξ‖ ≤
          1 + Bψ := fun k hk ↦ by
      have hζ := hinit_cube ξ hξ
      have hcomp_at : ContDiffAt ℝ M (fun y ↦ ψ (euclidInitCLM hd0 y)) ξ :=
        (hψ.contDiffAt (hUψ.mem_nhds (hUψ_sub hζ))).comp ξ (euclidInitCLM hd0).contDiff.contDiffAt
      rw [show (fun y ↦ euclidLastCLM hd0 y - ψ (euclidInitCLM hd0 y)) =
          ⇑(euclidLastCLM hd0) - fun y ↦ ψ (euclidInitCLM hd0 y) from rfl,
        iteratedFDeriv_sub_apply (euclidLastCLM hd0).contDiff.contDiffAt
          (hcomp_at.of_le (Nat.cast_le.2 hk))]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · match k with
        | 0 =>
          rw [norm_iteratedFDeriv_zero, euclidLastCLM_apply, Real.norm_eq_abs,
            euclidLast_of_pos hd0]
          exact abs_le.2 (mem_unitFreqCube_iff.1 hξ ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩)
        | 1 =>
          rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          exact norm_euclidLastCLM_le_one hd0
        | j + 2 =>
          rw [iteratedFDeriv_clm_of_two_le _ (by omega), norm_zero]; exact zero_le_one
      · calc ‖iteratedFDeriv ℝ k (ψ ∘ euclidInitCLM hd0) ξ‖
            ≤ ‖iteratedFDeriv ℝ k ψ (euclidInitCLM hd0 ξ)‖ * ‖euclidInitCLM hd0‖ ^ k :=
              norm_iteratedFDeriv_comp_clm_le (euclidInitCLM hd0) hUψ
                (hψ.of_le (Nat.cast_le.2 hk)) (hUψ_sub hζ)
          _ ≤ Bψ * 1 ^ k := by
              gcongr
              · exact hψ_bdd k hk _ hζ
              · exact norm_euclidInitCLM_le_one hd0
          _ = Bψ := by simp
    have hD_u : ∀ i, 1 ≤ i → i ≤ M → ‖iteratedFDerivWithin ℝ i u U ξ‖ ≤ (D₀ * L) ^ i := by
      intro i hi1 hiM
      have hmul : ‖iteratedFDerivWithin ℝ i
          (fun y ↦ η y * (euclidLastCLM hd0 y - ψ (euclidInitCLM hd0 y))) U ξ‖ ≤
          2 ^ i * Bη * (1 + Bψ) := by
        refine (norm_iteratedFDerivWithin_mul_le (hη.mono Set.inter_subset_left) hf₂_cd
          hU_open.uniqueDiffOn hξU (mod_cast hiM)).trans ?_
        calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k η U ξ‖ *
                ‖iteratedFDerivWithin ℝ (i - k)
                  (fun y ↦ euclidLastCLM hd0 y - ψ (euclidInitCLM hd0 y)) U ξ‖
            ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * Bη * (1 + Bψ) := by
              gcongr with k hk
              · have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                rw [iteratedFDerivWithin_of_isOpen k hU_open hξU]; exact hη_bdd k (by omega) ξ hξ
              · rw [iteratedFDerivWithin_of_isOpen (i - k) hU_open hξU]
                exact hD_f₂ (i - k) (by omega)
          _ = 2 ^ i * Bη * (1 + Bψ) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat]
      have hu_smul : u = (C₀ * δ)⁻¹ •
          fun y ↦ η y * (euclidLastCLM hd0 y - ψ (euclidInitCLM hd0 y)) := rfl
      rw [iteratedFDerivWithin_of_isOpen i hU_open hξU, hu_smul,
        iteratedFDeriv_const_smul_apply
          ((((hη.mono Set.inter_subset_left).mul hf₂_cd).contDiffAt (hU_open.mem_nhds hξU)).of_le
            (Nat.cast_le.2 hiM)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hC₀ hδ)),
        ← iteratedFDerivWithin_of_isOpen i hU_open hξU]
      calc (C₀ * δ)⁻¹ * ‖iteratedFDerivWithin ℝ i
              (fun y ↦ η y * (euclidLastCLM hd0 y - ψ (euclidInitCLM hd0 y))) U ξ‖
          ≤ (C₀ * δ)⁻¹ * (2 ^ i * Bη * (1 + Bψ)) := by gcongr
        _ = 2 ^ i * (Bη * (1 + Bψ)) * C₀⁻¹ * δ⁻¹ := by rw [mul_inv]; ring
        _ ≤ 2 ^ i * (Bη * (1 + Bψ)) ^ i * (max 1 C₀⁻¹) ^ i * L ^ i := by
            gcongr
            · exact le_self_pow₀ (by nlinarith) (by omega)
            · exact (le_max_right 1 C₀⁻¹).trans (le_self_pow₀ (le_max_left 1 C₀⁻¹) (by omega))
            · exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans
                (le_self_pow₀ hL_ge (by omega))
        _ = (D₀ * L) ^ i := by simp only [D₀, mul_pow]; ring
    rw [hm_eq, ← iteratedFDerivWithin_of_isOpen n hU_open hξU]
    refine (norm_iteratedFDerivWithin_mul_le (hφ.contDiffOn.comp hu_cd (Set.mapsTo_univ _ _))
      hχ.contDiffOn hU_open.uniqueDiffOn hξU (mod_cast hn)).trans ?_
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
            ‖iteratedFDerivWithin ℝ k (φ ∘ u) U ξ‖ * ‖iteratedFDerivWithin ℝ (n - k) χ U ξ‖
        ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
            ((n.factorial : ℝ) * Bφ * D₀ ^ n * L ^ k) * (Bχ * L ^ (n - k)) := by
          gcongr with k hk
          · have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            refine (norm_iteratedFDerivWithin_comp_le hφ.contDiffOn hu_cd
              (mod_cast (hkn.trans hn)) uniqueDiffOn_univ hU_open.uniqueDiffOn
              (Set.mapsTo_univ _ _) hξU
              (fun j hj ↦ by
                rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                exact hφ_bdd j (hj.trans (hkn.trans hn)) _)
              (fun j hj1 hjk ↦ hD_u j hj1 (hjk.trans (hkn.trans hn)))).trans ?_
            rw [mul_pow, show (k.factorial : ℝ) * Bφ * (D₀ ^ k * L ^ k) =
              (k.factorial : ℝ) * Bφ * D₀ ^ k * L ^ k by ring]; gcongr
          · rw [iteratedFDerivWithin_of_isOpen (n - k) hU_open hξU]
            refine (hχ_bdd (n - k) (by omega) ξ).trans ?_
            rw [Real.rpow_neg hσ.le, Real.rpow_natCast, ← inv_pow]
            gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
      _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
            ((n.factorial : ℝ) * Bφ * Bχ * D₀ ^ n * L ^ n) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            calc (n.choose k : ℝ) * ((n.factorial : ℝ) * Bφ * D₀ ^ n * L ^ k) * (Bχ * L ^ (n - k))
                = (n.choose k : ℝ) * ((n.factorial : ℝ) * Bφ * Bχ * D₀ ^ n *
                    (L ^ k * L ^ (n - k))) := by ring
              _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = 2 ^ n * (n.factorial : ℝ) * Bφ * Bχ * D₀ ^ n * L ^ n := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          ring
  · have hev : m =ᶠ[nhds ξ] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        (fun h ↦ hξ (hχ_cube h))] with y hy
      simp [m, image_eq_zero_of_notMem_tsupport hy]
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev n).eq_of_nhds,
      iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

/-- Non-vanishing witness for `curvedKernel`: with constant profile `φ = 1` and cutoff equal to the
indicator of `unitFreqCube d`, the kernel evaluates at the origin to `(2 : ℂ) ^ d ≠ 0`. -/
theorem curvedKernel_const_indicator_zero {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ δ : ℝ) :
    curvedKernel (fun _ ↦ 1) ψ η ((unitFreqCube d).indicator 1) C₀ δ 0 = (2 : ℂ) ^ d := by
  have hvol : volume (unitFreqCube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    rw [show unitFreqCube d = {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1} from
      Set.ext fun _ ↦ mem_unitFreqCube_iff, volume_euclidCube]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [curvedKernel_apply, Real.fourierInv_eq]
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, one_mul]
  rw [integral_indicator (isClosed_unitFreqCube d).measurableSet, Pi.one_def, setIntegral_const,
    Measure.real, hvol, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d),
    Complex.real_smul, mul_one, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Pointwise rapid decay of the curved-surface Fourier multiplier kernel, yielding
$\|K_\delta(x)\| \le C \delta \sigma^{d-1} (1 + \delta \|x\|)^{-M}$ uniformly in
$\delta, \sigma, \xi_0$ and $\varphi, \psi, \eta, \chi$. -/
theorem norm_curvedKernel_le {d M : ℕ} (hd : 2 ≤ d)
    {C₀ Bψ Bη Bφ Bχ : ℝ} (hC₀ : 0 < C₀) (hBψ : 1 ≤ Bψ) (hBη : 1 ≤ Bη)
    (hBφ : 1 ≤ Bφ) (hBχ : 1 ≤ Bχ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℂ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
      {η : EuclideanSpace ℝ (Fin d) → ℝ} {χ : EuclideanSpace ℝ (Fin d) → ℂ}
      {Uψ : Set (EuclideanSpace ℝ (Fin (d - 1)))} {Uη : Set (EuclideanSpace ℝ (Fin d))}
      {ξ₀ : EuclideanSpace ℝ (Fin d)} {δ σ : ℝ},
      ContDiff ℝ M φ →
      Function.support φ ⊆ Set.Icc (-2 : ℝ) 2 →
      (∀ j ≤ M, ∀ t : ℝ, ‖iteratedDeriv j φ t‖ ≤ Bφ) →
      IsOpen Uψ → unitFreqCube (d - 1) ⊆ Uψ →
      ContDiffOn ℝ M ψ Uψ →
      (∀ j ≤ M, ∀ ζ ∈ unitFreqCube (d - 1), ‖iteratedFDeriv ℝ j ψ ζ‖ ≤ Bψ) →
      IsOpen Uη → unitFreqCube d ⊆ Uη →
      ContDiffOn ℝ M η Uη →
      (∀ ξ ∈ unitFreqCube d, (1 / 2 : ℝ) ≤ η ξ ∧ η ξ ≤ 2) →
      (∀ j ≤ M, ∀ ξ ∈ unitFreqCube d, ‖iteratedFDeriv ℝ j η ξ‖ ≤ Bη) →
      ContDiff ℝ M χ →
      tsupport χ ⊆ {ξ | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ C₀ * σ} →
      {ξ | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ C₀ * σ} ⊆ unitFreqCube d →
      (∀ j ≤ M, ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ j χ ξ‖ ≤ Bχ * σ ^ (-(j : ℝ))) →
      0 < δ → δ ≤ σ → σ ≤ 1 →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ‖curvedKernel φ ψ η χ C₀ δ x‖ ≤ C * δ * σ ^ (d - 1) * decayWeight δ M x := by
  have hd0 : 0 < d := by omega
  set D₀ : ℝ := 2 * Bη * (1 + Bψ) * max 1 C₀⁻¹
  set B_sym : ℝ := 2 ^ M * (M.factorial : ℝ) * Bφ * Bχ * D₀ ^ M
  set C_vol : ℝ := (2 * C₀) ^ (d - 1) * (8 * C₀)
  set C : ℝ := 2 ^ M * (B_sym * C_vol)
  have hD₀_ge : 1 ≤ D₀ := by
    simpa only [D₀, one_mul] using mul_le_mul (by nlinarith : 1 ≤ 2 * Bη * (1 + Bψ))
      (le_max_left 1 C₀⁻¹) zero_le_one (by positivity)
  refine ⟨C, by positivity, ?_⟩
  intro φ ψ η χ Uψ Uη ξ₀ δ σ hφ hφ_supp hφ_bdd hUψ hUψ_sub hψ hψ_bdd
    hUη hUη_sub hη hη_range hη_bdd hχ hχ_supp hQ_sub hχ_bdd hδ hδσ hσ1 x
  have hσpos : 0 < σ := hδ.trans_le hδσ
  have hL_eq : max (max 1 δ⁻¹) (max 1 σ⁻¹) = δ⁻¹ := by
    rw [max_eq_right ((one_le_inv₀ hδ).2 (hδσ.trans hσ1)),
      max_eq_right ((one_le_inv₀ hσpos).2 hσ1), max_eq_left (inv_anti₀ hδ hδσ)]
  obtain ⟨hm_cd, hD_m⟩ := curvedSymbol_contDiff_and_deriv_le (δ := δ) (σ := σ) hd0 hC₀ hBψ hBη
    hBφ hBχ hδ hσpos hφ hφ_bdd hUψ hUψ_sub hψ hψ_bdd hUη hUη_sub hη hη_bdd hχ
    (hχ_supp.trans hQ_sub) hχ_bdd
  rw [hL_eq] at hD_m
  set m : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | (∀ i : Fin d, |ξ i - ξ₀ i| ≤ C₀ * σ) ∧ |euclidLast ξ - ψ (euclidInit ξ)| ≤ 4 * C₀ * δ}
  have hQ_closed :
      IsClosed {ξ : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ C₀ * σ} := by
    rw [show {ξ : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ C₀ * σ} =
      ⋂ i : Fin d, {ξ | |ξ i - ξ₀ i| ≤ C₀ * σ} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hψ_cont_Q' : ContinuousOn ψ {ζ | ∀ i : Fin (d - 1), |ζ i - euclidInit ξ₀ i| ≤ C₀ * σ} := by
    refine hψ.continuousOn.mono fun ζ hζ ↦ hUψ_sub fun i ↦ ?_
    have hξ0 : euclidSnoc ζ (euclidLast ξ₀) ∈ {ξ | ∀ i : Fin d, |ξ i - ξ₀ i| ≤ C₀ * σ} := fun j ↦ by
      rw [euclidSnoc_apply]; split_ifs with hj
      · simpa [euclidInit_apply] using hζ ⟨j.1, hj⟩
      · have := j.2
        rw [show j = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ from Fin.ext (show j.1 = d - 1 by omega),
          euclidLast_of_pos hd0, sub_self, abs_zero]; positivity
    simpa [euclidSnoc_apply, i.2] using mem_unitFreqCube_iff.1 (hQ_sub hξ0) ⟨i.1, by omega⟩
  have hS_closed : IsClosed S :=
    (ContinuousOn.abs (ContinuousOn.sub (continuous_euclidLast hd0).continuousOn
      (hψ_cont_Q'.comp (continuous_euclidInit hd0).continuousOn fun ξ hξ i ↦ by
        simpa [euclidInit_apply] using hξ ⟨i.1, by omega⟩))).preimage_isClosed_of_isClosed
      hQ_closed isClosed_Iic
  have hm_supp : tsupport m ⊆ S := closure_minimal (fun ξ hξ ↦ by
    simp only [Function.mem_support, m, mul_ne_zero_iff] at hξ
    have hξQ := hχ_supp (subset_closure (Function.mem_support.2 hξ.2))
    have hη_lo := (hη_range ξ (hQ_sub hξQ)).1
    have habs : |η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)| ≤ 2 :=
      abs_le.2 (hφ_supp (Function.mem_support.2 hξ.1))
    rw [abs_div, abs_mul, abs_of_pos (by linarith), abs_of_pos (mul_pos hC₀ hδ),
      div_le_iff₀ (mul_pos hC₀ hδ)] at habs
    exact ⟨hξQ, by nlinarith [abs_nonneg (euclidLast ξ - ψ (euclidInit ξ))]⟩) hS_closed
  have hvol_S : volume S ≤ ENNReal.ofReal (C_vol * δ * σ ^ (d - 1)) := by
    refine (volume_curvedSlab_le hd0 ψ ξ₀ (r := C₀ * σ) (h := 4 * C₀ * δ)
      (by positivity) (by positivity) hψ_cont_Q').trans_eq ?_
    congr 1; simp only [C_vol]
    rw [show (2 * (C₀ * σ)) ^ (d - 1) = (2 * C₀) ^ (d - 1) * σ ^ (d - 1) by
      rw [← mul_pow]; congr 1; ring]; ring
  let Lδ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    δ • ContinuousLinearMap.id ℝ _
  have hLδ_norm : ‖Lδ‖ ≤ δ := ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v ↦ by
    simp [Lδ, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  let Sδ : Set (EuclideanSpace ℝ (Fin d)) := Lδ ⁻¹' S
  have hSδ_closed : IsClosed Sδ := hS_closed.preimage Lδ.continuous
  have hvol_Sδ : volume Sδ = ENNReal.ofReal ((δ ^ d)⁻¹) * volume S := by
    have hpre : Sδ = (fun ξ : EuclideanSpace ℝ (Fin d) ↦ δ • ξ) ⁻¹' S := rfl
    rw [hpre, Measure.addHaar_preimage_smul volume hδ.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos hδ d))]
  have hvol_Sδ_ne_top : volume Sδ ≠ ⊤ := by
    rw [hvol_Sδ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_S)
  have hfδ_cd : ContDiff ℝ M (m ∘ Lδ) := hm_cd.comp Lδ.contDiff
  have hfδ_supp : tsupport (m ∘ Lδ) ⊆ Sδ :=
    closure_minimal (fun ξ hξ ↦ hm_supp (subset_closure hξ)) hSδ_closed
  have hfδ_deriv : ∀ n ≤ M, ∀ ξ, ‖iteratedFDeriv ℝ n (m ∘ Lδ) ξ‖ ≤ B_sym := fun n hn ξ ↦ by
    refine (norm_iteratedFDeriv_comp_clm_le Lδ isOpen_univ
      (hm_cd.of_le (Nat.cast_le.2 hn)).contDiffOn (Set.mem_univ _)).trans ?_
    calc ‖iteratedFDeriv ℝ n m (Lδ ξ)‖ * ‖Lδ‖ ^ n
        ≤ (2 ^ n * (n.factorial : ℝ) * Bφ * Bχ * D₀ ^ n * δ⁻¹ ^ n) * δ ^ n :=
          mul_le_mul (hD_m n hn _) (pow_le_pow_left₀ (norm_nonneg _) hLδ_norm n)
            (by positivity) (by positivity)
      _ = 2 ^ n * (n.factorial : ℝ) * Bφ * Bχ * D₀ ^ n := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, mul_one]
      _ ≤ B_sym := by
          dsimp only [B_sym]
          have h2 : (2 : ℝ) ^ n ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hn
          have hfac : (n.factorial : ℝ) ≤ (M.factorial : ℝ) := Nat.cast_le.2 (Nat.factorial_le hn)
          have hD : D₀ ^ n ≤ D₀ ^ M := pow_le_pow_right₀ hD₀_ge hn
          gcongr
  have hfou_eq : ‖curvedKernel φ ψ η χ C₀ δ x‖ = δ ^ d * ‖𝓕 (m ∘ Lδ) (-(δ • x))‖ := by
    rw [curvedKernel_apply, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq]
    have hcov := Measure.integral_comp_smul volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-⟪ξ, -x⟫) • m ξ) δ
    simp only [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hδ d))] at hcov
    have hinner : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪δ • ξ, -x⟫) • m (δ • ξ)) =
        fun ξ ↦ 𝐞 (-⟪ξ, -(δ • x)⟫) • (m ∘ Lδ) ξ := funext fun ξ ↦ by
      simp [Lδ, inner_smul_left, inner_smul_right]
    rw [hinner] at hcov
    have h1 : δ ^ d • ∫ ξ, 𝐞 (-⟪ξ, -(δ • x)⟫) • (m ∘ Lδ) ξ = ∫ ξ, 𝐞 (-⟪ξ, -x⟫) • m ξ := by
      rw [hcov, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (pow_pos hδ d).ne', one_smul]
    rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hδ d)]
  have hdec := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hfδ_cd
    hvol_Sδ_ne_top hfδ_supp hfδ_deriv (-(δ • x))
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at hdec
  rw [decayWeight_eq_inv_pow hδ.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm,
    hfou_eq]
  have hvol_real : δ ^ d * volume.real Sδ ≤ C_vol * δ * σ ^ (d - 1) := by
    rw [Measure.real, hvol_Sδ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← mul_assoc, mul_inv_cancel₀ (pow_pos hδ d).ne', one_mul]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  calc (1 + δ * ‖x‖) ^ M * (δ ^ d * ‖𝓕 (m ∘ Lδ) (-(δ • x))‖)
      = δ ^ d * ((1 + δ * ‖x‖) ^ M * ‖𝓕 (m ∘ Lδ) (-(δ • x))‖) := by ring
    _ ≤ δ ^ d * (2 ^ M * (B_sym * volume.real Sδ)) := by gcongr
    _ = 2 ^ M * B_sym * (δ ^ d * volume.real Sδ) := by ring
    _ ≤ 2 ^ M * B_sym * (C_vol * δ * σ ^ (d - 1)) := by gcongr
    _ = C * δ * σ ^ (d - 1) := by simp only [C]; ring

end CurvedKernel

/-! ### Section 3: Uniform $L^1$ inverse Fourier bounds for $K_\delta$ -/

section UniformL1

/-- General $L^1$ inverse Fourier bound for a compactly supported $C^{d+1}$ function on
$\mathbb{R}^d$. -/
theorem lintegral_norm_fourierInv_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hf : ContDiff ℝ (d + 1) f) (hS : MeasurableSet S) (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) (hB : ∀ j ≤ d + 1, ∀ ξ, ‖iteratedFDeriv ℝ j f ξ‖ ≤ B) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖𝓕⁻ f x‖ₑ ≤
      ENNReal.ofReal (2 ^ (d + 1) * (B * volume.real S) *
        ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (d + 1) x) := by
  let _ := hS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖𝓕⁻ f x‖ ≤ 2 ^ (d + 1) * (B * volume.real S) * decayWeight 1 (d + 1) x := fun x ↦ by
    have h := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS' hfS hB (-x)
    rw [norm_neg, ← Real.fourierInv_eq_fourier_neg] at h
    rw [decayWeight_eq_inv_pow zero_le_one, one_mul, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]; exact h
  have hmeas_w : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (decayWeight 1 (d + 1) x)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable.ennreal_ofReal
  calc ∫⁻ x, ‖𝓕⁻ f x‖ₑ
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (d + 1) * (B * volume.real S)) *
          ENNReal.ofReal (decayWeight 1 (d + 1) x) := lintegral_mono fun x ↦ by
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (2 ^ (d + 1) * (B * volume.real S)) *
          ∫⁻ x, ENNReal.ofReal (decayWeight 1 (d + 1) x) := lintegral_const_mul _ hmeas_w
    _ = ENNReal.ofReal (2 ^ (d + 1) * (B * volume.real S) *
          ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (d + 1) x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_decayWeight one_pos (Nat.lt_succ_self d))
            (Filter.Eventually.of_forall fun x ↦ (decayWeight_pos zero_le_one (d + 1) x).le),
          ← ENNReal.ofReal_mul (by positivity)]

/-- Uniform $L^1$ bound for $K_\delta$ in the large-scale regime $\delta \ge 1$. -/
theorem lintegral_norm_curvedKernel_le_of_one_le {d : ℕ} (hd : 2 ≤ d)
    {C₀ Bψ Bη Bφ Bχ : ℝ} (hC₀ : 0 < C₀) (hBψ : 1 ≤ Bψ) (hBη : 1 ≤ Bη)
    (hBφ : 1 ≤ Bφ) (hBχ : 1 ≤ Bχ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℂ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
      {η : EuclideanSpace ℝ (Fin d) → ℝ} {χ : EuclideanSpace ℝ (Fin d) → ℂ}
      {Uψ : Set (EuclideanSpace ℝ (Fin (d - 1)))} {Uη : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ},
      ContDiff ℝ (d + 1) φ →
      (∀ j ≤ d + 1, ∀ t : ℝ, ‖iteratedDeriv j φ t‖ ≤ Bφ) →
      IsOpen Uψ → unitFreqCube (d - 1) ⊆ Uψ →
      ContDiffOn ℝ (d + 1) ψ Uψ →
      (∀ j ≤ d + 1, ∀ ζ ∈ unitFreqCube (d - 1), ‖iteratedFDeriv ℝ j ψ ζ‖ ≤ Bψ) →
      IsOpen Uη → unitFreqCube d ⊆ Uη →
      ContDiffOn ℝ (d + 1) η Uη →
      (∀ j ≤ d + 1, ∀ ξ ∈ unitFreqCube d, ‖iteratedFDeriv ℝ j η ξ‖ ≤ Bη) →
      ContDiff ℝ (d + 1) χ →
      tsupport χ ⊆ unitFreqCube d →
      (∀ j ≤ d + 1, ∀ ξ : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ j χ ξ‖ ≤ Bχ) →
      1 ≤ δ →
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖curvedKernel φ ψ η χ C₀ δ x‖ₑ ≤ ENNReal.ofReal C := by
  have hd0 : 0 < d := by omega
  set D₀ : ℝ := 2 * Bη * (1 + Bψ) * max 1 C₀⁻¹
  set B_sym : ℝ := 2 ^ (d + 1) * ((d + 1).factorial : ℝ) * Bφ * Bχ * D₀ ^ (d + 1)
  have hI_w := integral_decayWeight_one_pos (d := d) (Nat.lt_succ_self d)
  refine ⟨2 ^ (d + 1) * (B_sym * (2 : ℝ) ^ d) *
    ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (d + 1) x, by positivity, ?_⟩
  intro φ ψ η χ Uψ Uη δ hφ hφ_bdd hUψ hUψ_sub hψ hψ_bdd hUη hUη_sub hη hη_bdd
    hχ hχ_cube hχ_bdd hδ1
  have hL1 : max (max 1 δ⁻¹) (max 1 (1 : ℝ)⁻¹) = 1 := by
    rw [inv_one, max_self, max_eq_left (inv_le_one_of_one_le₀ hδ1), max_self]
  obtain ⟨hm_cd, hD_m⟩ := curvedSymbol_contDiff_and_deriv_le (δ := δ) (σ := 1) hd0 hC₀ hBψ hBη hBφ
    hBχ (by linarith) one_pos hφ hφ_bdd hUψ hUψ_sub hψ hψ_bdd hUη hUη_sub hη hη_bdd hχ hχ_cube
    (fun j hj ξ ↦ by simpa using hχ_bdd j hj ξ)
  rw [hL1] at hD_m
  have hD₀_ge : 1 ≤ D₀ := by
    simpa only [D₀, one_mul] using mul_le_mul (by nlinarith : 1 ≤ 2 * Bη * (1 + Bψ))
      (le_max_left 1 C₀⁻¹) zero_le_one (by positivity)
  have hvol_cube : volume (unitFreqCube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    rw [show unitFreqCube d = {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1} from
      Set.ext fun _ ↦ mem_unitFreqCube_iff, volume_euclidCube]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have hm_supp : tsupport (fun ξ ↦ φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ) ⊆
      unitFreqCube d :=
    closure_minimal (fun ξ hξ ↦ hχ_cube (subset_closure (Function.mem_support.2
      (mul_ne_zero_iff.1 (Function.mem_support.1 hξ)).2))) (isClosed_unitFreqCube d)
  refine (lintegral_norm_fourierInv_le (B := B_sym) hm_cd (isClosed_unitFreqCube d).measurableSet
    (hvol_cube ▸ ENNReal.ofReal_ne_top) hm_supp fun j hj ξ ↦ (hD_m j hj ξ).trans ?_).trans_eq ?_
  · dsimp only [B_sym]; rw [one_pow, mul_one]
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) hj
    have hfac : (j.factorial : ℝ) ≤ ((d + 1).factorial : ℝ) := Nat.cast_le.2 (Nat.factorial_le hj)
    have hD : D₀ ^ j ≤ D₀ ^ (d + 1) := pow_le_pow_right₀ hD₀_ge hj
    gcongr
  · rw [Measure.real, hvol_cube, ENNReal.toReal_ofReal (by positivity)]

/-- Plancherel + Cauchy–Schwarz $L^1$ bound for the inverse Fourier transform of a compactly
supported $C^N$ function whose $n$-th derivative scales as $B \delta^{-n}$ ($2N > d$). -/
private lemma lintegral_norm_fourierInv_le_plancherel {d N : ℕ} {δ B : ℝ}
    (hδ : 0 < δ) (hN : d < 2 * N) (hB : 0 ≤ B)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiff ℝ N f) (hS : MeasurableSet S) (hS' : volume S ≠ ⊤) (hfS : tsupport f ⊆ S)
    (hD : ∀ n ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ n f ξ‖ ≤ B * δ⁻¹ ^ n) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖𝓕⁻ f x‖ₑ ≤
      ENNReal.ofReal ((∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (2 * N) x) ^ (1 / 2 : ℝ) *
        (2 ^ (2 * N) * (1 + (d : ℝ) ^ (N + 1))) ^ (1 / 2 : ℝ) * B *
        δ ^ (-(d : ℝ) / 2) * (volume.real S) ^ (1 / 2 : ℝ)) := by
  have hint : ∀ n ≤ N, Integrable (iteratedFDeriv ℝ n f) volume := fun n hn ↦
    ((integrable_indicator_iff hS).2 (integrableOn_const (C := B * δ⁻¹ ^ n) hS')).mono'
      (hf.continuous_iteratedFDeriv (mod_cast hn)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        by_cases hξ : ξ ∈ S
        · rw [Set.indicator_of_mem hξ]; exact hD n hn ξ
        · rw [Set.indicator_of_notMem hξ,
            Function.notMem_support.1 fun h ↦ hξ (hfS (support_iteratedFDeriv_subset n h)),
            norm_zero])
  have hL2_of_supp : ∀ {g : EuclideanSpace ℝ (Fin d) → ℂ} {C : ℝ}, 0 ≤ C →
      Continuous g → (∀ ξ ∉ S, g ξ = 0) → (∀ ξ, ‖g ξ‖ ≤ C) →
      ∫⁻ w, ‖𝓕 g w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ 2 * volume.real S) := by
    intro g C hC hg_cont hg_supp hg_bd
    have hg_ind : ∀ ξ, ‖g ξ‖ ≤ S.indicator (fun _ ↦ C) ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ S
      · rw [Set.indicator_of_mem hξ]; exact hg_bd ξ
      · rw [Set.indicator_of_notMem hξ, hg_supp ξ hξ, norm_zero]
    have hg_int : Integrable g volume :=
      ((integrable_indicator_iff hS).2 (integrableOn_const (C := C) hS')).mono'
        hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_ind)
    have hsq_le : ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ 2 * volume.real S) := by
      calc ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ ξ, S.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) ξ := lintegral_mono fun ξ ↦ by
            by_cases hξ : ξ ∈ S
            · rw [Set.indicator_of_mem hξ, ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
              exact ENNReal.ofReal_le_ofReal (by
                rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd ξ) 2)
            · rw [Set.indicator_of_notMem hξ, hg_supp ξ hξ, eNorm_zero,
                ENNReal.zero_rpow_of_pos (by norm_num)]
        _ = ENNReal.ofReal (C ^ 2) * volume S := lintegral_indicator_const hS _
        _ = ENNReal.ofReal (C ^ 2 * volume.real S) := by
            rw [ENNReal.ofReal_mul (sq_nonneg C), Measure.real, ENNReal.ofReal_toReal hS']
    have hg_lp2 : MemLp g 2 volume := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_cont.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      exact (ENNReal.rpow_le_rpow hsq_le (by norm_num)).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    have hpl := hg_int.eLpNorm_fourier_two_eq hg_lp2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_int.continuous_fourier.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_cont.aestronglyMeasurable] at hpl
    simp only [ENNReal.toReal_ofNat] at hpl
    have heq : ∫⁻ w, ‖𝓕 g w‖ₑ ^ (2 : ℝ) = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) := by
      have := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) hpl
      simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] using this
    exact heq ▸ hsq_le
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun j ξ ↦
    iteratedFDeriv ℝ N f ξ (fun _ ↦ EuclideanSpace.single j (1 : ℝ))
  have hg_fou : ∀ (j : Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |w j| ^ N * ‖𝓕 f w‖ ≤ ‖𝓕 (g j) w‖ := fun j w ↦ by
    have hkey := congrFun (Real.fourier_iteratedFDeriv (N := N) hf
      (fun n hn ↦ hint n (mod_cast hn)) le_rfl) w
    have happ : 𝓕 (g j) w =
        (𝓕 (iteratedFDeriv ℝ N f) w) (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) :=
      (Real.fourier_continuousMultilinearMap_apply (hint N le_rfl)).symm
    rw [happ, hkey, VectorFourier.fourierPowSMulRight_apply]
    simp only [neg_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
      norm_pow, norm_neg, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I, mul_one]
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
      ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (by nlinarith [Real.two_le_pi, abs_nonneg (w j)]) N) (norm_nonneg _)
  have hpt_sq : ∀ w : EuclideanSpace ℝ (Fin d),
      ((1 + δ * ‖w‖) ^ N * ‖𝓕 f w‖) ^ 2 ≤
        2 ^ (2 * N) * (‖𝓕 f w‖ ^ 2 + δ ^ (2 * N) * (d : ℝ) ^ N * ∑ j : Fin d, ‖𝓕 (g j) w‖ ^ 2) := by
    intro w
    have h1 : (1 + δ * ‖w‖) ^ (2 * N) ≤ 2 ^ (2 * N) * (1 + (δ * ‖w‖) ^ (2 * N)) := by
      rcases le_total (δ * ‖w‖) 1 with hle | hge
      · calc (1 + δ * ‖w‖) ^ (2 * N) ≤ (2 : ℝ) ^ (2 * N) := by gcongr; linarith
          _ ≤ 2 ^ (2 * N) * (1 + (δ * ‖w‖) ^ (2 * N)) := by
              nlinarith [pow_nonneg (mul_nonneg hδ.le (norm_nonneg w)) (2 * N),
                pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * N)]
      · calc (1 + δ * ‖w‖) ^ (2 * N) ≤ (2 * (δ * ‖w‖)) ^ (2 * N) := by gcongr; linarith
          _ = 2 ^ (2 * N) * (δ * ‖w‖) ^ (2 * N) := mul_pow _ _ _
          _ ≤ 2 ^ (2 * N) * (1 + (δ * ‖w‖) ^ (2 * N)) := by gcongr; linarith
    have hnorm_pow : ‖w‖ ^ (2 * N) ≤ (d : ℝ) ^ N * ∑ j : Fin d, |w j| ^ (2 * N) := by
      by_cases hd0 : d = 0
      · subst hd0
        have hw0 : ‖w‖ = 0 := by simp [Subsingleton.elim w 0]
        rw [hw0, zero_pow (by omega : 2 * N ≠ 0)]; simp
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
          Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |w j|) hne
        have hsq : ‖w‖ ^ 2 ≤ (d : ℝ) * |w j₀| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin d, ‖w j‖ ^ 2 ≤ ∑ _j : Fin d, |w j₀| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
            _ = (d : ℝ) * |w j₀| ^ 2 := by simp
        calc ‖w‖ ^ (2 * N) = (‖w‖ ^ 2) ^ N := by rw [← pow_mul]
          _ ≤ ((d : ℝ) * |w j₀| ^ 2) ^ N := pow_le_pow_left₀ (sq_nonneg _) hsq N
          _ = (d : ℝ) ^ N * |w j₀| ^ (2 * N) := by rw [mul_pow, ← pow_mul]
          _ ≤ (d : ℝ) ^ N * ∑ j : Fin d, |w j| ^ (2 * N) := by
              gcongr
              exact Finset.single_le_sum (f := fun j : Fin d ↦ |w j| ^ (2 * N))
                (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)
    have hsum_le : (δ * ‖w‖) ^ (2 * N) * ‖𝓕 f w‖ ^ 2 ≤
        δ ^ (2 * N) * (d : ℝ) ^ N * ∑ j : Fin d, ‖𝓕 (g j) w‖ ^ 2 := by
      calc (δ * ‖w‖) ^ (2 * N) * ‖𝓕 f w‖ ^ 2
          = δ ^ (2 * N) * (‖w‖ ^ (2 * N) * ‖𝓕 f w‖ ^ 2) := by rw [mul_pow]; ring
        _ ≤ δ ^ (2 * N) * (((d : ℝ) ^ N * ∑ j : Fin d, |w j| ^ (2 * N)) * ‖𝓕 f w‖ ^ 2) := by gcongr
        _ = δ ^ (2 * N) * (d : ℝ) ^ N * ∑ j : Fin d, (|w j| ^ N * ‖𝓕 f w‖) ^ 2 := by
            rw [mul_assoc ((d : ℝ) ^ N), ← mul_assoc (δ ^ (2 * N)), Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul, mul_comm N 2]
        _ ≤ δ ^ (2 * N) * (d : ℝ) ^ N * ∑ j : Fin d, ‖𝓕 (g j) w‖ ^ 2 := by
            gcongr with j; exact hg_fou j w
    calc ((1 + δ * ‖w‖) ^ N * ‖𝓕 f w‖) ^ 2
        = (1 + δ * ‖w‖) ^ (2 * N) * ‖𝓕 f w‖ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm N 2]
      _ ≤ 2 ^ (2 * N) * (1 + (δ * ‖w‖) ^ (2 * N)) * ‖𝓕 f w‖ ^ 2 := by gcongr
      _ = 2 ^ (2 * N) * (‖𝓕 f w‖ ^ 2 + (δ * ‖w‖) ^ (2 * N) * ‖𝓕 f w‖ ^ 2) := by ring
      _ ≤ 2 ^ (2 * N) *
            (‖𝓕 f w‖ ^ 2 + δ ^ (2 * N) * (d : ℝ) ^ N * ∑ j : Fin d, ‖𝓕 (g j) w‖ ^ 2) := by gcongr
  have hg_cont : ∀ j : Fin d, Continuous (g j) := fun j ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ℂ
      (fun _ ↦ EuclideanSpace.single j (1 : ℝ))).continuous.comp
      (hf.continuous_iteratedFDeriv (mod_cast le_rfl))
  have hsingle_norm : ∀ j : Fin d, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := fun j ↦ by
    simp [PiLp.norm_single]
  have hL2_f : ∫⁻ w, ‖𝓕 f w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2 * volume.real S) :=
    hL2_of_supp hB hf.continuous (fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hfS h))
      (fun ξ ↦ by simpa [norm_iteratedFDeriv_zero] using hD 0 (Nat.zero_le N) ξ)
  have hL2_g : ∀ j : Fin d, ∫⁻ w, ‖𝓕 (g j) w‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((B * δ⁻¹ ^ N) ^ 2 * volume.real S) := fun j ↦ by
    refine hL2_of_supp (by positivity) (hg_cont j)
      (fun ξ hξ ↦ by
        simp [g, Function.notMem_support.1 fun h ↦ hξ (hfS (support_iteratedFDeriv_subset N h))])
      (fun ξ ↦ ?_)
    refine ((iteratedFDeriv ℝ N f ξ).le_opNorm _).trans ?_
    simp only [hsingle_norm, Finset.prod_const_one, mul_one]
    exact hD N le_rfl ξ
  have hf_int : Integrable f volume :=
    (hint 0 (Nat.zero_le N)).norm.mono' hf.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_iteratedFDeriv_zero])
  have hf_fou_cont : Continuous (𝓕 f) := hf_int.continuous_fourier
  have hg_fou_cont : ∀ j : Fin d, Continuous (𝓕 (g j)) := fun j ↦
    ((hint N le_rfl).norm.mono' (hg_cont j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ((iteratedFDeriv ℝ N f ξ).le_opNorm _).trans
        (by simp [hsingle_norm]))).continuous_fourier
  have hL2_weighted : ∫⁻ w, (ENNReal.ofReal ((1 + δ * ‖w‖) ^ N) * ‖𝓕 f w‖ₑ) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 ^ (2 * N) * (1 + (d : ℝ) ^ (N + 1)) * B ^ 2 * volume.real S) := by
    calc ∫⁻ w, (ENNReal.ofReal ((1 + δ * ‖w‖) ^ N) * ‖𝓕 f w‖ₑ) ^ (2 : ℝ)
        ≤ ∫⁻ w, ENNReal.ofReal (2 ^ (2 * N)) * (‖𝓕 f w‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal (δ ^ (2 * N) * (d : ℝ) ^ N) * ∑ j : Fin d, ‖𝓕 (g j) w‖ₑ ^ (2 : ℝ)) := by
          refine lintegral_mono fun w ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two]
          have hrhs : ENNReal.ofReal (2 ^ (2 * N) *
              (‖𝓕 f w‖ ^ 2 + δ ^ (2 * N) * (d : ℝ) ^ N * ∑ j : Fin d, ‖𝓕 (g j) w‖ ^ 2)) =
              ENNReal.ofReal (2 ^ (2 * N)) * (ENNReal.ofReal ‖𝓕 f w‖ ^ (2 : ℝ) +
                ENNReal.ofReal (δ ^ (2 * N) * (d : ℝ) ^ N) *
                  ∑ j : Fin d, ‖𝓕 (g j) w‖ₑ ^ (2 : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            simp only [← Real.rpow_two,
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
              ofReal_norm]
          exact hrhs ▸ ENNReal.ofReal_le_ofReal (hpt_sq w)
      _ = ENNReal.ofReal (2 ^ (2 * N)) * ((∫⁻ w, ‖𝓕 f w‖ₑ ^ (2 : ℝ)) +
            ENNReal.ofReal (δ ^ (2 * N) * (d : ℝ) ^ N) *
              ∑ j : Fin d, ∫⁻ w, ‖𝓕 (g j) w‖ₑ ^ (2 : ℝ)) := by
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_finsetSum Finset.univ fun j _ ↦ by fun_prop]
      _ ≤ ENNReal.ofReal (2 ^ (2 * N)) * (ENNReal.ofReal (B ^ 2 * volume.real S) +
            ENNReal.ofReal (δ ^ (2 * N) * (d : ℝ) ^ N) *
              ∑ _j : Fin d, ENNReal.ofReal ((B * δ⁻¹ ^ N) ^ 2 * volume.real S)) := by
          gcongr with j; exact hL2_g j
      _ = ENNReal.ofReal (2 ^ (2 * N) * (1 + (d : ℝ) ^ (N + 1)) * B ^ 2 * volume.real S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcan : δ ^ (2 * N) * (δ⁻¹ ^ N) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm N 2, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow]
          calc 2 ^ (2 * N) * (B ^ 2 * volume.real S +
                  δ ^ (2 * N) * (d : ℝ) ^ N *
                    ((d : ℝ) * ((B * δ⁻¹ ^ N) ^ 2 * volume.real S)))
              = 2 ^ (2 * N) * (B ^ 2 * volume.real S +
                  (δ ^ (2 * N) * (δ⁻¹ ^ N) ^ 2) *
                    ((d : ℝ) ^ (N + 1) * B ^ 2 * volume.real S)) := by
                rw [mul_pow, pow_succ]; ring
            _ = _ := by rw [hcan]; ring
  have hI_pos := integral_decayWeight_one_pos (d := d) hN
  have hL2_wt : ∫⁻ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (decayWeight δ N w) ^ (2 : ℝ) =
      ENNReal.ofReal
        (δ ^ (-(d : ℝ)) * ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (2 * N) x) := by
    have hsq : ∀ w : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (decayWeight δ N w) ^ (2 : ℝ) = ENNReal.ofReal (decayWeight δ (2 * N) w) :=
      fun w ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (decayWeight_pos hδ.le N w).le
          (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; simp only [decayWeight_apply,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + δ * ‖w‖)]
        congr 1; push_cast; ring
    simp_rw [hsq]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_decayWeight hδ hN)
      (Filter.Eventually.of_forall fun x ↦ (decayWeight_pos hδ.le (2 * N) x).le)]
    congr 1
    have heq := integral_decayWeight_eq (d := d) (M := 2 * N) hδ
    rw [integral_const_mul] at heq
    rw [Real.rpow_neg hδ.le, Real.rpow_natCast, ← heq, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hδ d).ne', one_mul]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun w ↦ ENNReal.ofReal (decayWeight δ N w))
    (g := fun w ↦ ENNReal.ofReal ((1 + δ * ‖w‖) ^ N) * ‖𝓕 f w‖ₑ)
    ((Continuous.rpow_const (by fun_prop)
      fun _ ↦ Or.inl (by positivity)).measurable.ennreal_ofReal.aemeasurable)
    (((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + δ * ‖w‖) ^ N).measurable
      |>.ennreal_ofReal).mul hf_fou_cont.eNorm.measurable).aemeasurable
  have hneg : ∫⁻ x, ‖𝓕⁻ f x‖ₑ = ∫⁻ w, ‖𝓕 f w‖ₑ := by
    simpa only [Real.fourierInv_eq_fourier_neg] using
      lintegral_neg_eq_self (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 f w‖ₑ) (μ := volume)
  have hfactor : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖𝓕 f w‖ₑ = ENNReal.ofReal (decayWeight δ N w) *
        (ENNReal.ofReal ((1 + δ * ‖w‖) ^ N) * ‖𝓕 f w‖ₑ) := fun w ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (decayWeight_pos hδ.le N w).le,
      decayWeight_eq_inv_pow hδ.le, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [hneg, lintegral_congr hfactor]
  refine hcs.trans ?_
  rw [hL2_wt]
  refine (by gcongr : _ * (_ ^ (1 / 2 : ℝ)) ≤ _ * (ENNReal.ofReal
      (2 ^ (2 * N) * (1 + (d : ℝ) ^ (N + 1)) * B ^ 2 * volume.real S) ^ (1 / 2 : ℝ))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hδ.le, show (-(d : ℝ)) * (1 / 2 : ℝ) = -(d : ℝ) / 2 by ring,
    show (B ^ 2) ^ (1 / 2 : ℝ) = B by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num]
  ring

/-- Uniform $L^1$ bound for the curved-surface multiplier kernel in the small-scale regime
$0 < \delta \le 1$: $\|K_\delta\|_{L^1(\mathbb{R}^d)} \le C \delta^{-(d-1)/2}$, with $C > 0$
depending only on $d, C_0, B_\psi, B_\eta, B_\varphi, B_\chi$. -/
theorem lintegral_norm_curvedKernel_le_rpow {d : ℕ} (hd : 2 ≤ d)
    {C₀ Bψ Bη Bφ Bχ : ℝ} (hC₀ : 0 < C₀) (hBψ : 1 ≤ Bψ) (hBη : 1 ≤ Bη)
    (hBφ : 1 ≤ Bφ) (hBχ : 1 ≤ Bχ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℂ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
      {η : EuclideanSpace ℝ (Fin d) → ℝ} {χ : EuclideanSpace ℝ (Fin d) → ℂ}
      {Uψ : Set (EuclideanSpace ℝ (Fin (d - 1)))} {Uη : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ},
      ContDiff ℝ (d + 1) φ →
      Function.support φ ⊆ Set.Icc (-2 : ℝ) 2 →
      (∀ j ≤ d + 1, ∀ t : ℝ, ‖iteratedDeriv j φ t‖ ≤ Bφ) →
      IsOpen Uψ → unitFreqCube (d - 1) ⊆ Uψ →
      ContDiffOn ℝ (d + 1) ψ Uψ →
      (∀ j ≤ d + 1, ∀ ζ ∈ unitFreqCube (d - 1), ‖iteratedFDeriv ℝ j ψ ζ‖ ≤ Bψ) →
      IsOpen Uη → unitFreqCube d ⊆ Uη →
      ContDiffOn ℝ (d + 1) η Uη →
      (∀ ξ ∈ unitFreqCube d, (1 / 2 : ℝ) ≤ η ξ ∧ η ξ ≤ 2) →
      (∀ j ≤ d + 1, ∀ ξ ∈ unitFreqCube d, ‖iteratedFDeriv ℝ j η ξ‖ ≤ Bη) →
      ContDiff ℝ (d + 1) χ →
      tsupport χ ⊆ unitFreqCube d →
      (∀ j ≤ d + 1, ∀ ξ : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ j χ ξ‖ ≤ Bχ) →
      0 < δ → δ ≤ 1 →
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖curvedKernel φ ψ η χ C₀ δ x‖ₑ ≤
        ENNReal.ofReal (C * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) := by
  have hd0 : 0 < d := by omega
  have hN : d < 2 * (d + 1) := by omega
  set D₀ : ℝ := 2 * Bη * (1 + Bψ) * max 1 C₀⁻¹
  set B_sym : ℝ := 2 ^ (d + 1) * ((d + 1).factorial : ℝ) * Bφ * Bχ * D₀ ^ (d + 1)
  set C_vol : ℝ := (2 : ℝ) ^ (d - 1) * (8 * C₀)
  have hI_pos := integral_decayWeight_one_pos (d := d) hN
  set C : ℝ :=
    (∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (2 * (d + 1)) x) ^ (1 / 2 : ℝ) *
      (2 ^ (2 * (d + 1)) * (1 + (d : ℝ) ^ (d + 2))) ^ (1 / 2 : ℝ) * B_sym * C_vol ^ (1 / 2 : ℝ)
  have hD₀_ge : 1 ≤ D₀ := by
    simpa only [D₀, one_mul] using mul_le_mul (by nlinarith : 1 ≤ 2 * Bη * (1 + Bψ))
      (le_max_left 1 C₀⁻¹) zero_le_one (by positivity)
  refine ⟨C, by positivity, ?_⟩
  intro φ ψ η χ Uψ Uη δ hφ hφ_supp hφ_bdd hUψ hUψ_sub hψ hψ_bdd
    hUη hUη_sub hη hη_range hη_bdd hχ hχ_cube hχ_bdd hδ hδ1
  have hL_eq : max (max 1 δ⁻¹) (max 1 (1 : ℝ)⁻¹) = δ⁻¹ := by
    rw [inv_one, max_self, max_eq_right ((one_le_inv₀ hδ).2 hδ1),
      max_eq_left ((one_le_inv₀ hδ).2 hδ1)]
  obtain ⟨hm_cd, hD_m⟩ := curvedSymbol_contDiff_and_deriv_le (δ := δ) (σ := 1) hd0 hC₀ hBψ hBη hBφ
    hBχ hδ one_pos hφ hφ_bdd hUψ hUψ_sub hψ hψ_bdd hUη hUη_sub hη hη_bdd hχ hχ_cube
    (fun j hj ξ ↦ by simpa using hχ_bdd j hj ξ)
  rw [hL_eq] at hD_m
  set m : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ φ (η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)) * χ ξ
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | (∀ i : Fin d, |ξ i - (0 : EuclideanSpace ℝ (Fin d)) i| ≤ 1) ∧
      |euclidLast ξ - ψ (euclidInit ξ)| ≤ 4 * C₀ * δ}
  have hcube_eq : {ξ : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, |ξ i - (0 : EuclideanSpace ℝ (Fin d)) i| ≤ 1} = unitFreqCube d := by
    ext ξ; simp [mem_unitFreqCube_iff, abs_le]
  have hψ_cont : ContinuousOn ψ {ζ | ∀ i : Fin (d - 1),
      |ζ i - euclidInit (0 : EuclideanSpace ℝ (Fin d)) i| ≤ 1} :=
    hψ.continuousOn.mono fun ζ hζ ↦ hUψ_sub fun i ↦ by
      simpa [euclidInit_apply, abs_le] using hζ i
  have hS_closed : IsClosed S :=
    (ContinuousOn.abs (ContinuousOn.sub (continuous_euclidLast hd0).continuousOn
      (hψ_cont.comp (continuous_euclidInit hd0).continuousOn fun ξ hξ i ↦ by
        simpa [euclidInit_apply] using hξ ⟨i.1, by omega⟩))).preimage_isClosed_of_isClosed
      (hcube_eq.symm ▸ isClosed_unitFreqCube d) isClosed_Iic
  have hm_supp : tsupport m ⊆ S := closure_minimal (fun ξ hξ ↦ by
    simp only [Function.mem_support, m, mul_ne_zero_iff] at hξ
    have hξQ : ξ ∈ unitFreqCube d := hχ_cube (subset_closure (Function.mem_support.2 hξ.2))
    have hη_lo := (hη_range ξ hξQ).1
    have habs : |η ξ * (euclidLast ξ - ψ (euclidInit ξ)) / (C₀ * δ)| ≤ 2 :=
      abs_le.2 (hφ_supp (Function.mem_support.2 hξ.1))
    rw [abs_div, abs_mul, abs_of_pos (by linarith), abs_of_pos (mul_pos hC₀ hδ),
      div_le_iff₀ (mul_pos hC₀ hδ)] at habs
    exact ⟨(Set.ext_iff.1 hcube_eq ξ).2 hξQ,
      by nlinarith [abs_nonneg (euclidLast ξ - ψ (euclidInit ξ))]⟩)
    hS_closed
  have hvol_S : volume S ≤ ENNReal.ofReal (C_vol * δ) := by
    refine (volume_curvedSlab_le hd0 ψ 0 (r := 1) (h := 4 * C₀ * δ) zero_le_one (by positivity)
      hψ_cont).trans_eq ?_
    congr 1; simp only [C_vol]; ring
  have hvol_ne_top : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_S
  have hvol_real : volume.real S ≤ C_vol * δ := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hD_unif : ∀ n ≤ d + 1, ∀ ξ, ‖iteratedFDeriv ℝ n m ξ‖ ≤ B_sym * δ⁻¹ ^ n := fun n hn ξ ↦ by
    refine (hD_m n hn ξ).trans ?_
    dsimp only [B_sym]
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) hn
    have hfac : (n.factorial : ℝ) ≤ ((d + 1).factorial : ℝ) := Nat.cast_le.2 (Nat.factorial_le hn)
    have hD : D₀ ^ n ≤ D₀ ^ (d + 1) := pow_le_pow_right₀ hD₀_ge hn
    gcongr
  refine (lintegral_norm_fourierInv_le_plancherel hδ hN (by positivity) hm_cd
    hS_closed.measurableSet hvol_ne_top hm_supp hD_unif).trans (ENNReal.ofReal_le_ofReal ?_)
  calc (∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (2 * (d + 1)) x) ^ (1 / 2 : ℝ) *
        (2 ^ (2 * (d + 1)) * (1 + (d : ℝ) ^ (d + 1 + 1))) ^ (1 / 2 : ℝ) * B_sym *
        δ ^ (-(d : ℝ) / 2) * (volume.real S) ^ (1 / 2 : ℝ)
      ≤ (∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 (2 * (d + 1)) x) ^ (1 / 2 : ℝ) *
          (2 ^ (2 * (d + 1)) * (1 + (d : ℝ) ^ (d + 2))) ^ (1 / 2 : ℝ) * B_sym *
          δ ^ (-(d : ℝ) / 2) * (C_vol * δ) ^ (1 / 2 : ℝ) := by gcongr
    _ = C * (δ ^ (-(d : ℝ) / 2) * δ ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hδ.le]; simp only [C]; ring
    _ = C * δ ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hδ]; congr 2; rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring

end UniformL1

/-! ### Section 4: Rapid-decay convolution and off-ball spatial localization -/

section SpatialLocalization

/-- Young's $L^p$ convolution bound for the rapid-decay weight `decayWeight δ M` when $M > d$
and $1 \le p \le \infty$:
$\|\mathfrak{K}_M \star_l g\|_{L^p} \le \delta^{-d} (\int \mathfrak{K}_M^{(1)}) \|g\|_{L^p}$. -/
theorem eLpNorm_lconvolution_decayWeight_le {d M : ℕ} {δ : ℝ} {p : ℝ≥0∞}
    (hδ : 0 < δ) (hM : d < M) (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : AEMeasurable g volume) :
    eLpNorm ((fun y ↦ ENNReal.ofReal (decayWeight δ M y)) ⋆ₗ[volume] g) p volume ≤
      ENNReal.ofReal (δ ^ (-(d : ℝ)) * ∫ x : EuclideanSpace ℝ (Fin d), decayWeight 1 M x) *
        eLpNorm g p volume := by
  have hw_meas : AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (decayWeight δ M y)) volume :=
    (Continuous.rpow_const (by fun_prop)
      fun _ ↦ Or.inl (by positivity)).measurable.ennreal_ofReal.aemeasurable
  have hy := eLpNorm_lconvolution_le (μ := volume) (p := 1) (q := p) (r := p)
    le_rfl hp (by rw [inv_one]) hw_meas hg
  refine hy.trans_eq ?_
  congr 1
  rw [eLpNorm_one_eq_lintegral_eNorm hw_meas.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_decayWeight hδ hM)
    (Filter.Eventually.of_forall fun x ↦ (decayWeight_pos hδ.le M x).le)]
  congr 1
  have heq := integral_decayWeight_eq (d := d) (M := M) hδ
  rw [integral_const_mul] at heq
  rw [Real.rpow_neg hδ.le, Real.rpow_natCast, ← heq, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hδ d).ne', one_mul]

/-- Pointwise convolution bound for any kernel dominated by $A \cdot \mathfrak{K}_M$:
$\|(K \star_L f)(x)\| \le \|L\| A (\mathfrak{K}_M \star_l \|f\|)(x)$. -/
theorem enorm_convolution_le_lconvolution_decayWeight {𝕜 E E' F : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (L : E →L[𝕜] E' →L[𝕜] F) {d M : ℕ} {δ A : ℝ} (hA : 0 ≤ A)
    {K : EuclideanSpace ℝ (Fin d) → E} {f : EuclideanSpace ℝ (Fin d) → E'}
    (hK : ∀ w, ‖K w‖ ≤ A * decayWeight δ M w) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(K ⋆[L, volume] f) x‖ₑ ≤
      ‖L‖ₑ * ENNReal.ofReal A *
        ((fun y ↦ ENNReal.ofReal (decayWeight δ M y)) ⋆ₗ[volume] (fun y ↦ ‖f y‖ₑ)) x := by
  rw [lconvolution_def, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top
    ENNReal.ofReal_ne_top)]
  refine (enorm_convolution_le_lintegral L volume x).trans (lintegral_mono fun t ↦ ?_)
  have hKt : ‖K t‖ₑ ≤ ENNReal.ofReal A * ENNReal.ofReal (decayWeight δ M t) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (hK t)
  calc ‖L‖ₑ * ‖K t‖ₑ * ‖f (x - t)‖ₑ
      ≤ ‖L‖ₑ * (ENNReal.ofReal A * ENNReal.ofReal (decayWeight δ M t)) * ‖f (x - t)‖ₑ := by gcongr
    _ = ‖L‖ₑ * ENNReal.ofReal A * (ENNReal.ofReal (decayWeight δ M t) * ‖f (-t + x)‖ₑ) := by
      rw [neg_add_eq_sub]; ring

/-- Pointwise off-ball rapid-decay tail bound for convolutions: if
$\|K(w)\| \le A \mathfrak{K}_M(w)$ with $M \ge d + 1$, then for $x \in B(z, \delta^{-1})$ and $f$
restricted to the complement of $B(z, 2 \delta^{-(1+\varepsilon)})$,
$\|(K \star_L (\mathbf{1}_{B^c} f))(x)\| \le
  \|L\| A \delta^{\varepsilon (M - (d+1))} (\mathfrak{K}_{d+1} \star_l \|f\|)(x)$. -/
theorem enorm_convolution_offBall_le {𝕜 E E' F : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (L : E →L[𝕜] E' →L[𝕜] F) {d M : ℕ} {δ ε A : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hM : d + 1 ≤ M) (hA : 0 ≤ A)
    {K : EuclideanSpace ℝ (Fin d) → E} {f : EuclideanSpace ℝ (Fin d) → E'}
    (hK : ∀ w, ‖K w‖ ≤ A * decayWeight δ M w)
    {z x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball z δ⁻¹) :
    ‖(K ⋆[L, volume] ((Metric.ball z (2 * δ ^ (-(1 + ε))))ᶜ.indicator f)) x‖ₑ ≤
      ‖L‖ₑ * ENNReal.ofReal (A * δ ^ (ε * ((M : ℝ) - (d + 1)))) *
        ((fun y ↦ ENNReal.ofReal (decayWeight δ (d + 1) y)) ⋆ₗ[volume]
          (fun y ↦ ‖f y‖ₑ)) x := by
  rw [lconvolution_def, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top
    ENNReal.ofReal_ne_top)]
  refine (enorm_convolution_le_lintegral L volume x).trans (lintegral_mono fun t ↦ ?_)
  by_cases hmem : x - t ∈ Metric.ball z (2 * δ ^ (-(1 + ε)))
  · have hind : (Metric.ball z (2 * δ ^ (-(1 + ε))))ᶜ.indicator f (x - t) = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
    rw [hind, eNorm_zero, mul_zero]; exact zero_le
  · have hind : (Metric.ball z (2 * δ ^ (-(1 + ε))))ᶜ.indicator f (x - t) = f (x - t) :=
      Set.indicator_of_mem hmem _
    have hKt : ‖K t‖ₑ ≤ ENNReal.ofReal (A * δ ^ (ε * ((M : ℝ) - (d + 1)))) *
        ENNReal.ofReal (decayWeight δ (d + 1) t) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hK t).trans ?_)
      have hoff := decayWeight_offBall_le hδ hδ1 hε hM hx hmem
      rw [sub_sub_cancel] at hoff
      calc A * decayWeight δ M t
          ≤ A * (δ ^ (ε * ((M : ℝ) - (d + 1))) * decayWeight δ (d + 1) t) := by gcongr
        _ = A * δ ^ (ε * ((M : ℝ) - (d + 1))) * decayWeight δ (d + 1) t := by ring
    rw [hind]
    calc ‖L‖ₑ * ‖K t‖ₑ * ‖f (x - t)‖ₑ
        ≤ ‖L‖ₑ * (ENNReal.ofReal (A * δ ^ (ε * ((M : ℝ) - (d + 1)))) *
            ENNReal.ofReal (decayWeight δ (d + 1) t)) * ‖f (x - t)‖ₑ := by gcongr
      _ = ‖L‖ₑ * ENNReal.ofReal (A * δ ^ (ε * ((M : ℝ) - (d + 1)))) *
            (ENNReal.ofReal (decayWeight δ (d + 1) t) * ‖f (-t + x)‖ₑ) := by
          rw [neg_add_eq_sub]; ring

end SpatialLocalization

end MeasureTheory
