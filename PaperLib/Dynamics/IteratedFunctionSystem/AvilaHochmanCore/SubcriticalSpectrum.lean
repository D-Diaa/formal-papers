module

public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
public import PaperLib.Analysis.Spectral.AlmostReducible
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
import PaperLib.Dynamics.IteratedFunctionSystem.AvilaHochmanCore.AubrySpectralDuality
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvilaAccelProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.JohnsonHyperbolicity
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ThoulessFormula
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IshiiPasturProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLyapunovProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoPeriodicSpectrum
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoSpectralContinuity
import Mathlib.NumberTheory.Real.Irrational

/-!
# Subcritical, Critical, and Supercritical Spectrum of the Almost Mathieu Operator

Consequences (under standard Lean axioms) combining the Bourgain–Jitomirskaya–Avila complexified
Lyapunov formula, Johnson's uniform hyperbolicity characterization, Avila's quantization of
acceleration, almost reducibility, the Ishii–Pastur–Kotani absolutely continuous spectrum theorem,
the Thouless formula, Aubry–André spectral and IDS duality, and periodic spectral continuity for the
Almost Mathieu family.

## Main results

* `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_lyapunov_subcritical_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_lyapunov_supercritical_eq`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_lyapunov_supercritical_pos`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_not_uniformlyHyperbolic_on_spectrum`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuCocycle_isSubcritical`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuCocycle_isCritical`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuCocycle_isSupercritical`,
  `PaperLib.Dynamics.AvilaHochmanCore.subcriticalEnergySet_almostMathieu_eq_of_lt_one`,
  `PaperLib.Dynamics.AvilaHochmanCore.subcriticalEnergySet_almostMathieu_eq_empty_of_one_le`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_quantized_acceleration`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_acceleration_subcritical_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_isAlmostReducible_imp_subcritical`:
  Lyapunov exponent, hyperbolicity, quantized acceleration, and regime classification.
* `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_zeroLyapunovSet_eq_spectrum_of_lt_one`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_acSpectrum_eq_support_restrict_of_lt_one`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_acSpectrum_eq_empty_of_one_lt`:
  absolutely continuous spectrum via Ishii–Pastur–Kotani.
* `PaperLib.Dynamics.AvilaHochmanCore.idsMeasure_singleton_eq_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_ids_log_integral_eq_zero_of_lt_one`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_ids_log_integral_dual`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieu_periodic_lyapunov_le_dual`:
  IDS atomlessness, Thouless formula, Aubry–André duality, and periodic spectral continuity.
* `PaperLib.Dynamics.AvilaHochmanCore.nonempty_subcriticalEnergySet_half_sqrt_two`,
  `PaperLib.Dynamics.AvilaHochmanCore.subcriticalEnergySet_one_sqrt_two_eq_empty`,
  `PaperLib.Dynamics.AvilaHochmanCore.subcriticalEnergySet_two_sqrt_two_eq_empty`:
  regime instantiations at $\alpha = \sqrt{2}$.

## References

* A. Avila, *Global theory of one-frequency Schrödinger operators*, Acta Math. **215** (2015), 1–54.
* J. Bourgain and S. Jitomirskaya, *Absolutely continuous spectrum for 1D quasiperiodic operators*,
Invent. Math. **148** (2002), 453–463.
* R. Johnson, *Exponential dichotomy, rotation number, and linear differential operators with
bounded coefficients*, J. Differential Equations **61** (1986), 54–78.
* Y. Last and B. Simon, *Eigenfunctions, transfer matrices, and absolutely continuous spectrum of
one-dimensional Schrödinger operators*, Invent. Math. **135** (1999), 329–367.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib.Dynamics Dynamics TransferCocycle
open scoped Matrix

namespace PaperLib.Dynamics.AvilaHochmanCore

/-! ### 1. Basic Cocycle and Operator Properties for the Almost Mathieu Family -/

/-- Self-adjointness of the Almost Mathieu operator $H_{\lambda, \alpha, x}$. -/
theorem isSelfAdjoint_almostMathieuOperator (lam α x : ℝ) :
    IsSelfAdjoint (almostMathieuOperator lam α x) := by
  rw [almostMathieuOperator_def]
  exact isSelfAdjoint_qpSchrodingerOp α (almostMathieuPotentialFun lam) x

/-- Analyticity and $1$-periodicity of the Almost Mathieu transfer cocycle on any horizontal
strip $S_{\delta_0}$ ($\delta_0 > 0$). -/
theorem isAnalyticCocycle_almostMathieuCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (lam : ℝ) (E : ℂ) :
    IsAnalyticCocycle δ₀ (almostMathieuCocycle lam E) := by
  rw [almostMathieuCocycle_def]
  exact isAnalyticCocycle_qpSchrodingerCocycle
    (isAnalyticPotential_almostMathieuPotentialFun hδ₀ lam) E

/-- Real-slice invariance of the Almost Mathieu transfer cocycle at every real energy $E$. -/
theorem hasRealSlice_almostMathieuCocycle (lam E : ℝ) :
    HasRealSlice (almostMathieuCocycle lam (E : ℂ)) := by
  rw [almostMathieuCocycle_def]
  exact hasRealSlice_qpSchrodingerCocycle
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) E

/-- Johnson's theorem specialized to the Almost Mathieu operator at irrational frequency $\alpha$:
the real-slice transfer cocycle at energy $E$ is uniformly hyperbolic if and only if
$E \notin \Sigma_{\lambda, \alpha}$. -/
theorem isUniformlyHyperbolic_almostMathieuCocycle_iff_notMem_spectrum {α : ℝ}
    (hα : Irrational α) (lam E : ℝ) :
    IsUniformlyHyperbolic α (complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0) ↔
      E ∉ almostMathieuSpectrum lam α := by
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  rw [almostMathieuCocycle_def, almostMathieuSpectrum_def]
  exact ⟨isUniformlyHyperbolic_imp_notMem_spectrum hα hv E,
    notMem_spectrum_imp_isUniformlyHyperbolic hα hv E⟩

/-- Outside the Almost Mathieu spectrum $\Sigma_{\lambda, \alpha}$ (for irrational $\alpha$),
the Lyapunov exponent $L(\alpha, A_{\lambda, E, 0})$ is strictly positive. -/
theorem almostMathieu_lyapunov_pos_of_notMem_spectrum {α lam E : ℝ}
    (hα : Irrational α) (hE : E ∉ almostMathieuSpectrum lam α) :
    0 < complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 := by
  have huh := (isUniformlyHyperbolic_almostMathieuCocycle_iff_notMem_spectrum hα lam E).mpr hE
  have hA := isAnalyticCocycle_almostMathieuCocycle zero_lt_one lam (E : ℂ)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  rw [complexifiedLyapunov_apply]
  exact huh.qpLyapunov_pos (hA.continuous_complexifiedSlice h0)
    (hA.periodic_complexifiedSlice h0)

/-! ### 2. Lyapunov Exponent, Acceleration, and Regime Classification -/

/-- In the subcritical and critical regimes ($\lambda > 0$,
$|\varepsilon| \le -\frac{\log \lambda}{2\pi}$, which forces $\lambda \le 1$), for irrational
$\alpha$ and $E \in \Sigma_{\lambda, \alpha}$, the complexified Lyapunov exponent vanishes. -/
theorem almostMathieu_lyapunov_subcritical_zero {α lam E ε : ℝ}
    (hα : Irrational α) (hlam0 : 0 < lam)
    (hE : E ∈ almostMathieuSpectrum lam α)
    (hε : |ε| ≤ -Real.log lam / (2 * Real.pi)) :
    complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) ε = 0 := by
  rw [bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof hα hlam0 hE ε, max_eq_right]
  linarith [(le_div_iff₀ Real.two_pi_pos).mp hε]

/-- Exact value of the uncomplexified Lyapunov exponent in the critical and supercritical regimes:
for $1 \le \lambda$, irrational $\alpha$, and $E \in \Sigma_{\lambda, \alpha}$,
$L(\alpha, A_{\lambda, E, 0}) = \log \lambda$. -/
theorem almostMathieu_lyapunov_supercritical_eq {α lam E : ℝ}
    (hα : Irrational α) (hlam : 1 ≤ lam) (hE : E ∈ almostMathieuSpectrum lam α) :
    complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 = Real.log lam := by
  have hlam0 : 0 < lam := by linarith
  rw [bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof hα hlam0 hE 0]
  simp [Real.log_nonneg hlam]

/-- In the supercritical regime ($1 < \lambda$), for irrational $\alpha$ and
$E \in \Sigma_{\lambda, \alpha}$, the uncomplexified Lyapunov exponent is strictly positive. -/
theorem almostMathieu_lyapunov_supercritical_pos {α lam E : ℝ}
    (hα : Irrational α) (hlam : 1 < lam) (hE : E ∈ almostMathieuSpectrum lam α) :
    0 < complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 := by
  rw [almostMathieu_lyapunov_supercritical_eq hα hlam.le hE]
  exact Real.log_pos hlam

/-- For irrational $\alpha$, no spectral energy $E \in \Sigma_{\lambda, \alpha}$ yields a
uniformly hyperbolic transfer cocycle. -/
theorem almostMathieu_not_uniformlyHyperbolic_on_spectrum {α lam E : ℝ}
    (hα : Irrational α) (hE : E ∈ almostMathieuSpectrum lam α) :
    ¬ IsUniformlyHyperbolic α (complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0) :=
  fun huh ↦ ((isUniformlyHyperbolic_almostMathieuCocycle_iff_notMem_spectrum hα lam E).mp huh) hE

/-- For $0 < \lambda < 1$, irrational $\alpha$, and any spectral energy
$E \in \Sigma_{\lambda, \alpha}$, the Almost Mathieu cocycle is subcritical on every strip
$S_{\delta_0}$ ($\delta_0 > 0$). -/
theorem almostMathieuCocycle_isSubcritical {δ₀ α lam E : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hE : E ∈ almostMathieuSpectrum lam α) :
    IsSubcritical δ₀ α (almostMathieuCocycle lam (E : ℂ)) := by
  refine isSubcritical_iff.mpr ⟨isAnalyticCocycle_almostMathieuCocycle hδ₀ lam (E : ℂ),
    hasRealSlice_almostMathieuCocycle lam E,
    almostMathieu_not_uniformlyHyperbolic_on_spectrum hα hE, ?_⟩
  have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  let η : ℝ := min (δ₀ / 2) (-Real.log lam / (2 * Real.pi))
  have hη_pos : 0 < η := lt_min (half_pos hδ₀) (div_pos (neg_pos.mpr hlog_neg) Real.two_pi_pos)
  have hη_lt : η < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  refine ⟨η, ⟨hη_pos, hη_lt⟩, fun ε hε ↦ ?_⟩
  have hε_abs : |ε| ≤ -Real.log lam / (2 * Real.pi) :=
    (abs_lt.mpr hε).le.trans (min_le_right _ _)
  exact almostMathieu_lyapunov_subcritical_zero hα hlam0 hE hε_abs

/-- At critical coupling $\lambda = 1$, for irrational $\alpha$ and every spectral energy
$E \in \Sigma_{1, \alpha}$, the Almost Mathieu cocycle is critical on every strip
$S_{\delta_0}$ ($\delta_0 > 0$). -/
theorem almostMathieuCocycle_isCritical {δ₀ α lam E : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hlam : lam = 1)
    (hE : E ∈ almostMathieuSpectrum lam α) :
    IsCritical δ₀ α (almostMathieuCocycle lam (E : ℂ)) := by
  subst hlam
  refine isCritical_iff.mpr ⟨isAnalyticCocycle_almostMathieuCocycle hδ₀ 1 (E : ℂ),
    hasRealSlice_almostMathieuCocycle 1 E,
    almostMathieu_not_uniformlyHyperbolic_on_spectrum hα hE, ?_, ?_⟩
  · exact almostMathieu_lyapunov_supercritical_eq hα le_rfl hE |>.trans Real.log_one
  · intro ε _ hne
    rw [bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof hα one_pos hE ε, Real.log_one,
      zero_add]
    exact lt_max_iff.mpr (Or.inl (mul_pos Real.two_pi_pos (abs_pos.mpr hne)))

/-- For $1 < \lambda$, irrational $\alpha$, and every spectral energy
$E \in \Sigma_{\lambda, \alpha}$, the Almost Mathieu cocycle is supercritical on every strip
$S_{\delta_0}$ ($\delta_0 > 0$). -/
theorem almostMathieuCocycle_isSupercritical {δ₀ α lam E : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hlam : 1 < lam)
    (hE : E ∈ almostMathieuSpectrum lam α) :
    IsSupercritical δ₀ α (almostMathieuCocycle lam (E : ℂ)) :=
  isSupercritical_iff.mpr ⟨isAnalyticCocycle_almostMathieuCocycle hδ₀ lam (E : ℂ),
    hasRealSlice_almostMathieuCocycle lam E,
    almostMathieu_not_uniformlyHyperbolic_on_spectrum hα hE,
    almostMathieu_lyapunov_supercritical_pos hα hlam hE⟩

/-- For $0 < \lambda < 1$, irrational $\alpha$, and $\delta_0 > 0$, the subcritical energy set
of the Almost Mathieu potential equals the full spectrum $\Sigma_{\lambda, \alpha}$. -/
theorem subcriticalEnergySet_almostMathieu_eq_of_lt_one {δ₀ α lam : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) = almostMathieuSpectrum lam α := by
  ext E
  rw [mem_subcriticalEnergySet_iff, ← almostMathieuSpectrum_def, ← almostMathieuCocycle_def]
  exact ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, almostMathieuCocycle_isSubcritical hδ₀ hα hlam0 hlam1 hE⟩⟩

/-- For $1 \le \lambda$, irrational $\alpha$, and $\delta_0 > 0$, the subcritical energy set
of the Almost Mathieu potential is empty. -/
theorem subcriticalEnergySet_almostMathieu_eq_empty_of_one_le {δ₀ α lam : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hlam : 1 ≤ lam) :
    subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) = ∅ := by
  ext E
  simp only [mem_subcriticalEnergySet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hE_mem, hsub⟩
  rw [← almostMathieuSpectrum_def] at hE_mem
  rw [← almostMathieuCocycle_def] at hsub
  rcases lt_or_eq_of_le hlam with hgt | heq
  · exact not_isSubcritical_and_isSupercritical
      ⟨hsub, almostMathieuCocycle_isSupercritical hδ₀ hα hgt hE_mem⟩
  · exact not_isSubcritical_and_isCritical
      ⟨hsub, almostMathieuCocycle_isCritical hδ₀ hα heq.symm hE_mem⟩

/-- Quantization of Avila's acceleration for the Almost Mathieu cocycle at every irrational
frequency $\alpha$, coupling $\lambda \in \mathbb{R}$, complex energy $E \in \mathbb{C}$, and
complexification $\varepsilon \in \mathbb{R}$. -/
theorem almostMathieu_quantized_acceleration {α : ℝ}
    (hα : Irrational α) (lam : ℝ) (E : ℂ) (ε : ℝ) :
    ∃ k : ℤ, acceleration α (almostMathieuCocycle lam E) ε = (k : ℝ) := by
  let δ₀ : ℝ := |ε| + 1
  have hδ₀ : 0 < δ₀ := by positivity
  have hε : ε ∈ Ioo (-δ₀) δ₀ := by
    refine ⟨?_, ?_⟩ <;> linarith [neg_abs_le ε, le_abs_self ε]
  exact avila_quantizationOfAcceleration_proof hα
    (isAnalyticCocycle_almostMathieuCocycle hδ₀ lam E) hε

/-- Explicit vanishing of Avila's acceleration on the subcritical strip: for $0 < \lambda < 1$,
irrational $\alpha$, $E \in \Sigma_{\lambda, \alpha}$, and $|\varepsilon| < -\frac{\log
\lambda}{2\pi}$,
the acceleration satisfies $\omega(\alpha, A_{\lambda, E}, \varepsilon) = 0$. -/
theorem almostMathieu_acceleration_subcritical_zero {α lam E ε : ℝ}
    (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hE : E ∈ almostMathieuSpectrum lam α)
    (hε : ε ∈ Ioo (-(-Real.log lam / (2 * Real.pi))) (-Real.log lam / (2 * Real.pi))) :
    acceleration α (almostMathieuCocycle lam (E : ℂ)) ε = 0 := by
  let η : ℝ := -Real.log lam / (2 * Real.pi)
  let δ₀ : ℝ := η + 1
  have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  have hη_pos : 0 < η := div_pos (neg_pos.mpr hlog_neg) Real.two_pi_pos
  have hδ₀ : 0 < δ₀ := by positivity
  have hA := isAnalyticCocycle_almostMathieuCocycle hδ₀ lam (E : ℂ)
  have hε_strip : ε ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  refine tendsto_nhds_unique (hA.tendsto_acceleration α hε_strip)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hε.2)] with h hh
  have hε_abs : |ε| ≤ η := (abs_lt.mpr hε).le
  have hεh_abs : |ε + h| ≤ η := (abs_lt.mpr ⟨by linarith [hε.1, hh.1], by linarith [hh.2]⟩).le
  rw [almostMathieu_lyapunov_subcritical_zero hα hlam0 hE hεh_abs,
    almostMathieu_lyapunov_subcritical_zero hα hlam0 hE hε_abs, sub_self, zero_div]

/-- Explicit unit acceleration above the Lyapunov corner: for $\lambda > 0$, irrational $\alpha$,
$E \in \Sigma_{\lambda, \alpha}$, and $\varepsilon \ge \max(0, -\frac{\log \lambda}{2\pi})$,
the acceleration satisfies $\omega(\alpha, A_{\lambda, E}, \varepsilon) = 1$. -/
theorem almostMathieu_acceleration_eq_one_of_nonneg {α lam E ε : ℝ}
    (hα : Irrational α) (hlam : 0 < lam) (hE : E ∈ almostMathieuSpectrum lam α)
    (hε0 : 0 ≤ ε) (hε_ge : -Real.log lam / (2 * Real.pi) ≤ ε) :
    acceleration α (almostMathieuCocycle lam (E : ℂ)) ε = 1 := by
  let δ₀ : ℝ := ε + 1
  have hδ₀ : 0 < δ₀ := by positivity
  have hA := isAnalyticCocycle_almostMathieuCocycle hδ₀ lam (E : ℂ)
  have hε_strip : ε ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, by linarith⟩
  refine tendsto_nhds_unique (hA.tendsto_acceleration α hε_strip)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have h1 : 0 ≤ Real.log lam + 2 * Real.pi * |ε| := by
    rw [abs_of_nonneg hε0]
    linarith [(div_le_iff₀ Real.two_pi_pos).mp hε_ge]
  have h2 : 0 ≤ Real.log lam + 2 * Real.pi * |ε + h| := by
    rw [abs_of_nonneg (by linarith [hh.1])]
    have h2pi_h : 0 < 2 * Real.pi * h := mul_pos Real.two_pi_pos hh.1
    linarith [(div_le_iff₀ Real.two_pi_pos).mp hε_ge]
  rw [bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof hα hlam hE (ε + h),
    bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof hα hlam hE ε,
    max_eq_left h2, max_eq_left h1, abs_of_nonneg hε0, abs_of_nonneg (by linarith [hh.1])]
  have hne : h ≠ 0 := hh.1.ne'
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hne, hpi]
  ring

/-- Bridge from almost reducibility to subcriticality on the Almost Mathieu spectrum. -/
theorem almostMathieu_isAlmostReducible_imp_subcritical {δ₀ α lam E : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hE : E ∈ almostMathieuSpectrum lam α)
    (har : IsAlmostReducible δ₀ α (almostMathieuCocycle lam (E : ℂ))) :
    IsSubcritical δ₀ α (almostMathieuCocycle lam (E : ℂ)) :=
  har.isSubcritical (isAnalyticCocycle_almostMathieuCocycle hδ₀ lam (E : ℂ))
    (hasRealSlice_almostMathieuCocycle lam E)
    (almostMathieu_not_uniformlyHyperbolic_on_spectrum hα hE)

/-- Non-almost-reducibility of critical and supercritical Almost Mathieu cocycles on the
spectrum ($1 \le \lambda$). -/
theorem almostMathieu_not_isAlmostReducible_of_one_le {δ₀ α lam E : ℝ}
    (hδ₀ : 0 < δ₀) (hα : Irrational α) (hlam : 1 ≤ lam) (hE : E ∈ almostMathieuSpectrum lam α) :
    ¬ IsAlmostReducible δ₀ α (almostMathieuCocycle lam (E : ℂ)) := by
  intro har
  have hsub := almostMathieu_isAlmostReducible_imp_subcritical hδ₀ hα hE har
  have hmem : E ∈ subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) := by
    rw [mem_subcriticalEnergySet_iff, ← almostMathieuSpectrum_def, ← almostMathieuCocycle_def]
    exact ⟨hE, hsub⟩
  rw [subcriticalEnergySet_almostMathieu_eq_empty_of_one_le hδ₀ hα hlam] at hmem
  exact hmem

/-! ### 3. Absolutely Continuous Spectrum via Ishii–Pastur–Kotani -/

/-- For $0 < \lambda \le 1$ and irrational $\alpha$, the zero-Lyapunov energy set of the Almost
Mathieu cocycle coincides with the spectrum $\Sigma_{\lambda, \alpha}$. -/
theorem almostMathieu_zeroLyapunovSet_eq_spectrum_of_le_one {α lam : ℝ}
    (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    {E : ℝ | complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 = 0} =
      almostMathieuSpectrum lam α := by
  ext E
  simp only [mem_ofPred_eq]
  constructor
  · intro hL0
    by_contra hnot
    exact (almostMathieu_lyapunov_pos_of_notMem_spectrum hα hnot).ne' hL0
  · intro hE
    have hlog_nn : 0 ≤ -Real.log lam / (2 * Real.pi) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hlam0.le hlam1)) Real.two_pi_pos.le
    exact almostMathieu_lyapunov_subcritical_zero hα hlam0 hE (by simpa using hlog_nn)

/-- For $0 < \lambda < 1$ and irrational $\alpha$, the zero-Lyapunov energy set of the Almost
Mathieu cocycle equals $\Sigma_{\lambda, \alpha}$. -/
theorem almostMathieu_zeroLyapunovSet_eq_spectrum_of_lt_one {α lam : ℝ}
    (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    {E : ℝ | complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 = 0} =
      almostMathieuSpectrum lam α :=
  almostMathieu_zeroLyapunovSet_eq_spectrum_of_le_one hα hlam0 hlam1.le

private lemma almostMathieu_acSpectrum_eq_support_zeroLyapunov {α lam : ℝ}
    (hα : Irrational α) (x : ℝ)
    (hT : IsSelfAdjoint (almostMathieuOperator lam α x)) :
    acSpectrum (almostMathieuOperator lam α x) hT =
      (volume.restrict
        {E : ℝ | complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 = 0}).support := by
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  have hdef := almostMathieuOperator_def lam α x
  revert hT
  rw [hdef]
  intro hT
  rw [ishiiPasturKotani_acSpectrum_proof hα hv x]
  simp only [← almostMathieuCocycle_def]

/-- In the subcritical regime ($0 < \lambda < 1$), for irrational $\alpha$ and every phase
$x \in \mathbb{R}$, the absolutely continuous spectrum of $H_{\lambda, \alpha, x}$ equals the
topological support of Lebesgue measure restricted to $\Sigma_{\lambda, \alpha}$. -/
theorem almostMathieu_acSpectrum_eq_support_restrict_of_lt_one {α lam : ℝ}
    (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam < 1) (x : ℝ)
    (hT : IsSelfAdjoint (almostMathieuOperator lam α x) :=
      isSelfAdjoint_almostMathieuOperator lam α x) :
    acSpectrum (almostMathieuOperator lam α x) hT =
      (volume.restrict (almostMathieuSpectrum lam α)).support := by
  rw [almostMathieu_acSpectrum_eq_support_zeroLyapunov hα x hT,
    almostMathieu_zeroLyapunovSet_eq_spectrum_of_lt_one hα hlam0 hlam1]

/-- In the supercritical regime ($1 < \lambda$), for irrational $\alpha$ and every phase
$x \in \mathbb{R}$, the absolutely continuous spectrum of $H_{\lambda, \alpha, x}$ is empty. -/
theorem almostMathieu_acSpectrum_eq_empty_of_one_lt {α lam : ℝ}
    (hα : Irrational α) (hlam : 1 < lam) (x : ℝ)
    (hT : IsSelfAdjoint (almostMathieuOperator lam α x) :=
      isSelfAdjoint_almostMathieuOperator lam α x) :
    acSpectrum (almostMathieuOperator lam α x) hT = ∅ := by
  rw [almostMathieu_acSpectrum_eq_support_zeroLyapunov hα x hT]
  have hempty :
      {E : ℝ | complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) 0 = 0} = ∅ := by
    ext E
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    by_cases hE : E ∈ almostMathieuSpectrum lam α
    · exact (almostMathieu_lyapunov_supercritical_pos hα hlam hE).ne'
    · exact (almostMathieu_lyapunov_pos_of_notMem_spectrum hα hE).ne'
  rw [hempty, Measure.restrict_empty, Measure.support_zero]

/-! ### 4. Thouless Formula, IDS Duality, and Periodic Spectral Continuity Bridges -/

/-- The Thouless formula specialized to the Almost Mathieu family at irrational frequency
$\alpha$. -/
theorem almostMathieu_thouless_formula {α : ℝ} (hα : Irrational α) (lam : ℝ) (E : ℂ) :
    IntegrableOn (fun E' : ℝ ↦ Real.log ‖E - (E' : ℂ)‖)
      (almostMathieuSpectrum lam α) (almostMathieuIDSMeasure lam α) ∧
    complexifiedLyapunov α (almostMathieuCocycle lam E) 0 =
      ∫ E' in almostMathieuSpectrum lam α, Real.log ‖E - (E' : ℂ)‖
        ∂(almostMathieuIDSMeasure lam α) := by
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  simpa only [almostMathieuSpectrum_def, almostMathieuIDSMeasure_def, almostMathieuCocycle_def]
    using thouless_lyapunov_ids_formula_proof hα hv E

/-- Continuity of the Integrated Density of States (no point masses): for irrational $\alpha$ and
any analytic $1$-periodic real potential $v$, `idsMeasure α v {E₀} = 0` for every
$E_0 \in \mathbb{R}$. -/
theorem idsMeasure_singleton_eq_zero {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E₀ : ℝ) :
    idsMeasure α v {E₀} = 0 := by
  let μ := idsMeasure α v
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_idsMeasure hv α
  have hsupp_null : μ (qpSchrodingerSpectrum α v)ᶜ = 0 :=
    idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα
  by_contra hne0
  have hreal_pos : 0 < μ.real {E₀} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hne0 (measure_ne_top μ _)
  obtain ⟨R, hR_sub⟩ := (isCompact_qpSchrodingerSpectrum α v).isBounded.subset_ball 0
  let K : ℝ := |E₀| + |R| + 2
  have hK_gt1 : 1 < K := by dsimp [K]; linarith [abs_nonneg E₀, abs_nonneg R]
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt1
  let η : ℝ := min 1 (Real.exp (-(Real.log K + 1) / μ.real {E₀}))
  have hη_pos : 0 < η := lt_min zero_lt_one (Real.exp_pos _)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_log : Real.log η ≤ -(Real.log K + 1) / μ.real {E₀} := by
    calc Real.log η ≤ Real.log (Real.exp (-(Real.log K + 1) / μ.real {E₀})) :=
          Real.log_le_log hη_pos (min_le_right _ _)
      _ = -(Real.log K + 1) / μ.real {E₀} := Real.log_exp _
  let w : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
  obtain ⟨hint_on, hthou⟩ := thouless_lyapunov_ids_formula_proof hα hv w
  have hrestrict : (idsMeasure α v).restrict (qpSchrodingerSpectrum α v) = idsMeasure α v :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp_null)
  have hint : Integrable (fun t : ℝ ↦ Real.log ‖w - (t : ℂ)‖) μ := by
    rw [IntegrableOn, hrestrict] at hint_on
    exact hint_on
  change complexifiedLyapunov α (qpSchrodingerCocycle w v) 0 =
      ∫ E', Real.log ‖w - (E' : ℂ)‖ ∂((idsMeasure α v).restrict (qpSchrodingerSpectrum α v))
    at hthou
  rw [hrestrict] at hthou
  have hL_nonneg : 0 ≤ complexifiedLyapunov α (qpSchrodingerCocycle w v) 0 := by
    rw [complexifiedLyapunov_apply]
    exact qpLyapunov_nonneg α _
  have hbound : ∀ t ∈ qpSchrodingerSpectrum α v, Real.log ‖w - (t : ℂ)‖ ≤ Real.log K := by
    intro t ht
    have ht_ball : dist t 0 < R := hR_sub ht
    rw [Real.dist_eq, sub_zero] at ht_ball
    have hnorm_pos : 0 < ‖w - (t : ℂ)‖ := by
      have him : η ≤ ‖w - (t : ℂ)‖ := by
        simpa [w, abs_of_pos hη_pos] using Complex.abs_im_le_norm (w - (t : ℂ))
      exact hη_pos.trans_le him
    have hnorm_lt : ‖w - (t : ℂ)‖ < K := by
      rw [show w - (t : ℂ) = ((E₀ - t : ℝ) : ℂ) + (η : ℂ) * Complex.I by
        dsimp [w]; push_cast; ring]
      calc ‖((E₀ - t : ℝ) : ℂ) + (η : ℂ) * Complex.I‖
          ≤ ‖((E₀ - t : ℝ) : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |E₀ - t| + η := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
        _ < K := by dsimp [K]; linarith [abs_sub E₀ t, lt_of_lt_of_le ht_ball (le_abs_self R)]
    exact Real.log_le_log hnorm_pos hnorm_lt.le
  have hsplit : ∫ t : ℝ, Real.log ‖w - (t : ℂ)‖ ∂μ =
      (∫ t in ({E₀} : Set ℝ), Real.log ‖w - (t : ℂ)‖ ∂μ) +
        ∫ t in (({E₀} : Set ℝ)ᶜ), Real.log ‖w - (t : ℂ)‖ ∂μ :=
    (integral_add_compl (measurableSet_singleton E₀) hint).symm
  have hterm1 : ∫ t in ({E₀} : Set ℝ), Real.log ‖w - (t : ℂ)‖ ∂μ =
      μ.real {E₀} * Real.log η := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      Measure.real_def]
    have hw : ‖w - (E₀ : ℂ)‖ = η := by
      simp [w, abs_of_pos hη_pos]
    rw [hw]
  have hterm2 : ∫ t in ({E₀} : Set ℝ)ᶜ, Real.log ‖w - (t : ℂ)‖ ∂μ ≤ Real.log K := by
    let μc : Measure ℝ := μ.restrict ({E₀} : Set ℝ)ᶜ
    have hae_le : ∀ᵐ (t : ℝ) ∂μc, Real.log ‖w - (t : ℂ)‖ ≤ Real.log K := by
      have hae_spec : ∀ᵐ (t : ℝ) ∂μc, t ∈ qpSchrodingerSpectrum α v := by
        dsimp only [μc]
        rw [ae_iff, Measure.restrict_apply' (measurableSet_singleton E₀).compl]
        exact measure_mono_null inter_subset_left hsupp_null
      exact hae_spec.mono hbound
    have hle := integral_mono_ae hint.integrableOn (integrable_const (Real.log K)) hae_le
    rw [integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] at hle
    have hμ_le1 : (μ ({E₀} : Set ℝ)ᶜ).toReal ≤ 1 :=
      (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))).trans_eq
        (by rw [measure_univ, ENNReal.toReal_one])
    exact hle.trans (mul_le_of_le_one_left hlogK_pos.le hμ_le1)
  have hmul_le : μ.real {E₀} * Real.log η ≤ -(Real.log K + 1) := by
    calc μ.real {E₀} * Real.log η
        ≤ μ.real {E₀} * (-(Real.log K + 1) / μ.real {E₀}) :=
          mul_le_mul_of_nonneg_left hη_log hreal_pos.le
      _ = -(Real.log K + 1) := mul_div_cancel₀ _ hreal_pos.ne'
  linarith

/-- For irrational $\alpha$, the Almost Mathieu IDS measure `almostMathieuIDSMeasure lam α` has
no atoms. -/
theorem almostMathieuIDSMeasure_singleton_eq_zero {α : ℝ} (hα : Irrational α) (lam E₀ : ℝ) :
    almostMathieuIDSMeasure lam α {E₀} = 0 := by
  rw [almostMathieuIDSMeasure_def]
  exact idsMeasure_singleton_eq_zero hα
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) E₀

/-- Vanishing of the Thouless logarithmic potential integral on the spectrum in the subcritical
and critical regimes ($0 < \lambda \le 1$) at irrational frequency $\alpha$. -/
theorem almostMathieu_ids_log_integral_eq_zero_of_lt_one {α lam E : ℝ}
    (hα : Irrational α) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hE : E ∈ almostMathieuSpectrum lam α) :
    ∫ E' in almostMathieuSpectrum lam α, Real.log ‖(E : ℂ) - (E' : ℂ)‖
      ∂(almostMathieuIDSMeasure lam α) = 0 := by
  have hthou := (almostMathieu_thouless_formula hα lam (E : ℂ)).2
  rw [← hthou]
  have hlog_nn : 0 ≤ -Real.log lam / (2 * Real.pi) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hlam0.le hlam1)) Real.two_pi_pos.le
  exact almostMathieu_lyapunov_subcritical_zero hα hlam0 hE (by simpa using hlog_nn)

/-- Aubry–André duality for the Thouless logarithmic potential integral: for irrational $\alpha$,
$\lambda \ne 0$, and every complex energy $E \in \mathbb{C}$,
$\int_{\Sigma_{\lambda, \alpha}} \log |E - E'|\, dN_{\lambda, \alpha}(E') =
\log |\lambda| + \int_{\Sigma_{\lambda^{-1}, \alpha}} \log |\lambda^{-1} E - E'|\,
dN_{\lambda^{-1}, \alpha}(E')$. -/
theorem almostMathieu_ids_log_integral_dual {α lam : ℝ}
    (hα : Irrational α) (hlam : lam ≠ 0) (E : ℂ) :
    ∫ E' in almostMathieuSpectrum lam α, Real.log ‖E - (E' : ℂ)‖
      ∂(almostMathieuIDSMeasure lam α) =
    Real.log |lam| +
      ∫ E' in almostMathieuSpectrum lam⁻¹ α, Real.log ‖(lam⁻¹ : ℂ) * E - (E' : ℂ)‖
        ∂(almostMathieuIDSMeasure lam⁻¹ α) := by
  let μ := almostMathieuIDSMeasure lam α
  let μ' := almostMathieuIDSMeasure lam⁻¹ α
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  have hv' := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam⁻¹
  have hprob' : IsProbabilityMeasure μ' := by
    dsimp [μ']
    rw [almostMathieuIDSMeasure_def]
    exact isProbabilityMeasure_idsMeasure hv' α
  have hres : μ.restrict (almostMathieuSpectrum lam α) = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    change μ (almostMathieuSpectrum lam α)ᶜ = 0
    simpa only [μ, almostMathieuIDSMeasure_def, almostMathieuSpectrum_def] using
      idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα
  have hres' : μ'.restrict (almostMathieuSpectrum lam⁻¹ α) = μ' := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    change μ' (almostMathieuSpectrum lam⁻¹ α)ᶜ = 0
    simpa only [μ', almostMathieuIDSMeasure_def, almostMathieuSpectrum_def] using
      idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv' hα
  change ∫ E' in almostMathieuSpectrum lam α, Real.log ‖E - (E' : ℂ)‖ ∂μ =
    Real.log |lam| +
      ∫ E' in almostMathieuSpectrum lam⁻¹ α, Real.log ‖(lam⁻¹ : ℂ) * E - (E' : ℂ)‖ ∂μ'
  rw [hres, hres']
  have hmap : μ = Measure.map (fun t : ℝ ↦ lam * t) μ' :=
    (map_almostMathieuIDSMeasure_dual hlam α).symm
  have hmeas_mul : Measurable (fun t : ℝ ↦ lam * t) := measurable_const.mul measurable_id
  have hmeas_log : AEStronglyMeasurable (fun E' : ℝ ↦ Real.log ‖E - (E' : ℂ)‖)
      (Measure.map (fun t : ℝ ↦ lam * t) μ') :=
    (Real.measurable_log.comp (continuous_norm.measurable.comp
      (measurable_const.sub Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  rw [hmap, integral_map hmeas_mul.aemeasurable hmeas_log]
  have hae_ne : ∀ᵐ t : ℝ ∂μ', (lam⁻¹ : ℂ) * E - (t : ℂ) ≠ 0 := by
    by_cases him : E.im = 0
    · have hE_eq : E = (E.re : ℂ) := Complex.ext rfl (by simp [him])
      have hsing : μ' {lam⁻¹ * E.re} = 0 := almostMathieuIDSMeasure_singleton_eq_zero hα lam⁻¹ _
      have hae_sing : ∀ᵐ t : ℝ ∂μ', t ≠ lam⁻¹ * E.re := by
        rw [ae_iff]
        simpa [not_not] using hsing
      refine hae_sing.mono fun t ht ↦ ?_
      rw [hE_eq]
      intro h0
      apply ht
      have hre := congrArg Complex.re h0
      simp [← Complex.ofReal_inv] at hre
      linarith
    · refine Eventually.of_forall fun t h0 ↦ him ?_
      have him0 := congrArg Complex.im h0
      simp [← Complex.ofReal_inv] at him0
      exact him0.resolve_left hlam
  have hae_eq : (fun t : ℝ ↦ Real.log ‖E - ((lam * t : ℝ) : ℂ)‖) =ᵐ[μ']
      fun t : ℝ ↦ Real.log |lam| + Real.log ‖(lam⁻¹ : ℂ) * E - (t : ℂ)‖ := by
    refine hae_ne.mono fun t ht ↦ ?_
    dsimp only
    have hfac : E - ((lam * t : ℝ) : ℂ) = (lam : ℂ) * ((lam⁻¹ : ℂ) * E - (t : ℂ)) := by
      push_cast
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      field_simp [hlamC]
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.log_mul (abs_ne_zero.mpr hlam) (norm_ne_zero_iff.mpr ht)]
  have hint' : Integrable (fun t : ℝ ↦ Real.log ‖(lam⁻¹ : ℂ) * E - (t : ℂ)‖) μ' := by
    have h1 := (almostMathieu_thouless_formula hα lam⁻¹ ((lam⁻¹ : ℂ) * E)).1
    rwa [IntegrableOn, hres'] at h1
  rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hint', integral_const,
    probReal_univ, one_smul]

/-- Aubry–André duality for the uncomplexified Almost Mathieu Lyapunov exponent at arbitrary
complex energy $E \in \mathbb{C}$ and irrational frequency $\alpha$:
$L(\alpha, A_{\lambda, E, 0}) = \log |\lambda| + L(\alpha, A_{\lambda^{-1}, \lambda^{-1} E, 0})$. -/
theorem almostMathieu_lyapunov_dual {α lam : ℝ}
    (hα : Irrational α) (hlam : lam ≠ 0) (E : ℂ) :
    complexifiedLyapunov α (almostMathieuCocycle lam E) 0 =
      Real.log |lam| +
        complexifiedLyapunov α (almostMathieuCocycle lam⁻¹ ((lam⁻¹ : ℂ) * E)) 0 := by
  rw [(almostMathieu_thouless_formula hα lam E).2,
    (almostMathieu_thouless_formula hα lam⁻¹ ((lam⁻¹ : ℂ) * E)).2]
  exact almostMathieu_ids_log_integral_dual hα hlam E

/-- Periodic Almost Mathieu Lyapunov upper bound coupled with quantitative spectral continuity
and Aubry–André duality: every $E \in \Sigma_{\lambda, \alpha}$ ($\lambda > 0$) has a periodic
spectral energy $E' \in \mathrm{spec}_{\mathbb{R}}(H_{\lambda, p/q, x_0})$ within the $1/2$-Hölder
spectral continuity bound satisfying both the primal and dual periodic Lyapunov upper bounds. -/
theorem almostMathieu_periodic_lyapunov_le_dual {lam α : ℝ} (hlam : 0 < lam)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    {E : ℝ} (hE : E ∈ almostMathieuSpectrum lam α) (ε : ℝ) :
    ∃ x₀ : ℝ, ∃ E' ∈ spectrum ℝ (almostMathieuOperator lam ((p : ℝ) / q) x₀),
      |E' - E| ≤ (8 + 4 * Real.pi * |lam|) * Real.sqrt |(p : ℝ) / q - α| +
        4 * Real.pi * |lam| * |(p : ℝ) / q - α| ∧
      complexifiedLyapunov ((p : ℝ) / q) (almostMathieuCocycle lam (E' : ℂ)) ε ≤
        max (Real.log lam + 2 * Real.pi * |ε|) 0 + Real.log 7 / q ∧
      complexifiedLyapunov ((p : ℝ) / q)
        (almostMathieuCocycle lam⁻¹ ((lam⁻¹ * E' : ℝ) : ℂ)) ε ≤
        max (-Real.log lam + 2 * Real.pi * |ε|) 0 + Real.log 7 / q := by
  obtain ⟨x₀, E', hE', hdist⟩ :=
    exists_mem_spectrum_near_of_mem_almostMathieuSpectrum (α' := (p : ℝ) / q) hE
  have hprimal := complexifiedLyapunov_periodic_le hq hcop hlam hE' ε
  obtain ⟨θ₀, hdual_mem⟩ :=
    (iUnion_spectrum_almostMathieuOperator_dual hlam.ne' ((p : ℝ) / q) E').mp ⟨x₀, hE'⟩
  have hdual := complexifiedLyapunov_periodic_le hq hcop (inv_pos.mpr hlam) hdual_mem ε
  rw [Real.log_inv] at hdual
  exact ⟨x₀, E', hE', hdist, hprimal, hdual⟩

/-! ### 5. Non-Degenerate Concrete Witnesses at Frequency $\alpha = \sqrt{2}$ -/

/-- At $\alpha = \sqrt{2}$ and $\lambda = 1/2$, the subcritical energy set of the Almost Mathieu
potential (on strip $S_1$) is nonempty. -/
theorem nonempty_subcriticalEnergySet_half_sqrt_two :
    (subcriticalEnergySet 1 (Real.sqrt 2) (almostMathieuPotentialFun (1 / 2))).Nonempty := by
  rw [subcriticalEnergySet_almostMathieu_eq_of_lt_one zero_lt_one irrational_sqrt_two
    (by norm_num) (by norm_num), almostMathieuSpectrum_def]
  exact nonempty_qpSchrodingerSpectrum (Real.sqrt 2) (almostMathieuPotentialFun (1 / 2))

/-- At $\alpha = \sqrt{2}$ and critical coupling $\lambda = 1$, the subcritical energy set of the
Almost Mathieu potential is empty. -/
theorem subcriticalEnergySet_one_sqrt_two_eq_empty :
    subcriticalEnergySet 1 (Real.sqrt 2) (almostMathieuPotentialFun 1) = ∅ :=
  subcriticalEnergySet_almostMathieu_eq_empty_of_one_le zero_lt_one irrational_sqrt_two le_rfl

/-- At $\alpha = \sqrt{2}$ and supercritical coupling $\lambda = 2$, the subcritical energy set of
the Almost Mathieu potential is empty. -/
theorem subcriticalEnergySet_two_sqrt_two_eq_empty :
    subcriticalEnergySet 1 (Real.sqrt 2) (almostMathieuPotentialFun 2) = ∅ :=
  subcriticalEnergySet_almostMathieu_eq_empty_of_one_le zero_lt_one irrational_sqrt_two
    (by norm_num)

/-- Concrete subcritical witness at $\alpha = \sqrt{2}$, $\lambda = 1/2$: there exists a spectral
energy $E \in \Sigma_{1/2, \sqrt{2}}$ whose cocycle is subcritical with vanishing Lyapunov
exponent and vanishing acceleration at $\varepsilon = 0$. -/
example :
    ∃ E ∈ almostMathieuSpectrum (1 / 2) (Real.sqrt 2),
      IsSubcritical 1 (Real.sqrt 2) (almostMathieuCocycle (1 / 2) (E : ℂ)) ∧
      complexifiedLyapunov (Real.sqrt 2) (almostMathieuCocycle (1 / 2) (E : ℂ)) 0 = 0 ∧
      acceleration (Real.sqrt 2) (almostMathieuCocycle (1 / 2) (E : ℂ)) 0 = 0 := by
  obtain ⟨E, hE⟩ := nonempty_subcriticalEnergySet_half_sqrt_two
  rw [mem_subcriticalEnergySet_iff, ← almostMathieuSpectrum_def, ← almostMathieuCocycle_def] at hE
  obtain ⟨hL0, hω0⟩ := isSubcritical_imp_lyapunov_zero_and_accel_zero hE.2
  exact ⟨E, hE.1, hE.2, hL0, hω0⟩

/-- Concrete critical witness at $\alpha = \sqrt{2}$, $\lambda = 1$. -/
example :
    ∃ E ∈ almostMathieuSpectrum 1 (Real.sqrt 2),
      IsCritical 1 (Real.sqrt 2) (almostMathieuCocycle 1 (E : ℂ)) := by
  obtain ⟨E, hE⟩ :=
    nonempty_qpSchrodingerSpectrum (Real.sqrt 2) (almostMathieuPotentialFun 1)
  rw [← almostMathieuSpectrum_def] at hE
  exact ⟨E, hE, almostMathieuCocycle_isCritical zero_lt_one irrational_sqrt_two rfl hE⟩

/-- Concrete supercritical witness at $\alpha = \sqrt{2}$, $\lambda = 2$. -/
example :
    ∃ E ∈ almostMathieuSpectrum 2 (Real.sqrt 2),
      IsSupercritical 1 (Real.sqrt 2) (almostMathieuCocycle 2 (E : ℂ)) ∧
      0 < complexifiedLyapunov (Real.sqrt 2) (almostMathieuCocycle 2 (E : ℂ)) 0 := by
  obtain ⟨E, hE⟩ :=
    nonempty_qpSchrodingerSpectrum (Real.sqrt 2) (almostMathieuPotentialFun 2)
  rw [← almostMathieuSpectrum_def] at hE
  exact ⟨E, hE, almostMathieuCocycle_isSupercritical zero_lt_one irrational_sqrt_two
    (by norm_num) hE, almostMathieu_lyapunov_supercritical_pos irrational_sqrt_two (by norm_num) hE⟩

/-- Concrete absolutely continuous spectrum witness at $\alpha = \sqrt{2}$, $\lambda = 1/2$,
$x = 0$. -/
example :
    acSpectrum (almostMathieuOperator (1 / 2) (Real.sqrt 2) 0)
        (isSelfAdjoint_almostMathieuOperator (1 / 2) (Real.sqrt 2) 0) =
      (volume.restrict (almostMathieuSpectrum (1 / 2) (Real.sqrt 2))).support :=
  almostMathieu_acSpectrum_eq_support_restrict_of_lt_one irrational_sqrt_two
    (by norm_num) (by norm_num) 0

/-- Concrete empty absolutely continuous spectrum witness at $\alpha = \sqrt{2}$, $\lambda = 2$,
$x = 0$. -/
example :
    acSpectrum (almostMathieuOperator 2 (Real.sqrt 2) 0)
        (isSelfAdjoint_almostMathieuOperator 2 (Real.sqrt 2) 0) = ∅ :=
  almostMathieu_acSpectrum_eq_empty_of_one_lt irrational_sqrt_two (by norm_num) 0

end PaperLib.Dynamics.AvilaHochmanCore
