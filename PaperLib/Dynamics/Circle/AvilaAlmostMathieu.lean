module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger
import PaperLib.Meta.Megatheorem

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLyapunovProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IshiiPasturProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.JitomirskayaLocalization
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ThoulessFormula
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvilaAccelProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.JohnsonHyperbolicity

/-!
# Avila's Global Theory, Kotani–Thouless Theory, and Almost Mathieu Phase Transitions

This module packages the proved pillars and canonical `megatheorem` of Avila's global theory of
analytic one-frequency $\mathrm{SL}(2, \mathbb{C})$ cocycles, Kotani–Ishii–Pastur–Johnson and
Thouless spectral theory for analytic quasiperiodic Schrödinger operators on
$\ell^2(\mathbb{Z}; \mathbb{C})$, and the Bourgain–Jitomirskaya–Avila metal–insulator phase
transition and Ten Martini theorem for Almost Mathieu operators, together with their unbundled
corollaries under standard Lean axioms and `@[megatheorem_corollary]`.

Foundations under standard Lean axioms (convexity, continuity, monotonicity, right-continuity of
acceleration, Schwarz reflection, regime trichotomy, converse of almost reducibility, and
base-case/sharpness witnesses) live in `PaperLib.Analysis.Spectral.TransferCocycle.Convexity`,
`PaperLib.Analysis.Spectral.AlmostReducible`, and
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger`.

## Main results

- Canonical `megatheorem` pillar:
  `PaperLib.Dynamics.avilaJitomirskaya_tenMartini_and_measure`.
- Proved spectral & cocycle theorems (under standard Lean axioms):
  `PaperLib.Dynamics.avila_quantizationOfAcceleration`,
  `PaperLib.Dynamics.johnson_hyperbolicity_iff_notMem_spectrum`,
  `PaperLib.Dynamics.thouless_lyapunov_ids_formula`,
  `PaperLib.Dynamics.ishiiPasturKotani_acSpectrum`,
  `PaperLib.Dynamics.bourgainJitomirskayaAvila_almostMathieu_lyapunov`,
  `PaperLib.Dynamics.jitomirskaya_almostMathieu_andersonLocalization`.
- Helpers (under standard Lean axioms):
  `PaperLib.Dynamics.isSelfAdjoint_almostMathieuOperator`,
  `PaperLib.Dynamics.isNonResonantPhase_sqrt_two_quarter`,
  `PaperLib.Dynamics.not_isNonResonantPhase_sqrt_two_half`,
  `PaperLib.Dynamics.ae_isNonResonantPhase`.
- Global cocycle, Kotani–Thouless, and Almost Mathieu corollaries (under standard Lean axioms):
  `PaperLib.Dynamics.avila_lyapunov_piecewiseAffineTwoPiInt`,
  `PaperLib.Dynamics.isSubcritical_iff_lyapunov_zero_and_accel_zero`,
  `PaperLib.Dynamics.isCritical_iff_lyapunov_zero_and_one_le_accel`,
  `PaperLib.Dynamics.qpLyapunov_pos_of_notMem_spectrum`,
  `PaperLib.Dynamics.idsMeasure_singleton_eq_zero`,
  `PaperLib.Dynamics.almostMathieu_subcritical_of_lt_one`,
  `PaperLib.Dynamics.almostMathieu_critical_of_eq_one`,
  `PaperLib.Dynamics.almostMathieu_supercritical_of_one_lt`,
  `PaperLib.Dynamics.almostMathieu_supercritical_acSpectrum_eq_empty`,
  `PaperLib.Dynamics.almostMathieu_supercritical_ae_andersonLocalization`,
  `PaperLib.Dynamics.almostMathieuIDSMeasure_logarithmicEnergy_and_capacity`,
  `PaperLib.Dynamics.almostMathieu_sqrt_two_acSpectrum_and_localization`.
- `@[megatheorem_corollary]` consequences (from `avilaJitomirskaya_tenMartini_and_measure`):
  `PaperLib.Dynamics.almostMathieu_critical_zeroMeasure_and_empty_acSpectrum`.

## References

* A. Avila, *Global theory of one-frequency Schrödinger operators*, Acta Math. 215 (2015), no. 1,
  1–54, `doi:10.1007/s11511-015-0128-7`.
* A. Avila and S. Jitomirskaya, *The Ten Martini problem*, Ann. of Math. (2) 170 (2009), no. 1,
  303–342, `doi:10.4007/annals.2009.170.303`.
* A. Avila and R. Krikorian, *Reducibility or non-uniform hyperbolicity for quasiperiodic
  Schrödinger cocycles*, Ann. of Math. (2) 164 (2006), no. 3, 911–940,
  `doi:10.4007/annals.2006.164.911`.
* J. Avron and B. Simon, *Almost periodic Schrödinger operators II. The integrated density of
  states*, Duke Math. J. 50 (1983), no. 1, 369–391, `doi:10.1215/s0012-7094-83-05016-0`.
* J. Bourgain and S. Jitomirskaya, *Absolutely continuous spectrum for 1D quasiperiodic operators*,
  Invent. Math. 148 (2002), no. 3, 453–463, `doi:10.1007/s002220100196`.
* J. Bourgain and S. Jitomirskaya, *Continuity of the Lyapunov exponent for quasiperiodic operators
  with analytic potential*, J. Statist. Phys. 108 (2002), no. 5–6, 1203–1218,
  `doi:10.1023/a:1019751801035`.
* W. Craig and B. Simon, *Subharmonicity of the Lyaponov index*, Duke Math. J. 50 (1983), no. 2,
  551–560, `doi:10.1215/s0012-7094-83-05025-1`.
* K. Ishii, *Localization of eigenstates and transport phenomena in the one-dimensional disordered
  system*, Progr. Theoret. Phys. Suppl. 53 (1973), 77–138, `doi:10.1143/ptps.53.77`.
* S. Jitomirskaya, *Metal-insulator transition for the almost Mathieu operator*, Ann. of Math. (2)
  150 (1999), no. 3, 1159–1175, `doi:10.2307/121066`.
* S. Jitomirskaya and I. V. Krasovsky, *Continuity of the measure of the spectrum for discrete
  quasiperiodic operators*, Math. Res. Lett. 9 (2002), no. 4, 413–421,
  `doi:10.4310/mrl.2002.v9.n4.a1`.
* R. A. Johnson, *Exponential dichotomy, rotation number, and linear differential operators with
  bounded coefficients*, J. Differential Equations 61 (1986), no. 1, 54–78,
  `doi:10.1016/0022-0396(86)90125-7`.
* S. Kotani, *Ljapunov indices determine absolutely continuous spectra of stationary random
  one-dimensional Schrödinger operators*, Stochastic Analysis (Katata/Kyoto, 1982), North-Holland
  Math. Library 32 (1984), 225–247, `doi:10.1016/s0924-6509(08)70395-7`.
* Y. Last, *Zero measure spectrum for the almost Mathieu operator*, Comm. Math. Phys. 164 (1994),
  no. 2, 421–432, `doi:10.1007/bf02101708`.
* Y. Last and B. Simon, *Eigenfunctions, transfer matrices, and absolutely continuous spectrum of
  one-dimensional Schrödinger operators*, Invent. Math. 135 (1999), no. 2, 329–367,
  `doi:10.1007/s002220050288`.
* L. A. Pastur, *Spectral properties of disordered systems in the one-body approximation*, Comm.
  Math. Phys. 75 (1980), no. 2, 179–196, `doi:10.1007/bf01222516`.
* J. Puig, *Cantor spectrum for the almost Mathieu operator*, Comm. Math. Phys. 244 (2004), no. 2,
  297–309, `doi:10.1007/s00220-003-0977-3`.
* D. J. Thouless, *A relation between the density of states and range of localization for one
  dimensional random systems*, J. Phys. C 5 (1972), no. 1, 77–81,
  `doi:10.1088/0022-3719/5/1/010`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology Dynamics
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace PaperLib.Dynamics

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

/-! ### 1. Canonical Megatheorem and Proved Spectral Pillars -/

section CanonicalMegatheorems

/-- **Avila's Quantization of Acceleration** (Avila 2015, *Acta Math.* 215, 1–54, Theorem 1).
For every irrational `α`, analytic $1$-periodic $\mathrm{SL}(2, \mathbb{C})$ cocycle `A` on
$S_{\delta_0}$, and `ε ∈ (-δ₀, δ₀)`, Avila's acceleration is an integer. -/
theorem avila_quantizationOfAcceleration {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {ε : ℝ} (hε : ε ∈ Ioo (-δ₀) δ₀) :
    ∃ k : ℤ, TransferCocycle.acceleration α A ε = (k : ℝ) :=
  avila_quantizationOfAcceleration_proof hα hA hε

/-- **Johnson's Uniform Hyperbolicity Characterization** (Johnson 1986, *J. Diff. Eq.* 61, 54–78).
For every irrational `α`, analytic $1$-periodic real potential `v`, and `E : ℝ`,
`E ∉ qpSchrodingerSpectrum α v` iff the real-slice transfer cocycle is uniformly hyperbolic. -/
theorem johnson_hyperbolicity_iff_notMem_spectrum {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) :
    E ∉ qpSchrodingerSpectrum α v ↔
      TransferCocycle.IsUniformlyHyperbolic α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0) :=
  ⟨notMem_spectrum_imp_isUniformlyHyperbolic hα hv E,
    isUniformlyHyperbolic_imp_notMem_spectrum hα hv E⟩

/-- **Thouless Formula** (Thouless 1972; Avron–Simon 1983, *Duke Math. J.* 50; Craig–Simon 1983,
*Duke Math. J.* 50). For every irrational `α`, analytic $1$-periodic real potential `v`, and
`E : ℂ`, `E' ↦ log ‖E - E'‖` is integrable on `qpSchrodingerSpectrum α v` against
`idsMeasure α v` with integral equal to $L(\alpha, A^{(E, v)}_0)$. -/
theorem thouless_lyapunov_ids_formula {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℂ) :
    IntegrableOn (fun E' : ℝ ↦ Real.log ‖E - (E' : ℂ)‖)
      (qpSchrodingerSpectrum α v) (idsMeasure α v) ∧
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle E v) 0 =
      ∫ E' in qpSchrodingerSpectrum α v, Real.log ‖E - (E' : ℂ)‖ ∂(idsMeasure α v) :=
  thouless_lyapunov_ids_formula_proof hα hv E

/-- **Ishii–Pastur–Kotani and Last–Simon Theorem** (Ishii 1973; Pastur 1980, *Comm. Math. Phys.*
75; Kotani 1984; Last–Simon 1999, *Invent. Math.* 135, 329–367, Theorem 1.4). For every irrational
`α`, analytic $1$-periodic real potential `v`, and `x : ℝ`, the AC spectrum of
`qpSchrodingerOp α v x` equals `(volume.restrict {E | L(E) = 0}).support`. -/
theorem ishiiPasturKotani_acSpectrum {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (x : ℝ) :
    acSpectrum (qpSchrodingerOp α v x) (isSelfAdjoint_qpSchrodingerOp α v x) =
      (volume.restrict
        {E : ℝ | TransferCocycle.complexifiedLyapunov α
          (qpSchrodingerCocycle (E : ℂ) v) 0 = 0}).support :=
  ishiiPasturKotani_acSpectrum_proof hα hv x

/-- **Ten Martini Theorem and Exact Almost Mathieu Spectrum Measure**. For every irrational
`α` and `lam > 0`, `almostMathieuSpectrum lam α` is a Cantor set of Lebesgue measure
`4 * |1 - lam|`:
- Cantor spectrum: J. Puig, *Cantor spectrum for the almost Mathieu operator*, *Comm. Math. Phys.*
  244 (2004), no. 2, 297–309, `doi:10.1007/s00220-003-0977-3`, and A. Avila and S. Jitomirskaya,
  *The Ten Martini problem*, *Ann. of Math.* (2) 170 (2009), no. 1, 303–342,
  `doi:10.4007/annals.2009.170.303`;
- Exact spectral measure: Y. Last, *Zero measure spectrum for the almost Mathieu operator*,
  *Comm. Math. Phys.* 164 (1994), no. 2, 421–432, `doi:10.1007/bf02101708`, S. Jitomirskaya and
  I. V. Krasovsky, *Continuity of the measure of the spectrum for discrete quasiperiodic operators*,
  *Math. Res. Lett.* 9 (2002), no. 4, 413–421, `doi:10.4310/mrl.2002.v9.n4.a1`, and A. Avila and
  R. Krikorian, *Reducibility or non-uniform hyperbolicity for quasiperiodic Schrödinger cocycles*,
  *Ann. of Math.* (2) 164 (2006), no. 3, 911–940, `doi:10.4007/annals.2006.164.911`. -/
megatheorem avilaJitomirskaya_tenMartini_and_measure {α lam : ℝ}
    (hα : Irrational α) (hlam : 0 < lam) :
    IsCantorSet (almostMathieuSpectrum lam α) ∧
    volume (almostMathieuSpectrum lam α) = ENNReal.ofReal (4 * |1 - lam|)

/-- **Bourgain–Jitomirskaya–Avila Almost Mathieu Lyapunov Formula** (Bourgain–Jitomirskaya
2002, *Invent. Math.* 148; Avila 2015, *Acta Math.* 215). For every irrational `α`, `lam > 0`,
`E ∈ almostMathieuSpectrum lam α`, and `ε : ℝ`,
$L(\alpha, A_{\lambda, E, \varepsilon}) = \max\{\log \lambda + 2\pi |\varepsilon|, 0\}$. -/
theorem bourgainJitomirskayaAvila_almostMathieu_lyapunov {α lam : ℝ}
    (hα : Irrational α) (hlam : 0 < lam)
    {E : ℝ} (hE : E ∈ almostMathieuSpectrum lam α) (ε : ℝ) :
    TransferCocycle.complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) ε =
      max (Real.log lam + 2 * Real.pi * |ε|) 0 :=
  bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof hα hlam hE ε

/-- **Jitomirskaya's Almost Mathieu Anderson Localization Theorem** (Jitomirskaya 1999,
*Ann. of Math.* 150, 1159–1175, Theorem 1). For every irrational Diophantine frequency `α`,
supercritical coupling `1 < lam`, and Diophantine non-resonant phase `x` (`IsNonResonantPhase`),
`almostMathieuOperator lam α x` exhibits Anderson localization. -/
theorem jitomirskaya_almostMathieu_andersonLocalization {α lam x : ℝ}
    (hα : Irrational α) (hlam : 1 < lam)
    (hdio : IsDiophantineFrequency α) (hnr : IsNonResonantPhase α x) :
    HasAndersonLocalization (almostMathieuOperator lam α x) :=
  jitomirskaya_almostMathieu_andersonLocalization_proof hα hlam hdio hnr

end CanonicalMegatheorems

/-! ### 2. Real-Analysis, Spectral, and Capacity Helpers (Standard Lean Axioms) -/

section StandardAxiomsHelpers

/-- Self-adjointness of `almostMathieuOperator lam α x`. -/
theorem isSelfAdjoint_almostMathieuOperator (lam α x : ℝ) :
    IsSelfAdjoint (almostMathieuOperator lam α x) := by
  rw [almostMathieuOperator_def]
  exact isSelfAdjoint_qpSchrodingerOp α (almostMathieuPotentialFun lam) x

/-- Positive witness: at frequency $\sqrt{2}$, $x = 1/4$ is Diophantine non-resonant. -/
theorem isNonResonantPhase_sqrt_two_quarter : IsNonResonantPhase (Real.sqrt 2) (1 / 4) := by
  obtain ⟨c, hc, τ, hτ, hbound⟩ := isDiophantineFrequency_iff.mp isDiophantineFrequency_sqrt_two
  refine isNonResonantPhase_iff.mpr
    ⟨min (1 / 2) (c * (2 : ℝ) ^ (-τ) / 2), lt_min (by norm_num) (by positivity), τ, hτ,
      fun k m ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · have hne : (2 * m - 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |(2 * (m : ℝ) - 1)| := by exact_mod_cast Int.one_le_abs hne
    have hhalf : (1 / 2 : ℝ) ≤ |2 * (1 / 4 : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
      have : |2 * (m : ℝ) - 1| =
          2 * |2 * (1 / 4 : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
        rw [show 2 * (m : ℝ) - 1 =
          -(2 * (2 * (1 / 4 : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 - (m : ℝ))) by ring,
          abs_neg, abs_mul, abs_of_nonneg zero_le_two]
      linarith
    have hpow : (1 + |((0 : ℤ) : ℝ)|) ^ (-τ) = 1 := by simp
    rw [hpow, mul_one]; exact (min_le_left _ _).trans hhalf
  · have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    have h2k : 2 * k ≠ 0 := by omega
    have hb := hbound (2 * k) h2k (2 * m - 1)
    have hEq : |((2 * k : ℤ) : ℝ) * Real.sqrt 2 - ((2 * m - 1 : ℤ) : ℝ)| =
        2 * |2 * (1 / 4 : ℝ) + (k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
      push_cast
      rw [show 2 * (k : ℝ) * Real.sqrt 2 - (2 * (m : ℝ) - 1) =
        2 * (2 * (1 / 4 : ℝ) + (k : ℝ) * Real.sqrt 2 - (m : ℝ)) by ring,
        abs_mul, abs_of_nonneg zero_le_two]
    have hpow_le : (1 + |(k : ℝ)|) ^ (-τ) ≤ |(k : ℝ)| ^ (-τ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos τ)
        (Real.rpow_le_rpow hk_pos.le (by linarith) (by linarith))
    have h2pow : |((2 * k : ℤ) : ℝ)| ^ (-τ) = (2 : ℝ) ^ (-τ) * |(k : ℝ)| ^ (-τ) := by
      push_cast; rw [abs_mul, abs_of_nonneg zero_le_two, Real.mul_rpow zero_le_two hk_pos.le]
    rw [h2pow, hEq] at hb
    calc min (1 / 2) (c * (2 : ℝ) ^ (-τ) / 2) * (1 + |(k : ℝ)|) ^ (-τ)
        ≤ (c * (2 : ℝ) ^ (-τ) / 2) * |(k : ℝ)| ^ (-τ) := by
          gcongr; exact min_le_right _ _
      _ = (c * ((2 : ℝ) ^ (-τ) * |(k : ℝ)| ^ (-τ))) / 2 := by ring
      _ ≤ |2 * (1 / 4 : ℝ) + (k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by linarith

/-- Negative witness: $x = 1/2$ is resonant for $\sqrt{2}$. -/
theorem not_isNonResonantPhase_sqrt_two_half : ¬ IsNonResonantPhase (Real.sqrt 2) (1 / 2) := by
  intro hnr
  obtain ⟨c, hc, τ, _, hbound⟩ := isNonResonantPhase_iff.mp hnr
  have h0 := hbound 0 1
  norm_num at h0
  linarith

/-- Lebesgue-almost every phase $x \in \mathbb{R}$ satisfies Jitomirskaya's Diophantine
non-resonance condition `IsNonResonantPhase α x`. -/
theorem ae_isNonResonantPhase (α : ℝ) : ∀ᵐ x : ℝ ∂volume, IsNonResonantPhase α x := by
  rw [ae_iff]
  let B : Set ℝ := {x : ℝ | ¬ IsNonResonantPhase α x}
  have hcover : B ⊆ ⋃ a : ℤ, B ∩ Icc (a : ℝ) ((a : ℝ) + 1) := fun x hx ↦
    mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  refine measure_mono_null hcover (measure_iUnion_null fun a ↦ ?_)
  have hsum_nat : Summable (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)) ^ (-2 : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, add_comm (1 : ℝ)]
    rw [Real.rpow_neg (by positivity), inv_eq_one_div, Real.rpow_two, sq]
  have hsum_int : Summable (fun k : ℤ ↦ (1 + |(k : ℝ)|) ^ (-2 : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_nat.congr fun n ↦ by simp, hsum_nat.congr fun n ↦ by simp⟩
  let S : ℝ := ∑' k : ℤ, (1 + |(k : ℝ)|) ^ (-2 : ℝ)
  have hle_N : ∀ N : ℕ,
      volume (B ∩ Icc (a : ℝ) ((a : ℝ) + 1)) ≤
        ENNReal.ofReal (6 * S / ((N : ℝ) + 1)) := fun N ↦ by
    let ε : ℝ := ((N : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    let r : ℤ → ℝ := fun k ↦ ε * (1 + |(k : ℝ)|) ^ (-2 : ℝ)
    let m₀ : ℤ → ℤ := fun k ↦ ⌊2 * (a : ℝ) + (k : ℝ) * α⌋
    have hsub : B ∩ Icc (a : ℝ) ((a : ℝ) + 1) ⊆
        ⋃ k : ℤ, ⋃ m ∈ Finset.Icc (m₀ k - 1) (m₀ k + 4),
          Ioo (((m : ℝ) - (k : ℝ) * α - r k) / 2) (((m : ℝ) - (k : ℝ) * α + r k) / 2) := by
      rintro x ⟨hxB, hxa, hx1⟩
      have hnot : ¬ ∀ k m : ℤ,
          ε * (1 + |(k : ℝ)|) ^ (-2 : ℝ) ≤ |2 * x + (k : ℝ) * α - (m : ℝ)| :=
        fun h ↦ hxB (isNonResonantPhase_iff.mpr ⟨ε, hε_pos, 2, by norm_num, h⟩)
      push Not at hnot
      obtain ⟨k, m, hlt⟩ := hnot
      have hr_le : r k ≤ 1 := by
        have hp : (1 + |(k : ℝ)|) ^ (-2 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [abs_nonneg (k : ℝ)])
            (by norm_num))
        exact (mul_le_mul_of_nonneg_left hp hε_pos.le).trans (by linarith)
      have hfl_le : (m₀ k : ℝ) ≤ 2 * (a : ℝ) + (k : ℝ) * α := Int.floor_le _
      have hfl_lt : 2 * (a : ℝ) + (k : ℝ) * α < (m₀ k : ℝ) + 1 := Int.lt_floor_add_one _
      have habs := abs_lt.mp hlt
      have hm_lo : m₀ k - 1 ≤ m := by
        have : ((m₀ k - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
      have hm_hi : m ≤ m₀ k + 4 := by
        have : (m : ℝ) < ((m₀ k + 4 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
      refine mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, ?_⟩⟩
      exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
    have hcard : ∀ k : ℤ, ((Finset.Icc (m₀ k - 1) (m₀ k + 4)).card : ℝ≥0∞) = 6 := fun k ↦ by
      rw [Int.card_Icc]
      have h6 : m₀ k + 4 + 1 - (m₀ k - 1) = 6 := by omega
      rw [h6]; norm_num
    calc volume (B ∩ Icc (a : ℝ) ((a : ℝ) + 1))
        ≤ ∑' k : ℤ, volume (⋃ m ∈ Finset.Icc (m₀ k - 1) (m₀ k + 4),
            Ioo (((m : ℝ) - (k : ℝ) * α - r k) / 2) (((m : ℝ) - (k : ℝ) * α + r k) / 2)) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' k : ℤ, 6 * ENNReal.ofReal (r k) := by
          refine tsum_le_tsum (fun k ↦ ?_)
          refine (measure_biUnion_finset_le _ _).trans ?_
          have hvol : ∀ m ∈ Finset.Icc (m₀ k - 1) (m₀ k + 4),
              volume (Ioo (((m : ℝ) - (k : ℝ) * α - r k) / 2)
                (((m : ℝ) - (k : ℝ) * α + r k) / 2)) = ENNReal.ofReal (r k) := fun m _ ↦ by
            rw [Real.volume_Ioo]; congr 1; ring
          rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul, hcard k]
      _ = ENNReal.ofReal (6 * S / ((N : ℝ) + 1)) := by
          have hsum_r : Summable r := hsum_int.mul_left ε
          have htsum_r : ∑' k : ℤ, ENNReal.ofReal (r k) = ENNReal.ofReal (∑' k : ℤ, r k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_r).symm
          rw [ENNReal.tsum_mul_left, htsum_r, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), tsum_mul_left]
          congr 1; dsimp [S, ε]; ring
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (6 * S / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_N)) bot_le

private lemma isProbabilityMeasure_almostMathieuIDSMeasure (lam α : ℝ) :
    IsProbabilityMeasure (almostMathieuIDSMeasure lam α) := by
  rw [almostMathieuIDSMeasure_def]
  exact isProbabilityMeasure_idsMeasure
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) α

private lemma almostMathieuIDSMeasure_compl_eq_zero {α : ℝ} (hα : Irrational α) (lam : ℝ) :
    almostMathieuIDSMeasure lam α (almostMathieuSpectrum lam α)ᶜ = 0 := by
  rw [almostMathieuIDSMeasure_def, almostMathieuSpectrum_def]
  exact idsMeasure_compl_qpSchrodingerSpectrum_eq_zero
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) hα

private lemma schrodingerSpectralPVM_qpPotential_eq (α : ℝ) (v : ℂ → ℂ) (x : ℝ) :
    PaperLib.JacobiOperator.schrodingerSpectralPVM (qpPotential α v x) =
      (qpSchrodingerOp α v x).realSpectralPVM (isSelfAdjoint_qpSchrodingerOp α v x) := by
  simp only [PaperLib.JacobiOperator.schrodingerSpectralPVM_def,
    PaperLib.JacobiOperator.jacobiSpectralPVM_def,
    qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]

private lemma affine_of_const_acceleration_on_Ico {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {a b c : ℝ}
    (ha : -δ₀ < a) (hab : a < b) (hb : b < δ₀)
    (hconst : ∀ t ∈ Ico a b, TransferCocycle.acceleration α A t = c) :
    ∀ t ∈ Icc a b, TransferCocycle.complexifiedLyapunov α A t =
      TransferCocycle.complexifiedLyapunov α A a + 2 * Real.pi * c * (t - a) := by
  let f := TransferCocycle.complexifiedLyapunov α A
  have hconv := hA.convexOn_complexifiedLyapunov α
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have ha_mem : a ∈ Ioo (-δ₀) δ₀ := ⟨ha, hab.trans hb⟩
  have hIco : ∀ t ∈ Ico a b, f t = f a + 2 * Real.pi * c * (t - a) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hta
    · simp
    · have ht_mem : t ∈ Ioo (-δ₀) δ₀ := ⟨ha.trans hta, ht.2.trans hb⟩
      have hlow : c ≤ (f t - f a) / (2 * Real.pi * (t - a)) := by
        rw [← hconst a ⟨le_rfl, hab⟩]
        refine le_of_tendsto (hA.tendsto_acceleration α ha_mem) ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hta)] with h hh
        have hsec := hconv.secant_mono (a := a) (x := a + h) (y := t) ha_mem
          ⟨by linarith [ha, hh.1], by linarith [hh.2, ht_mem.2]⟩ ht_mem
          (by linarith [hh.1]) hta.ne' (by linarith [hh.2])
        rw [add_sub_cancel_left] at hsec
        have hdiv := div_le_div_of_nonneg_right hsec hpi.le
        rwa [div_div, mul_comm h (2 * Real.pi), div_div, mul_comm (t - a) (2 * Real.pi)] at hdiv
      have hhigh : (f t - f a) / (2 * Real.pi * (t - a)) ≤ c := by
        rw [← hconst t ht]
        refine ge_of_tendsto (hA.tendsto_acceleration α ht_mem) ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_mem.2)] with h hh
        have hsec := hconv.slope_mono_adjacent (x := a) (y := t) (z := t + h) ha_mem
          ⟨by linarith [ht_mem.1, hh.1], by linarith [hh.2]⟩ hta (by linarith [hh.1])
        rw [add_sub_cancel_left] at hsec
        have hdiv := div_le_div_of_nonneg_right hsec hpi.le
        rwa [div_div, mul_comm (t - a) (2 * Real.pi), div_div, mul_comm h (2 * Real.pi)] at hdiv
      linarith [(div_eq_iff (mul_pos hpi (sub_pos.mpr hta)).ne').mp (le_antisymm hhigh hlow)]
  intro t ht
  rcases ht.2.eq_or_lt with htb_eq | htb
  · rw [htb_eq]
    have ht1 : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
      ((hA.continuousOn_complexifiedLyapunov α).continuousAt
        (Ioo_mem_nhds (ha.trans hab) hb)).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun x : ℝ ↦ f a + 2 * Real.pi * c * (x - a)) (𝓝[<] b)
        (𝓝 (f a + 2 * Real.pi * c * (b - a))) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        f a + 2 * Real.pi * c * (x - a)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (ht1.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hab] with x hx; exact hIco x ⟨hx.1.le, hx.2⟩)) ht2
  · exact hIco t ⟨ht.1, htb⟩

private lemma realSpectralPVM_diag_compl_spectrum_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    (T.realSpectralPVM hT).diag φ (spectrum ℝ T)ᶜ = 0 := by
  have := hT.isStarNormal
  rw [T.realSpectralPVM_diag hT φ, Measure.map_apply
    (by fun_prop : Measurable fun z : spectrum ℂ T ↦ (z : ℂ).re)
    (spectrum.isClosed T).measurableSet.compl,
    show (fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' (spectrum ℝ T)ᶜ = ∅ by
      ext ⟨z, hz⟩
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      obtain ⟨r, hr, rfl⟩ := hT.spectrumRestricts.algebraMap_image ▸ hz; simpa using hr,
    measure_empty]

private lemma bddAbove_exp_logarithmicEnergy_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    [∀ μ : Measure ℝ, Decidable (HasFiniteLogEnergy μ)] :
    BddAbove ((fun μ : Measure ℝ ↦
        if HasFiniteLogEnergy μ then Real.exp (logarithmicEnergy μ) else 0) ''
      {μ | IsProbabilityMeasure μ ∧ μ Kᶜ = 0}) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 0 R₀; let D : ℝ := max 1 (2 * R)
  have hD_pos : 0 < D := zero_lt_one.trans_le (le_max_left 1 (2 * R))
  have hR_le : ∀ x ∈ K, |x| ≤ R := fun x hx ↦
    (Real.norm_eq_abs x ▸ mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_right 0 R₀)
  refine ⟨D, ?_⟩
  rintro _ ⟨μ, ⟨hprob, hcompl⟩, rfl⟩
  dsimp only; split_ifs with hfin
  · obtain ⟨hdiag, hint⟩ := hasFiniteLogEnergy_iff.mp hfin
    have hμK : ∀ᵐ x : ℝ ∂μ, x ∈ K := ae_iff.mpr hcompl
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hμK).and
        ((QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hμK).and
          (ae_iff.mpr (by simpa [not_not] using hdiag :
            (μ.prod μ) {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = 0)))
    have hlog_le : logarithmicEnergy μ ≤ Real.log D := by
      rw [logarithmicEnergy_def]
      calc ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ.prod μ)
          ≤ ∫ _ : ℝ × ℝ, Real.log D ∂(μ.prod μ) :=
            integral_mono_ae hint (integrable_const (Real.log D))
              (hae_prod.mono fun p ⟨h1, h2, hne⟩ ↦ Real.log_le_log
                (abs_pos.mpr (sub_ne_zero.mpr hne))
                ((abs_sub p.1 p.2).trans ((add_le_add (hR_le p.1 h1) (hR_le p.2 h2)).trans
                  (by linarith [le_max_right 1 (2 * R)]))))
        _ = Real.log D := by rw [integral_const, probReal_univ, one_smul]
    exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log hD_pos)
  · exact hD_pos.le

-- Non-vacuity witness for Ten Martini (irrational α, 0 < lam) and λ = 0 purely-AC free
-- Laplacian diagonal-measure witness (standard Lean axioms).
example :
    Irrational (Real.sqrt 2) ∧
    IsDiophantineFrequency (Real.sqrt 2) ∧
    IsAnalyticPotential 1 (almostMathieuPotentialFun (1 / 2)) ∧
    (0 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) < 1 ∧
    ∀ ψ : ℓ²ℤ, (PaperLib.JacobiOperator.schrodingerSpectralPVM 0).diag ψ ≪ volume := by
  refine ⟨irrational_sqrt_two, isDiophantineFrequency_sqrt_two,
    isAnalyticPotential_almostMathieuPotentialFun zero_lt_one (1 / 2),
    by norm_num, by norm_num, fun ψ ↦ ?_⟩
  have h := (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp
    isPurelyAbsolutelyContinuousOn_discreteSchrodinger_zero ψ
  rwa [Measure.restrict_univ] at h

-- Sharpness witness for `0 < lam` in `avilaJitomirskaya_tenMartini_and_measure` at
-- $\lambda = 0$, $\alpha = \sqrt{2}$ (standard Lean axioms).
example : Irrational (Real.sqrt 2) ∧ ¬ IsCantorSet (almostMathieuSpectrum 0 (Real.sqrt 2)) :=
  ⟨irrational_sqrt_two, not_isCantorSet_almostMathieuSpectrum_zero (Real.sqrt 2)⟩

end StandardAxiomsHelpers

/-! ### 3. Global Cocycle, Kotani–Thouless, and Almost Mathieu Corollaries -/

section AvilaGlobalAndAlmostMathieuCorollaries

private lemma exists_right_const_acceleration {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo (-δ₀) δ₀) :
    ∃ r > 0, ε₀ + r < δ₀ ∧ ∀ t ∈ Ico ε₀ (ε₀ + r),
      TransferCocycle.acceleration α A t = TransferCocycle.acceleration α A ε₀ := by
  have hcont := continuousWithinAt_Ici_acceleration_of_isAnalyticCocycle (α := α) hA hε₀
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  let r : ℝ := min r₀ ((δ₀ - ε₀) / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos (sub_pos.mpr hε₀.2))
  have hr_lt : ε₀ + r < δ₀ := by linarith [min_le_right r₀ ((δ₀ - ε₀) / 2), hε₀.2]
  refine ⟨r, hr_pos, hr_lt, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Ioo (-δ₀) δ₀ := ⟨hε₀.1.trans_le ht.1, ht.2.trans hr_lt⟩
  have hdist : dist t ε₀ < r₀ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_left _ _)
  have hlt_half : |TransferCocycle.acceleration α A t - TransferCocycle.acceleration α A ε₀| <
      1 / 2 := by simpa [Real.dist_eq] using hr₀ ht.1 hdist
  obtain ⟨kt, hkt⟩ := avila_quantizationOfAcceleration hα hA ht_mem
  obtain ⟨k0, hk0⟩ := avila_quantizationOfAcceleration hα hA hε₀
  rw [hkt, hk0] at hlt_half ⊢
  have hdiff : |(kt - k0 : ℤ)| < 1 := by
    have h1 : |((kt - k0 : ℤ) : ℝ)| < 1 := by push_cast; linarith
    exact_mod_cast h1
  have hzeq : kt = k0 := by have := abs_lt.mp hdiff; omega
  exact_mod_cast hzeq

/-- **Piecewise Affinity of the Complexified Lyapunov Exponent** (Avila 2015, *Acta Math.* 215,
1–54): for every irrational `α` and analytic $1$-periodic $\mathrm{SL}(2, \mathbb{C})$ cocycle
`A` on $S_{\delta_0}$, `ε ↦ complexifiedLyapunov α A ε` is piecewise affine on `(-δ₀, δ₀)` with
slopes in `2πℤ`. -/
theorem avila_lyapunov_piecewiseAffineTwoPiInt {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) :
    IsPiecewiseAffineTwoPiInt δ₀ (TransferCocycle.complexifiedLyapunov α A) := by
  have hgap_ind : ∀ (d : ℕ) (a b : ℝ) (ka kb : ℤ),
      -δ₀ < a → a < b → b < δ₀ →
      TransferCocycle.acceleration α A a = (ka : ℝ) →
      TransferCocycle.acceleration α A b = (kb : ℝ) →
      (kb - ka).toNat ≤ d →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ (pts : Fin (m + 1) → ℝ) (slopes : Fin m → ℤ),
        StrictMono pts ∧ pts 0 = a ∧ pts (Fin.last m) = b ∧
        ∀ (i : Fin m) (t : ℝ), t ∈ Icc (pts (Fin.castSucc i)) (pts i.succ) →
          TransferCocycle.complexifiedLyapunov α A t =
            TransferCocycle.complexifiedLyapunov α A (pts (Fin.castSucc i)) +
              2 * Real.pi * (slopes i : ℝ) * (t - pts (Fin.castSucc i)) := by
    intro d
    induction d with
    | zero =>
      intro a b ka kb ha hab hb hka hkb hgap
      have hka_le_kb : ka ≤ kb := by
        have hm := hA.monotoneOn_acceleration α ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab.le
        rw [hka, hkb] at hm; exact_mod_cast hm
      have hkeq : ka = kb := by omega
      have hconst : ∀ t ∈ Ico a b,
          TransferCocycle.acceleration α A t = (ka : ℝ) := fun t ht ↦ by
        have ht_mem : t ∈ Ioo (-δ₀) δ₀ := ⟨ha.trans_le ht.1, ht.2.trans hb⟩
        have h1 := hA.monotoneOn_acceleration α ⟨ha, hab.trans hb⟩ ht_mem ht.1
        have h2 := hA.monotoneOn_acceleration α ht_mem ⟨ha.trans hab, hb⟩ ht.2.le
        rw [hka] at h1; rw [hkb, ← hkeq] at h2; exact le_antisymm h2 h1
      refine ⟨1, le_rfl, ![a, b], ![ka], ?_, rfl, rfl, fun i t ht ↦ ?_⟩
      · intro j₁ j₂ hj; fin_cases j₁ <;> fin_cases j₂ <;> simp [hab] at hj ⊢
      · fin_cases i; exact affine_of_const_acceleration_on_Ico hA ha hab hb hconst t ht
    | succ d ih =>
      intro a b ka kb ha hab hb hka hkb hgap
      let S : Set ℝ := {x ∈ Icc a b | TransferCocycle.acceleration α A x = (ka : ℝ)}
      have ha_mem : a ∈ Ioo (-δ₀) δ₀ := ⟨ha, hab.trans hb⟩
      have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, hka⟩
      have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
      let c : ℝ := sSup S
      have hac : a < c := by
        obtain ⟨r, hr_pos, _, hr_const⟩ := exists_right_const_acceleration hα hA ha_mem
        let a' : ℝ := a + min (r / 2) ((b - a) / 2)
        have ha'_gt : a < a' := by
          linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hab))]
        exact ha'_gt.trans_le (le_csSup hS_bdd
          ⟨⟨ha'_gt.le, by linarith [min_le_right (r / 2) ((b - a) / 2)]⟩, by
            rw [← hka]; exact hr_const a'
              ⟨ha'_gt.le, by linarith [min_le_left (r / 2) ((b - a) / 2)]⟩⟩)
      have hcb : c ≤ b := csSup_le hS_ne fun _ hx ↦ hx.1.2
      have hconst_ac : ∀ t ∈ Ico a c,
          TransferCocycle.acceleration α A t = (ka : ℝ) := fun t ht ↦ by
        obtain ⟨y, hyS, hty⟩ := exists_lt_of_lt_csSup hS_ne ht.2
        have ht_mem : t ∈ Ioo (-δ₀) δ₀ :=
          ⟨ha.trans_le ht.1, ht.2.trans_le (hcb.trans_lt hb).le⟩
        have hy_mem : y ∈ Ioo (-δ₀) δ₀ := ⟨ha.trans_le hyS.1.1, hyS.1.2.trans_lt hb⟩
        have h1 := hA.monotoneOn_acceleration α ha_mem ht_mem ht.1
        have h2 := hA.monotoneOn_acceleration α ht_mem hy_mem hty.le
        rw [hka] at h1; rw [hyS.2] at h2; exact le_antisymm h2 h1
      have haff_ac := affine_of_const_acceleration_on_Ico hA ha hac (hcb.trans_lt hb) hconst_ac
      rcases hcb.eq_or_lt with hcb_eq | hcb_lt
      · refine ⟨1, le_rfl, ![a, b], ![ka], ?_, rfl, rfl, fun i t ht ↦ ?_⟩
        · intro j₁ j₂ hj; fin_cases j₁ <;> fin_cases j₂ <;> simp [hab] at hj ⊢
        · fin_cases i; rw [← hcb_eq] at ht; exact haff_ac t ht
      · have hc_mem : c ∈ Ioo (-δ₀) δ₀ := ⟨ha.trans hac, hcb_lt.trans hb⟩
        obtain ⟨kc, hkc⟩ := avila_quantizationOfAcceleration hα hA hc_mem
        have hka_lt_kc : ka < kc := by
          have hka_le_kc : ka ≤ kc := by
            have h1 := hA.monotoneOn_acceleration α ha_mem hc_mem hac.le
            rw [hka, hkc] at h1; exact_mod_cast h1
          refine lt_of_le_of_ne hka_le_kc fun heq ↦ ?_
          obtain ⟨r, hr_pos, _, hr_const⟩ := exists_right_const_acceleration hα hA hc_mem
          let c' : ℝ := c + min (r / 2) ((b - c) / 2)
          have hc'_gt : c < c' := by
            linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hcb_lt))]
          exact not_le_of_gt hc'_gt (le_csSup hS_bdd
            ⟨⟨hac.le.trans hc'_gt.le, by linarith [min_le_right (r / 2) ((b - c) / 2)]⟩, by
              rw [hr_const c' ⟨hc'_gt.le, by linarith [min_le_left (r / 2) ((b - c) / 2)]⟩,
                hkc, ← heq]⟩)
        obtain ⟨m, hm, pts', slopes', hmono', hp0', hplast', hseg'⟩ :=
          ih c b kc kb (ha.trans hac) hcb_lt hb hkc hkb (by omega)
        let pts : Fin (m + 1 + 1) → ℝ := Fin.cons a pts'
        let slopes : Fin (m + 1) → ℤ := Fin.cons ka slopes'
        refine ⟨m + 1, by omega, pts, slopes, ?_, rfl, ?_, fun i t ht ↦ ?_⟩
        · intro j₁ j₂
          refine Fin.cases ?_ (fun k₁ ↦ ?_) j₁ <;>
            refine Fin.cases ?_ (fun k₂ ↦ ?_) j₂ <;> intro hj
          · exact absurd hj (lt_irrefl _)
          · simp only [pts, Fin.cons_zero, Fin.cons_succ]
            exact hac.trans_le (hp0' ▸ hmono'.monotone (Fin.zero_le k₂))
          · exact absurd hj (not_lt_of_ge (Fin.zero_le _))
          · simp only [pts, Fin.cons_succ]; exact hmono' (Fin.succ_lt_succ_iff.mp hj)
        · change pts (Fin.last m).succ = b; simp only [pts, Fin.cons_succ, hplast']
        · revert ht
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> intro ht
          · simp only [pts, slopes, Fin.castSucc_zero, Fin.succ_zero_eq_one,
              Fin.cons_zero] at ht ⊢
            have h1 : Fin.cons (α := fun _ ↦ ℝ) a pts' (1 : Fin (m + 2)) = c := by
              change Fin.cons (α := fun _ ↦ ℝ) a pts' (0 : Fin (m + 1)).succ = c
              rw [Fin.cons_succ, hp0']
            rw [h1] at ht; exact haff_ac t ht
          · have hcs : pts (Fin.castSucc j.succ) = pts' (Fin.castSucc j) := by
              change Fin.cons (α := fun _ ↦ ℝ) a pts' (Fin.castSucc j.succ) = _
              rw [← Fin.succ_castSucc, Fin.cons_succ]
            simp only [pts, slopes, Fin.cons_succ, hcs] at ht ⊢; exact hseg' j t ht
  rw [isPiecewiseAffineTwoPiInt_iff]
  intro a b ha hab hb
  obtain ⟨ka, hka⟩ := avila_quantizationOfAcceleration hα hA ⟨ha, hab.trans hb⟩
  obtain ⟨kb, hkb⟩ := avila_quantizationOfAcceleration hα hA ⟨ha.trans hab, hb⟩
  exact hgap_ind (kb - ka).toNat a b ka kb ha hab hb hka hkb le_rfl

/-- **Subcriticality Characterization via Zero Lyapunov Exponent and Zero Acceleration**
(Avila 2015, *Acta Math.* 215, 1–54): for a non-uniformly-hyperbolic analytic real-slice cocycle
over an irrational rotation, subcriticality is equivalent to `L(0) = 0 ∧ ω(0) = 0`. -/
theorem isSubcritical_iff_lyapunov_zero_and_accel_zero {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hreal : TransferCocycle.HasRealSlice A)
    (hnh : ¬ TransferCocycle.IsUniformlyHyperbolic α (TransferCocycle.complexifiedSlice A 0)) :
    TransferCocycle.IsSubcritical δ₀ α A ↔
      TransferCocycle.complexifiedLyapunov α A 0 = 0 ∧ TransferCocycle.acceleration α A 0 = 0 := by
  refine ⟨isSubcritical_imp_lyapunov_zero_and_accel_zero, ?_⟩
  rintro ⟨hL0, hω0⟩
  obtain ⟨r, hr_pos, hr_lt, hr_const⟩ :=
    exists_right_const_acceleration hα hA ⟨neg_lt_zero.mpr hA.1, hA.1⟩
  rw [zero_add] at hr_lt hr_const
  have haff := affine_of_const_acceleration_on_Ico hA (neg_lt_zero.mpr hA.1) hr_pos hr_lt
    (fun t ht ↦ (hr_const t ht).trans hω0)
  refine TransferCocycle.isSubcritical_iff.mpr
    ⟨hA, hreal, hnh, r, ⟨hr_pos, hr_lt⟩, fun ε hε ↦ ?_⟩
  have hε_δ : ε ∈ Ioo (-δ₀) δ₀ :=
    ⟨by linarith [hr_lt, hε.1], by linarith [hr_lt, hε.2]⟩
  have hpos_val : ∀ t ∈ Icc (0 : ℝ) r,
      TransferCocycle.complexifiedLyapunov α A t = 0 := fun t ht ↦ by rw [haff t ht, hL0]; ring
  rcases le_or_gt 0 ε with hge | hlt
  · exact hpos_val ε ⟨hge, hε.2.le⟩
  · rw [← hA.complexifiedLyapunov_neg α hreal hε_δ]
    exact hpos_val (-ε) ⟨by linarith, by linarith [hε.1]⟩

/-- **Criticality Characterization via Zero Lyapunov Exponent and Positive Integer Acceleration**
(Avila 2015, *Acta Math.* 215, 1–54): for a non-uniformly-hyperbolic analytic real-slice cocycle
over an irrational rotation, criticality is equivalent to `L(0) = 0 ∧ 1 ≤ ω(0)`. -/
theorem isCritical_iff_lyapunov_zero_and_one_le_accel {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hreal : TransferCocycle.HasRealSlice A)
    (hnh : ¬ TransferCocycle.IsUniformlyHyperbolic α (TransferCocycle.complexifiedSlice A 0)) :
    TransferCocycle.IsCritical δ₀ α A ↔
      TransferCocycle.complexifiedLyapunov α A 0 = 0 ∧ 1 ≤ TransferCocycle.acceleration α A 0 := by
  refine ⟨fun hcrit ↦ ⟨(TransferCocycle.isCritical_iff.mp hcrit).2.2.2.1, ?_⟩,
    fun ⟨hL0, hω1⟩ ↦
      isCritical_of_lyapunov_zero_and_accel_pos hA hreal hnh hL0 (zero_lt_one.trans_le hω1)⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hA.1, hA.1⟩
  have hL0 := (TransferCocycle.isCritical_iff.mp hcrit).2.2.2.1
  obtain ⟨k, hk⟩ := avila_quantizationOfAcceleration hα hA h0_mem
  have hω_nonneg : 0 ≤ TransferCocycle.acceleration α A 0 := by
    refine ge_of_tendsto (hA.tendsto_acceleration α h0_mem) ?_
    filter_upwards [Ioo_mem_nhdsGT hA.1] with h hh
    have hge := hA.complexifiedLyapunov_zero_le α hreal ⟨by linarith [hA.1, hh.1], hh.2⟩
    rw [zero_add]
    exact div_nonneg (sub_nonneg.mpr hge) (mul_pos Real.two_pi_pos hh.1).le
  have hω_ne : TransferCocycle.acceleration α A 0 ≠ 0 := fun h0 ↦
    TransferCocycle.not_isSubcritical_and_isCritical
      ⟨(isSubcritical_iff_lyapunov_zero_and_accel_zero hα hA hreal hnh).mpr ⟨hL0, h0⟩, hcrit⟩
  rw [hk] at hω_nonneg hω_ne ⊢
  have hk_nonneg : (0 : ℤ) ≤ k := by exact_mod_cast hω_nonneg
  have hk_ne : k ≠ 0 := fun h0 ↦ hω_ne (by exact_mod_cast h0)
  have hk_one : (1 : ℤ) ≤ k := by omega
  exact_mod_cast hk_one

/-- **Resolvent Positivity of the Lyapunov Exponent** (Johnson 1986): for irrational `α` and
analytic $1$-periodic real potential `v`, any energy `E ∉ qpSchrodingerSpectrum α v` has strictly
positive real-slice Lyapunov exponent. -/
theorem qpLyapunov_pos_of_notMem_spectrum {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v)
    {E : ℝ} (hE : E ∉ qpSchrodingerSpectrum α v) :
    0 < TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 := by
  have huh := (johnson_hyperbolicity_iff_notMem_spectrum hα hv E).mp hE
  have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ)
  have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ :=
    ⟨neg_lt_zero.mpr (isAnalyticPotential_iff.mp hv).1, (isAnalyticPotential_iff.mp hv).1⟩
  exact huh.qpLyapunov_pos (hA.continuous_complexifiedSlice h0) (hA.periodic_complexifiedSlice h0)

/-- **Atom-Freeness (Continuity) of the IDS Measure** (Thouless 1972; Avron–Simon 1983): for
irrational `α` and analytic $1$-periodic real potential `v`, `idsMeasure α v {E} = 0` for every
`E : ℝ`. -/
theorem idsMeasure_singleton_eq_zero {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) :
    idsMeasure α v {E} = 0 := by
  classical
  let μ := idsMeasure α v; let S := qpSchrodingerSpectrum α v
  have : IsProbabilityMeasure μ := isProbabilityMeasure_idsMeasure hv α
  by_cases hES : E ∈ S
  · by_contra hne
    let p : ℝ := μ.real {E}
    have hp : 0 < p := ENNReal.toReal_pos hne (measure_ne_top μ {E})
    obtain ⟨R₀, hR₀⟩ :=
      (isCompact_qpSchrodingerSpectrum α v).isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max 0 R₀; let K : ℝ := 2 * R + 2
    have hspec_abs : ∀ E' ∈ S, |E'| ≤ R := fun E' hE' ↦
      (Real.norm_eq_abs E' ▸ mem_closedBall_zero_iff.mp (hR₀ hE')).trans (le_max_right 0 R₀)
    have hlogK : 0 < Real.log K := Real.log_pos (by dsimp [K]; linarith [le_max_left 0 R₀])
    let B : ℝ := Real.log K / p + 1; let δ : ℝ := Real.exp (-B)
    have hδ_pos : 0 < δ := Real.exp_pos (-B)
    let z : ℂ := (E : ℂ) + (δ : ℂ) * Complex.I
    obtain ⟨hint, hthou⟩ := thouless_lyapunov_ids_formula hα hv z
    let g : ℝ → ℝ := fun E' ↦ Real.log K - Real.log ‖z - (E' : ℂ)‖
    have hg_nonneg : ∀ E' ∈ S, 0 ≤ g E' := fun E' hE' ↦ by
      have him_le : δ ≤ ‖z - (E' : ℂ)‖ := by
        simpa [z, abs_of_pos hδ_pos] using Complex.abs_im_le_norm (z - (E' : ℂ))
      have hnorm_lt : ‖z - (E' : ℂ)‖ < K := by
        rw [show z - (E' : ℂ) = ((E - E' : ℝ) : ℂ) + (δ : ℂ) * Complex.I by
          dsimp [z]; push_cast; ring]
        calc ‖((E - E' : ℝ) : ℂ) + (δ : ℂ) * Complex.I‖
            ≤ ‖((E - E' : ℝ) : ℂ)‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |E - E'| + δ := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
          _ < K := by
              have hδ_lt1 : δ < 1 :=
                Real.exp_lt_one_iff.mpr (by dsimp [B]; linarith [div_pos hlogK hp])
              linarith [abs_sub E E', hspec_abs E hES, hspec_abs E' hE']
      exact sub_nonneg.mpr (Real.log_le_log (hδ_pos.trans_le him_le) hnorm_lt.le)
    have hS_meas : MeasurableSet S :=
      (isCompact_qpSchrodingerSpectrum α v).isClosed.measurableSet
    have hmono : ∫ E' in ({E} : Set ℝ), g E' ∂μ ≤ ∫ E' in S, g E' ∂μ :=
      setIntegral_mono_set ((integrableOn_const (hs := measure_ne_top μ S)).sub hint)
        ((ae_restrict_mem hS_meas).mono hg_nonneg)
        (Eventually.of_forall fun E' hE' ↦ by rw [mem_singleton_iff.mp hE']; exact hES)
    have hsing_eq : ∫ E' in ({E} : Set ℝ), g E' ∂μ = p * (Real.log K + B) := by
      have hgE : g E = Real.log K + B := by
        dsimp [g, z, δ]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-B)), Real.log_exp]; ring
      rw [setIntegral_congr_fun (measurableSet_singleton E)
          (fun E' hE' ↦ by rw [mem_singleton_iff.mp hE', hgE]), setIntegral_const, smul_eq_mul]
    have hS_real : μ.real S = 1 := by
      have hu := prob_add_prob_compl (μ := μ) hS_meas
      rw [idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα, add_zero] at hu
      simp [Measure.real_def, hu]
    have hS_int : ∫ E' in S, g E' ∂μ ≤ Real.log K := by
      have hL_nn : 0 ≤ TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0 := by
        rw [TransferCocycle.complexifiedLyapunov_def]
        exact TransferCocycle.qpLyapunov_nonneg α _
      rw [integral_sub (integrableOn_const (hs := measure_ne_top μ S)) hint,
        setIntegral_const, smul_eq_mul, hS_real, one_mul, ← hthou]
      linarith
    have hpB : p * (Real.log K + B) = p * Real.log K + Real.log K + p := by
      dsimp [B]; rw [mul_add, mul_add, mul_div_cancel₀ _ hp.ne']; ring
    rw [hsing_eq, hpB] at hmono
    linarith [hmono, hS_int, mul_pos hp hlogK, hp]
  · exact measure_mono_null (singleton_subset_iff.mpr hES)
      (idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα)

private lemma not_isUniformlyHyperbolic_almostMathieu_of_mem {α lam E : ℝ}
    (hα : Irrational α) (hE : E ∈ almostMathieuSpectrum lam α) :
    ¬ TransferCocycle.IsUniformlyHyperbolic α
        (TransferCocycle.complexifiedSlice
          (qpSchrodingerCocycle (E : ℂ) (almostMathieuPotentialFun lam)) 0) :=
  mt (johnson_hyperbolicity_iff_notMem_spectrum hα
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) E).mpr
    (not_not.mpr (by rwa [← almostMathieuSpectrum_def]))

/-- **Subcritical Almost Mathieu Cocycle Regime** (Bourgain–Jitomirskaya 2002; Avila 2015):
for irrational `α`, `δ₀ > 0`, and `0 < lam < 1`, every spectral energy `E ∈ almostMathieuSpectrum
lam α` yields a subcritical cocycle and `subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) =
almostMathieuSpectrum lam α`. -/
theorem almostMathieu_subcritical_of_lt_one {δ₀ α lam : ℝ}
    (hα : Irrational α) (hδ₀ : 0 < δ₀) (hlam : 0 < lam) (hlt : lam < 1) :
    (∀ {E : ℝ}, E ∈ almostMathieuSpectrum lam α →
      TransferCocycle.IsSubcritical δ₀ α (almostMathieuCocycle lam (E : ℂ))) ∧
    subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) = almostMathieuSpectrum lam α := by
  have hsub : ∀ {E : ℝ}, E ∈ almostMathieuSpectrum lam α →
      TransferCocycle.IsSubcritical δ₀ α (almostMathieuCocycle lam (E : ℂ)) := by
    intro E hE
    have hv := isAnalyticPotential_almostMathieuPotentialFun hδ₀ lam
    let η : ℝ := min (δ₀ / 2) (-Real.log lam / (2 * Real.pi))
    have hη_pos : 0 < η :=
      lt_min (half_pos hδ₀) (div_pos (neg_pos.mpr (Real.log_neg hlam hlt)) Real.two_pi_pos)
    rw [almostMathieuCocycle_def]
    refine TransferCocycle.isSubcritical_iff.mpr
      ⟨isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ), hasRealSlice_qpSchrodingerCocycle hv E,
        not_isUniformlyHyperbolic_almostMathieu_of_mem hα hE,
        η, ⟨hη_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩, fun ε hε ↦ ?_⟩
    rw [← almostMathieuCocycle_def,
      bourgainJitomirskayaAvila_almostMathieu_lyapunov hα hlam hE ε, max_eq_right]
    have hmul := mul_le_mul_of_nonneg_left
      ((abs_lt.mpr hε).le.trans (min_le_right _ _)) Real.two_pi_pos.le
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hmul; linarith
  refine ⟨fun {E} hE ↦ hsub hE, ?_⟩
  ext E
  simp only [mem_subcriticalEnergySet_iff, almostMathieuSpectrum_def, ← almostMathieuCocycle_def]
  exact ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, hsub (by rwa [almostMathieuSpectrum_def])⟩⟩

/-- **Critical Almost Mathieu Cocycle Regime** (Bourgain–Jitomirskaya 2002; Avila 2015):
for irrational `α` and `δ₀ > 0`, every spectral energy `E ∈ almostMathieuSpectrum 1 α` yields a
critical cocycle and `subcriticalEnergySet δ₀ α (almostMathieuPotentialFun 1) = ∅`. -/
theorem almostMathieu_critical_of_eq_one {δ₀ α : ℝ} (hα : Irrational α) (hδ₀ : 0 < δ₀) :
    (∀ {E : ℝ}, E ∈ almostMathieuSpectrum 1 α →
      TransferCocycle.IsCritical δ₀ α (almostMathieuCocycle 1 (E : ℂ))) ∧
    subcriticalEnergySet δ₀ α (almostMathieuPotentialFun 1) = ∅ := by
  have hcrit : ∀ {E : ℝ}, E ∈ almostMathieuSpectrum 1 α →
      TransferCocycle.IsCritical δ₀ α (almostMathieuCocycle 1 (E : ℂ)) := by
    intro E hE
    have hv := isAnalyticPotential_almostMathieuPotentialFun hδ₀ 1
    rw [almostMathieuCocycle_def]
    refine TransferCocycle.isCritical_iff.mpr
      ⟨isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ), hasRealSlice_qpSchrodingerCocycle hv E,
        not_isUniformlyHyperbolic_almostMathieu_of_mem hα hE, ?_, fun ε _ hε ↦ ?_⟩
    · rw [← almostMathieuCocycle_def]
      simpa using bourgainJitomirskayaAvila_almostMathieu_lyapunov hα zero_lt_one hE 0
    · rw [← almostMathieuCocycle_def,
        bourgainJitomirskayaAvila_almostMathieu_lyapunov hα zero_lt_one hE ε,
        Real.log_one, zero_add]
      exact lt_of_lt_of_le (mul_pos Real.two_pi_pos (abs_pos.mpr hε)) (le_max_left _ _)
  refine ⟨fun {E} hE ↦ hcrit hE, ?_⟩
  ext E; simp only [mem_subcriticalEnergySet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hE hs
  have hE' : E ∈ almostMathieuSpectrum 1 α := by rwa [almostMathieuSpectrum_def]
  rw [← almostMathieuCocycle_def] at hs
  exact TransferCocycle.not_isSubcritical_and_isCritical ⟨hs, hcrit hE'⟩

/-- **Critical Almost Mathieu Zero-Measure Spectrum and Empty AC Spectrum** (Last 1994;
Avila–Jitomirskaya 2009; Ishii–Pastur–Kotani): for irrational `α`, `almostMathieuSpectrum 1 α` has
zero Lebesgue measure and `acSpectrum` vanishes at every phase `x : ℝ`. -/
@[megatheorem_corollary]
theorem almostMathieu_critical_zeroMeasure_and_empty_acSpectrum {α : ℝ} (hα : Irrational α) :
    volume (almostMathieuSpectrum 1 α) = 0 ∧
    ∀ x : ℝ,
      acSpectrum (almostMathieuOperator 1 α x) (isSelfAdjoint_almostMathieuOperator 1 α x) = ∅ := by
  have hvol1 : volume (almostMathieuSpectrum 1 α) = 0 := by
    simpa using (avilaJitomirskaya_tenMartini_and_measure hα zero_lt_one).2
  refine ⟨hvol1, fun x ↦ ?_⟩
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one 1
  refine acSpectrum_eq_empty_of_volume_spectrum_eq_zero
    (isSelfAdjoint_almostMathieuOperator 1 α x) ?_
  have hspec : spectrum ℝ (almostMathieuOperator 1 α x) = almostMathieuSpectrum 1 α := by
    rw [almostMathieuOperator_def, almostMathieuSpectrum_def]
    exact spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x
  refine (congrArg volume (Eq.trans ?_ hspec)).trans hvol1
  ext E; simp only [spectrum.mem_iff, not_iff_not]; rfl

/-- **Supercritical Almost Mathieu Cocycle Regime** (Bourgain–Jitomirskaya 2002; Avila 2015):
for irrational `α`, `δ₀ > 0`, and `1 < lam`, every spectral energy `E ∈ almostMathieuSpectrum lam α`
yields a supercritical cocycle and `subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) = ∅`.
-/
theorem almostMathieu_supercritical_of_one_lt {δ₀ α lam : ℝ}
    (hα : Irrational α) (hδ₀ : 0 < δ₀) (hlam : 1 < lam) :
    (∀ {E : ℝ}, E ∈ almostMathieuSpectrum lam α →
      TransferCocycle.IsSupercritical δ₀ α (almostMathieuCocycle lam (E : ℂ))) ∧
    subcriticalEnergySet δ₀ α (almostMathieuPotentialFun lam) = ∅ := by
  have hsup : ∀ {E : ℝ}, E ∈ almostMathieuSpectrum lam α →
      TransferCocycle.IsSupercritical δ₀ α (almostMathieuCocycle lam (E : ℂ)) := by
    intro E hE
    have hv := isAnalyticPotential_almostMathieuPotentialFun hδ₀ lam
    rw [almostMathieuCocycle_def]
    refine TransferCocycle.isSupercritical_iff.mpr
      ⟨isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ), hasRealSlice_qpSchrodingerCocycle hv E,
        not_isUniformlyHyperbolic_almostMathieu_of_mem hα hE, ?_⟩
    rw [← almostMathieuCocycle_def,
      bourgainJitomirskayaAvila_almostMathieu_lyapunov hα (zero_lt_one.trans hlam) hE 0,
      abs_zero, mul_zero, add_zero]
    exact lt_of_lt_of_le (Real.log_pos hlam) (le_max_left _ _)
  refine ⟨fun {E} hE ↦ hsup hE, ?_⟩
  ext E; simp only [mem_subcriticalEnergySet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hE hs
  have hE' : E ∈ almostMathieuSpectrum lam α := by rwa [almostMathieuSpectrum_def]
  rw [← almostMathieuCocycle_def] at hs
  exact TransferCocycle.not_isSubcritical_and_isSupercritical ⟨hs, hsup hE'⟩

/-- **Empty AC Spectrum in the Supercritical Almost Mathieu Regime** (Ishii–Pastur–Kotani;
Bourgain–Jitomirskaya 2002): for irrational `α`, `1 < lam`, and every phase `x : ℝ`, both
`acSpectrum` and `absolutelyContinuousSubspace` vanish. -/
theorem almostMathieu_supercritical_acSpectrum_eq_empty {α lam : ℝ}
    (hα : Irrational α) (hlam : 1 < lam) (x : ℝ) :
    acSpectrum (almostMathieuOperator lam α x) (isSelfAdjoint_almostMathieuOperator lam α x) = ∅ ∧
    (PaperLib.JacobiOperator.schrodingerSpectralPVM
      (qpPotential α (almostMathieuPotentialFun lam) x)).absolutelyContinuousSubspace = ⊥ := by
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  have hempty_ac :
      acSpectrum (almostMathieuOperator lam α x) (isSelfAdjoint_almostMathieuOperator lam α x) =
        ∅ := by
    simp only [almostMathieuOperator_def]
    rw [ishiiPasturKotani_acSpectrum hα hv x]
    have hempty : {E : ℝ | TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle (E : ℂ) (almostMathieuPotentialFun lam)) 0 = 0} = ∅ := by
      ext E; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      by_cases hE : E ∈ almostMathieuSpectrum lam α
      · have hlyap := bourgainJitomirskayaAvila_almostMathieu_lyapunov hα
          (zero_lt_one.trans hlam) hE 0
        rw [almostMathieuCocycle_def, abs_zero, mul_zero, add_zero,
          max_eq_left (Real.log_pos hlam).le] at hlyap
        rw [hlyap]; exact (Real.log_pos hlam).ne'
      · rw [almostMathieuSpectrum_def] at hE
        exact (qpLyapunov_pos_of_notMem_spectrum hα hv hE).ne'
    rw [hempty, Measure.restrict_empty, Measure.support_zero]
  refine ⟨hempty_ac, ?_⟩
  have hempty := hempty_ac
  simp only [almostMathieuOperator_def, acSpectrum_def] at hempty
  let P :=
    PaperLib.JacobiOperator.schrodingerSpectralPVM (qpPotential α (almostMathieuPotentialFun lam) x)
  have hPeq := schrodingerSpectralPVM_qpPotential_eq α (almostMathieuPotentialFun lam) x
  have hunion : ∀ ψ : ℓ²ℤ, (P.diag (P.acProjection ψ)).support = ∅ :=
    iUnion_eq_empty.mp (subset_empty_iff.mp (subset_closure.trans
      (by simpa [P, hPeq] using hempty.subset)))
  rw [eq_bot_iff]; intro ψ hψ
  have hdiag0 : P.diag ψ = 0 := by
    rw [← (P.acProjection_eq_self_iff ψ).mpr hψ]
    exact Measure.support_eq_empty_iff.mp (hunion ψ)
  have hproj0 : P.proj univ MeasurableSet.univ ψ = 0 :=
    (P.diag_apply_eq_zero_iff MeasurableSet.univ ψ).mp (by simp [hdiag0])
  simpa [P.proj_univ] using hproj0

/-- **Almost-Everywhere Anderson Localization for Supercritical Diophantine Almost Mathieu**
(Jitomirskaya 1999): for irrational Diophantine `α` and `1 < lam`, `almostMathieuOperator lam α x`
exhibits Anderson localization for Lebesgue-almost every phase `x : ℝ`. -/
theorem almostMathieu_supercritical_ae_andersonLocalization {α lam : ℝ}
    (hα : Irrational α) (hlam : 1 < lam) (hdio : IsDiophantineFrequency α) :
    ∀ᵐ x : ℝ ∂volume, HasAndersonLocalization (almostMathieuOperator lam α x) :=
  (ae_isNonResonantPhase α).mono fun _ hnr ↦
    jitomirskaya_almostMathieu_andersonLocalization hα hlam hdio hnr

/-- **Logarithmic Energy of the Almost Mathieu IDS Measure and Capacity Lower Bound** (Thouless
1972; Bourgain–Jitomirskaya 2002; Avila 2015): for irrational `α` and `lam > 0`,
`almostMathieuIDSMeasure lam α` has finite logarithmic energy `max (Real.log lam) 0`, and
`max lam 1 ≤ logarithmicCapacity (almostMathieuSpectrum lam α)`. -/
theorem almostMathieuIDSMeasure_logarithmicEnergy_and_capacity {α lam : ℝ}
    (hα : Irrational α) (hlam : 0 < lam) :
    HasFiniteLogEnergy (almostMathieuIDSMeasure lam α) ∧
    logarithmicEnergy (almostMathieuIDSMeasure lam α) = max (Real.log lam) 0 ∧
    (∫ p in almostMathieuSpectrum lam α ×ˢ almostMathieuSpectrum lam α,
      Real.log |p.1 - p.2|
        ∂((almostMathieuIDSMeasure lam α).prod (almostMathieuIDSMeasure lam α)) =
      max (Real.log lam) 0) ∧
    max lam 1 ≤ logarithmicCapacity (almostMathieuSpectrum lam α) := by
  classical
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  let μ := almostMathieuIDSMeasure lam α; let S := almostMathieuSpectrum lam α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_almostMathieuIDSMeasure lam α
  have hcompl : μ Sᶜ = 0 := almostMathieuIDSMeasure_compl_eq_zero hα lam
  have hintE_fn : ∀ {E : ℝ}, E ∈ S →
      Integrable (fun E' : ℝ ↦ Real.log |E - E'|) μ ∧
      ∫ E' : ℝ, Real.log |E - E'| ∂μ = max (Real.log lam) 0 := by
    intro E hE
    have hrest : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
    obtain ⟨hint, hthou⟩ := thouless_lyapunov_ids_formula hα hv (E : ℂ)
    rw [← almostMathieuSpectrum_def, ← almostMathieuIDSMeasure_def] at hint hthou
    rw [← almostMathieuCocycle_def] at hthou
    have hnorm_eq : (fun E' : ℝ ↦ Real.log ‖(E : ℂ) - (E' : ℂ)‖) =
        fun E' : ℝ ↦ Real.log |E - E'| :=
      funext fun E' ↦ by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change Integrable (fun E' : ℝ ↦ Real.log ‖(E : ℂ) - (E' : ℂ)‖) (μ.restrict S) at hint
    rw [hrest, hnorm_eq] at hint hthou
    exact ⟨hint, hthou.symm.trans (by
      simpa using bourgainJitomirskayaAvila_almostMathieu_lyapunov hα hlam hE 0)⟩
  have hfin : HasFiniteLogEnergy μ := by
    refine hasFiniteLogEnergy_iff.mpr ⟨?_, ?_⟩
    · rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have h0 : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
        rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
        dsimp [μ]; rw [almostMathieuIDSMeasure_def]
        exact idsMeasure_singleton_eq_zero hα hv x
      rw [lintegral_congr h0, lintegral_zero]
    · obtain ⟨R₀, hR₀⟩ := (isCompact_qpSchrodingerSpectrum α
          (almostMathieuPotentialFun lam)).isBounded.subset_closedBall (0 : ℝ)
      let R : ℝ := max 0 R₀; let K : ℝ := 2 * R + 2
      have hspec_abs : ∀ E' ∈ S, |E'| ≤ R := fun E' hE' ↦ by
        rw [show S = qpSchrodingerSpectrum α (almostMathieuPotentialFun lam) from
          almostMathieuSpectrum_def lam α] at hE'
        exact (Real.norm_eq_abs E' ▸ mem_closedBall_zero_iff.mp (hR₀ hE')).trans
          (le_max_right 0 R₀)
      have hK1 : 1 < K := by dsimp [K]; linarith [le_max_left 0 R₀]
      let F : ℝ × ℝ → ℝ := fun p ↦ Real.log K - Real.log |p.1 - p.2|
      have hF_meas : Measurable F := measurable_const.sub
        (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).log
      have hF_int : Integrable F (μ.prod μ) := by
        refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm,
          lintegral_prod _ hF_meas.norm.ennreal_ofReal.aemeasurable]
        have haeS : ∀ᵐ E : ℝ ∂μ, E ∈ S := ae_iff.mpr hcompl
        have hslice : ∀ E ∈ S, ∫⁻ E' : ℝ, ENNReal.ofReal ‖F (E, E')‖ ∂μ =
            ENNReal.ofReal (Real.log K - max (Real.log lam) 0) := fun E hE ↦ by
          obtain ⟨hintE, hvalE⟩ := hintE_fn hE
          have hae_nn : ∀ᵐ E' : ℝ ∂μ, 0 ≤ F (E, E') :=
            haeS.mono fun E' hE' ↦ sub_nonneg.mpr <| by
              rcases eq_or_ne |E - E'| 0 with h0 | hne
              · rw [h0, Real.log_zero]; exact (Real.log_pos hK1).le
              · exact Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) hne.symm)
                  (by linarith [abs_sub E E', hspec_abs E hE, hspec_abs E' hE'])
          have hnorm_ae : (fun E' : ℝ ↦ ENNReal.ofReal ‖F (E, E')‖) =ᵐ[μ]
              fun E' : ℝ ↦ ENNReal.ofReal (F (E, E')) :=
            hae_nn.mono fun E' hnn ↦ by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hF_intE : Integrable (fun E' : ℝ ↦ F (E, E')) μ :=
            (integrable_const (Real.log K)).sub hintE
          rw [lintegral_congr_ae hnorm_ae,
            ← ofReal_integral_eq_lintegral_ofReal hF_intE hae_nn]
          dsimp only [F]
          rw [integral_sub (integrable_const (Real.log K)) hintE, integral_const, probReal_univ,
            one_smul, hvalE]
        rw [lintegral_congr_ae (haeS.mono hslice)]; simp
      rw [show (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) =
          fun p : ℝ × ℝ ↦ Real.log K - F p from funext fun p ↦ by dsimp [F]; ring]
      exact (integrable_const (Real.log K)).sub hF_int
  have henergy : logarithmicEnergy μ = max (Real.log lam) 0 := by
    have hfin' := hasFiniteLogEnergy_iff.mp hfin
    rw [logarithmicEnergy_def, integral_prod _ hfin'.2]
    have hcongr : (fun E : ℝ ↦ ∫ E' : ℝ, Real.log |E - E'| ∂μ) =ᵐ[μ]
        fun _ : ℝ ↦ max (Real.log lam) 0 :=
      (ae_iff.mpr hcompl).mono fun _ hE ↦ (hintE_fn hE).2
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  have hdbl : ∫ p in S ×ˢ S, Real.log |p.1 - p.2| ∂(μ.prod μ) = max (Real.log lam) 0 := by
    have h1 : ∀ᵐ E : ℝ ∂μ, E ∈ S := ae_iff.mpr hcompl
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ S ×ˢ S :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1).and
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1)
    rw [Measure.restrict_eq_self_of_ae_mem hae, ← logarithmicEnergy_def]
    exact henergy
  have hcap : max lam 1 ≤ logarithmicCapacity S := by
    have hmem : μ ∈ {μ₀ : Measure ℝ | IsProbabilityMeasure μ₀ ∧ μ₀ Sᶜ = 0} := ⟨this, hcompl⟩
    have hbdd := bddAbove_exp_logarithmicEnergy_of_isCompact (K := S)
      (by rw [show S = qpSchrodingerSpectrum α (almostMathieuPotentialFun lam) from
        almostMathieuSpectrum_def lam α]
          exact isCompact_qpSchrodingerSpectrum α (almostMathieuPotentialFun lam))
    have hexp : (if HasFiniteLogEnergy μ then Real.exp (logarithmicEnergy μ) else 0) =
        max lam 1 := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfin h, henergy]
      rcases le_or_gt 1 lam with hge1 | hlt1
      · rw [max_eq_left (Real.log_nonneg hge1), Real.exp_log hlam, max_eq_left hge1]
      · rw [max_eq_right (Real.log_neg hlam hlt1).le, Real.exp_zero, max_eq_right hlt1.le]
    rw [logarithmicCapacity_def, ← hexp]
    exact le_csSup hbdd ⟨μ, hmem, rfl⟩
  exact ⟨hfin, henergy, hdbl, hcap⟩

/-- **Quadratic-Irrational ($\alpha = \sqrt{2}$) Ishii–Pastur–Kotani and Anderson Localization
Witnesses** (Ishii–Pastur–Kotani; Jitomirskaya 1999): at $\alpha = \sqrt{2}$, the AC spectrum
equals `(volume.restrict {E | L(E) = 0}).support` for all `lam, x : ℝ`, and
`almostMathieuOperator 2 (Real.sqrt 2) (1 / 4)` satisfies Anderson localization. -/
theorem almostMathieu_sqrt_two_acSpectrum_and_localization :
    (∀ lam x : ℝ,
      acSpectrum (almostMathieuOperator lam (Real.sqrt 2) x)
        (isSelfAdjoint_almostMathieuOperator lam (Real.sqrt 2) x) =
        (volume.restrict {E : ℝ | TransferCocycle.complexifiedLyapunov (Real.sqrt 2)
          (almostMathieuCocycle lam (E : ℂ)) 0 = 0}).support) ∧
    HasAndersonLocalization (almostMathieuOperator 2 (Real.sqrt 2) (1 / 4)) := by
  refine ⟨fun lam x ↦ ?_, ?_⟩
  · simp only [almostMathieuOperator_def, almostMathieuCocycle_def]
    exact ishiiPasturKotani_acSpectrum irrational_sqrt_two
      (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) x
  · exact jitomirskaya_almostMathieu_andersonLocalization irrational_sqrt_two one_lt_two
      isDiophantineFrequency_sqrt_two isNonResonantPhase_sqrt_two_quarter

end AvilaGlobalAndAlmostMathieuCorollaries

end PaperLib.Dynamics
