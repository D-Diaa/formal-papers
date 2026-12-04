module

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Analysis.Matrix.SpectralFunction
import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quantum Skew Relative Entropy, Audenaert's Trace-Distance Bound, and Binary CQ Entropy

For finite-dimensional complex matrix algebras `Matrix n n ℂ`, this module develops the
minimum-error binary state discrimination probability `Matrix.helstromError`, Audenaert's
normalized quantum $\alpha$-skew relative entropy `Matrix.skewRelativeEntropy`, the quantum
Jensen–Shannon divergence `Matrix.quantumJensenShannonDiv`, and the binary classical-quantum
conditional von Neumann entropy lower bound in terms of Helstrom guessing probability, stated on
the canonical quantum trace distance `Matrix.traceDist` from
`PaperLib.InformationTheory.QuantumEntropy.Fidelity`.

The central analytical inequality is **Audenaert's trace-distance upper bound**
(`Matrix.IsDensityMatrix.skewRelativeEntropy_le_traceDist`): for density matrices $\rho, \sigma$
and skew parameter $\alpha \in (0, 1)$,
$$
  \frac{1}{-\log \alpha}\, D(\rho \Vert \alpha \rho + (1 - \alpha)\sigma)
    \le T(\rho, \sigma) = \frac{1}{2}\,\lVert \rho - \sigma \rVert_1.
$$
Its proof differentiates $u \mapsto \mathrm{Re}\,\mathrm{Tr}(\rho \log(u \rho + (1 - u)\sigma))$ on
$[\alpha, 1]$ via the Daleckii–Krein Fréchet derivative formula, represents the logarithmic divided
difference $\mathrm{dslope}\log(a, b)$ for $a, b > 0$ by the compact unit-interval integral
$\int_0^1 ((1 - s)a + s)^{-1} ((1 - s)b + s)^{-1}\,ds$, bounds the positive Jordan–Hahn component by
$T(\rho, \sigma)/u$ via Loewner domination $u \rho \le u \rho + (1 - u)\sigma$, and extends from
strictly positive states to general density matrices via isometric support compression
(`Matrix.supportIsometry`) and depolarizing regularization.

## Main declarations

- **Helstrom error**:
  `Matrix.helstromError`, `Matrix.helstromError_def`, `Matrix.helstromError_one_sub`,
  `Matrix.helstromError_half`, `Matrix.helstromError_le_half`,
  `Matrix.IsDensityMatrix.helstromError_nonneg`.
- **Quantum skew relative entropy and Audenaert's bound**:
  `Matrix.skewRelativeEntropy`, `Matrix.skewRelativeEntropy_def`, `Matrix.skewRelativeEntropy_self`,
  `Matrix.IsDensityMatrix.skewRelativeEntropy_nonneg`,
  `Matrix.IsDensityMatrix.skewRelativeEntropy_le_traceDist`.
- **Quantum Jensen–Shannon divergence**:
  `Matrix.quantumJensenShannonDiv`, `Matrix.quantumJensenShannonDiv_def`,
  `Matrix.quantumJensenShannonDiv_self`, `Matrix.quantumJensenShannonDiv_comm`,
  `Matrix.IsDensityMatrix.quantumJensenShannonDiv_eq_half_add_skewRelativeEntropy`,
  `Matrix.IsDensityMatrix.quantumJensenShannonDiv_nonneg`,
  `Matrix.IsDensityMatrix.quantumJensenShannonDiv_le_traceDist_mul_log_two`.
- **Binary classical-quantum conditional entropy and qubit strictness witness**:
  `Matrix.cqCondEntropy_ge_neg_log_one_sub_helstromError`,
  `Matrix.exists_skewRelativeEntropy_strict_witness`.

## Source correspondence

- `\label{thm:qe-cq-cond-entropy}`: `Matrix.cqCondEntropy_ge_neg_log_one_sub_helstromError`
  (M. Tomamichel, *Quantum Information Processing with Finite Resources*, Springer, 2015).
- `\label{prop:qe-skew-witness}`: `Matrix.exists_skewRelativeEntropy_strict_witness`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace Matrix

/-! ### Section 1: Trace-Norm Bridge, Jordan–Hahn Trace Identities, and Helstrom Error -/

section TraceDistAndHelstrom

private lemma traceNorm_eq_schattenNorm_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : A.traceNorm = schattenNorm 1 A := by
  rw [traceNorm_eq_sum_singularValues, schattenNorm_one]

private lemma traceDist_eq_half_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : traceDist ρ σ = (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  rw [traceDist_def, traceNorm_eq_schattenNorm_one]
  ring

private lemma isHermitian_sub_real_smul {n : Type*} {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (a b : ℝ) :
    (a • ρ - b • σ).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, star_trivial,
    star_trivial, hρ.eq, hσ.eq]

private lemma isHermitian_add_real_smul {n : Type*} {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (a b : ℝ) :
    (a • ρ + b • σ).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
    star_trivial, hρ.eq, hσ.eq]

private lemma traceNorm_real_smul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix n n ℂ) : (c • A).traceNorm = c * A.traceNorm := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), traceNorm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]

/-- Jordan–Hahn trace-norm sum identity: for a Hermitian matrix `A`, the real traces of `A_+` and
`(-A)_+` sum to `A.traceNorm`. -/
private lemma re_trace_posSemidefPart_add_neg_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    RCLike.re hA.posSemidefPart.trace + RCLike.re hA.neg.posSemidefPart.trace = A.traceNorm := by
  have hneg_cfc : hA.neg.posSemidefPart = cfc (fun t : ℝ ↦ max (-t) 0) A := by
    have hsmul : (-1 : ℝ) • A = -A := by simp
    rw [hA.neg.posSemidefPart_eq_cfc, ← hsmul,
      ← cfc_comp_smul (-1 : ℝ) (fun t : ℝ ↦ max t 0) A
        (continuous_id.max continuous_const).continuousOn hA.isSelfAdjoint]
    exact cfc_congr fun t _ ↦ by simp
  rw [hA.posSemidefPart_eq_cfc, hneg_cfc, hA.trace_cfc, hA.trace_cfc,
    hA.traceNorm_eq_sum_abs_eigenvalues, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.ofReal_re]
  rcases le_total 0 (hA.eigenvalues i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi, add_zero]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi, zero_add]

private lemma two_mul_re_trace_posSemidefPart {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    2 * RCLike.re hA.posSemidefPart.trace = A.traceNorm + RCLike.re A.trace := by
  have hsum := re_trace_posSemidefPart_add_neg_eq_traceNorm hA
  have hdiff : RCLike.re hA.posSemidefPart.trace - RCLike.re hA.neg.posSemidefPart.trace =
      RCLike.re A.trace := by
    simpa only [trace_sub, map_sub] using
      congrArg (fun M ↦ RCLike.re M.trace) hA.posSemidefPart_sub_neg
  linarith

private lemma two_mul_re_trace_neg_posSemidefPart {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    2 * RCLike.re hA.neg.posSemidefPart.trace = A.traceNorm - RCLike.re A.trace := by
  have hsum := re_trace_posSemidefPart_add_neg_eq_traceNorm hA
  have hdiff : RCLike.re hA.posSemidefPart.trace - RCLike.re hA.neg.posSemidefPart.trace =
      RCLike.re A.trace := by
    simpa only [trace_sub, map_sub] using
      congrArg (fun M ↦ RCLike.re M.trace) hA.posSemidefPart_sub_neg
  linarith

private lemma re_trace_posSemidefPart_sub_eq_traceDist {n : Type*} [Fintype n]
    [DecidableEq n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    RCLike.re (hρ.isHermitian.sub hσ.isHermitian).posSemidefPart.trace = traceDist ρ σ := by
  have h2 := two_mul_re_trace_posSemidefPart (hρ.isHermitian.sub hσ.isHermitian)
  rw [trace_sub, map_sub, hρ.re_trace, hσ.re_trace, sub_self, add_zero] at h2
  rw [traceDist_eq_half_traceNorm]
  linarith

/-- The **Helstrom minimum-error probability**
$p_{\mathrm{err}}(p; \rho, \sigma) =
  \tfrac{1}{2} - \tfrac{1}{2}\,\lVert (1 - p)\rho - p \sigma \rVert_1$
for binary quantum state discrimination with prior weights `1 - p` and `p`. -/
def helstromError {n : Type*} [Fintype n] (p : ℝ) (ρ σ : Matrix n n ℂ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * ((1 - p) • ρ - p • σ).traceNorm

/-- Definitional expansion of `Matrix.helstromError`. -/
theorem helstromError_def {n : Type*} [Fintype n] (p : ℝ) (ρ σ : Matrix n n ℂ) :
    helstromError p ρ σ = (1 / 2 : ℝ) - (1 / 2 : ℝ) * ((1 - p) • ρ - p • σ).traceNorm := by rfl

/-- Prior-swap symmetry of `Matrix.helstromError`. -/
theorem helstromError_one_sub {n : Type*} [Fintype n] (p : ℝ) (ρ σ : Matrix n n ℂ) :
    helstromError (1 - p) σ ρ = helstromError p ρ σ := by
  rw [helstromError_def, helstromError_def,
    show (1 - (1 - p)) • σ - (1 - p) • ρ = -((1 - p) • ρ - p • σ) by module, traceNorm_neg]

/-- At uniform prior `p = 1 / 2`,
`helstromError (1 / 2) ρ σ = (1 / 2) * (1 - traceDist ρ σ)`. -/
theorem helstromError_half {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    helstromError (1 / 2) ρ σ = (1 / 2 : ℝ) * (1 - traceDist ρ σ) := by
  have hsub : ((1 - (1 / 2 : ℝ)) • ρ - (1 / 2 : ℝ) • σ) = (1 / 2 : ℝ) • (ρ - σ) := by module
  rw [helstromError_def, traceDist_eq_half_traceNorm, hsub, traceNorm_real_smul (by positivity)]
  ring

/-- The Helstrom error never exceeds `1 / 2`. -/
theorem helstromError_le_half {n : Type*} [Fintype n] (p : ℝ) (ρ σ : Matrix n n ℂ) :
    helstromError p ρ σ ≤ 1 / 2 := by
  rw [helstromError_def]
  linarith [traceNorm_nonneg ((1 - p) • ρ - p • σ)]

/-- For density matrices `ρ, σ` and `p ∈ [0, 1]`, the Helstrom error is nonnegative. -/
theorem IsDensityMatrix.helstromError_nonneg {n : Type*} [Fintype n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ helstromError p ρ σ := by
  have hle : ((1 - p) • ρ - p • σ).traceNorm ≤ 1 := by
    calc ((1 - p) • ρ - p • σ).traceNorm
        = ((1 - p) • ρ + -(p • σ)).traceNorm := by rw [sub_eq_add_neg]
      _ ≤ ((1 - p) • ρ).traceNorm + (-(p • σ)).traceNorm := traceNorm_add_le _ _
      _ = 1 := by
        rw [traceNorm_neg, traceNorm_real_smul (sub_nonneg.mpr hp₁), traceNorm_real_smul hp₀,
          hρ.posSemidef.traceNorm_eq_re_trace, hσ.posSemidef.traceNorm_eq_re_trace,
          hρ.re_trace, hσ.re_trace]
        ring
  rw [helstromError_def]
  linarith

end TraceDistAndHelstrom

/-! ### Section 2: Quantum Skew Relative Entropy and Nonnegativity -/

section SkewRelativeEntropyBasic

/-- **Audenaert's normalized quantum $\alpha$-skew relative entropy**
$$
  S_\alpha(\rho \Vert \sigma) = \frac{1}{-\log \alpha}\,
    \mathrm{Re}\,\mathrm{Tr}\!\bigl(\rho\,(\log \rho - \log(\alpha \rho + (1 - \alpha)\sigma))\bigr)
$$
for parameter `α : ℝ` and matrices `ρ, σ : Matrix n n ℂ`. -/
def skewRelativeEntropy {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ)
    (ρ σ : Matrix n n ℂ) : ℝ :=
  (-Real.log α)⁻¹ *
    RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log (α • ρ + (1 - α) • σ))).trace

/-- Definitional expansion of `Matrix.skewRelativeEntropy`. -/
theorem skewRelativeEntropy_def {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ)
    (ρ σ : Matrix n n ℂ) :
    skewRelativeEntropy α ρ σ =
      (-Real.log α)⁻¹ *
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log (α • ρ + (1 - α) • σ))).trace := by rfl

/-- The skew relative entropy vanishes when both matrix arguments coincide. -/
@[simp, grind =]
theorem skewRelativeEntropy_self {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ)
    (ρ : Matrix n n ℂ) : skewRelativeEntropy α ρ ρ = 0 := by
  have hmix : α • ρ + (1 - α) • ρ = ρ := by module
  simp [skewRelativeEntropy_def, hmix]

/-- **Nonnegativity of quantum skew relative entropy**: for density matrices `ρ, σ` and
`α ∈ (0, 1)`, `0 ≤ skewRelativeEntropy α ρ σ`. -/
theorem IsDensityMatrix.skewRelativeEntropy_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : 0 ≤ skewRelativeEntropy α ρ σ := by
  set M : Matrix n n ℂ := α • ρ + (1 - α) • σ
  have hM : M.IsDensityMatrix :=
    convex_setOf_isDensityMatrix hρ hσ hα₀.le (sub_nonneg.mpr hα₁.le) (by ring)
  have hker : LinearMap.ker M.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := fun v hv ↦ by
    have hsub : (M - α • ρ).PosSemidef := by
      simpa [M] using hσ.posSemidef.smul (sub_nonneg.mpr hα₁.le)
    have h0 := PosSemidef.mulVec_eq_zero_of_posSemidef_sub (hρ.posSemidef.smul hα₀.le) hsub hv
    rw [smul_mulVec, smul_eq_zero] at h0
    exact h0.resolve_left hα₀.ne'
  have hrel := hρ.posSemidef.relativeEntropy_nonneg hM.posSemidef (hρ.trace.trans hM.trace.symm)
  rw [relativeEntropy_of_ker_le hker, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hrel
  have hlog_neg : Real.log α < 0 := Real.log_neg hα₀ hα₁
  exact mul_nonneg (inv_nonneg.mpr (neg_nonneg.mpr hlog_neg.le)) hrel

end SkewRelativeEntropyBasic

/-! ### Section 3: Audenaert's Trace-Distance Upper Bound -/

section AudenaertBound

private lemma seg_pos_of_pos {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - s) * a + s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · norm_num
  · have h1s : 0 < 1 - s := sub_pos.mpr hs1
    linarith [mul_pos h1s ha, hs.1]

/-- Compact `[0, 1]` integral representation of the logarithmic divided difference:
for `a, b > 0`, `dslope Real.log a b = ∫ s in 0..1, (((1 - s) * a + s) * ((1 - s) * b + s))⁻¹`. -/
private lemma dslope_log_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dslope Real.log a b =
      ∫ s in (0 : ℝ)..1, (((1 - s) * a + s) * ((1 - s) * b + s))⁻¹ := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ (((1 - s) * a + s) * ((1 - s) * b + s))⁻¹) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
      (mul_pos (seg_pos_of_pos ha hs) (seg_pos_of_pos hb hs)).ne'
  rcases eq_or_ne a b with rfl | hne
  · rw [dslope_same, Real.deriv_log]
    rcases eq_or_ne a 1 with rfl | ha1
    · simp
    · let F : ℝ → ℝ := fun s ↦ -(1 - a)⁻¹ * ((1 - s) * a + s)⁻¹
      have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((((1 - s) * a + s) * ((1 - s) * a + s))⁻¹) s := fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hpos : (1 - s) * a + s ≠ 0 := (seg_pos_of_pos ha hs).ne'
        have hd_lin : HasDerivAt (fun x : ℝ ↦ (1 - x) * a + x) (1 - a) s := by
          convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul_const a).add
            (hasDerivAt_id' s) using 1
          ring
        convert (hd_lin.inv hpos).const_mul (-(1 - a)⁻¹) using 1
        field_simp [h1a, hpos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp only [F]
      field_simp [h1a, ha.ne']
      ring
  · let F : ℝ → ℝ := fun s ↦
      (a - b)⁻¹ * (Real.log ((1 - s) * b + s) - Real.log ((1 - s) * a + s))
    have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((((1 - s) * a + s) * ((1 - s) * b + s))⁻¹) s := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hua : (1 - s) * a + s ≠ 0 := (seg_pos_of_pos ha hs).ne'
      have hub : (1 - s) * b + s ≠ 0 := (seg_pos_of_pos hb hs).ne'
      have hda : HasDerivAt (fun x : ℝ ↦ (1 - x) * a + x) (1 - a) s := by
        convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul_const a).add
          (hasDerivAt_id' s) using 1
        ring
      have hdb : HasDerivAt (fun x : ℝ ↦ (1 - x) * b + x) (1 - b) s := by
        convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul_const b).add
          (hasDerivAt_id' s) using 1
        ring
      convert ((hdb.log hub).sub (hda.log hua)).const_mul (a - b)⁻¹ using 1
      field_simp [hab, hua, hub]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      dslope_of_ne Real.log hne.symm, slope_def_field]
    dsimp only [F]
    have hF1 : (1 - (1 : ℝ)) * b + 1 = 1 := by ring
    have hF1' : (1 - (1 : ℝ)) * a + 1 = 1 := by ring
    have hF0 : (1 - (0 : ℝ)) * b + 0 = b := by ring
    have hF0' : (1 - (0 : ℝ)) * a + 0 = a := by ring
    rw [hF1, hF1', hF0, hF0', sub_self, mul_zero, zero_sub]
    field_simp [hab, hba]
    ring

private lemma posSemidef_re_trace_mul_nonneg {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ RCLike.re (X * Y).trace := by
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  have h := hX.re_frobenius_inner_nonneg hY
  rwa [frobenius_inner_eq_trace_conjTranspose_mul, hX.isHermitian.eq] at h

private lemma spectrum_subset_Ioi_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosDef) : spectrum ℝ B ⊆ Set.Ioi 0 := by
  rw [hB.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hB.eigenvalues_pos i

private lemma trace_eq_sum_diag {n R : Type*} [Fintype n] [AddCommMonoid R] (A : Matrix n n R) :
    A.trace = ∑ i, A i i := rfl

private lemma re_trace_mul_daleckiiKrein_log_eq_integral {n : Type*} [Fintype n] [DecidableEq n]
    {B M : Matrix n n ℂ} (ρ : Matrix n n ℂ) (hB : B.PosDef) (hM : M.IsHermitian) :
    let U : Matrix n n ℂ := ↑hB.1.eigenvectorUnitary
    let b : n → ℝ := hB.1.eigenvalues
    let D : ℝ → Matrix n n ℂ := fun s ↦ diagonal fun i ↦ ((((1 - s) * b i + s)⁻¹ : ℝ) : ℂ)
    RCLike.re (ρ * daleckiiKreinCLM Real.log ⟨B, hB.1.isSelfAdjoint⟩
        ⟨M, hM.isSelfAdjoint⟩).trace =
      ∫ s in (0 : ℝ)..1,
        RCLike.re ((Uᴴ * ρ * U) * (D s * (Uᴴ * M * U) * D s)).trace := by
  intro U b D
  set P : Matrix n n ℂ := Uᴴ * ρ * U
  set Q : Matrix n n ℂ := Uᴴ * M * U
  have hBh_eq : isHermitian_iff_isSelfAdjoint.mpr hB.1.isSelfAdjoint = hB.1 :=
    Subsingleton.elim _ _
  have htr : (ρ * daleckiiKreinCLM Real.log ⟨B, hB.1.isSelfAdjoint⟩
        ⟨M, hM.isSelfAdjoint⟩).trace =
      (P * ((dividedDiffMatrix Real.log B hB.1).map (algebraMap ℝ ℂ) ⊙ Q)).trace := by
    rw [daleckiiKreinCLM_apply]
    dsimp only
    rw [hBh_eq]
    set ΓM := (dividedDiffMatrix Real.log B hB.1).map (algebraMap ℝ ℂ) ⊙ Q
    calc (ρ * (U * ΓM * Uᴴ)).trace
        = (ρ * (U * ΓM) * Uᴴ).trace := by rw [← Matrix.mul_assoc ρ (U * ΓM) Uᴴ]
      _ = (Uᴴ * (ρ * (U * ΓM))).trace := trace_mul_comm _ Uᴴ
      _ = (P * ΓM).trace := by simp only [P, Matrix.mul_assoc]
  have hlhs :
      RCLike.re (P * ((dividedDiffMatrix Real.log B hB.1).map (algebraMap ℝ ℂ) ⊙ Q)).trace =
        ∑ i, ∑ j, dslope Real.log (b i) (b j) * RCLike.re (P i j * Q j i) := by
    rw [trace_eq_sum_diag]
    simp only [Matrix.mul_apply, hadamard_apply, map_apply, dividedDiffMatrix_apply,
      RCLike.algebraMap_eq_ofReal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : dslope Real.log (b j) (b i) = dslope Real.log (b i) (b j) := by
      have h := congr_fun₂ (dividedDiffMatrix_transpose Real.log B hB.1) i j
      simpa [dividedDiffMatrix_apply] using h
    rw [hsymm, ← RCLike.re_ofReal_mul]
    congr 1
    ring
  have hrhs_eq (s : ℝ) : RCLike.re (P * (D s * Q * D s)).trace =
      ∑ i, ∑ j, (((1 - s) * b i + s) * ((1 - s) * b j + s))⁻¹ * RCLike.re (P i j * Q j i) := by
    have hDQD (j i : n) : (D s * Q * D s) j i =
        ((((1 - s) * b i + s) * ((1 - s) * b j + s))⁻¹ : ℝ) * Q j i := by
      simp only [D, mul_diagonal, diagonal_mul]
      push_cast
      rw [mul_inv]
      ring
    rw [trace_eq_sum_diag]
    simp only [Matrix.mul_apply, hDQD, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← RCLike.re_ofReal_mul]
    congr 1
    exact mul_left_comm (P i j) _ (Q j i)
  have hcont_term (i j : n) : ContinuousOn
      (fun s : ℝ ↦ (((1 - s) * b i + s) * ((1 - s) * b j + s))⁻¹ * RCLike.re (P i j * Q j i))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
      (mul_pos (seg_pos_of_pos (hB.eigenvalues_pos i) hs)
        (seg_pos_of_pos (hB.eigenvalues_pos j) hs)).ne').mul continuousOn_const
  rw [htr, hlhs]
  simp_rw [hrhs_eq]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuousOn_finsetSum Finset.univ fun j _ ↦ hcont_term i j).intervalIntegrable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hcont_term i j).intervalIntegrable]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_mul_const,
    ← dslope_log_eq_integral (hB.eigenvalues_pos i) (hB.eigenvalues_pos j)]

private lemma re_trace_mul_daleckiiKrein_log_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ B M : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hB : B.PosDef) (hM : M.PosSemidef) :
    0 ≤ RCLike.re (ρ * daleckiiKreinCLM Real.log ⟨B, hB.1.isSelfAdjoint⟩
        ⟨M, hM.isHermitian.isSelfAdjoint⟩).trace := by
  rw [re_trace_mul_daleckiiKrein_log_eq_integral ρ hB hM.isHermitian]
  refine intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ ?_
  set U : Matrix n n ℂ := ↑hB.1.eigenvectorUnitary
  set D : Matrix n n ℂ := diagonal fun i ↦ ((((1 - s) * hB.1.eigenvalues i + s)⁻¹ : ℝ) : ℂ)
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases hij : j = i
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hP : (Uᴴ * ρ * U).PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hQ : (D * (Uᴴ * M * U) * D).PosSemidef := by
    simpa only [hD_herm.eq] using (hM.conjTranspose_mul_mul_same U).conjTranspose_mul_mul_same D
  exact posSemidef_re_trace_mul_nonneg hP hQ

private lemma re_trace_mul_daleckiiKrein_log_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ B M : Matrix n n ℂ} (hB : B.PosDef) (hM : M.PosSemidef)
    {u : ℝ} (hu : 0 < u) (hdom : (B - u • ρ).PosSemidef) :
    RCLike.re (ρ * daleckiiKreinCLM Real.log ⟨B, hB.1.isSelfAdjoint⟩
        ⟨M, hM.isHermitian.isSelfAdjoint⟩).trace ≤ u⁻¹ * RCLike.re M.trace := by
  set U : Matrix n n ℂ := ↑hB.1.eigenvectorUnitary
  set b : n → ℝ := hB.1.eigenvalues
  set P : Matrix n n ℂ := Uᴴ * ρ * U
  set Q : Matrix n n ℂ := Uᴴ * M * U
  set D : ℝ → Matrix n n ℂ := fun s ↦ diagonal fun i ↦ ((((1 - s) * b i + s)⁻¹ : ℝ) : ℂ)
  have hUB : Uᴴ * B * U = diagonal fun i ↦ (b i : ℂ) := by
    have hst := hB.1.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at hst
  have hR : (u⁻¹ • diagonal (fun i ↦ (b i : ℂ)) - P).PosSemidef := by
    have h1 : (u⁻¹ • (Uᴴ * (B - u • ρ) * U)).PosSemidef :=
      (hdom.conjTranspose_mul_mul_same U).smul (inv_nonneg.mpr hu.le)
    have heq : u⁻¹ • (Uᴴ * (B - u • ρ) * U) = u⁻¹ • diagonal (fun i ↦ (b i : ℂ)) - P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hUB, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
    rwa [heq] at h1
  have hQ_psd : Q.PosSemidef := hM.conjTranspose_mul_mul_same U
  have hint_lhs : IntervalIntegrable
      (fun s : ℝ ↦ RCLike.re (P * (D s * Q * D s)).trace) MeasureTheory.volume 0 1 := by
    have heq : (fun s : ℝ ↦ RCLike.re (P * (D s * Q * D s)).trace) =
        fun s ↦ ∑ i, ∑ j, (((1 - s) * b i + s) * ((1 - s) * b j + s))⁻¹ *
          RCLike.re (P i j * Q j i) := by
      ext s
      have hDQD (j i : n) : (D s * Q * D s) j i =
          ((((1 - s) * b i + s) * ((1 - s) * b j + s))⁻¹ : ℝ) * Q j i := by
        simp only [D, mul_diagonal, diagonal_mul]
        push_cast
        rw [mul_inv]
        ring
      rw [trace_eq_sum_diag]
      simp only [Matrix.mul_apply, hDQD, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← RCLike.re_ofReal_mul]
      congr 1
      exact mul_left_comm (P i j) _ (Q j i)
    rw [heq]
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
      (mul_pos (seg_pos_of_pos (hB.eigenvalues_pos i) hs)
        (seg_pos_of_pos (hB.eigenvalues_pos j) hs)).ne').mul continuousOn_const
  have hcont_rhs_term (i : n) : ContinuousOn
      (fun s : ℝ ↦ u⁻¹ * (b i * (((1 - s) * b i + s) * ((1 - s) * b i + s))⁻¹ *
        RCLike.re (Q i i))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul <| (continuousOn_const.mul <|
      ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
        (mul_pos (seg_pos_of_pos (hB.eigenvalues_pos i) hs)
          (seg_pos_of_pos (hB.eigenvalues_pos i) hs)).ne').mul continuousOn_const
  rw [re_trace_mul_daleckiiKrein_log_eq_integral ρ hB hM.isHermitian]
  refine (intervalIntegral.integral_mono_on zero_le_one hint_lhs
    (continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_rhs_term i).intervalIntegrable
    fun s _ ↦ ?_).trans_eq ?_
  · have hD_herm : (D s).IsHermitian := by
      ext i j
      by_cases hij : j = i
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hDQD : (D s * Q * D s).PosSemidef := by
      simpa only [hD_herm.eq] using hQ_psd.conjTranspose_mul_mul_same (D s)
    have hnonneg := posSemidef_re_trace_mul_nonneg hR hDQD
    rw [sub_mul, trace_sub, map_sub, smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul] at hnonneg
    have hdiag_tr : RCLike.re (diagonal (fun i ↦ (b i : ℂ)) * (D s * Q * D s)).trace =
        ∑ i, b i * (((1 - s) * b i + s) * ((1 - s) * b i + s))⁻¹ * RCLike.re (Q i i) := by
      have hentry (i : n) : (diagonal (fun k ↦ (b k : ℂ)) * (D s * Q * D s)) i i =
          ((b i * (((1 - s) * b i + s) * ((1 - s) * b i + s))⁻¹ : ℝ) : ℂ) * Q i i := by
        simp only [D, diagonal_mul, mul_diagonal]
        push_cast
        rw [mul_inv]
        ring
      rw [trace_eq_sum_diag, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (congrArg RCLike.re (hentry i)).trans (RCLike.re_ofReal_mul _ _)
    rw [hdiag_tr, Finset.mul_sum] at hnonneg
    linarith
  · rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hcont_rhs_term i).intervalIntegrable]
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
    have hQtr : RCLike.re Q.trace = RCLike.re M.trace := by
      dsimp only [Q]
      rw [trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← hQtr, trace_eq_sum_diag, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : hB.1.eigenvalues i ≠ 0 := (hB.eigenvalues_pos i).ne'
    have hfun : (fun s : ℝ ↦ u⁻¹ * (b i * (((1 - s) * b i + s) * ((1 - s) * b i + s))⁻¹ *
          RCLike.re (Q i i))) =
        fun s : ℝ ↦ (u⁻¹ * b i * RCLike.re (Q i i)) *
          (((1 - s) * b i + s) * ((1 - s) * b i + s))⁻¹ := by
      ext s; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      ← dslope_log_eq_integral (hB.eigenvalues_pos i) (hB.eigenvalues_pos i),
      dslope_same, Real.deriv_log]
    dsimp only [b]
    field_simp [hbi]

/-- Step A of Audenaert's bound: strictly positive density matrices `ρ, σ`. -/
private lemma skewRelativeEntropy_le_traceDist_of_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hρ_pd : ρ.PosDef) (hσ_pd : σ.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    skewRelativeEntropy α ρ σ ≤ traceDist ρ σ := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let X₀ : selfAdjoint (Matrix n n ℂ) := ⟨σ, hσ.isHermitian.isSelfAdjoint⟩
  let H : selfAdjoint (Matrix n n ℂ) :=
    ⟨ρ - σ, (hρ.isHermitian.sub hσ.isHermitian).isSelfAdjoint⟩
  let Lρ : Matrix n n ℂ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ RCLike.re (ρ * M).trace
        map_add' := fun M₁ M₂ ↦ by simp [mul_add, trace_add]
        map_smul' := fun r M ↦ by simp [trace_smul, RCLike.real_smul_eq_coe_mul] }
      ((Fintype.card n : ℝ) * ‖ρ‖) fun M ↦ by
        change |RCLike.re (ρ * M).trace| ≤ (Fintype.card n : ℝ) * ‖ρ‖ * ‖M‖
        refine (RCLike.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_mul_le ρ M) (by positivity)
  let line : ℝ →L[ℝ] selfAdjoint (Matrix n n ℂ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H
  let g : ℝ → ℝ := fun u ↦ RCLike.re (ρ * cfc Real.log (u • ρ + (1 - u) • σ)).trace
  have hB_eq (u : ℝ) : ((X₀ + line u : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      u • ρ + (1 - u) • σ := by
    change σ + u • (ρ - σ) = u • ρ + (1 - u) • σ
    module
  have hB_pd {u : ℝ} (hu : u ∈ Set.Icc α 1) : (u • ρ + (1 - u) • σ).PosDef :=
    (hρ_pd.smul (hα₀.trans_le hu.1)).add_posSemidef (hσ_pd.posSemidef.smul (sub_nonneg.mpr hu.2))
  have hg_deriv {u : ℝ} (hu : u ∈ Set.Icc α 1) :
      HasDerivAt g (RCLike.re (ρ * daleckiiKreinCLM Real.log
        ⟨u • ρ + (1 - u) • σ, (hB_pd hu).1.isSelfAdjoint⟩ H).trace) u := by
    have hspec : spectrum ℝ ((X₀ + line u : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) ⊆
        Set.Ioi 0 := by
      rw [hB_eq u]
      exact spectrum_subset_Ioi_of_posDef (hB_pd hu)
    have hlog_c1 : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
    have hfderiv := Lρ.hasFDerivAt.comp u <|
      (hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_c1 hspec).comp u
        (line.hasFDerivAt.const_add X₀)
    have hfun : Lρ ∘ spectralFun Real.log ∘ (fun s : ℝ ↦ X₀ + line s) = g := by
      ext s
      simp only [Function.comp_apply, spectralFun_def, hB_eq s, g, Lρ, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
    have hval : (Lρ.comp ((daleckiiKreinCLM Real.log (X₀ + line u)).comp line)) 1 =
        RCLike.re (ρ * daleckiiKreinCLM Real.log
          ⟨u • ρ + (1 - u) • σ, (hB_pd hu).1.isSelfAdjoint⟩ H).trace := by
      have hsub : X₀ + u • H = ⟨u • ρ + (1 - u) • σ, (hB_pd hu).1.isSelfAdjoint⟩ :=
        Subtype.ext (hB_eq u)
      simp only [ContinuousLinearMap.comp_apply, line, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul, Lρ, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsub]
    rw [← hfun, ← hval]
    exact hfderiv.hasDerivAt
  set hΔ := hρ.isHermitian.sub hσ.isHermitian
  set Δp := hΔ.posSemidefPart
  set Δm := hΔ.neg.posSemidefPart
  have hg_le {u : ℝ} (hu : u ∈ Set.Icc α 1) :
      RCLike.re (ρ * daleckiiKreinCLM Real.log
        ⟨u • ρ + (1 - u) • σ, (hB_pd hu).1.isSelfAdjoint⟩ H).trace ≤
        u⁻¹ * traceDist ρ σ := by
    have hH_split : H = ⟨Δp, hΔ.isHermitian_posSemidefPart.isSelfAdjoint⟩ -
        ⟨Δm, hΔ.neg.isHermitian_posSemidefPart.isSelfAdjoint⟩ :=
      Subtype.ext hΔ.posSemidefPart_sub_neg.symm
    rw [hH_split, map_sub, Matrix.mul_sub, trace_sub, map_sub]
    have hnonneg := re_trace_mul_daleckiiKrein_log_nonneg hρ.posSemidef (hB_pd hu)
      hΔ.neg.posSemidef_posSemidefPart
    have hdom : ((u • ρ + (1 - u) • σ) - u • ρ).PosSemidef := by
      simpa using hσ.posSemidef.smul (sub_nonneg.mpr hu.2)
    have hup := re_trace_mul_daleckiiKrein_log_le (hB_pd hu)
      hΔ.posSemidef_posSemidefPart (hα₀.trans_le hu.1) hdom
    rw [re_trace_posSemidefPart_sub_eq_traceDist hρ hσ] at hup
    linarith
  let F : ℝ → ℝ := fun u ↦ g u - traceDist ρ σ * Real.log u
  have hF_deriv {u : ℝ} (hu : u ∈ Set.Icc α 1) :
      ∃ d : ℝ, HasDerivAt F d u ∧ d ≤ 0 := by
    have hu_pos : 0 < u := hα₀.trans_le hu.1
    refine ⟨_, (hg_deriv hu).sub
      ((Real.hasDerivAt_log hu_pos.ne').const_mul (traceDist ρ σ)), ?_⟩
    linarith [hg_le hu, show traceDist ρ σ * u⁻¹ = u⁻¹ * traceDist ρ σ by ring]
  have hanti : AntitoneOn F (Set.Icc α 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc α 1)
      (fun u hu ↦ (hF_deriv hu).choose_spec.1.continuousAt.continuousWithinAt)
      (fun u hu ↦
        (hF_deriv (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    obtain ⟨d, hd, hd0⟩ := hF_deriv (interior_subset hu)
    rwa [hd.deriv]
  have hle_end : F 1 ≤ F α := hanti ⟨le_rfl, hα₁.le⟩ ⟨hα₁.le, le_rfl⟩ hα₁.le
  have hg1 : g 1 = RCLike.re (ρ * cfc Real.log ρ).trace := by
    dsimp only [g]
    rw [one_smul, sub_self, zero_smul, add_zero]
  dsimp only [F] at hle_end
  rw [hg1, Real.log_one, mul_zero, sub_zero] at hle_end
  have hdiff_le : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log (α • ρ + (1 - α) • σ))).trace ≤
      (-Real.log α) * traceDist ρ σ := by
    rw [Matrix.mul_sub, trace_sub, map_sub]
    dsimp only [g] at hle_end
    linarith
  have hlog_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα₀ hα₁)
  rw [skewRelativeEntropy_def]
  calc (-Real.log α)⁻¹ *
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log (α • ρ + (1 - α) • σ))).trace
      ≤ (-Real.log α)⁻¹ * ((-Real.log α) * traceDist ρ σ) :=
        mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hlog_pos.le)
    _ = traceDist ρ σ := inv_mul_cancel_left₀ hlog_pos.ne' _

/-- Step B1: density matrices `ρ, σ` whose mixture `α • ρ + (1 - α) • σ` is positive definite. -/
private lemma skewRelativeEntropy_le_traceDist_of_posDef_mix {n : Type*} [Fintype n]
    [DecidableEq n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hM_pd : (α • ρ + (1 - α) • σ).PosDef) :
    skewRelativeEntropy α ρ σ ≤ traceDist ρ σ := by
  have : Nonempty n := hρ.nonempty
  set τ : Matrix n n ℂ := (Fintype.card n : ℝ)⁻¹ • 1
  have hτ_pd : τ.PosDef := posDef_inv_card_smul_one
  have hτ_dm : τ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  set M : Matrix n n ℂ := α • ρ + (1 - α) • σ
  let ρd : ℝ → Matrix n n ℂ := fun δ ↦ (1 - δ) • ρ + δ • τ
  let σd : ℝ → Matrix n n ℂ := fun δ ↦ (1 - δ) • σ + δ • τ
  let Md : ℝ → Matrix n n ℂ := fun δ ↦ (1 - δ) • M + δ • τ
  have hMd_eq (δ : ℝ) : α • ρd δ + (1 - α) • σd δ = Md δ := by
    dsimp only [ρd, σd, Md, M]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  have hρd_herm (δ : ℝ) : (ρd δ).IsHermitian :=
    isHermitian_add_real_smul hρ.isHermitian hτ_dm.isHermitian (1 - δ) δ
  have hMd_herm (δ : ℝ) : (Md δ).IsHermitian :=
    isHermitian_add_real_smul hM_pd.1 hτ_dm.isHermitian (1 - δ) δ
  have hbound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      skewRelativeEntropy α (ρd δ) (σd δ) ≤ (1 - δ) * traceDist ρ σ := fun δ hδ ↦ by
    have hρd_dm : (ρd δ).IsDensityMatrix :=
      convex_setOf_isDensityMatrix hρ hτ_dm (sub_nonneg.mpr hδ.2.le) hδ.1.le (by ring)
    have hσd_dm : (σd δ).IsDensityMatrix :=
      convex_setOf_isDensityMatrix hσ hτ_dm (sub_nonneg.mpr hδ.2.le) hδ.1.le (by ring)
    have hρd_pd : (ρd δ).PosDef :=
      PosDef.posSemidef_add (hρ.posSemidef.smul (sub_nonneg.mpr hδ.2.le)) (hτ_pd.smul hδ.1)
    have hσd_pd : (σd δ).PosDef :=
      PosDef.posSemidef_add (hσ.posSemidef.smul (sub_nonneg.mpr hδ.2.le)) (hτ_pd.smul hδ.1)
    refine (skewRelativeEntropy_le_traceDist_of_posDef
        hρd_dm hσd_dm hρd_pd hσd_pd hα₀ hα₁).trans_eq ?_
    have hdiff : ρd δ - σd δ = (1 - δ) • (ρ - σ) := by
      dsimp only [ρd, σd]; module
    rw [traceDist_eq_half_traceNorm, traceDist_eq_half_traceNorm, hdiff,
      traceNorm_real_smul (sub_nonneg.mpr hδ.2.le)]
    ring
  have hρd_cont : Continuous ρd := by dsimp only [ρd]; fun_prop
  have hMd_cont : Continuous Md := by dsimp only [Md]; fun_prop
  have htr_re_cont : Continuous fun A : Matrix n n ℂ ↦ RCLike.re A.trace := by
    unfold Matrix.trace; fun_prop
  have hent_tendsto : Tendsto (fun δ : ℝ ↦ (ρd δ).vonNeumannEntropy) (𝓝 0)
      (𝓝 ρ.vonNeumannEntropy) := by
    have hcfc_cont : Continuous fun δ : ℝ ↦ cfc Real.negMulLog (ρd δ) :=
      (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog).comp_continuous hρd_cont
        fun δ ↦ hρd_herm δ
    have hvne_cont : Continuous fun δ : ℝ ↦ (ρd δ).vonNeumannEntropy := by
      simp_rw [vonNeumannEntropy_def]
      exact htr_re_cont.comp hcfc_cont
    simpa [ρd] using hvne_cont.tendsto 0
  have hlogM_tendsto : Tendsto (fun δ : ℝ ↦ cfc Real.log (Md δ)) (𝓝 0) (𝓝 (cfc Real.log M)) := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    let Msub : ℝ → selfAdjoint (Matrix n n ℂ) := fun δ ↦ ⟨Md δ, (hMd_herm δ).isSelfAdjoint⟩
    have hMsub_cont : Continuous Msub := hMd_cont.subtype_mk _
    have hM0 : Msub 0 = ⟨M, hM_pd.1.isSelfAdjoint⟩ := by
      apply Subtype.ext; simp [Msub, Md]
    have hlog_c1 : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
    have hcat : ContinuousAt (spectralFun Real.log) (Msub 0) := by
      rw [hM0]
      exact (hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_c1
        (spectrum_subset_Ioi_of_posDef hM_pd)).continuousAt
    simpa only [Function.comp_def, spectralFun_def, hM0] using
      hcat.tendsto.comp hMsub_cont.continuousAt
  have hskew_eq (δ : ℝ) : skewRelativeEntropy α (ρd δ) (σd δ) =
      (-Real.log α)⁻¹ * (-(ρd δ).vonNeumannEntropy -
        RCLike.re (ρd δ * cfc Real.log (Md δ)).trace) := by
    rw [skewRelativeEntropy_def, hMd_eq δ, Matrix.mul_sub, trace_sub, map_sub,
      (hρd_herm δ).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  have hskew_zero : skewRelativeEntropy α ρ σ =
      (-Real.log α)⁻¹ * (-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log M).trace) := by
    rw [skewRelativeEntropy_def, Matrix.mul_sub, trace_sub, map_sub,
      hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  have htr_tendsto : Tendsto (fun δ : ℝ ↦ RCLike.re (ρd δ * cfc Real.log (Md δ)).trace) (𝓝 0)
      (𝓝 (RCLike.re (ρ * cfc Real.log M).trace)) := by
    have hρ0 : Tendsto ρd (𝓝 0) (𝓝 ρ) := by simpa [ρd] using hρd_cont.tendsto 0
    exact (htr_re_cont.tendsto _).comp (hρ0.mul hlogM_tendsto)
  have hlhs_tendsto : Tendsto (fun δ : ℝ ↦ skewRelativeEntropy α (ρd δ) (σd δ)) (𝓝[>] 0)
      (𝓝 (skewRelativeEntropy α ρ σ)) := by
    simp_rw [hskew_eq, hskew_zero]
    exact ((hent_tendsto.neg.sub htr_tendsto).const_mul (-Real.log α)⁻¹).mono_left
      nhdsWithin_le_nhds
  have hrhs_tendsto : Tendsto (fun δ : ℝ ↦ (1 - δ) * traceDist ρ σ) (𝓝[>] 0)
      (𝓝 (traceDist ρ σ)) := by
    have hc : Continuous fun δ : ℝ ↦ (1 - δ) * traceDist ρ σ := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

private lemma conj_real_smul_add {m n : Type*} [Fintype m] (A : Matrix n m ℂ) (B : Matrix m n ℂ)
    (a b : ℝ) (ρ σ : Matrix m m ℂ) :
    a • (A * ρ * B) + b • (A * σ * B) = A * (a • ρ + b • σ) * B := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, RCLike.real_smul_eq_coe_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma skewRelativeEntropy_conj_of_conjTranspose_mul_self {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    (α : ℝ) (ρ σ : Matrix m m ℂ) :
    skewRelativeEntropy α (W * ρ * Wᴴ) (W * σ * Wᴴ) = skewRelativeEntropy α ρ σ := by
  have hmix : α • (W * ρ * Wᴴ) + (1 - α) • (W * σ * Wᴴ) = W * (α • ρ + (1 - α) • σ) * Wᴴ :=
    conj_real_smul_add W Wᴴ α (1 - α) ρ σ
  set D := cfc Real.log ρ - cfc Real.log (α • ρ + (1 - α) • σ)
  have hcfc : cfc Real.log (W * ρ * Wᴴ) - cfc Real.log (α • (W * ρ * Wᴴ) + (1 - α) • (W * σ * Wᴴ)) =
      W * D * Wᴴ := by
    rw [hmix, cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
      cfc_conj_of_conjTranspose_mul_self hW Real.log_zero (α • ρ + (1 - α) • σ),
      ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hprod : (W * ρ * Wᴴ) * (W * D * Wᴴ) = W * (ρ * D) * Wᴴ := by
    calc (W * ρ * Wᴴ) * (W * D * Wᴴ) = W * ρ * (Wᴴ * W) * D * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (ρ * D) * Wᴴ := by rw [hW, Matrix.mul_one, Matrix.mul_assoc W ρ D]
  rw [skewRelativeEntropy_def, skewRelativeEntropy_def, hcfc, hprod,
    trace_conj_of_conjTranspose_mul_self hW]

private lemma supportIsometry_conj_of_le_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M X : Matrix n n ℂ} (hM : M.PosSemidef) (hX : X.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hle : (M - c • X).PosSemidef) :
    let W := supportIsometry hM
    W * (Wᴴ * X * W) * Wᴴ = X := by
  intro W
  set Q : Matrix n n ℂ := 1 - W * Wᴴ
  have hQh : Q.IsHermitian := by
    dsimp only [Q]
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hQM : M * Q = 0 := by
    have h0 := congrArg conjTranspose (one_sub_supportIsometry_mul_conjTranspose_mul hM)
    rwa [conjTranspose_mul, hM.isHermitian.eq, hQh.eq, conjTranspose_zero] at h0
  have hXQ : X * Q = 0 := by
    ext i j
    have hv : (X * Q) *ᵥ Pi.single j 1 = 0 := by
      rw [← mulVec_mulVec]
      have hkerM : M *ᵥ (Q *ᵥ Pi.single j 1) = 0 := by rw [mulVec_mulVec, hQM, zero_mulVec]
      have hkerX := PosSemidef.mulVec_eq_zero_of_posSemidef_sub (hX.smul hc.le) hle hkerM
      rw [smul_mulVec, smul_eq_zero] at hkerX
      exact hkerX.resolve_left hc.ne'
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hv i
  have hQX : Q * X = 0 := by
    have h0 := congrArg conjTranspose hXQ
    rwa [conjTranspose_mul, hQh.eq, hX.isHermitian.eq, conjTranspose_zero] at h0
  have hXW : X * (W * Wᴴ) = X :=
    (sub_eq_zero.mp (by simpa only [Q, mul_sub, Matrix.mul_one] using hXQ)).symm
  have hWX : (W * Wᴴ) * X = X :=
    (sub_eq_zero.mp (by simpa only [Q, sub_mul, Matrix.one_mul] using hQX)).symm
  calc W * (Wᴴ * X * W) * Wᴴ = ((W * Wᴴ) * X) * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hWX, hXW]

/-- **Audenaert's Trace-Distance Bound (2014)**: for any density matrices `ρ, σ : Matrix n n ℂ`
and skew parameter `α ∈ (0, 1)`, `skewRelativeEntropy α ρ σ ≤ traceDist ρ σ`. -/
theorem IsDensityMatrix.skewRelativeEntropy_le_traceDist {n : Type*} [Fintype n]
    [DecidableEq n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    skewRelativeEntropy α ρ σ ≤ traceDist ρ σ := by
  set M : Matrix n n ℂ := α • ρ + (1 - α) • σ
  have hM_dm : M.IsDensityMatrix :=
    convex_setOf_isDensityMatrix hρ hσ hα₀.le (sub_nonneg.mpr hα₁.le) (by ring)
  set hM := hM_dm.posSemidef
  set W : Matrix n (SupportIdx hM) ℂ := supportIsometry hM
  have hW : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hM
  set ρ' : Matrix (SupportIdx hM) (SupportIdx hM) ℂ := Wᴴ * ρ * W
  set σ' : Matrix (SupportIdx hM) (SupportIdx hM) ℂ := Wᴴ * σ * W
  have hρ_rec : W * ρ' * Wᴴ = ρ :=
    supportIsometry_conj_of_le_smul hM hρ.posSemidef hα₀
      (by simpa [M] using hσ.posSemidef.smul (sub_nonneg.mpr hα₁.le))
  have hσ_rec : W * σ' * Wᴴ = σ :=
    supportIsometry_conj_of_le_smul hM hσ.posSemidef (sub_pos.mpr hα₁)
      (by simpa [M] using hρ.posSemidef.smul hα₀.le)
  have hρ'_dm : ρ'.IsDensityMatrix :=
    (isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW).mp (hρ_rec.symm ▸ hρ)
  have hσ'_dm : σ'.IsDensityMatrix :=
    (isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW).mp (hσ_rec.symm ▸ hσ)
  have hM'_eq : α • ρ' + (1 - α) • σ' = supportState hM := by
    rw [supportState_def]
    exact conj_real_smul_add Wᴴ W α (1 - α) ρ σ
  have hM'_pd : (α • ρ' + (1 - α) • σ').PosDef := hM'_eq ▸ posDef_supportState hM
  rw [← hρ_rec, ← hσ_rec, skewRelativeEntropy_conj_of_conjTranspose_mul_self hW,
    traceDist_conj_of_conjTranspose_mul_self hW]
  exact skewRelativeEntropy_le_traceDist_of_posDef_mix hρ'_dm hσ'_dm hα₀ hα₁ hM'_pd

end AudenaertBound

/-! ### Section 4: Quantum Jensen–Shannon Divergence -/

section QuantumJensenShannon

/-- The **quantum Jensen–Shannon divergence**
$\mathrm{QJS}(\rho, \sigma) = S\bigl(\tfrac{1}{2}\rho + \tfrac{1}{2}\sigma\bigr)
  - \tfrac{1}{2} S(\rho) - \tfrac{1}{2} S(\sigma)$
of matrices `ρ, σ : Matrix n n ℂ`. -/
def quantumJensenShannonDiv {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  ((1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • σ).vonNeumannEntropy -
    (1 / 2 : ℝ) * ρ.vonNeumannEntropy - (1 / 2 : ℝ) * σ.vonNeumannEntropy

/-- Definitional expansion of `Matrix.quantumJensenShannonDiv`. -/
theorem quantumJensenShannonDiv_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) :
    quantumJensenShannonDiv ρ σ =
      ((1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • σ).vonNeumannEntropy -
        (1 / 2 : ℝ) * ρ.vonNeumannEntropy - (1 / 2 : ℝ) * σ.vonNeumannEntropy := by rfl

/-- The quantum Jensen–Shannon divergence vanishes on identical arguments. -/
@[simp, grind =]
theorem quantumJensenShannonDiv_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : quantumJensenShannonDiv ρ ρ = 0 := by
  have hmix : (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • ρ = ρ := by module
  rw [quantumJensenShannonDiv_def, hmix]
  ring

/-- Symmetry of `Matrix.quantumJensenShannonDiv`. -/
theorem quantumJensenShannonDiv_comm {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : quantumJensenShannonDiv ρ σ = quantumJensenShannonDiv σ ρ := by
  rw [quantumJensenShannonDiv_def, quantumJensenShannonDiv_def,
    add_comm ((1 / 2 : ℝ) • ρ) ((1 / 2 : ℝ) • σ)]
  ring

/-- Representation of `quantumJensenShannonDiv` as the average of midpoint skew relative
entropies: $\mathrm{QJS}(\rho, \sigma) = \frac{\log 2}{2}\bigl(S_{1/2}(\rho \Vert \sigma) +
S_{1/2}(\sigma \Vert \rho)\bigr)$. -/
theorem IsDensityMatrix.quantumJensenShannonDiv_eq_half_add_skewRelativeEntropy
    {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    quantumJensenShannonDiv ρ σ =
      (Real.log 2 / 2) *
        (skewRelativeEntropy (1 / 2) ρ σ + skewRelativeEntropy (1 / 2) σ ρ) := by
  set ω : Matrix n n ℂ := (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • σ
  have hω : ω.IsHermitian := isHermitian_add_real_smul hρ.isHermitian hσ.isHermitian _ _
  have hmix₁ : (1 / 2 : ℝ) • ρ + (1 - (1 / 2 : ℝ)) • σ = ω := by
    dsimp only [ω]; norm_num
  have hmix₂ : (1 / 2 : ℝ) • σ + (1 - (1 / 2 : ℝ)) • ρ = ω := by
    dsimp only [ω]; norm_num; rw [add_comm]
  have hlog : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hs₁ : skewRelativeEntropy (1 / 2) ρ σ =
      (Real.log 2)⁻¹ * (-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log ω).trace) := by
    rw [skewRelativeEntropy_def, hmix₁, hlog, Matrix.mul_sub, trace_sub, map_sub,
      hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  have hs₂ : skewRelativeEntropy (1 / 2) σ ρ =
      (Real.log 2)⁻¹ * (-σ.vonNeumannEntropy - RCLike.re (σ * cfc Real.log ω).trace) := by
    rw [skewRelativeEntropy_def, hmix₂, hlog, Matrix.mul_sub, trace_sub, map_sub,
      hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  have hω_ent := hω.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hω_lin : RCLike.re (ω * cfc Real.log ω).trace =
      (1 / 2 : ℝ) * RCLike.re (ρ * cfc Real.log ω).trace +
        (1 / 2 : ℝ) * RCLike.re (σ * cfc Real.log ω).trace := by
    dsimp only [ω]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, trace_add, trace_smul, trace_smul, map_add,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul]
  rw [hs₁, hs₂, quantumJensenShannonDiv_def]
  change ω.vonNeumannEntropy - (1 / 2 : ℝ) * ρ.vonNeumannEntropy -
      (1 / 2 : ℝ) * σ.vonNeumannEntropy = _
  rw [hω_ent, hω_lin]
  field_simp [hlog_ne]
  ring

/-- Nonnegativity of `Matrix.quantumJensenShannonDiv` on density matrices. -/
theorem IsDensityMatrix.quantumJensenShannonDiv_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ quantumJensenShannonDiv ρ σ := by
  rw [hρ.quantumJensenShannonDiv_eq_half_add_skewRelativeEntropy hσ]
  have hlog : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  exact mul_nonneg hlog <| add_nonneg
    (hρ.skewRelativeEntropy_nonneg hσ (by norm_num) (by norm_num))
    (hσ.skewRelativeEntropy_nonneg hρ (by norm_num) (by norm_num))

/-- **Briët–Harremoës / Audenaert Quantum Jensen–Shannon Trace-Distance Bound**:
for density matrices `ρ, σ : Matrix n n ℂ`,
`quantumJensenShannonDiv ρ σ ≤ Real.log 2 * traceDist ρ σ`. -/
theorem IsDensityMatrix.quantumJensenShannonDiv_le_traceDist_mul_log_two
    {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    quantumJensenShannonDiv ρ σ ≤ Real.log 2 * traceDist ρ σ := by
  rw [hρ.quantumJensenShannonDiv_eq_half_add_skewRelativeEntropy hσ]
  have h1 := hρ.skewRelativeEntropy_le_traceDist hσ (α := 1 / 2)
    (by norm_num) (by norm_num)
  have h2 := hσ.skewRelativeEntropy_le_traceDist hρ (α := 1 / 2)
    (by norm_num) (by norm_num)
  rw [traceDist_comm σ ρ] at h2
  have hlog : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  calc (Real.log 2 / 2) * (skewRelativeEntropy (1 / 2) ρ σ + skewRelativeEntropy (1 / 2) σ ρ)
      ≤ (Real.log 2 / 2) * (traceDist ρ σ + traceDist ρ σ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hlog
    _ = Real.log 2 * traceDist ρ σ := by ring

end QuantumJensenShannon

/-! ### Section 5: Binary Classical-Quantum Conditional Entropy Bound -/

section CQCondEntropy

private lemma cfc_log_smul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • σ) = cfc Real.log σ + Real.log c • 1 := by
  have hcont_img : ContinuousOn Real.log ((fun x : ℝ ↦ c • x) '' spectrum ℝ σ) :=
    (σ.finite_real_spectrum.image (fun x : ℝ ↦ c • x)).continuousOn Real.log
  rw [← cfc_comp_smul c Real.log σ hcont_img hσ.1.isSelfAdjoint]
  have hcongr : cfc (fun x : ℝ ↦ Real.log (c • x)) σ =
      cfc (fun x : ℝ ↦ Real.log x + Real.log c) σ := by
    refine cfc_congr fun x hx ↦ ?_
    have hx_pos : 0 < x := spectrum_subset_Ioi_of_posDef hσ hx
    simp only [smul_eq_mul, Real.log_mul hc.ne' hx_pos.ne', add_comm]
  rw [hcongr, cfc_add σ Real.log (fun _ ↦ Real.log c)
    (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
    cfc_const (Real.log c) σ hσ.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- **Binary Classical-Quantum Conditional Min-Entropy Bound**: for density matrices
`ρ₀, ρ₁ : Matrix n n ℂ` and prior probability `p ∈ [0, 1]`, the conditional von Neumann entropy
$H(X \mid Y)_\rho = h_2(p) + (1 - p) S(\rho_0) + p S(\rho_1) - S((1 - p)\rho_0 + p\rho_1)$
dominates the conditional min-entropy $-\log(1 - p_{\mathrm{err}}(p; \rho_0, \rho_1))$:
$$
  -\log\bigl(1 - p_{\mathrm{err}}(p; \rho_0, \rho_1)\bigr)
    \le h_2(p) + (1 - p) S(\rho_0) + p S(\rho_1) - S\bigl((1 - p)\rho_0 + p \rho_1\bigr).
$$ -/
theorem cqCondEntropy_ge_neg_log_one_sub_helstromError {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₀ ρ₁ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (hρ₁ : ρ₁.IsDensityMatrix)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    -Real.log (1 - helstromError p ρ₀ ρ₁) ≤
      Real.binEntropy p + (1 - p) * ρ₀.vonNeumannEntropy + p * ρ₁.vonNeumannEntropy -
        ((1 - p) • ρ₀ + p • ρ₁).vonNeumannEntropy := by
  have : Nonempty n := hρ₀.nonempty
  set Δ : Matrix n n ℂ := (1 - p) • ρ₀ - p • ρ₁
  have hΔ : Δ.IsHermitian := isHermitian_sub_real_smul hρ₀.isHermitian hρ₁.isHermitian (1 - p) p
  set σY : Matrix n n ℂ := (1 - p) • ρ₀ + hΔ.neg.posSemidefPart
  have hσY_alt : σY = p • ρ₁ + hΔ.posSemidefPart := by
    have hjb := hΔ.posSemidefPart_sub_neg
    dsimp only [σY, Δ] at hjb ⊢
    calc (1 - p) • ρ₀ + hΔ.neg.posSemidefPart
        = (1 - p) • ρ₀ + hΔ.neg.posSemidefPart + (hΔ.posSemidefPart - hΔ.neg.posSemidefPart -
            ((1 - p) • ρ₀ - p • ρ₁)) := by rw [hjb, sub_self, add_zero]
      _ = p • ρ₁ + hΔ.posSemidefPart := by abel
  have hσY_psd : σY.PosSemidef :=
    (hρ₀.posSemidef.smul (sub_nonneg.mpr hp₁)).add hΔ.neg.posSemidef_posSemidefPart
  have hσY_tr : RCLike.re σY.trace = 1 - helstromError p ρ₀ ρ₁ := by
    have hneg := two_mul_re_trace_neg_posSemidefPart hΔ
    have hΔtr : RCLike.re Δ.trace = 1 - 2 * p := by
      dsimp only [Δ]
      rw [trace_sub, trace_smul, trace_smul, map_sub, RCLike.real_smul_eq_coe_mul,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
        hρ₀.re_trace, hρ₁.re_trace]
      ring
    dsimp only [σY]
    rw [trace_add, trace_smul, map_add, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      hρ₀.re_trace, helstromError_def]
    linarith
  have hp_guess_pos : 0 < 1 - helstromError p ρ₀ ρ₁ := by
    linarith [helstromError_le_half p ρ₀ ρ₁]
  set ρY : Matrix n n ℂ := (1 - p) • ρ₀ + p • ρ₁
  have hρY_dm : ρY.IsDensityMatrix :=
    convex_setOf_isDensityMatrix hρ₀ hρ₁ (sub_nonneg.mpr hp₁) hp₀ (by ring)
  set RHS : ℝ := Real.binEntropy p + (1 - p) * ρ₀.vonNeumannEntropy +
    p * ρ₁.vonNeumannEntropy - ρY.vonNeumannEntropy
  have hstep (ε : ℝ) (hε : 0 < ε) :
      -Real.log (1 - helstromError p ρ₀ ρ₁ + ε * (Fintype.card n : ℝ)) ≤ RHS := by
    set σε : Matrix n n ℂ := σY + ε • 1
    have hσε_pd : σε.PosDef := PosDef.posSemidef_add hσY_psd (PosDef.one.smul hε)
    have hdom₀ : (σε - (1 - p) • ρ₀).PosSemidef := by
      have heq : σε - (1 - p) • ρ₀ = hΔ.neg.posSemidefPart + ε • 1 := by
        dsimp only [σε, σY]; abel
      rw [heq]
      exact hΔ.neg.posSemidef_posSemidefPart.add (PosDef.one.smul hε).posSemidef
    have hdom₁ : (σε - p • ρ₁).PosSemidef := by
      have heq : σε - p • ρ₁ = hΔ.posSemidefPart + ε • 1 := by
        dsimp only [σε]; rw [hσY_alt]; abel
      rw [heq]
      exact hΔ.posSemidef_posSemidefPart.add (PosDef.one.smul hε).posSemidef
    have hle₀ := (hρ₀.posSemidef.smul (sub_nonneg.mpr hp₁)).re_trace_mul_cfc_log_le hdom₀
    have hle₁ := (hρ₁.posSemidef.smul hp₀).re_trace_mul_cfc_log_le hdom₁
    have hh₀ : ((1 - p) • ρ₀).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hρ₀.isHermitian.eq]
    have hh₁ : (p • ρ₁).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hρ₁.isHermitian.eq]
    have hS₀ : RCLike.re (((1 - p) • ρ₀) * cfc Real.log ((1 - p) • ρ₀)).trace =
        -((1 - p) * ρ₀.vonNeumannEntropy + Real.negMulLog (1 - p)) := by
      have h1 := hh₀.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
      have h2 := hρ₀.isHermitian.vonNeumannEntropy_smul (1 - p)
      rw [hρ₀.re_trace, mul_one] at h2
      linarith
    have hS₁ : RCLike.re ((p • ρ₁) * cfc Real.log (p • ρ₁)).trace =
        -(p * ρ₁.vonNeumannEntropy + Real.negMulLog p) := by
      have h1 := hh₁.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
      have h2 := hρ₁.isHermitian.vonNeumannEntropy_smul p
      rw [hρ₁.re_trace, mul_one] at h2
      linarith
    have hsum_upper : -(Real.binEntropy p + (1 - p) * ρ₀.vonNeumannEntropy +
          p * ρ₁.vonNeumannEntropy) ≤
        RCLike.re (ρY * cfc Real.log σε).trace := by
      have hadd : RCLike.re (((1 - p) • ρ₀) * cfc Real.log σε).trace +
            RCLike.re ((p • ρ₁) * cfc Real.log σε).trace =
          RCLike.re (ρY * cfc Real.log σε).trace := by
        dsimp only [ρY]; rw [add_mul, trace_add, map_add]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      linarith
    set cε : ℝ := RCLike.re σε.trace
    have hcε_eq : cε = 1 - helstromError p ρ₀ ρ₁ + ε * (Fintype.card n : ℝ) := by
      dsimp only [cε, σε]
      rw [trace_add, trace_smul, trace_one, map_add, hσY_tr, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, RCLike.natCast_re]
    have hcε_pos : 0 < cε := by
      rw [hcε_eq]
      have hcard : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg hε.le hcard]
    have hσε_tr_coe : σε.trace = (cε : ℂ) := by
      rw [hσε_pd.1.trace_eq_sum_eigenvalues]
      dsimp only [cε]
      rw [hσε_pd.1.trace_eq_sum_eigenvalues, map_sum]
      simp
    have hnorm_tr : (cε⁻¹ • σε).trace = 1 := by
      rw [trace_smul, hσε_tr_coe, RCLike.real_smul_eq_coe_mul]
      push_cast
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hcε_pos.ne')
    have hklein := hρY_dm.posSemidef.relativeEntropy_nonneg
      (hσε_pd.smul (inv_pos.mpr hcε_pos)).posSemidef (hρY_dm.trace.trans hnorm_tr.symm)
    rw [relativeEntropy_of_posDef (hσε_pd.smul (inv_pos.mpr hcε_pos)), ← EReal.coe_zero,
      EReal.coe_le_coe_iff, Matrix.mul_sub, trace_sub, map_sub] at hklein
    have hlog_smul : RCLike.re (ρY * cfc Real.log (cε⁻¹ • σε)).trace =
        RCLike.re (ρY * cfc Real.log σε).trace - Real.log cε := by
      rw [cfc_log_smul_of_posDef hσε_pd (inv_pos.mpr hcε_pos), Real.log_inv, Matrix.mul_add,
        trace_add, map_add, mul_smul_comm, Matrix.mul_one, trace_smul,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hρY_dm.re_trace, mul_one]
      ring
    have hρY_ent := hρY_dm.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
    rw [← hcε_eq]
    dsimp only [RHS]
    linarith
  have hlim : Tendsto
      (fun ε : ℝ ↦ -Real.log (1 - helstromError p ρ₀ ρ₁ + ε * (Fintype.card n : ℝ)))
      (𝓝[>] 0) (𝓝 (-Real.log (1 - helstromError p ρ₀ ρ₁))) := by
    have hinner : Continuous fun ε : ℝ ↦ 1 - helstromError p ρ₀ ρ₁ + ε * (Fintype.card n : ℝ) := by
      fun_prop
    have ht0 : Tendsto (fun ε : ℝ ↦ 1 - helstromError p ρ₀ ρ₁ + ε * (Fintype.card n : ℝ))
        (𝓝 0) (𝓝 (1 - helstromError p ρ₀ ρ₁)) := by
      simpa using hinner.tendsto 0
    exact (((Real.continuousAt_log hp_guess_pos.ne').tendsto.comp ht0).neg).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hstep)

end CQCondEntropy

/-! ### Section 6: Qubit Strictness Witness -/

section Witness

private lemma cfc_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    (d : n → ℝ) :
    cfc f (diagonal fun i ↦ (d i : ℂ)) = diagonal fun i ↦ (f (d i) : ℂ) := by
  have hd : (diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
    ext i j
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun n ℂ).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin (diagonal fun i ↦ (d i : ℂ)) (EuclideanSpace.basisFun n ℂ k) =
      (d k : ℂ) • EuclideanSpace.basisFun n ℂ k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hd.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- Concrete qubit density matrices `ρ = diag(1, 0)` and `σ = diag(1/2, 1/2)` on `Fin 2`
witnessing strict positivity and strict separation in Audenaert's bound at `α = 1 / 2`:
`0 < skewRelativeEntropy (1 / 2) ρ σ < traceDist ρ σ`. -/
theorem exists_skewRelativeEntropy_strict_witness :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        0 < skewRelativeEntropy (1 / 2) ρ σ ∧
        skewRelativeEntropy (1 / 2) ρ σ < traceDist ρ σ := by
  let dρ : Fin 2 → ℝ := ![1, 0]
  let dσ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (dρ i : ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (dσ i : ℂ)
  have hρ_dm : ρ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨PosSemidef.diagonal fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [dρ]
    · simp [ρ, dρ, trace_diagonal, Fin.sum_univ_two]
  have hσ_dm : σ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨PosSemidef.diagonal fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [dσ]
    · simp [σ, dσ, trace_diagonal, Fin.sum_univ_two]
      norm_num
  have htd : traceDist ρ σ = 1 / 2 := by
    have hdiff : ρ - σ = diagonal fun i : Fin 2 ↦ ((dρ i - dσ i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ρ, σ]
      · simp [ρ, σ, hij]
    rw [traceDist_eq_half_traceNorm, hdiff, traceNorm_diagonal, Fin.sum_univ_two]
    simp only [dρ, dσ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hskew : skewRelativeEntropy (1 / 2) ρ σ = (Real.log 2)⁻¹ * Real.log (4 / 3) := by
    let dM : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    have hmix : (1 / 2 : ℝ) • ρ + (1 - (1 / 2 : ℝ)) • σ = diagonal fun i ↦ (dM i : ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ρ, σ, dρ, dσ, dM, RCLike.real_smul_eq_coe_mul] <;> norm_num
    have hlog2 : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [skewRelativeEntropy_def, hmix, hlog2, cfc_diagonal_ofReal, cfc_diagonal_ofReal]
    have htr : RCLike.re (ρ * (diagonal (fun i ↦ (Real.log (dρ i) : ℂ)) -
          diagonal (fun i ↦ (Real.log (dM i) : ℂ)))).trace =
        -Real.log (3 / 4 : ℝ) := by
      simp only [ρ, dρ, dM, Matrix.trace, diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
        diagonal_apply, Matrix.sub_apply]
      simp [Real.log_one, Real.log_zero]
    rw [htr]
    have h34 : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [h34]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨ρ, σ, hρ_dm, hσ_dm, ?_, ?_⟩
  · rw [hskew]
    exact mul_pos (inv_pos.mpr hlog2_pos) hlog43_pos
  · rw [hskew, htd, inv_mul_lt_iff₀ hlog2_pos]
    have hlt : Real.log ((4 / 3 : ℝ) ^ 2) < Real.log 2 :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith

end Witness

end Matrix
