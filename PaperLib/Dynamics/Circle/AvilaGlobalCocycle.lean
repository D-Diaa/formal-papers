module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import PaperLib.Dynamics.Circle.OrderCocycle
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLowerChambers
import PaperLib.Dynamics.Circle.AvilaAlmostMathieu
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Herman Subharmonicity and Avila's Global Analytic $\mathrm{SL}(2, \mathbb{R})$-Cocycles

This module bridges irrational rotations on `UnitAddCircle` (`AddCircle (1 : ℝ)`) with holomorphic
one-frequency $\mathrm{SL}(2, \mathbb{C})$ transfer cocycles, proves Herman's universal complexified
subharmonic lower bound for arbitrary nonzero couplings $\lambda \in \mathbb{R} \setminus \{0\}$
and complex energies $E \in \mathbb{C}$, establishes the complete three-regime piecewise-affine
phase-transition bounds for the Almost Mathieu complexified Lyapunov envelope, and proves
unconditional global regime characterizations and Almost Mathieu base and sharpness results:

1. **Circle-rotation analytic $\mathrm{SL}(2, \mathbb{R})$-cocycle carriers and envelopes**:
   `AnalyticSL2Cocycle` and `ComplexifiedLyapunovEnvelope` connect dense irrational rotation orbits
   on `UnitAddCircle` (`UnitAddCircle.denseRange_zsmul_coe_iff`) to holomorphic cocycle products
   `cocycleProd`, complexified Lyapunov exponents `lyapunovAt`, and quantized integer accelerations
   `accelAt`.
2. **Polynomial transfer lift and universal Herman–Jensen subharmonic lower bound**:
   we prove $\det S_{\lambda, E}(z) = 1$, evaluate the holomorphic polynomial transfer lift
   $B_{\lambda, E}(w) = \begin{pmatrix} Ew - \lambda(w^2 + 1) & -w \\ w & 0 \end{pmatrix}$ and its
   iterates at the origin ($B_{\lambda, E}(0) = \begin{pmatrix} -\lambda & 0 \\ 0 & 0 \end{pmatrix}$
   and $B_n(0) = \begin{pmatrix} (-\lambda)^n & 0 \\ 0 & 0 \end{pmatrix}$ for $n \ge 1$), prove
   exact cosine-evenness symmetry $L(-\alpha, A_{\lambda, E, -\varepsilon}) =
   L(\alpha, A_{\lambda, E, \varepsilon})$ for all $E \in \mathbb{C}$, and establish Herman's bound
   $L(\alpha, A_{\lambda, E, \varepsilon}) \ge \max(0, \log|\lambda| + 2\pi|\varepsilon|)$ (in
   particular $L(\alpha, A_{\lambda, E, 0}) \ge \max(0, \log|\lambda|)$) for every
   $\lambda \in \mathbb{R} \setminus \{0\}$ and $E \in \mathbb{C}$.
3. **Concrete Almost Mathieu piecewise-affine phase-transition bounds**:
   for $f_\lambda(\varepsilon) = \max(0, \log|\lambda| + 2\pi|\varepsilon|)$, we prove natively
   across all three coupling regimes:
   - $0 < |\lambda| < 1$: $f_\lambda(0) = 0$, flat zero plateau on
     $|\varepsilon| \le -\log|\lambda| / (2\pi) > 0$, normalized right-derivative $0$ at $0$, and
     slope jump to $1$ for $\varepsilon > -\log|\lambda| / (2\pi)$;
   - $|\lambda| = 1$: $f_\lambda(0) = 0$, strict V-shaped corner $2\pi|\varepsilon|$, and
     normalized right-derivative $1$ at $0$;
   - $|\lambda| > 1$: $f_\lambda(0) = \log|\lambda| > 0$, affine branch
     $\log|\lambda| + 2\pi|\varepsilon|$, and normalized right-derivative $1$ at $0$.
4. **Global regime classification and Almost Mathieu base and sharpness results**:
   we prove hyperbolic Lyapunov positivity and the unconditional non-hyperbolic $(L(0), \omega(0))$
   regime classification (`avila_nonhyperbolic_regime_classification`) under standard Lean axioms,
   and establish standard-axiom $\lambda = 0$ base-case almost reducibility and $|\lambda| \ge 1$
   sharpness refutations.

## Main definitions

- `PaperLib.Dynamics.AvilaCocycle.AnalyticSL2Cocycle`,
  `PaperLib.Dynamics.AvilaCocycle.ComplexifiedLyapunovEnvelope`,
  `PaperLib.Dynamics.AvilaCocycle.AnalyticSL2Cocycle.toComplexifiedEnvelope`.
- `PaperLib.Dynamics.AvilaCocycle.almostMathieuStepMatrix`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuPolyTransfer`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuPolyIter`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuAffineEnvelope`,
  `PaperLib.Dynamics.AvilaCocycle.normalizedRightSlope`.

## Main results

- `PaperLib.Dynamics.AvilaCocycle.det_almostMathieuStepMatrix`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuPolyTransfer_zero`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuPolyIter_zero_eval`,
  `PaperLib.Dynamics.AvilaCocycle.complexifiedLyapunov_almostMathieu_neg_symm`,
  `PaperLib.Dynamics.AvilaCocycle.herman_complexified_lower_bound`,
  `PaperLib.Dynamics.AvilaCocycle.herman_real_slice_lower_bound`.
- `PaperLib.Dynamics.AvilaCocycle.almostMathieuAffineEnvelope_subcritical`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuAffineEnvelope_critical`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieuAffineEnvelope_supercritical`.
- `PaperLib.Dynamics.AvilaCocycle.AnalyticSL2Cocycle.lyapunov_pos_of_isUniformlyHyperbolic`,
  `PaperLib.Dynamics.AvilaCocycle.avila_nonhyperbolic_regime_classification`,
  `PaperLib.Dynamics.AvilaCocycle.almostMathieu_zero_isAlmostReducible`,
  `PaperLib.Dynamics.AvilaCocycle.not_isAlmostReducible_almostMathieu_of_one_le`.

## References

* M. R. Herman, *Une méthode pour minorer les exposants de Lyapounov et quelques exemples montrant
  le caractère local d'un théorème d'Arnold et de Moser sur le tore de dimension $2$*, Comment.
  Math. Helv. 58 (1983), no. 3, 453–502.
* J. Bourgain and S. Jitomirskaya, *Continuity of the Lyapunov exponent for quasiperiodic operators
  with analytic potential*, J. Statist. Phys. 108 (2002), no. 5–6, 1203–1218.
* A. Avila and S. Jitomirskaya, *Almost localization and almost reducibility*, J. Eur. Math. Soc.
  (JEMS) 12 (2010), no. 1, 93–131.
* A. Avila, *Global theory of one-frequency Schrödinger operators*, Acta Math. 215 (2015), no. 1,
  1–54.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace PaperLib.Dynamics.AvilaCocycle

/-! ### 1. Circle-Rotation Analytic $\mathrm{SL}(2, \mathbb{R})$-Cocycles and Envelopes -/

section CarriersAndCircleBridge

/-- Canonical carrier for a one-frequency analytic $\mathrm{SL}(2, \mathbb{R})$-cocycle over an
irrational rotation on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, extending holomorphically to the
horizontal strip $S_{\delta_0} = \{|\mathrm{Im}\, z| < \delta_0\}$. -/
structure AnalyticSL2Cocycle where
  /-- Irrational base rotation frequency $\alpha \in \mathbb{R} \setminus \mathbb{Q}$. -/
  freq : ℝ
  /-- Holomorphic strip half-width $\delta_0 > 0$. -/
  stripWidth : ℝ
  /-- Holomorphic $1$-periodic cocycle map $A : S_{\delta_0} \to \mathrm{SL}(2, \mathbb{C})$. -/
  stepMatrix : ℂ → SL2ℂ
  /-- Irrationality of the rotation frequency. -/
  irrational_freq : Irrational freq
  /-- Holomorphicity and $1$-periodicity on $S_{\delta_0}$. -/
  isAnalytic : TransferCocycle.IsAnalyticCocycle stripWidth stepMatrix
  /-- Real-slice $\mathrm{SL}(2, \mathbb{R})$ invariance along $\mathbb{R} \subset S_{\delta_0}$. -/
  hasRealSlice : TransferCocycle.HasRealSlice stepMatrix

/-- Strict positivity $\delta_0 > 0$ of the analytic strip width. -/
theorem AnalyticSL2Cocycle.stripWidth_pos (C : AnalyticSL2Cocycle) : 0 < C.stripWidth :=
  (TransferCocycle.isAnalyticCocycle_iff.mp C.isAnalytic).1

/-- Base circle rotation $x \mapsto \alpha + x$ on `UnitAddCircle` (`AddCircle (1 : ℝ)`). -/
@[expose] noncomputable def AnalyticSL2Cocycle.circleRotation (C : AnalyticSL2Cocycle)
    (x : UnitAddCircle) : UnitAddCircle :=
  (C.freq : UnitAddCircle) + x

/-- Topological minimality bridge to `PaperLib.Dynamics.Circle.OrderCocycle`: the integer
rotation orbit $\{n\alpha \bmod 1 : n \in \mathbb{Z}\}$ is dense in `UnitAddCircle`. -/
theorem AnalyticSL2Cocycle.denseRange_circleOrbit (C : AnalyticSL2Cocycle) :
    DenseRange (fun n : ℤ ↦ n • (C.freq : UnitAddCircle)) :=
  UnitAddCircle.denseRange_zsmul_coe_iff.mpr C.irrational_freq

/-- $n$-step holomorphic cocycle product $A_n(z) = A(z + (n-1)\alpha) \cdots A(z)$. -/
@[expose] def AnalyticSL2Cocycle.cocycleProd (C : AnalyticSL2Cocycle) (n : ℕ) (z : ℂ) : SL2ℂ :=
  TransferCocycle.complexIterate C.freq C.stepMatrix n z

@[simp]
theorem AnalyticSL2Cocycle.cocycleProd_zero (C : AnalyticSL2Cocycle) (z : ℂ) :
    C.cocycleProd 0 z = 1 :=
  TransferCocycle.complexIterate_zero C.freq C.stepMatrix z

@[simp]
theorem AnalyticSL2Cocycle.cocycleProd_succ (C : AnalyticSL2Cocycle) (n : ℕ) (z : ℂ) :
    C.cocycleProd (n + 1) z = C.stepMatrix (z + (n : ℂ) * (C.freq : ℂ)) * C.cocycleProd n z :=
  TransferCocycle.complexIterate_succ C.freq C.stepMatrix n z

/-- Additive cocycle identity $A_{m+n}(z) = A_m(z + n\alpha)\, A_n(z)$. -/
theorem AnalyticSL2Cocycle.cocycleProd_add (C : AnalyticSL2Cocycle) (m n : ℕ) (z : ℂ) :
    C.cocycleProd (m + n) z =
      C.cocycleProd m (z + (n : ℂ) * (C.freq : ℂ)) * C.cocycleProd n z :=
  TransferCocycle.complexIterate_add C.freq C.stepMatrix m n z

/-- Phase-complexified Lyapunov exponent $L(\varepsilon) = L(\alpha, A(\cdot + i\varepsilon))$. -/
@[expose] noncomputable def AnalyticSL2Cocycle.lyapunovAt (C : AnalyticSL2Cocycle) (ε : ℝ) : ℝ :=
  TransferCocycle.complexifiedLyapunov C.freq C.stepMatrix ε

theorem AnalyticSL2Cocycle.lyapunovAt_apply (C : AnalyticSL2Cocycle) (ε : ℝ) :
    C.lyapunovAt ε = TransferCocycle.complexifiedLyapunov C.freq C.stepMatrix ε := rfl

/-- Avila's normalized right-derivative acceleration $\omega(\alpha, A_\varepsilon)$. -/
@[expose] noncomputable def AnalyticSL2Cocycle.accelAt (C : AnalyticSL2Cocycle) (ε : ℝ) : ℝ :=
  TransferCocycle.acceleration C.freq C.stepMatrix ε

theorem AnalyticSL2Cocycle.accelAt_apply (C : AnalyticSL2Cocycle) (ε : ℝ) :
    C.accelAt ε = TransferCocycle.acceleration C.freq C.stepMatrix ε := rfl

/-- Bundled convex, even, integer-slope complexified Lyapunov envelope associated with an
`AnalyticSL2Cocycle`. -/
structure ComplexifiedLyapunovEnvelope where
  /-- Underlying one-frequency analytic $\mathrm{SL}(2, \mathbb{R})$-cocycle. -/
  cocycle : AnalyticSL2Cocycle
  /-- Integer-valued quantized acceleration map $\varepsilon \mapsto \omega(\varepsilon) \in
  \mathbb{Z}$. -/
  quantizedSlope : ℝ → ℤ
  /-- Convexity of $\varepsilon \mapsto L(\varepsilon)$ on $(-\delta_0, \delta_0)$. -/
  convex_lyapunov :
    ConvexOn ℝ (Ioo (-cocycle.stripWidth) cocycle.stripWidth) cocycle.lyapunovAt
  /-- Schwarz-reflection even symmetry $L(-\varepsilon) = L(\varepsilon)$ on
  $(-\delta_0, \delta_0)$. -/
  even_lyapunov :
    ∀ ε ∈ Ioo (-cocycle.stripWidth) cocycle.stripWidth,
      cocycle.lyapunovAt (-ε) = cocycle.lyapunovAt ε
  /-- Exact quantization $\omega(\alpha, A_\varepsilon) = \mathrm{quantizedSlope}(\varepsilon) \in
  \mathbb{Z}$ on $(-\delta_0, \delta_0)$. -/
  quantized_accel :
    ∀ ε ∈ Ioo (-cocycle.stripWidth) cocycle.stripWidth,
      cocycle.accelAt ε = (quantizedSlope ε : ℝ)

/-- Canonical construction of the `ComplexifiedLyapunovEnvelope` of any `AnalyticSL2Cocycle` under
standard Lean axioms via subharmonic convexity, Schwarz reflection, and Avila's quantization of
acceleration. -/
noncomputable def AnalyticSL2Cocycle.toComplexifiedEnvelope (C : AnalyticSL2Cocycle) :
    ComplexifiedLyapunovEnvelope where
  cocycle := C
  quantizedSlope ε :=
    if hε : ε ∈ Ioo (-C.stripWidth) C.stripWidth then
      Classical.choose
        (PaperLib.Dynamics.avila_quantizationOfAcceleration C.irrational_freq C.isAnalytic hε)
    else 0
  convex_lyapunov := C.isAnalytic.convexOn_complexifiedLyapunov C.freq
  even_lyapunov _ hε := C.isAnalytic.complexifiedLyapunov_neg C.freq C.hasRealSlice hε
  quantized_accel ε hε := by
    rw [AnalyticSL2Cocycle.accelAt_apply]
    have hchoose :
        (if h : ε ∈ Ioo (-C.stripWidth) C.stripWidth then
          Classical.choose
            (PaperLib.Dynamics.avila_quantizationOfAcceleration C.irrational_freq C.isAnalytic h)
        else 0) =
          Classical.choose
            (PaperLib.Dynamics.avila_quantizationOfAcceleration
              C.irrational_freq C.isAnalytic hε) := by
      simp [hε]
    rw [hchoose]
    exact Classical.choose_spec
      (PaperLib.Dynamics.avila_quantizationOfAcceleration C.irrational_freq C.isAnalytic hε)

@[simp]
theorem AnalyticSL2Cocycle.toComplexifiedEnvelope_cocycle (C : AnalyticSL2Cocycle) :
    C.toComplexifiedEnvelope.cocycle = C := by
  dsimp [AnalyticSL2Cocycle.toComplexifiedEnvelope]

end CarriersAndCircleBridge

/-! ### 2. Polynomial Transfer Lift and Herman's Subharmonic Lower Bound -/

section HermanSubharmonicLowerBound

/-- Raw $2 \times 2$ Almost Mathieu Schrödinger transfer matrix
$S_{\lambda, E}(z) = \begin{pmatrix} E - 2\lambda\cos(2\pi z) & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] noncomputable def almostMathieuStepMatrix (lam : ℝ) (E z : ℂ) : Mat2ℂ :=
  Matrix.of ![![E - (2 * lam : ℂ) * Complex.cos (2 * Real.pi * z), -1], ![1, 0]]

/-- **Symplectic Unit Determinant Identity** $\det S_{\lambda, E}(z) = 1$ for all $\lambda \in
\mathbb{R}$ and $E, z \in \mathbb{C}$. -/
@[simp]
theorem det_almostMathieuStepMatrix (lam : ℝ) (E z : ℂ) :
    (almostMathieuStepMatrix lam E z).det = 1 := by
  rw [almostMathieuStepMatrix, Matrix.det_fin_two]
  simp

/-- Exact matrix agreement between `PaperLib.Dynamics.almostMathieuCocycle` and
`almostMathieuStepMatrix`. -/
theorem coe_almostMathieuCocycle_eq_stepMatrix (lam : ℝ) (E z : ℂ) :
    ((PaperLib.Dynamics.almostMathieuCocycle lam E z : SL2ℂ) : Mat2ℂ) =
      almostMathieuStepMatrix lam E z := by
  rw [PaperLib.Dynamics.almostMathieuCocycle_def, PaperLib.Dynamics.coe_qpSchrodingerCocycle,
    PaperLib.Dynamics.almostMathieuPotentialFun_apply, almostMathieuStepMatrix]

/-- Holomorphic polynomial transfer matrix lift
$B_{\lambda, E}(w) = \begin{pmatrix} E w - \lambda(w^2 + 1) & -w \\ w & 0 \end{pmatrix}$ clearing
the $w^{-1}$ pole of $2\cos(2\pi z) = w + w^{-1}$ along $w = e^{2\pi i z}$. -/
@[expose] def almostMathieuPolyTransfer (lam : ℝ) (E w : ℂ) : Mat2ℂ :=
  Matrix.of ![![E * w - (lam : ℂ) * (w ^ 2 + 1), -w], ![w, 0]]

/-- **Origin Evaluation of One-Step Polynomial Transfer Matrix**:
$B_{\lambda, E}(0) = \begin{pmatrix} -\lambda & 0 \\ 0 & 0 \end{pmatrix}$. -/
@[simp]
theorem almostMathieuPolyTransfer_zero (lam : ℝ) (E : ℂ) :
    almostMathieuPolyTransfer lam E 0 = Matrix.of ![![(-lam : ℂ), 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [almostMathieuPolyTransfer]

/-- $n$-step rotated polynomial transfer matrix product
$B_n(w) = B_{\lambda, E}(e^{2\pi i (n-1)\alpha} w) \cdots B_{\lambda, E}(w)$. -/
@[expose] noncomputable def almostMathieuPolyIter (α lam : ℝ) (E : ℂ) : ℕ → ℂ → Mat2ℂ
  | 0, _ => 1
  | n + 1, w =>
    almostMathieuPolyTransfer lam E
      (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) *
      almostMathieuPolyIter α lam E n w

@[simp]
theorem almostMathieuPolyIter_zero_step (α lam : ℝ) (E w : ℂ) :
    almostMathieuPolyIter α lam E 0 w = 1 := rfl

@[simp]
theorem almostMathieuPolyIter_succ_step (α lam : ℝ) (E : ℂ) (n : ℕ) (w : ℂ) :
    almostMathieuPolyIter α lam E (n + 1) w =
      almostMathieuPolyTransfer lam E
        (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) *
        almostMathieuPolyIter α lam E n w := rfl

private lemma almostMathieuPolyIter_eq_amoPolyProd (α lam : ℝ) (E : ℂ) (n : ℕ) (w : ℂ) :
    almostMathieuPolyIter α lam E n w = Dynamics.amoPolyProd α lam E n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [almostMathieuPolyIter_succ_step, Dynamics.amoPolyProd_succ, ih]
    rfl

/-- **Exact Origin Power Evaluation of $n$-Step Polynomial Transfer Products**: for every $n \ge 1$,
$B_n(0) = \begin{pmatrix} (-\lambda)^n & 0 \\ 0 & 0 \end{pmatrix}$. -/
theorem almostMathieuPolyIter_zero_eval (α lam : ℝ) (E : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    almostMathieuPolyIter α lam E n 0 = Matrix.of ![![(-lam : ℂ) ^ n, 0], ![0, 0]] := by
  have hn0 : n ≠ 0 := by omega
  rw [almostMathieuPolyIter_eq_amoPolyProd, Dynamics.amoPolyProd_zero_apply]
  simp [hn0]

/-- Cosine-evenness phase reflection $A_{\lambda, E}(-z) = A_{\lambda, E}(z)$ valid for all
$\lambda \in \mathbb{R}$ and arbitrary complex energies $E \in \mathbb{C}$. -/
theorem almostMathieuCocycle_neg (lam : ℝ) (E z : ℂ) :
    PaperLib.Dynamics.almostMathieuCocycle lam E (-z) =
      PaperLib.Dynamics.almostMathieuCocycle lam E z := by
  apply Subtype.ext
  rw [coe_almostMathieuCocycle_eq_stepMatrix, coe_almostMathieuCocycle_eq_stepMatrix]
  dsimp [almostMathieuStepMatrix]
  rw [show 2 * (Real.pi : ℂ) * (-z) = -(2 * Real.pi * z) by ring, Complex.cos_neg]

private lemma complexIterate_almostMathieu_neg (α lam : ℝ) (E : ℂ) (n : ℕ) (z : ℂ) :
    TransferCocycle.complexIterate (-α) (PaperLib.Dynamics.almostMathieuCocycle lam E) n (-z) =
      TransferCocycle.complexIterate α (PaperLib.Dynamics.almostMathieuCocycle lam E) n z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TransferCocycle.complexIterate_succ, TransferCocycle.complexIterate_succ, ih]
    congr 1
    rw [show -z + (n : ℂ) * ((-α : ℝ) : ℂ) = -(z + (n : ℂ) * (α : ℂ)) by push_cast; ring,
      almostMathieuCocycle_neg]

/-- **Cosine-Evenness Complexified Lyapunov Symmetry for Arbitrary Complex Energy $E \in
\mathbb{C}$**: $L(-\alpha, A_{\lambda, E, -\varepsilon}) = L(\alpha, A_{\lambda, E, \varepsilon})$
without requiring `HasRealSlice` (even when $\mathrm{Im}\, E \ne 0$). -/
theorem complexifiedLyapunov_almostMathieu_neg_symm (α lam : ℝ) (E : ℂ) (ε : ℝ) :
    TransferCocycle.complexifiedLyapunov (-α)
        (PaperLib.Dynamics.almostMathieuCocycle lam E) (-ε) =
      TransferCocycle.complexifiedLyapunov α
        (PaperLib.Dynamics.almostMathieuCocycle lam E) ε := by
  rw [TransferCocycle.complexifiedLyapunov_apply, TransferCocycle.complexifiedLyapunov_apply,
    TransferCocycle.qpLyapunov_def, TransferCocycle.qpLyapunov_def]
  congr 1; ext y; simp only [mem_image, mem_Ici]
  suffices h_int : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate (-α)
        (TransferCocycle.complexifiedSlice
          (PaperLib.Dynamics.almostMathieuCocycle lam E) (-ε))
        (n : ℤ) x : Mat2ℂ)‖) =
      (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (PaperLib.Dynamics.almostMathieuCocycle lam E) ε)
        (n : ℤ) x : Mat2ℂ)‖) by
    constructor <;> rintro ⟨n, hn, rfl⟩ <;> exact ⟨n, hn, by rw [h_int n]⟩
  intro n
  have hv := PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun
    (by positivity : (0 : ℝ) < |ε| + 1) lam
  have hA : TransferCocycle.IsAnalyticCocycle (|ε| + 1)
      (PaperLib.Dynamics.almostMathieuCocycle lam E) := by
    rw [PaperLib.Dynamics.almostMathieuCocycle_def]
    exact PaperLib.Dynamics.isAnalyticCocycle_qpSchrodingerCocycle hv E
  have hneg_mem : -ε ∈ Ioo (-(|ε| + 1)) (|ε| + 1) := by
    rw [mem_Ioo]; constructor <;> linarith [neg_le_abs ε, le_abs_self ε]
  let φ : ℝ → ℝ := fun x ↦ Real.log ‖(TransferCocycle.qpIterate (-α)
    (TransferCocycle.complexifiedSlice (PaperLib.Dynamics.almostMathieuCocycle lam E) (-ε))
    (n : ℤ) x : Mat2ℂ)‖
  have hφ_per : Function.Periodic φ 1 := fun x ↦ by
    dsimp only [φ]
    rw [TransferCocycle.qpIterate_complexifiedSlice_natCast,
      TransferCocycle.qpIterate_complexifiedSlice_natCast]
    have hper1 : ∀ k : ℕ, ∀ z ∈ TransferCocycle.horizontalStrip (|ε| + 1),
        TransferCocycle.complexIterate (-α)
            (PaperLib.Dynamics.almostMathieuCocycle lam E) k (z + 1) =
          TransferCocycle.complexIterate (-α)
            (PaperLib.Dynamics.almostMathieuCocycle lam E) k z := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro z hz
        have hstrip :
            z + (k : ℂ) * ((-α : ℝ) : ℂ) ∈ TransferCocycle.horizontalStrip (|ε| + 1) := by
          simpa [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_neg] using
            TransferCocycle.add_ofReal_mem_horizontalStrip hz ((k : ℝ) * (-α))
        rw [TransferCocycle.complexIterate_succ, TransferCocycle.complexIterate_succ, ih z hz,
          show z + 1 + (k : ℂ) * ((-α : ℝ) : ℂ) =
            (z + (k : ℂ) * ((-α : ℝ) : ℂ)) + 1 by ring,
          (TransferCocycle.isAnalyticCocycle_iff.mp hA).2.2 _ hstrip]
    rw [show (((x + 1 : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) =
        ((x : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) + 1 by push_cast; ring,
      hper1 n _ (TransferCocycle.slice_mem_horizontalStrip hneg_mem x)]
  have hpt : ∀ x : ℝ,
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (PaperLib.Dynamics.almostMathieuCocycle lam E) ε)
        (n : ℤ) x : Mat2ℂ)‖ = φ (-x) := fun x ↦ by
    dsimp only [φ]
    rw [TransferCocycle.qpIterate_complexifiedSlice_natCast,
      TransferCocycle.qpIterate_complexifiedSlice_natCast,
      show ((-x : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I =
        -((x : ℂ) + (ε : ℂ) * Complex.I) by push_cast; ring,
      complexIterate_almostMathieu_neg]
  change (∫ x in (0 : ℝ)..1, φ x) =
    ∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α
      (TransferCocycle.complexifiedSlice (PaperLib.Dynamics.almostMathieuCocycle lam E) ε)
      (n : ℤ) x : Mat2ℂ)‖
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hshift : (∫ x in (-1 : ℝ)..0, φ x) = ∫ x in (0 : ℝ)..1, φ x := by
    simpa only [neg_add_cancel, zero_add] using hφ_per.intervalIntegral_add_eq (-1) 0
  exact hshift.symm

private lemma herman_one_sided_ge (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (E : ℂ) (t : ℝ) :
    Real.log |lam| + 2 * Real.pi * t ≤
      TransferCocycle.complexifiedLyapunov α
        (PaperLib.Dynamics.almostMathieuCocycle lam E) t := by
  have hv := PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun
    (by positivity : (0 : ℝ) < |t| + 1) lam
  have hA := PaperLib.Dynamics.isAnalyticCocycle_qpSchrodingerCocycle hv E
  have ht_mem : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := abs_lt.mp (by linarith)
  rw [PaperLib.Dynamics.almostMathieuCocycle_def, TransferCocycle.complexifiedLyapunov_apply]
  refine ge_of_tendsto (TransferCocycle.tendsto_qpLyapunov α
    (hA.continuous_complexifiedSlice ht_mem) (hA.periodic_complexifiedSlice ht_mem)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let R : ℝ := Real.exp (-2 * Real.pi * t)
  have hR_pos : 0 < R := Real.exp_pos _
  let g : ℂ → ℂ := fun w ↦ almostMathieuPolyIter α lam E n w 0 0
  have hg_eq : g = fun w ↦ Dynamics.amoPolyProd α lam E n w 0 0 :=
    funext fun w ↦
      congrArg (fun M : Mat2ℂ ↦ M 0 0) (almostMathieuPolyIter_eq_amoPolyProd α lam E n w)
  have hg_ana : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) |R|) := by
    rw [hg_eq]
    exact (Dynamics.analyticOnNhd_amoPolyProd_entry α lam E n 0 0).mono (subset_univ _)
  have hg0 : g 0 = (-lam : ℂ) ^ n := by
    dsimp [g]; rw [almostMathieuPolyIter_zero_eval α lam E hn]; simp
  have hg0_ne : g 0 ≠ 0 := by
    rw [hg0]; exact pow_ne_zero n (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam))
  have hjensen := hg_ana.circleAverage_log_norm hg0_ne
  have hsum_nonneg : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor g (closedBall (0 : ℂ) |R|) u *
      Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |R|
    · by_cases hu0 : u = 0
      · subst hu0
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_ana hu,
          (hg_ana 0 hu).analyticOrderAt_eq_zero.mpr hg0_ne]
        simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_ana u) ?_
        rw [zero_sub, norm_neg]
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hu_le : ‖u‖ ≤ R := by
          simpa [mem_closedBall, dist_zero_right, abs_of_pos hR_pos] using hu
        exact Real.log_nonneg ((le_mul_inv_iff₀ hu_pos).mpr (by simpa using hu_le))
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
  have havg_ge : (n : ℝ) * Real.log |lam| ≤ Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R := by
    have hlog0 : Real.log ‖g 0‖ = (n : ℝ) * Real.log |lam| := by
      rw [hg0, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.log_pow]
    linarith [hjensen, hsum_nonneg]
  have hcircle : ∀ x : ℝ, circleMap (0 : ℂ) R (2 * Real.pi * x) =
      Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (t : ℂ) * Complex.I)) := fun x ↦ by
    rw [circleMap, zero_add, show (R : ℂ) = Complex.exp ((-2 * Real.pi * t : ℝ) : ℂ) by
      simp [R, Complex.ofReal_exp], ← Complex.exp_add]
    congr 1
    have hI2 : (2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) =
        -(2 * (Real.pi : ℂ) * (t : ℂ)) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)
          = (2 * (Real.pi : ℂ) * (t : ℂ)) * (Complex.I ^ 2) := by ring
        _ = -(2 * (Real.pi : ℂ) * (t : ℂ)) := by rw [Complex.I_sq]; ring
    rw [mul_add, hI2]; push_cast; ring
  have havg_le : Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R ≤
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice
            (PaperLib.Dynamics.qpSchrodingerCocycle E
              (PaperLib.Dynamics.almostMathieuPotentialFun lam)) t)
          (n : ℤ) x : Mat2ℂ)‖) - 2 * Real.pi * (n : ℝ) * t := by
    have hint_g : CircleIntegrable (fun w ↦ Real.log ‖g w‖) 0 R :=
      (hg_ana.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    let F : ℝ → ℝ := fun x ↦
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice
          (PaperLib.Dynamics.qpSchrodingerCocycle E
            (PaperLib.Dynamics.almostMathieuPotentialFun lam)) t)
        (n : ℤ) x : Mat2ℂ)‖ - 2 * Real.pi * (n : ℝ) * t
    have hF_cont : Continuous F :=
      (TransferCocycle.continuous_log_norm_qpIterate α
        (hA.continuous_complexifiedSlice ht_mem) n).sub continuous_const
    have havg_eq : Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R =
        ∫ x in (0 : ℝ)..1, Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) + (t : ℂ) * Complex.I)))‖ := by
      rw [Real.circleAverage_def, smul_eq_mul]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun θ : ℝ ↦ Real.log ‖g (circleMap 0 R θ)‖) (a := 0) (b := 1) Real.two_pi_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hcircle x]
    have hsub_ae : ∀ᵐ (x : ℝ) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)),
        Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ F x := by
      have hzeros : (volume : Measure ℝ) {θ : ℝ | g (circleMap 0 R θ) = 0} = 0 := by
        have hfin : ({z ∈ sphere (0 : ℂ) |R| | g z = 0}).Finite := by
          have hdiv := (MeromorphicOn.divisor g (closedBall (0 : ℂ) |R|)).finiteSupport
            (isCompact_closedBall 0 |R|)
          refine hdiv.subset fun z ⟨hzs, hz0⟩ ↦ ?_
          have hzb : z ∈ closedBall (0 : ℂ) |R| := sphere_subset_closedBall hzs
          simp only [Function.mem_support, ne_eq,
            MeromorphicOn.AnalyticOnNhd.divisor_apply hg_ana hzb]
          have hnot_top : analyticOrderAt g z ≠ ⊤ := fun htop ↦
            hg0_ne (hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_closedBall (0 : ℂ) |R|).isPreconnected hzb
              (analyticOrderAt_eq_top.mp htop) (mem_closedBall_self (abs_nonneg R)))
          have hne0 : analyticOrderAt g z ≠ 0 := by
            rw [ne_eq, (hg_ana z hzb).analyticOrderAt_eq_zero]
            exact not_not.mpr hz0
          rcases ENat.ne_top_iff_exists.mp hnot_top with ⟨k, hk⟩
          have hk0 : k ≠ 0 := fun h0 ↦ hne0 (by rw [← hk, h0]; rfl)
          rw [← hk]; simpa using hk0
        have hpre := (hfin.countable.preimage_circleMap (0 : ℂ) hR_pos.ne').measure_zero volume
        refine measure_mono_null ?_ hpre
        intro θ hθ
        exact ⟨by simp [circleMap], hθ⟩
      have hzeros_x : (volume : Measure ℝ) {x : ℝ | g (Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) + (t : ℂ) * Complex.I))) = 0} = 0 := by
        have heq : {x : ℝ | g (Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) + (t : ℂ) * Complex.I))) = 0} =
            (fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' {θ : ℝ | g (circleMap 0 R θ) = 0} := by
          ext x; simp only [mem_ofPred_eq, mem_preimage, hcircle x]
        rw [heq]
        have hm := Measure.addHaar_preimage_smul (volume : Measure ℝ) (r := (2 * Real.pi : ℝ))
          Real.two_pi_pos.ne' {θ : ℝ | g (circleMap 0 R θ) = 0}
        simpa [smul_eq_mul, hzeros] using hm
      have hae_ne : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ),
          g (Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (t : ℂ) * Complex.I))) ≠ 0 := by
        rw [ae_iff]
        simpa only [Classical.not_not] using hzeros_x
      filter_upwards [ae_restrict_of_ae hae_ne] with x hgx
      set z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
      obtain ⟨θ, hθ⟩ := Dynamics.amoPolyProd_exp α lam E n z
      have hnorm_g : ‖g (Complex.exp (2 * Real.pi * Complex.I * z))‖ ≤
          Real.exp (-2 * Real.pi * (n : ℝ) * t) *
            ‖(TransferCocycle.complexIterate α
              (PaperLib.Dynamics.almostMathieuCocycle lam E) n z : Mat2ℂ)‖ := by
        calc ‖g (Complex.exp (2 * Real.pi * Complex.I * z))‖
            = ‖Dynamics.amoPolyProd α lam E n (Complex.exp (2 * Real.pi * Complex.I * z)) 0 0‖ := by
              rw [hg_eq]
          _ ≤ ‖Dynamics.amoPolyProd α lam E n (Complex.exp (2 * Real.pi * Complex.I * z))‖ :=
              Dynamics.norm_entry_le_l2_opNorm _ 0 0
          _ = ‖Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (2 * Real.pi * Complex.I * z) ^ n‖ *
                ‖(TransferCocycle.complexIterate α
                  (PaperLib.Dynamics.almostMathieuCocycle lam E) n z : Mat2ℂ)‖ := by
              rw [hθ, norm_smul]
          _ = Real.exp (-2 * Real.pi * (n : ℝ) * t) *
                ‖(TransferCocycle.complexIterate α
                  (PaperLib.Dynamics.almostMathieuCocycle lam E) n z : Mat2ℂ)‖ := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_exp,
                show (2 * (Real.pi : ℂ) * Complex.I * z).re = -2 * Real.pi * t by simp [z],
                ← Real.exp_nat_mul,
                show (n : ℝ) * (-2 * Real.pi * t) = -2 * Real.pi * (n : ℝ) * t by ring]
      have hlog := Real.log_le_log (norm_pos_iff.mpr hgx) hnorm_g
      rw [Real.log_mul (Real.exp_ne_zero _) (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)).ne', Real.log_exp,
        ← TransferCocycle.qpIterate_complexifiedSlice_natCast α
          (PaperLib.Dynamics.almostMathieuCocycle lam E) t n x,
        PaperLib.Dynamics.almostMathieuCocycle_def] at hlog
      dsimp only [F]; linarith
    have hint_lhs : IntegrableOn (fun x : ℝ ↦ Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
        ((x : ℂ) + (t : ℂ) * Complex.I)))‖) (Ioc 0 1) volume := by
      have hci : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖g (circleMap 0 R θ)‖) volume 0
          (2 * Real.pi) := hint_g
      have hsc := hci.comp_mul_left (c := 2 * Real.pi)
      simp only [zero_div, div_self Real.two_pi_pos.ne'] at hsc
      have heq : (fun x : ℝ ↦ Real.log ‖g (circleMap 0 R (2 * Real.pi * x))‖) =
          fun x : ℝ ↦ Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) + (t : ℂ) * Complex.I)))‖ := funext fun x ↦ by rw [hcircle x]
      rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hsc
      exact hsc
    rw [havg_eq]
    have hmono := integral_mono_ae hint_lhs (hF_cont.intervalIntegrable 0 1).1 hsub_ae
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one] at hmono
    refine hmono.trans_eq ?_
    simp only [F, intervalIntegral.integral_sub
      ((TransferCocycle.continuous_log_norm_qpIterate α
        (hA.continuous_complexifiedSlice ht_mem) n).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hcomb : (n : ℝ) * (Real.log |lam| + 2 * Real.pi * t) ≤
      ∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice
            (PaperLib.Dynamics.qpSchrodingerCocycle E
              (PaperLib.Dynamics.almostMathieuPotentialFun lam)) t)
          (n : ℤ) x : Mat2ℂ)‖ := by linarith
  rw [le_div_iff₀ hn_pos]; simpa [mul_comm] using hcomb

/-- **Herman's Universal Complexified Subharmonic Lower Bound** (Herman 1983, *Comment. Math.
Helv.* 58, 453–502): for every frequency $\alpha \in \mathbb{R}$, nonzero coupling
$\lambda \in \mathbb{R} \setminus \{0\}$, complex energy $E \in \mathbb{C}$, and imaginary shift
$\varepsilon \in \mathbb{R}$,
$L(\alpha, A_{\lambda, E, \varepsilon}) \ge \max(0, \log|\lambda| + 2\pi|\varepsilon|)$. -/
theorem herman_complexified_lower_bound (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (E : ℂ) (ε : ℝ) :
    max 0 (Real.log |lam| + 2 * Real.pi * |ε|) ≤
      TransferCocycle.complexifiedLyapunov α
        (PaperLib.Dynamics.almostMathieuCocycle lam E) ε := by
  refine max_le (TransferCocycle.qpLyapunov_nonneg α _) ?_
  rcases le_or_gt 0 ε with hge | hlt
  · rw [abs_of_nonneg hge]
    exact herman_one_sided_ge α hlam E ε
  · rw [abs_of_neg hlt, ← complexifiedLyapunov_almostMathieu_neg_symm α lam E ε]
    exact herman_one_sided_ge (-α) hlam E (-ε)

/-- **Herman's Real-Slice Lower Bound**: for every $\alpha \in \mathbb{R}$, $\lambda \ne 0$, and
$E \in \mathbb{C}$, $L(\alpha, A_{\lambda, E, 0}) \ge \max(0, \log|\lambda|)$. -/
theorem herman_real_slice_lower_bound (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (E : ℂ) :
    max 0 (Real.log |lam|) ≤
      TransferCocycle.complexifiedLyapunov α (PaperLib.Dynamics.almostMathieuCocycle lam E) 0 := by
  simpa using herman_complexified_lower_bound α hlam E 0

end HermanSubharmonicLowerBound

/-! ### 3. Concrete Almost Mathieu Piecewise-Affine Phase-Transition Witness -/

section PiecewiseAffinePhaseTransition

/-- Explicit piecewise-affine complexified Lyapunov envelope
$f_\lambda(\varepsilon) = \max(0, \log|\lambda| + 2\pi|\varepsilon|)$ governing the Almost Mathieu
spectrum across all coupling regimes $\lambda \ne 0$. -/
@[expose] noncomputable def almostMathieuAffineEnvelope (lam ε : ℝ) : ℝ :=
  max 0 (Real.log |lam| + 2 * Real.pi * |ε|)

theorem almostMathieuAffineEnvelope_apply (lam ε : ℝ) :
    almostMathieuAffineEnvelope lam ε = max 0 (Real.log |lam| + 2 * Real.pi * |ε|) := rfl

/-- Normalized right-hand derivative operator $(2\pi)^{-1} f'_+(\varepsilon)$ matching
`TransferCocycle.acceleration`. -/
@[expose] noncomputable def normalizedRightSlope (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * limUnder (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ (f (ε + h) - f ε) / h)

/-- **Subcritical Regime ($0 < |\lambda| < 1$) of `almostMathieuAffineEnvelope`**:
$f_\lambda(0) = 0$, $f_\lambda$ vanishes identically on the nondegenerate flat plateau
$|\varepsilon| \le -\log|\lambda|/(2\pi) > 0$, has normalized right-slope $0$ at $\varepsilon = 0$,
and jumps to quantized integer slope $1$ for $\varepsilon > -\log|\lambda|/(2\pi)$. -/
theorem almostMathieuAffineEnvelope_subcritical {lam : ℝ} (hpos : 0 < |lam|) (hlt : |lam| < 1) :
    almostMathieuAffineEnvelope lam 0 = 0 ∧
    0 < -Real.log |lam| / (2 * Real.pi) ∧
    (∀ ε : ℝ, |ε| ≤ -Real.log |lam| / (2 * Real.pi) → almostMathieuAffineEnvelope lam ε = 0) ∧
    normalizedRightSlope (almostMathieuAffineEnvelope lam) 0 = 0 ∧
    (∀ ε : ℝ, -Real.log |lam| / (2 * Real.pi) < ε →
      normalizedRightSlope (almostMathieuAffineEnvelope lam) ε = 1) := by
  have hlog_neg : Real.log |lam| < 0 := Real.log_neg hpos hlt
  set η : ℝ := -Real.log |lam| / (2 * Real.pi)
  have hη_pos : 0 < η := div_pos (neg_pos.mpr hlog_neg) Real.two_pi_pos
  have hplateau : ∀ ε : ℝ, |ε| ≤ η → almostMathieuAffineEnvelope lam ε = 0 := fun ε hε ↦ by
    rw [almostMathieuAffineEnvelope_apply, max_eq_left_iff]
    have hmul := mul_le_mul_of_nonneg_left hε Real.two_pi_pos.le
    have hcancel : 2 * Real.pi * η = -Real.log |lam| := by
      dsimp [η]; exact mul_div_cancel₀ _ Real.two_pi_pos.ne'
    linarith
  have hf0 : almostMathieuAffineEnvelope lam 0 = 0 := hplateau 0 (by simp [hη_pos.le])
  refine ⟨hf0, hη_pos, hplateau, ?_, fun ε hε ↦ ?_⟩
  · rw [normalizedRightSlope]
    have hev : (fun h : ℝ ↦ (almostMathieuAffineEnvelope lam (0 + h) -
        almostMathieuAffineEnvelope lam 0) / h) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with h hh
      rw [zero_add, hf0, hplateau h (by rw [abs_of_pos hh.1]; exact hh.2.le), sub_zero, zero_div]
    rw [Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' hev.symm), mul_zero]
  · rw [normalizedRightSlope]
    have hε_pos : 0 < ε := hη_pos.trans hε
    have hlin_pos : 0 < Real.log |lam| + 2 * Real.pi * ε := by
      have hmul := mul_lt_mul_of_pos_left hε Real.two_pi_pos
      have hcancel : 2 * Real.pi * η = -Real.log |lam| := by
        dsimp [η]; exact mul_div_cancel₀ _ Real.two_pi_pos.ne'
      linarith
    have hfε : almostMathieuAffineEnvelope lam ε = Real.log |lam| + 2 * Real.pi * ε := by
      rw [almostMathieuAffineEnvelope_apply, abs_of_pos hε_pos, max_eq_right hlin_pos.le]
    have hev : (fun h : ℝ ↦ (almostMathieuAffineEnvelope lam (ε + h) -
        almostMathieuAffineEnvelope lam ε) / h) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 2 * Real.pi := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hpos_eh : 0 < ε + h := by linarith
      have hlin_eh : 0 ≤ Real.log |lam| + 2 * Real.pi * (ε + h) := by
        nlinarith [Real.two_pi_pos]
      rw [almostMathieuAffineEnvelope_apply, abs_of_pos hpos_eh, max_eq_right hlin_eh, hfε]
      field_simp [hh.ne']; ring
    rw [Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' hev.symm),
      inv_mul_cancel₀ Real.two_pi_pos.ne']

/-- **Critical Regime ($|\lambda| = 1$) of `almostMathieuAffineEnvelope`**:
$f_\lambda(0) = 0$, $f_\lambda(\varepsilon) = 2\pi|\varepsilon| > 0$ for all $\varepsilon \ne 0$,
and the normalized right-slope at the critical corner $\varepsilon = 0$ equals $1$. -/
theorem almostMathieuAffineEnvelope_critical {lam : ℝ} (hcrit : |lam| = 1) :
    almostMathieuAffineEnvelope lam 0 = 0 ∧
    (∀ ε : ℝ, almostMathieuAffineEnvelope lam ε = 2 * Real.pi * |ε|) ∧
    (∀ ε : ℝ, ε ≠ 0 → 0 < almostMathieuAffineEnvelope lam ε) ∧
    normalizedRightSlope (almostMathieuAffineEnvelope lam) 0 = 1 := by
  have hformula : ∀ ε : ℝ, almostMathieuAffineEnvelope lam ε = 2 * Real.pi * |ε| := fun ε ↦ by
    rw [almostMathieuAffineEnvelope_apply, hcrit, Real.log_one, zero_add,
      max_eq_right (mul_nonneg Real.two_pi_pos.le (abs_nonneg ε))]
  refine ⟨by rw [hformula 0, abs_zero, mul_zero], hformula, fun ε hε ↦ ?_, ?_⟩
  · rw [hformula ε]; exact mul_pos Real.two_pi_pos (abs_pos.mpr hε)
  · rw [normalizedRightSlope]
    have hev : (fun h : ℝ ↦ (almostMathieuAffineEnvelope lam (0 + h) -
        almostMathieuAffineEnvelope lam 0) / h) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 2 * Real.pi := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [hformula (0 + h), hformula 0, zero_add, abs_zero, mul_zero, sub_zero, abs_of_pos hh,
        mul_div_assoc, div_self hh.ne', mul_one]
    rw [Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' hev.symm),
      inv_mul_cancel₀ Real.two_pi_pos.ne']

/-- **Supercritical Regime ($|\lambda| > 1$) of `almostMathieuAffineEnvelope`**:
$f_\lambda(0) = \log|\lambda| > 0$, $f_\lambda(\varepsilon) = \log|\lambda| + 2\pi|\varepsilon|$
everywhere, and the normalized right-slope at $\varepsilon = 0$ equals $1$. -/
theorem almostMathieuAffineEnvelope_supercritical {lam : ℝ} (hsup : 1 < |lam|) :
    almostMathieuAffineEnvelope lam 0 = Real.log |lam| ∧
    0 < almostMathieuAffineEnvelope lam 0 ∧
    (∀ ε : ℝ, almostMathieuAffineEnvelope lam ε = Real.log |lam| + 2 * Real.pi * |ε|) ∧
    normalizedRightSlope (almostMathieuAffineEnvelope lam) 0 = 1 := by
  have hlog_pos : 0 < Real.log |lam| := Real.log_pos hsup
  have hformula : ∀ ε : ℝ,
      almostMathieuAffineEnvelope lam ε = Real.log |lam| + 2 * Real.pi * |ε| := fun ε ↦ by
    rw [almostMathieuAffineEnvelope_apply, max_eq_right]
    linarith [mul_nonneg Real.two_pi_pos.le (abs_nonneg ε)]
  have hf0 : almostMathieuAffineEnvelope lam 0 = Real.log |lam| := by
    rw [hformula 0, abs_zero, mul_zero, add_zero]
  refine ⟨hf0, hf0 ▸ hlog_pos, hformula, ?_⟩
  rw [normalizedRightSlope]
  have hev : (fun h : ℝ ↦ (almostMathieuAffineEnvelope lam (0 + h) -
      almostMathieuAffineEnvelope lam 0) / h) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 2 * Real.pi := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hformula (0 + h), hf0, zero_add, abs_of_pos hh]
    field_simp [hh.ne']; ring
  rw [Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' hev.symm),
    inv_mul_cancel₀ Real.two_pi_pos.ne']

-- Complete Almost Mathieu complexified Lyapunov phase-transition witness.
example :
    (∀ {α lam E : ℝ}, Irrational α → 0 < lam → E ∈ PaperLib.Dynamics.almostMathieuSpectrum lam α →
      ∀ ε : ℝ,
        TransferCocycle.complexifiedLyapunov α
            (PaperLib.Dynamics.almostMathieuCocycle lam (E : ℂ)) ε =
          almostMathieuAffineEnvelope lam ε) ∧
    (∀ {lam : ℝ}, 0 < |lam| → |lam| < 1 →
      almostMathieuAffineEnvelope lam 0 = 0 ∧
      (∀ ε : ℝ, |ε| ≤ -Real.log |lam| / (2 * Real.pi) → almostMathieuAffineEnvelope lam ε = 0) ∧
      normalizedRightSlope (almostMathieuAffineEnvelope lam) 0 = 0) ∧
    (∀ {lam : ℝ}, |lam| = 1 →
      almostMathieuAffineEnvelope lam 0 = 0 ∧
      normalizedRightSlope (almostMathieuAffineEnvelope lam) 0 = 1) ∧
    (∀ {lam : ℝ}, 1 < |lam| →
      almostMathieuAffineEnvelope lam 0 = Real.log |lam| ∧
      0 < almostMathieuAffineEnvelope lam 0 ∧
      normalizedRightSlope (almostMathieuAffineEnvelope lam) 0 = 1) := by
  refine ⟨fun {α lam E} hα hlam hE ε ↦ ?_,
    fun hpos hlt ↦ ⟨(almostMathieuAffineEnvelope_subcritical hpos hlt).1,
      (almostMathieuAffineEnvelope_subcritical hpos hlt).2.2.1,
      (almostMathieuAffineEnvelope_subcritical hpos hlt).2.2.2.1⟩,
    fun hcrit ↦ ⟨(almostMathieuAffineEnvelope_critical hcrit).1,
      (almostMathieuAffineEnvelope_critical hcrit).2.2.2⟩,
    fun hsup ↦ ⟨(almostMathieuAffineEnvelope_supercritical hsup).1,
      (almostMathieuAffineEnvelope_supercritical hsup).2.1,
      (almostMathieuAffineEnvelope_supercritical hsup).2.2.2⟩⟩
  rw [PaperLib.Dynamics.bourgainJitomirskayaAvila_almostMathieu_lyapunov hα hlam hE ε,
    almostMathieuAffineEnvelope_apply, abs_of_pos hlam, max_comm]

end PiecewiseAffinePhaseTransition

/-! ### 4. Global Regime Classification and Almost Mathieu Sharpness -/

section GlobalRegimesAndAlmostReducibility

/-- **Hyperbolic Lyapunov Positivity (Standard Lean Axioms)**: every uniformly hyperbolic
`AnalyticSL2Cocycle` has strictly positive real-slice Lyapunov exponent $L(0) > 0$. -/
theorem AnalyticSL2Cocycle.lyapunov_pos_of_isUniformlyHyperbolic (C : AnalyticSL2Cocycle)
    (huh : TransferCocycle.IsUniformlyHyperbolic C.freq
      (TransferCocycle.complexifiedSlice C.stepMatrix 0)) :
    0 < C.lyapunovAt 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-C.stripWidth) C.stripWidth :=
    ⟨neg_lt_zero.mpr C.stripWidth_pos, C.stripWidth_pos⟩
  rw [AnalyticSL2Cocycle.lyapunovAt_apply, TransferCocycle.complexifiedLyapunov_apply]
  exact huh.qpLyapunov_pos (C.isAnalytic.continuous_complexifiedSlice h0_mem)
    (C.isAnalytic.periodic_complexifiedSlice h0_mem)

private lemma affine_of_const_accel_on_Ico {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {a b c : ℝ}
    (ha : -δ₀ < a) (hab : a < b) (hb : b < δ₀)
    (hconst : ∀ t ∈ Ico a b, TransferCocycle.acceleration α A t = c) :
    ∀ t ∈ Ico a b, TransferCocycle.complexifiedLyapunov α A t =
      TransferCocycle.complexifiedLyapunov α A a + 2 * Real.pi * c * (t - a) := by
  let f := TransferCocycle.complexifiedLyapunov α A
  have hconv := hA.convexOn_complexifiedLyapunov α
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have ha_mem : a ∈ Ioo (-δ₀) δ₀ := ⟨ha, hab.trans hb⟩
  intro t ht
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

/-- **Unconditional Non-Hyperbolic $(L(0), \omega(0))$ Regime Classification (Standard Lean
Axioms)**: for any non-uniformly-hyperbolic `AnalyticSL2Cocycle`, quantization of acceleration and
subharmonic convexity classify supercriticality, subcriticality, and criticality purely in terms of
$(L(0), \omega(0))$:
- `IsSupercritical` $\iff L(0) > 0$;
- `IsSubcritical` $\iff L(0) = 0 \wedge \omega(0) = 0$;
- `IsCritical` $\iff L(0) = 0 \wedge \omega(0) \ge 1$. -/
theorem avila_nonhyperbolic_regime_classification (C : AnalyticSL2Cocycle)
    (hnh : ¬ TransferCocycle.IsUniformlyHyperbolic C.freq
      (TransferCocycle.complexifiedSlice C.stepMatrix 0)) :
    (TransferCocycle.IsSupercritical C.stripWidth C.freq C.stepMatrix ↔
      0 < C.lyapunovAt 0) ∧
    (TransferCocycle.IsSubcritical C.stripWidth C.freq C.stepMatrix ↔
      C.lyapunovAt 0 = 0 ∧ C.accelAt 0 = 0) ∧
    (TransferCocycle.IsCritical C.stripWidth C.freq C.stepMatrix ↔
      C.lyapunovAt 0 = 0 ∧ 1 ≤ C.accelAt 0) := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-C.stripWidth) C.stripWidth :=
    ⟨neg_lt_zero.mpr C.stripWidth_pos, C.stripWidth_pos⟩
  have hsub_iff : TransferCocycle.IsSubcritical C.stripWidth C.freq C.stepMatrix ↔
      C.lyapunovAt 0 = 0 ∧ C.accelAt 0 = 0 := by
    refine ⟨fun hsub ↦ ?_, ?_⟩
    · simpa only [AnalyticSL2Cocycle.lyapunovAt_apply, AnalyticSL2Cocycle.accelAt_apply] using
        PaperLib.Dynamics.isSubcritical_imp_lyapunov_zero_and_accel_zero hsub
    · rintro ⟨hL0, hω0⟩
      have hcont := PaperLib.Dynamics.continuousWithinAt_Ici_acceleration_of_isAnalyticCocycle
        (α := C.freq) C.isAnalytic h0_mem
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
      let r : ℝ := min r₀ (C.stripWidth / 2)
      have hr_pos : 0 < r := lt_min hr₀_pos (half_pos C.stripWidth_pos)
      have hr_lt : r < C.stripWidth :=
        (min_le_right _ _).trans_lt (half_lt_self C.stripWidth_pos)
      have hconst : ∀ t ∈ Ico (0 : ℝ) r,
          TransferCocycle.acceleration C.freq C.stepMatrix t = 0 := fun t ht ↦ by
        have ht_mem : t ∈ Ioo (-C.stripWidth) C.stripWidth :=
          ⟨(neg_lt_zero.mpr C.stripWidth_pos).trans_le ht.1, ht.2.trans hr_lt⟩
        have hdist : dist t 0 < r₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact ht.2.trans_le (min_le_left _ _)
        have hlt_half : |TransferCocycle.acceleration C.freq C.stepMatrix t -
            TransferCocycle.acceleration C.freq C.stepMatrix 0| < 1 / 2 := by
          simpa [Real.dist_eq] using hr₀ ht.1 hdist
        obtain ⟨kt, hkt⟩ :=
          PaperLib.Dynamics.avila_quantizationOfAcceleration C.irrational_freq C.isAnalytic ht_mem
        obtain ⟨k0, hk0⟩ :=
          PaperLib.Dynamics.avila_quantizationOfAcceleration C.irrational_freq C.isAnalytic h0_mem
        rw [hkt, hk0] at hlt_half
        have hdiff : |(kt - k0 : ℤ)| < 1 := by
          have h1 : |((kt - k0 : ℤ) : ℝ)| < 1 := by push_cast; linarith
          exact_mod_cast h1
        have hzeq : kt = k0 := by have := abs_lt.mp hdiff; omega
        rw [hkt, hzeq, ← hk0]
        simpa only [AnalyticSL2Cocycle.accelAt_apply] using hω0
      have haff := affine_of_const_accel_on_Ico C.isAnalytic (neg_lt_zero.mpr C.stripWidth_pos)
        hr_pos hr_lt hconst
      refine TransferCocycle.isSubcritical_iff.mpr
        ⟨C.isAnalytic, C.hasRealSlice, hnh, r, ⟨hr_pos, hr_lt⟩, fun ε hε ↦ ?_⟩
      have hε_mem : ε ∈ Ioo (-C.stripWidth) C.stripWidth :=
        ⟨by linarith [hr_lt, hε.1], by linarith [hr_lt, hε.2]⟩
      have hpos_val : ∀ t ∈ Ico (0 : ℝ) r,
          TransferCocycle.complexifiedLyapunov C.freq C.stepMatrix t = 0 := fun t ht ↦ by
        rw [haff t ht]
        rw [AnalyticSL2Cocycle.lyapunovAt_apply] at hL0
        rw [hL0]; ring
      rcases le_or_gt 0 ε with hge | hlt
      · exact hpos_val ε ⟨hge, hε.2⟩
      · rw [← C.isAnalytic.complexifiedLyapunov_neg C.freq C.hasRealSlice hε_mem]
        exact hpos_val (-ε) ⟨by linarith, by linarith [hε.1]⟩
  refine ⟨?_, hsub_iff, ?_⟩
  · rw [TransferCocycle.isSupercritical_iff, AnalyticSL2Cocycle.lyapunovAt_apply]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨C.isAnalytic, C.hasRealSlice, hnh, h⟩⟩
  · refine ⟨fun hcrit ↦ ⟨(TransferCocycle.isCritical_iff.mp hcrit).2.2.2.1, ?_⟩, fun ⟨hL0, hω1⟩ ↦
        PaperLib.Dynamics.isCritical_of_lyapunov_zero_and_accel_pos C.isAnalytic C.hasRealSlice
          hnh hL0 (zero_lt_one.trans_le hω1)⟩
    have hL0 : C.lyapunovAt 0 = 0 := (TransferCocycle.isCritical_iff.mp hcrit).2.2.2.1
    obtain ⟨k, hk⟩ :=
      PaperLib.Dynamics.avila_quantizationOfAcceleration C.irrational_freq C.isAnalytic h0_mem
    have hω_nonneg : 0 ≤ C.accelAt 0 := by
      rw [AnalyticSL2Cocycle.accelAt_apply]
      refine ge_of_tendsto (C.isAnalytic.tendsto_acceleration C.freq h0_mem) ?_
      filter_upwards [Ioo_mem_nhdsGT C.stripWidth_pos] with h hh
      have hh_mem : h ∈ Ioo (-C.stripWidth) C.stripWidth :=
        ⟨by linarith [C.stripWidth_pos, hh.1], hh.2⟩
      have hge := C.isAnalytic.complexifiedLyapunov_zero_le C.freq C.hasRealSlice hh_mem
      rw [zero_add]
      exact div_nonneg (sub_nonneg.mpr hge) (mul_pos Real.two_pi_pos hh.1).le
    have hω_ne : C.accelAt 0 ≠ 0 := fun h0 ↦
      TransferCocycle.not_isSubcritical_and_isCritical ⟨hsub_iff.mpr ⟨hL0, h0⟩, hcrit⟩
    rw [AnalyticSL2Cocycle.accelAt_apply, hk] at hω_nonneg hω_ne ⊢
    have hk_nonneg : (0 : ℤ) ≤ k := by exact_mod_cast hω_nonneg
    have hk_ne : k ≠ 0 := fun h0 ↦ hω_ne (by exact_mod_cast h0)
    have hk_one : (1 : ℤ) ≤ k := by omega
    exact_mod_cast hk_one

/-- **Base Case ($\lambda = 0$) of Almost Mathieu Almost Reducibility (Standard Lean Axioms)**:
at zero coupling $\lambda = 0$, `almostMathieuCocycle 0 (E : ℂ)` is a constant cocycle and is
therefore unconditionally almost reducible on every strip $S_{\delta_0}$ for every frequency
$\alpha \in \mathbb{R}$. -/
theorem almostMathieu_zero_isAlmostReducible (α : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (E : ℝ) :
    TransferCocycle.IsAlmostReducible δ₀ α (PaperLib.Dynamics.almostMathieuCocycle 0 (E : ℂ)) :=
  by
  let M : SL2ℂ := PaperLib.Dynamics.almostMathieuCocycle 0 (E : ℂ) 0
  have hconst : PaperLib.Dynamics.almostMathieuCocycle 0 (E : ℂ) = fun _ : ℂ ↦ M := by
    funext z
    apply Subtype.ext
    rw [coe_almostMathieuCocycle_eq_stepMatrix]
    change _ = ((PaperLib.Dynamics.almostMathieuCocycle 0 (E : ℂ) 0 : SL2ℂ) : Mat2ℂ)
    rw [coe_almostMathieuCocycle_eq_stepMatrix]
    simp [almostMathieuStepMatrix]
  rw [hconst]
  exact TransferCocycle.isAlmostReducible_iff.mpr
    ⟨δ₀ / 2, M, TransferCocycle.isAlmostReducibleOn_const (half_pos hδ₀) (half_lt_self hδ₀) α M⟩

/-- **Sharpness of Subcritical Coupling $0 < \lambda < 1$ (Standard Lean Axioms)**: for any
irrational frequency $\alpha$, strip width $\delta_0 > 0$, critical or supercritical coupling
$|\lambda| \ge 1$, and spectral energy $E \in \Sigma_{\lambda, \alpha}$, `almostMathieuCocycle`
is not almost reducible. In particular, `lam < 1` cannot be relaxed to `lam ≤ 1`. -/
theorem not_isAlmostReducible_almostMathieu_of_one_le {α δ₀ lam E : ℝ}
    (hα : Irrational α) (hδ₀ : 0 < δ₀) (hlam : 1 ≤ |lam|)
    (hE : E ∈ PaperLib.Dynamics.almostMathieuSpectrum lam α) :
    ¬ TransferCocycle.IsAlmostReducible δ₀ α
        (PaperLib.Dynamics.almostMathieuCocycle lam (E : ℂ)) := by
  intro har
  have hv := PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun hδ₀ lam
  have hnh : ¬ TransferCocycle.IsUniformlyHyperbolic α
      (TransferCocycle.complexifiedSlice
        (PaperLib.Dynamics.almostMathieuCocycle lam (E : ℂ)) 0) := by
    rw [PaperLib.Dynamics.almostMathieuCocycle_def]
    intro huh
    have hnot := (PaperLib.Dynamics.johnson_hyperbolicity_iff_notMem_spectrum hα hv E).mpr huh
    rw [← PaperLib.Dynamics.almostMathieuSpectrum_def] at hnot
    exact hnot hE
  have hsub :
      TransferCocycle.IsSubcritical δ₀ α (PaperLib.Dynamics.almostMathieuCocycle lam (E : ℂ)) := by
    have har' := har
    rw [PaperLib.Dynamics.almostMathieuCocycle_def] at har' hnh ⊢
    exact har'.isSubcritical (PaperLib.Dynamics.isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ))
      (PaperLib.Dynamics.hasRealSlice_qpSchrodingerCocycle hv E) hnh
  obtain ⟨_, _, _, η, ⟨hη0, _⟩, hzero⟩ := TransferCocycle.isSubcritical_iff.mp hsub
  have hε : η / 2 ∈ Ioo (-η) η := ⟨by linarith, by linarith⟩
  have hL0 : TransferCocycle.complexifiedLyapunov α
      (PaperLib.Dynamics.almostMathieuCocycle lam (E : ℂ)) (η / 2) = 0 := hzero (η / 2) hε
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlam; linarith
  have hherman := herman_complexified_lower_bound α hlam_ne (E : ℂ) (η / 2)
  have hlog_nn : 0 ≤ Real.log |lam| := Real.log_nonneg hlam
  have habs : 0 < |η / 2| := abs_pos.mpr (by linarith)
  have hpos_rhs : 0 < Real.log |lam| + 2 * Real.pi * |η / 2| := by
    linarith [mul_pos Real.two_pi_pos habs]
  rw [hL0] at hherman
  linarith [le_max_right (0 : ℝ) (Real.log |lam| + 2 * Real.pi * |η / 2|)]

-- Concrete critical sharpness witness at `λ = 1, α = √2`.
example :
    ∃ E ∈ PaperLib.Dynamics.almostMathieuSpectrum 1 (Real.sqrt 2),
      ¬ TransferCocycle.IsAlmostReducible 1 (Real.sqrt 2)
        (PaperLib.Dynamics.almostMathieuCocycle 1 (E : ℂ)) := by
  obtain ⟨E, hE⟩ :=
    PaperLib.Dynamics.nonempty_qpSchrodingerSpectrum (Real.sqrt 2)
      (PaperLib.Dynamics.almostMathieuPotentialFun 1)
  rw [← PaperLib.Dynamics.almostMathieuSpectrum_def] at hE
  exact ⟨E, hE, not_isAlmostReducible_almostMathieu_of_one_le irrational_sqrt_two zero_lt_one
    (by norm_num) hE⟩

-- Joint-hypothesis witness for subcritical Diophantine Almost Mathieu at `α = √2`, `λ = 1/2`.
example :
    ∃ E : ℝ,
      Irrational (Real.sqrt 2) ∧
      PaperLib.Dynamics.IsDiophantineFrequency (Real.sqrt 2) ∧
      (0 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧
      E ∈ PaperLib.Dynamics.almostMathieuSpectrum (1 / 2) (Real.sqrt 2) := by
  obtain ⟨E, hE⟩ := PaperLib.Dynamics.nonempty_qpSchrodingerSpectrum (Real.sqrt 2)
    (PaperLib.Dynamics.almostMathieuPotentialFun (1 / 2))
  rw [← PaperLib.Dynamics.almostMathieuSpectrum_def] at hE
  exact ⟨E, irrational_sqrt_two, PaperLib.Dynamics.isDiophantineFrequency_sqrt_two, zero_lt_one,
    by norm_num, by norm_num, hE⟩

-- Concrete critical `AnalyticSL2Cocycle` witness via `oscillatingRotationCocycle` at `α = √2`.
example :
    ∃ C_crit : AnalyticSL2Cocycle,
      C_crit.freq = Real.sqrt 2 ∧
      ¬ TransferCocycle.IsUniformlyHyperbolic C_crit.freq
        (TransferCocycle.complexifiedSlice C_crit.stepMatrix 0) ∧
      TransferCocycle.IsCritical C_crit.stripWidth C_crit.freq C_crit.stepMatrix ∧
      C_crit.lyapunovAt 0 = 0 ∧
      1 ≤ C_crit.accelAt 0 := by
  have hcrit := PaperLib.Dynamics.isCritical_oscillatingRotationCocycle zero_lt_one (Real.sqrt 2)
  obtain ⟨hana, hreal, hnh, hL0, _⟩ := TransferCocycle.isCritical_iff.mp hcrit
  let C_crit : AnalyticSL2Cocycle :=
    ⟨Real.sqrt 2, 1, PaperLib.Dynamics.oscillatingRotationCocycle, irrational_sqrt_two, hana,
      hreal⟩
  refine ⟨C_crit, rfl, hnh, hcrit, hL0, ?_⟩
  rw [AnalyticSL2Cocycle.accelAt_apply]
  change 1 ≤ TransferCocycle.acceleration (Real.sqrt 2)
    PaperLib.Dynamics.oscillatingRotationCocycle 0
  rw [PaperLib.Dynamics.acceleration_oscillatingRotationCocycle_zero]

-- Concrete non-vacuity witness at `α = √2` (hyperbolic, subcritical, and Herman `λ = -2, E = i`).
example :
    (∃ C_hyp : AnalyticSL2Cocycle,
      C_hyp.freq = Real.sqrt 2 ∧
      DenseRange (fun n : ℤ ↦ n • (C_hyp.freq : UnitAddCircle)) ∧
      TransferCocycle.IsUniformlyHyperbolic C_hyp.freq
        (TransferCocycle.complexifiedSlice C_hyp.stepMatrix 0) ∧
      0 < C_hyp.lyapunovAt 0 ∧
      C_hyp.accelAt 0 = 0) ∧
    (∃ C_sub : AnalyticSL2Cocycle,
      C_sub.freq = Real.sqrt 2 ∧
      PaperLib.Dynamics.IsDiophantineFrequency C_sub.freq ∧
      TransferCocycle.IsSubcritical C_sub.stripWidth C_sub.freq C_sub.stepMatrix ∧
      TransferCocycle.IsAlmostReducible C_sub.stripWidth C_sub.freq C_sub.stepMatrix) ∧
    Real.log 2 ≤ TransferCocycle.complexifiedLyapunov (Real.sqrt 2)
      (PaperLib.Dynamics.almostMathieuCocycle (-2) Complex.I) 0 := by
  have hana_hyp := TransferCocycle.isAnalyticCocycle_constHyperbolicCocycle zero_lt_one
  let C_hyp : AnalyticSL2Cocycle :=
    ⟨Real.sqrt 2, 1, TransferCocycle.constHyperbolicCocycle, irrational_sqrt_two,
      hana_hyp.1, hana_hyp.2⟩
  have huh_hyp : TransferCocycle.IsUniformlyHyperbolic C_hyp.freq
      (TransferCocycle.complexifiedSlice C_hyp.stepMatrix 0) :=
    TransferCocycle.isUniformlyHyperbolic_constHyperbolicCocycle (Real.sqrt 2)
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL_pos : 0 < C_hyp.lyapunovAt 0 :=
    huh_hyp.qpLyapunov_pos (hana_hyp.1.continuous_complexifiedSlice h0_mem)
      (hana_hyp.1.periodic_complexifiedSlice h0_mem)
  have hslice_const : ∀ ε : ℝ,
      TransferCocycle.complexifiedSlice TransferCocycle.constHyperbolicCocycle ε =
        TransferCocycle.complexifiedSlice TransferCocycle.constHyperbolicCocycle 0 := fun ε ↦ by
    ext x; simp [TransferCocycle.complexifiedSlice_apply]
  have hacc_zero : C_hyp.accelAt 0 = 0 := by
    rw [AnalyticSL2Cocycle.accelAt_apply, TransferCocycle.acceleration_def]
    have hfn : (fun h : ℝ ↦
        (TransferCocycle.complexifiedLyapunov C_hyp.freq C_hyp.stepMatrix (0 + h) -
          TransferCocycle.complexifiedLyapunov C_hyp.freq C_hyp.stepMatrix 0) / h) =
        fun _ ↦ (0 : ℝ) := funext fun h ↦ by
      simp only [C_hyp, TransferCocycle.complexifiedLyapunov_apply, hslice_const (0 + h),
        sub_self, zero_div]
    rw [hfn, Filter.Tendsto.limUnder_eq tendsto_const_nhds, mul_zero]
  have hsub_id := TransferCocycle.isSubcritical_constIdentityCocycle zero_lt_one (Real.sqrt 2)
  obtain ⟨hana_id, hreal_id, _, _⟩ := TransferCocycle.isSubcritical_iff.mp hsub_id
  let C_sub : AnalyticSL2Cocycle :=
    ⟨Real.sqrt 2, 1, TransferCocycle.constIdentityCocycle, irrational_sqrt_two, hana_id, hreal_id⟩
  have har_id : TransferCocycle.IsAlmostReducible 1 (Real.sqrt 2)
      TransferCocycle.constIdentityCocycle :=
    TransferCocycle.isAlmostReducible_iff.mpr
      ⟨1 / 2, 1, TransferCocycle.isAlmostReducibleOn_const (by norm_num) (by norm_num)
        (Real.sqrt 2) 1⟩
  have hherman := herman_real_slice_lower_bound (Real.sqrt 2) (by norm_num : (-2 : ℝ) ≠ 0)
    Complex.I
  rw [show |(-2 : ℝ)| = 2 by norm_num, max_eq_right (Real.log_pos one_lt_two).le] at hherman
  exact ⟨⟨C_hyp, rfl, C_hyp.denseRange_circleOrbit, huh_hyp, hL_pos, hacc_zero⟩,
    ⟨C_sub, rfl, PaperLib.Dynamics.isDiophantineFrequency_sqrt_two, hsub_id, har_id⟩,
    hherman⟩

end GlobalRegimesAndAlmostReducibility

end PaperLib.Dynamics.AvilaCocycle
