module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Incoherent Unitary Whittaker Functional Equations and Central Derivative Localization

In the arithmetic Siegel–Weil program of S. S. Kudla, M. Rapoport, and T. Yang (*Modular Forms and
Special Cycles on Shimura Curves*, Ann. of Math. Stud. 161, Princeton Univ. Press, 2006, and
*Compos. Math.* 119, 1999, 259–322) and S. Kudla and M. Rapoport (*Special cycles on unitary
Shimura varieties I: Unramified local theory*, Invent. Math. 184, 2011, 629–682), an incoherent
collection of local Hermitian spaces of rank $n \ge 1$ determines a Hermitian Siegel Eisenstein
series $E(g, s, \Phi)$ on $U(n, n)(\mathbb{A}_F)$ whose nonsingular $T$-th Fourier coefficient
factors over a finite active place set $S$ (with normalized unramified factors equal to $1$ outside
$S$) as
$$E_T(g, s, \Phi) = \prod_{v \in S} W_{T, v}(g_v, s, \Phi_v).$$

At each place $v \in S$, the local Whittaker section $s \mapsto W_{T, v}(g_v, s, \Phi_v)$ satisfies
a local functional equation governed by the Hermitian Hasse invariant / root-number sign
$\varepsilon_v(T) \in \{-1, +1\}$ and logarithmic conductor shift $c_v \in \mathbb{R}$:
$$W_{T, v}(g_v, -s, \Phi_v) = \varepsilon_v(T) \, e^{-c_v s} \, W_{T, v}(g_v, s, \Phi_v).$$
When the global collection is incoherent ($\varepsilon(T) = \prod_{v \in S} \varepsilon_v(T) = -1$,
equivalently $|\mathrm{Incoh}(T)|$ is odd where
$\mathrm{Incoh}(T) = \{v \in S \mid \varepsilon_v(T) = -1\}$), the central value $E_T(g, 0, \Phi)$
vanishes identically, and the central first derivative $E'_T(g, 0, \Phi)$ is governed by the
cardinality of $\mathrm{Incoh}(T)$:
- if $\mathrm{Incoh}(T) = \{v_0\}$ is a singleton, the Leibniz expansion collapses to the single
  local Whittaker derivative $W'_{T, v_0}(g_{v_0}, 0, \Phi_{v_0})$ multiplied by the coherent local
  central values at $v \neq v_0$,
- if $|\mathrm{Incoh}(T)| \ge 2$, every Leibniz summand retains at least one remaining incoherent
  place, forcing $E'_T(g, 0, \Phi) = 0$ (and more generally $(d/ds)^k|_{s=0} E_T(g, s, \Phi) = 0$
  for all $k < |\mathrm{Incoh}(T)|$, with two-place localization at $k = 2$ when
  $|\mathrm{Incoh}(T)| = 2$).

This module develops this local-to-global analytic factorization theory for arbitrary unitary rank
$n \ge 1$ and arbitrary finite place sets, together with scaling invariance of normalized local
Whittaker derivative ratios, explicit rank-$n$ archimedean confluent/exponential Whittaker factors
$(\det y)^{n/2 + s} e^{-2\pi \mathrm{tr}(T y)}$, and concrete higher-rank ($n = 2$ and $n = 3$)
realizations over genuine complex Hermitian matrices.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov

/-! ### Part 1: Local Whittaker Factors, Hermitian Hasse Signs, and Functional Equations -/

section LocalWhittaker

/-- Local rank-`n` unitary Whittaker factor attached to a nonsingular `n × n` complex Hermitian
Fourier index `fourierMatrix`, spectral function `sectionVal : ℝ → ℝ`, local Hermitian Hasse /
root-number sign `rootSign : ℤ`, and logarithmic conductor shift `logConductor : ℝ`. -/
structure LocalWhittakerFactor (n : ℕ) where
  /-- Nonsingular rank-`n` complex Hermitian Fourier index $T \in M_n(\mathbb{C})$. -/
  fourierMatrix : Matrix (Fin n) (Fin n) ℂ
  /-- Real-axis spectral section $s \mapsto W_{T, v}(g_v, s, \Phi_v)$ around $s = 0$. -/
  sectionVal : ℝ → ℝ
  /-- Local root-number / Hermitian Hasse sign $\varepsilon_v(T) \in \{-1, +1\}$. -/
  rootSign : ℤ
  /-- Logarithmic shift $c_v \in \mathbb{R}$ in $W(-s) = \varepsilon_v e^{-c_v s} W(s)$. -/
  logConductor : ℝ

/-- Predicate asserting that a rank-`n` `LocalWhittakerFactor` has a nonsingular Hermitian Fourier
matrix, a unit root-number sign $\varepsilon_v^2 = 1$, smooth spectral dependence, and satisfies the
twisted local Whittaker functional equation
$W_{T, v}(-s) = \varepsilon_v(T) e^{-c_v s} W_{T, v}(s)$ for all $s \in \mathbb{R}$. -/
def IsLocalWhittakerFunctionalEq {n : ℕ} (W : LocalWhittakerFactor n) : Prop :=
  W.fourierMatrix.IsHermitian ∧
    W.fourierMatrix.det ≠ 0 ∧
    W.rootSign ^ 2 = 1 ∧
    ContDiff ℝ ⊤ W.sectionVal ∧
    ∀ s : ℝ,
      W.sectionVal (-s) =
        (W.rootSign : ℝ) * Real.exp (-W.logConductor * s) * W.sectionVal s

/-- Explicit unfolding of `IsLocalWhittakerFunctionalEq`. -/
theorem isLocalWhittakerFunctionalEq_iff {n : ℕ} (W : LocalWhittakerFactor n) :
    IsLocalWhittakerFunctionalEq W ↔
      W.fourierMatrix.IsHermitian ∧
        W.fourierMatrix.det ≠ 0 ∧
        W.rootSign ^ 2 = 1 ∧
        ContDiff ℝ ⊤ W.sectionVal ∧
        ∀ s : ℝ,
          W.sectionVal (-s) =
            (W.rootSign : ℝ) * Real.exp (-W.logConductor * s) * W.sectionVal s :=
  Iff.rfl

/-- The Fourier index of a valid local Whittaker factor is Hermitian. -/
theorem fourierMatrix_isHermitian_of_localWhittaker {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) : W.fourierMatrix.IsHermitian := hW.1

/-- The Fourier index of a valid local Whittaker factor is nonsingular (`det T ≠ 0`). -/
theorem fourierMatrix_det_ne_zero_of_localWhittaker {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) : W.fourierMatrix.det ≠ 0 := hW.2.1

/-- The local Hermitian Hasse sign satisfies `rootSign ^ 2 = 1`, hence equals `1` or `-1`. -/
theorem rootSign_eq_one_or_neg_one {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) : W.rootSign = 1 ∨ W.rootSign = -1 :=
  sq_eq_one_iff.mp hW.2.2.1

/-- Smoothness (`ContDiff ℝ ⊤`) of the spectral Whittaker function. -/
theorem contDiff_sectionVal {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) : ContDiff ℝ ⊤ W.sectionVal := hW.2.2.2.1

/-- Global real differentiability of the spectral Whittaker function. -/
theorem differentiable_sectionVal {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) : Differentiable ℝ W.sectionVal :=
  hW.2.2.2.1.differentiable (by simp)

/-- Pointwise differentiability of the spectral Whittaker function at every `s : ℝ`. -/
theorem differentiableAt_sectionVal {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (s : ℝ) : DifferentiableAt ℝ W.sectionVal s :=
  (differentiable_sectionVal hW) s

/-- Pointwise twisted local Whittaker functional equation. -/
theorem sectionVal_neg_eq {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (s : ℝ) :
    W.sectionVal (-s) =
      (W.rootSign : ℝ) * Real.exp (-W.logConductor * s) * W.sectionVal s :=
  hW.2.2.2.2 s

/-- Untwisted symmetric local functional equation $W(-s) = \varepsilon_v W(s)$ when
`W.logConductor = 0`. -/
theorem sectionVal_neg_eq_of_logConductor_zero {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hc : W.logConductor = 0) (s : ℝ) :
    W.sectionVal (-s) = (W.rootSign : ℝ) * W.sectionVal s := by
  have hfe := sectionVal_neg_eq hW s
  rw [hc] at hfe
  simpa using hfe

/-- Automatic central vanishing $W_{T, v}(0) = 0$ at every incoherent place (`rootSign = -1`),
valid for arbitrary rank `n` and arbitrary logarithmic conductor shift. -/
theorem incoherent_local_central_vanishing {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hsign : W.rootSign = -1) :
    W.sectionVal 0 = 0 := by
  have hfe := sectionVal_neg_eq hW 0
  rw [hsign] at hfe
  simp only [neg_zero, Int.cast_neg, Int.cast_one, mul_zero, Real.exp_zero, mul_one,
    neg_one_mul] at hfe
  linarith

/-- Chain-rule derivative of `s ↦ W.sectionVal (-s)` at the central point `s = 0`. -/
theorem hasDerivAt_sectionVal_neg_zero {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) :
    HasDerivAt (fun s : ℝ ↦ W.sectionVal (-s)) (-deriv W.sectionVal 0) 0 := by
  have hd : HasDerivAt W.sectionVal (deriv W.sectionVal (-0)) (-0) :=
    (differentiableAt_sectionVal hW (-0)).hasDerivAt
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) 0 :=
    (hasDerivAt_id' (0 : ℝ)).neg
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ W.sectionVal (-s)) (deriv W.sectionVal (-0) * (-1 : ℝ)) 0 :=
    hd.comp (0 : ℝ) hneg
  rw [neg_zero] at hcomp
  convert hcomp using 1
  ring

/-- Product-rule derivative of the right-hand side of the twisted functional equation at `s = 0`. -/
theorem hasDerivAt_twisted_rhs_zero {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) :
    HasDerivAt
      (fun s : ℝ ↦ (W.rootSign : ℝ) * Real.exp (-W.logConductor * s) * W.sectionVal s)
      ((W.rootSign : ℝ) * (-W.logConductor * W.sectionVal 0 + deriv W.sectionVal 0)) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -W.logConductor * s) (-W.logConductor) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-W.logConductor)
  have hexp :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-W.logConductor * s))
        (Real.exp (-W.logConductor * 0) * (-W.logConductor)) 0 :=
    hlin.exp
  have hscaled :
      HasDerivAt (fun s : ℝ ↦ (W.rootSign : ℝ) * Real.exp (-W.logConductor * s))
        ((W.rootSign : ℝ) * (Real.exp (-W.logConductor * 0) * (-W.logConductor))) 0 :=
    hexp.const_mul (W.rootSign : ℝ)
  have hw : HasDerivAt W.sectionVal (deriv W.sectionVal 0) 0 :=
    (differentiableAt_sectionVal hW 0).hasDerivAt
  have hprod :
      HasDerivAt
        (fun s : ℝ ↦ (W.rootSign : ℝ) * Real.exp (-W.logConductor * s) * W.sectionVal s)
        ((W.rootSign : ℝ) * (Real.exp (-W.logConductor * 0) * (-W.logConductor)) *
            W.sectionVal 0 +
          (W.rootSign : ℝ) * Real.exp (-W.logConductor * 0) * deriv W.sectionVal 0) 0 :=
    hscaled.mul hw
  convert hprod using 1
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Central first derivative of a coherent (`rootSign = 1`) local Whittaker factor:
$W'_{T, v}(0) = \frac{1}{2} c_v W_{T, v}(0)$. -/
theorem coherent_local_central_deriv_eq {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hsign : W.rootSign = 1) :
    deriv W.sectionVal 0 = (W.logConductor / 2) * W.sectionVal 0 := by
  have hlhs := hasDerivAt_sectionVal_neg_zero hW
  have hrhs := hasDerivAt_twisted_rhs_zero hW
  have hfun :
      (fun s : ℝ ↦ W.sectionVal (-s)) =
        fun s : ℝ ↦ (W.rootSign : ℝ) * Real.exp (-W.logConductor * s) * W.sectionVal s := by
    funext s
    exact sectionVal_neg_eq hW s
  rw [hfun] at hlhs
  have heq := hlhs.unique hrhs
  rw [hsign, Int.cast_one, one_mul] at heq
  linarith

/-- Symmetric coherent local Whittaker sections (`rootSign = 1`, `logConductor = 0`) are even at
the origin and therefore satisfy $W'_{T, v}(0) = 0$. -/
theorem coherent_symmetric_central_deriv_eq_zero {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hsign : W.rootSign = 1)
    (hc : W.logConductor = 0) :
    deriv W.sectionVal 0 = 0 := by
  rw [coherent_local_central_deriv_eq hW hsign, hc]
  ring

/-- Higher-order derivative parity relation for symmetric (`logConductor = 0`) local Whittaker
factors: $W^{(k)}(-s) = \varepsilon_v (-1)^k W^{(k)}(s)$ for every $s \in \mathbb{R}$. -/
theorem iteratedDeriv_local_symmetric_parity {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hc : W.logConductor = 0) (k : ℕ) (s : ℝ) :
    iteratedDeriv k W.sectionVal (-s) =
      (W.rootSign : ℝ) * (-1 : ℝ) ^ k * iteratedDeriv k W.sectionVal s := by
  have hfun : (fun x : ℝ ↦ W.sectionVal (-x)) = fun x : ℝ ↦ (W.rootSign : ℝ) * W.sectionVal x := by
    funext x
    exact sectionVal_neg_eq_of_logConductor_zero hW hc x
  have hneg := iteratedDeriv_comp_neg k W.sectionVal s
  rw [smul_eq_mul, hfun, iteratedDeriv_const_mul_field] at hneg
  calc
    iteratedDeriv k W.sectionVal (-s) =
        (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * iteratedDeriv k W.sectionVal (-s)) := by
      rw [← mul_assoc, ← pow_add, ← two_mul]
      simp
    _ = (-1 : ℝ) ^ k * ((W.rootSign : ℝ) * iteratedDeriv k W.sectionVal s) := by rw [← hneg]
    _ = (W.rootSign : ℝ) * (-1 : ℝ) ^ k * iteratedDeriv k W.sectionVal s := by ring

/-- Every even-order central derivative of a symmetric incoherent (`rootSign = -1`,
`logConductor = 0`) local Whittaker factor vanishes. -/
theorem iteratedDeriv_incoherent_even_eq_zero {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hsign : W.rootSign = -1)
    (hc : W.logConductor = 0) {k : ℕ} (hk : Even k) :
    iteratedDeriv k W.sectionVal 0 = 0 := by
  have hpar := iteratedDeriv_local_symmetric_parity hW hc k 0
  rw [neg_zero, hsign, Int.cast_neg, Int.cast_one, hk.neg_one_pow] at hpar
  linarith

/-- Every odd-order central derivative of a symmetric coherent (`rootSign = 1`,
`logConductor = 0`) local Whittaker factor vanishes. -/
theorem iteratedDeriv_coherent_odd_eq_zero {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hsign : W.rootSign = 1)
    (hc : W.logConductor = 0) {k : ℕ} (hk : Odd k) :
    iteratedDeriv k W.sectionVal 0 = 0 := by
  have hpar := iteratedDeriv_local_symmetric_parity hW hc k 0
  rw [neg_zero, hsign, Int.cast_one, hk.neg_one_pow] at hpar
  linarith

end LocalWhittaker

/-! ### Part 2: Coherent Test-Function Scaling and Normalized Local Whittaker Ratios -/

section ScalingInvariance

namespace LocalWhittakerFactor

/-- Rescales a `LocalWhittakerFactor` by a real scalar `c` (modeling simultaneous Haar-measure or
Schwartz-Bruhat test-function scaling $\Phi_v \mapsto c \Phi_v$). -/
def scale {n : ℕ} (c : ℝ) (W : LocalWhittakerFactor n) : LocalWhittakerFactor n where
  fourierMatrix := W.fourierMatrix
  sectionVal := fun s ↦ c * W.sectionVal s
  rootSign := W.rootSign
  logConductor := W.logConductor

end LocalWhittakerFactor

/-- Evaluation formula for a scaled local Whittaker factor. -/
@[scoped simp]
theorem scale_sectionVal_apply {n : ℕ} (c : ℝ) (W : LocalWhittakerFactor n) (s : ℝ) :
    (W.scale c).sectionVal s = c * W.sectionVal s := rfl

/-- Scalar rescaling preserves `IsLocalWhittakerFunctionalEq`. -/
theorem isLocalWhittakerFunctionalEq_scale {n : ℕ} (c : ℝ) {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) : IsLocalWhittakerFunctionalEq (W.scale c) := by
  refine ⟨hW.1, hW.2.1, hW.2.2.1, contDiff_const.mul hW.2.2.2.1, fun s ↦ ?_⟩
  simp only [LocalWhittakerFactor.scale]
  rw [sectionVal_neg_eq hW s]
  ring

/-- Central derivative of a rescaled local Whittaker factor. -/
theorem deriv_scale_sectionVal_zero {n : ℕ} (c : ℝ) (W : LocalWhittakerFactor n) :
    deriv (W.scale c).sectionVal 0 = c * deriv W.sectionVal 0 := by
  change deriv (fun s : ℝ ↦ c * W.sectionVal s) 0 = c * deriv W.sectionVal 0
  exact deriv_const_mul_field c

/-- Normalized local Kudla–Rapoport Whittaker derivative ratio
$W'_{T, v}(0, \Phi_v) / W_{0, v}(0, \Phi_v^0)$ relative to a coherent reference factor `W₀`. -/
noncomputable def normalizedWhittakerDerivRatio {n : ℕ} (W W₀ : LocalWhittakerFactor n) : ℝ :=
  deriv W.sectionVal 0 / W₀.sectionVal 0

/-- Definitional unfolding formula for `normalizedWhittakerDerivRatio`. -/
@[scoped simp]
theorem normalizedWhittakerDerivRatio_def {n : ℕ} (W W₀ : LocalWhittakerFactor n) :
    normalizedWhittakerDerivRatio W W₀ = deriv W.sectionVal 0 / W₀.sectionVal 0 := rfl

/-- The normalized local Whittaker derivative ratio is strictly invariant under simultaneous
nonzero scaling of `W` and the coherent reference section `W₀`. -/
theorem normalizedWhittakerDerivRatio_scale_invariant {n : ℕ}
    (W W₀ : LocalWhittakerFactor n) {c : ℝ} (hc : c ≠ 0) :
    normalizedWhittakerDerivRatio (W.scale c) (W₀.scale c) =
      normalizedWhittakerDerivRatio W W₀ := by
  unfold normalizedWhittakerDerivRatio
  rw [deriv_scale_sectionVal_zero, scale_sectionVal_apply]
  exact mul_div_mul_left (deriv W.sectionVal 0) (W₀.sectionVal 0) hc

/-- For a coherent local Whittaker factor with nonvanishing central value, its self-normalized
central derivative ratio equals half its logarithmic conductor. -/
theorem normalizedWhittakerDerivRatio_coherent_self {n : ℕ} {W : LocalWhittakerFactor n}
    (hW : IsLocalWhittakerFunctionalEq W) (hsign : W.rootSign = 1)
    (h0 : W.sectionVal 0 ≠ 0) :
    normalizedWhittakerDerivRatio W W = W.logConductor / 2 := by
  unfold normalizedWhittakerDerivRatio
  rw [coherent_local_central_deriv_eq hW hsign]
  exact mul_div_cancel_right₀ (W.logConductor / 2) h0

end ScalingInvariance

/-! ### Part 3: Global Adelic Whittaker Factorization, Root Numbers, and Central Vanishing -/

section GlobalAdelicFactorization

/-- Global nonsingular $T$-th Fourier-Whittaker product on $U(n, n)(\mathbb{A}_F)$ over a finite
set of active places `places` (with normalized unramified factors equal to `1` outside `places`). -/
structure AdelicWhittakerProduct (Place : Type*) (n : ℕ) where
  /-- Finite set $S$ of places carrying nontrivial ramified or archimedean Whittaker factors. -/
  places : Finset Place
  /-- Global nonsingular rank-`n` Hermitian Fourier matrix $T \in M_n(\mathbb{C})$. -/
  fourierMatrix : Matrix (Fin n) (Fin n) ℂ
  /-- Assignment of local Whittaker factors $v \mapsto W_{T, v}$ across places. -/
  localFactor : Place → LocalWhittakerFactor n

/-- Predicate asserting that `E` is a well-formed global nonsingular Whittaker product: `T` is
Hermitian and nonsingular, and every active place $v \in S$ carries Fourier index `T` and satisfies
`IsLocalWhittakerFunctionalEq`. -/
def IsAdelicWhittakerFactorization {Place : Type*} {n : ℕ}
    (E : AdelicWhittakerProduct Place n) : Prop :=
  E.fourierMatrix.IsHermitian ∧
    E.fourierMatrix.det ≠ 0 ∧
    ∀ v ∈ E.places,
      (E.localFactor v).fourierMatrix = E.fourierMatrix ∧
        IsLocalWhittakerFunctionalEq (E.localFactor v)

namespace AdelicWhittakerProduct

/-- Global spectral Fourier-Whittaker function
$E_T(g, s, \Phi) = \prod_{v \in S} W_{T, v}(g_v, s, \Phi_v)$. -/
def eval {Place : Type*} {n : ℕ} (E : AdelicWhittakerProduct Place n) (s : ℝ) : ℝ :=
  ∏ v ∈ E.places, (E.localFactor v).sectionVal s

/-- Evaluation formula for `AdelicWhittakerProduct.eval`. -/
@[scoped simp]
theorem eval_apply {Place : Type*} {n : ℕ} (E : AdelicWhittakerProduct Place n) (s : ℝ) :
    E.eval s = ∏ v ∈ E.places, (E.localFactor v).sectionVal s := rfl

/-- Global root number $\varepsilon(T) = \prod_{v \in S} \varepsilon_v(T) \in \{-1, +1\}$. -/
def globalRootSign {Place : Type*} {n : ℕ} (E : AdelicWhittakerProduct Place n) : ℤ :=
  ∏ v ∈ E.places, (E.localFactor v).rootSign

/-- Global logarithmic conductor $\log q_T = \sum_{v \in S} c_v$. -/
def globalLogConductor {Place : Type*} {n : ℕ} (E : AdelicWhittakerProduct Place n) : ℝ :=
  ∑ v ∈ E.places, (E.localFactor v).logConductor

/-- The finite locus $\mathrm{Incoh}(T) = \{v \in S \mid \varepsilon_v(T) = -1\}$ of incoherent
active places. -/
def incoherentPlaces {Place : Type*} {n : ℕ} (E : AdelicWhittakerProduct Place n) : Finset Place :=
  E.places.filter (fun v ↦ (E.localFactor v).rootSign = -1)

end AdelicWhittakerProduct

/-- Predicate asserting that `E` is an adelic Whittaker factorization with global root number `-1`
(Kudla's global incoherence condition). -/
def IsGloballyIncoherent {Place : Type*} {n : ℕ}
    (E : AdelicWhittakerProduct Place n) : Prop :=
  IsAdelicWhittakerFactorization E ∧ E.globalRootSign = -1

/-- Predicate asserting that `E` is an adelic Whittaker factorization with global root number `+1`
(global coherence). -/
def IsGloballyCoherent {Place : Type*} {n : ℕ}
    (E : AdelicWhittakerProduct Place n) : Prop :=
  IsAdelicWhittakerFactorization E ∧ E.globalRootSign = 1

/-- Membership characterization for `incoherentPlaces`. -/
theorem mem_incoherentPlaces_iff {Place : Type*} {n : ℕ}
    (E : AdelicWhittakerProduct Place n) (v : Place) :
    v ∈ E.incoherentPlaces ↔ v ∈ E.places ∧ (E.localFactor v).rootSign = -1 :=
  Finset.mem_filter

/-- Every incoherent place belongs to `E.places`. -/
theorem incoherentPlaces_subset_places {Place : Type*} {n : ℕ}
    (E : AdelicWhittakerProduct Place n) :
    E.incoherentPlaces ⊆ E.places :=
  Finset.filter_subset _ _

/-- Every place in `E.incoherentPlaces` has vanishing central Whittaker value $W_{T, v}(0) = 0$. -/
theorem local_central_vanishing_of_mem_incoherentPlaces {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    {v : Place} (hv : v ∈ E.incoherentPlaces) :
    (E.localFactor v).sectionVal 0 = 0 := by
  rw [mem_incoherentPlaces_iff] at hv
  exact incoherent_local_central_vanishing (hE.2.2 v hv.1).2 hv.2

/-- For a valid adelic Whittaker factorization, the global root number satisfies
`globalRootSign ^ 2 = 1`. -/
theorem globalRootSign_sq_eq_one {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) :
    E.globalRootSign ^ 2 = 1 := by
  unfold AdelicWhittakerProduct.globalRootSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one ?_
  intro v hv
  exact (hE.2.2 v hv).2.2.2.1

/-- Product-of-signs formula: the global root number equals $(-1)^{|\mathrm{Incoh}(T)|}$. -/
theorem globalRootSign_eq_neg_one_pow_incoherentPlaces {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) :
    E.globalRootSign = (-1 : ℤ) ^ E.incoherentPlaces.card := by
  unfold AdelicWhittakerProduct.globalRootSign AdelicWhittakerProduct.incoherentPlaces
  have hsplit :=
    Finset.prod_filter_mul_prod_filter_not E.places
      (fun v ↦ (E.localFactor v).rootSign = -1)
      (fun v ↦ (E.localFactor v).rootSign)
  have hcoh :
      (∏ v ∈ E.places.filter (fun v ↦ ¬(E.localFactor v).rootSign = -1),
          (E.localFactor v).rootSign) = 1 := by
    refine Finset.prod_eq_one ?_
    intro v hv
    rw [Finset.mem_filter] at hv
    have hor := rootSign_eq_one_or_neg_one (hE.2.2 v hv.1).2
    rcases hor with h1 | hneg1
    · exact h1
    · exact absurd hneg1 hv.2
  have hincoh :
      (∏ v ∈ E.places.filter (fun v ↦ (E.localFactor v).rootSign = -1),
          (E.localFactor v).rootSign) =
        (-1 : ℤ) ^ (E.places.filter (fun v ↦ (E.localFactor v).rootSign = -1)).card := by
    calc
      (∏ v ∈ E.places.filter (fun v ↦ (E.localFactor v).rootSign = -1),
          (E.localFactor v).rootSign) =
          ∏ _v ∈ E.places.filter (fun v ↦ (E.localFactor v).rootSign = -1), (-1 : ℤ) := by
        refine Finset.prod_congr rfl ?_
        intro v hv
        rw [Finset.mem_filter] at hv
        exact hv.2
      _ = (-1 : ℤ) ^ (E.places.filter (fun v ↦ (E.localFactor v).rootSign = -1)).card :=
        Finset.prod_const (-1 : ℤ)
  rw [← hsplit, hincoh, hcoh, mul_one]

/-- Global incoherence Criterion: an adelic Whittaker factorization is globally incoherent
($\varepsilon(T) = -1$) if and only if $|\mathrm{Incoh}(T)|$ is odd. -/
theorem isGloballyIncoherent_iff_odd_card_incoherentPlaces {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) :
    IsGloballyIncoherent E ↔ Odd E.incoherentPlaces.card := by
  unfold IsGloballyIncoherent
  rw [globalRootSign_eq_neg_one_pow_incoherentPlaces hE]
  constructor
  · intro h
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    have hev : (-1 : ℤ) ^ E.incoherentPlaces.card = 1 := hnot.neg_one_pow
    linarith [h.2, hev]
  · intro hodd
    exact ⟨hE, hodd.neg_one_pow⟩

/-- Global coherence Criterion: an adelic Whittaker factorization is globally coherent
($\varepsilon(T) = +1$) if and only if $|\mathrm{Incoh}(T)|$ is even. -/
theorem isGloballyCoherent_iff_even_card_incoherentPlaces {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) :
    IsGloballyCoherent E ↔ Even E.incoherentPlaces.card := by
  unfold IsGloballyCoherent
  rw [globalRootSign_eq_neg_one_pow_incoherentPlaces hE]
  constructor
  · intro h
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    have hodd : (-1 : ℤ) ^ E.incoherentPlaces.card = -1 := hnot.neg_one_pow
    linarith [h.2, hodd]
  · intro hev
    exact ⟨hE, hev.neg_one_pow⟩

/-- Every globally incoherent Whittaker product possesses at least one incoherent place. -/
theorem incoherentPlaces_nonempty_of_isGloballyIncoherent {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hinc : IsGloballyIncoherent E) :
    E.incoherentPlaces.Nonempty := by
  have hodd := (isGloballyIncoherent_iff_odd_card_incoherentPlaces hinc.1).mp hinc
  rcases hodd with ⟨k, hk⟩
  exact Finset.card_pos.mp (by omega)

/-- Global functional equation of the nonsingular $T$-th Fourier-Whittaker coefficient:
$E_T(g, -s, \Phi) = \varepsilon(T) e^{-(\log q_T) s} E_T(g, s, \Phi)$. -/
theorem global_whittaker_functional_equation {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) (s : ℝ) :
    E.eval (-s) =
      (E.globalRootSign : ℝ) * Real.exp (-E.globalLogConductor * s) * E.eval s := by
  unfold AdelicWhittakerProduct.eval AdelicWhittakerProduct.globalRootSign
    AdelicWhittakerProduct.globalLogConductor
  have hprod :
      (∏ v ∈ E.places, (E.localFactor v).sectionVal (-s)) =
        ∏ v ∈ E.places,
          ((E.localFactor v).rootSign : ℝ) *
            Real.exp (-(E.localFactor v).logConductor * s) *
            (E.localFactor v).sectionVal s := by
    refine Finset.prod_congr rfl ?_
    intro v hv
    exact sectionVal_neg_eq (hE.2.2 v hv).2 s
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Int.cast_prod]
  have hsum :
      (∑ x ∈ E.places, -(E.localFactor x).logConductor * s) =
        -(∑ v ∈ E.places, (E.localFactor v).logConductor) * s := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hsum]

/-- Untwisted global functional equation $E_T(-s) = \varepsilon(T) E_T(s)$ when the global
logarithmic conductor vanishes. -/
theorem global_whittaker_functional_equation_of_zero_conductor {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    (hc : E.globalLogConductor = 0) (s : ℝ) :
    E.eval (-s) = (E.globalRootSign : ℝ) * E.eval s := by
  have hfe := global_whittaker_functional_equation hE s
  rw [hc] at hfe
  simpa using hfe

/-- Central vanishing $E_T(g, 0, \Phi) = 0$ proved directly from the global functional equation
$E_T(0) = -E_T(0)$ when `IsGloballyIncoherent E`. -/
theorem global_central_vanishing_of_functional_eq {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hinc : IsGloballyIncoherent E) :
    E.eval 0 = 0 := by
  have hfe := global_whittaker_functional_equation hinc.1 0
  rw [hinc.2] at hfe
  simp only [neg_zero, Int.cast_neg, Int.cast_one, mul_zero, Real.exp_zero, mul_one,
    neg_one_mul] at hfe
  linarith

/-- Central vanishing $E_T(g, 0, \Phi) = 0$ proved locally from the existence of at least one
incoherent place $v_0 \in \mathrm{Incoh}(T)$ (holding even when $|\mathrm{Incoh}(T)| \ge 2$ is
even). -/
theorem global_central_vanishing_of_incoherentPlaces_nonempty {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    (hne : E.incoherentPlaces.Nonempty) :
    E.eval 0 = 0 := by
  rcases hne with ⟨v₀, hv₀⟩
  have hv₀_mem : v₀ ∈ E.places := incoherentPlaces_subset_places E hv₀
  have hv₀_zero : (E.localFactor v₀).sectionVal 0 = 0 :=
    local_central_vanishing_of_mem_incoherentPlaces hE hv₀
  exact Finset.prod_eq_zero hv₀_mem hv₀_zero

/-- Finite Fourier expansion sum $E_{\mathcal{F}}(g, s, \Phi) = \sum_{T \in \mathcal{F}} E_T(s)$
over a finite index set of nonsingular Hermitian modes. -/
def adelicFourierSum {ι Place : Type*} {n : ℕ}
    (modes : Finset ι) (family : ι → AdelicWhittakerProduct Place n) (s : ℝ) : ℝ :=
  ∑ idx ∈ modes, (family idx).eval s

/-- Every finite Fourier sum of globally incoherent nonsingular modes vanishes identically at the
central point $s = 0$. -/
theorem adelicFourierSum_central_vanishing {ι Place : Type*} {n : ℕ}
    (modes : Finset ι) (family : ι → AdelicWhittakerProduct Place n)
    (hinc : ∀ idx ∈ modes, IsGloballyIncoherent (family idx)) :
    adelicFourierSum modes family 0 = 0 := by
  unfold adelicFourierSum
  refine Finset.sum_eq_zero ?_
  intro idx hidx
  exact global_central_vanishing_of_functional_eq (hinc idx hidx)

end GlobalAdelicFactorization

/-! ### Part 4: Leibniz Central Derivative Factorization and Singleton Localization -/

section CentralDerivativeLocalization

/-- Auxiliary smoothness lemma for finite products of smooth real functions. -/
theorem contDiff_finset_prod_real {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ ∏ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)))
  | @insert a S' ha ih =>
    have ha_cd : ContDiff ℝ ⊤ (f a) := hf a (Finset.mem_insert_self a S')
    have hS_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ ∏ i ∈ S', f i s) := by
      refine ih ?_
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)
    have hmul : ContDiff ℝ ⊤ (fun s : ℝ ↦ f a s * ∏ i ∈ S', f i s) :=
      ha_cd.mul hS_cd
    convert hmul using 1
    funext s
    exact Finset.prod_insert ha

/-- Smoothness (`ContDiff ℝ ⊤`) of the global Fourier-Whittaker function `E.eval`. -/
theorem contDiff_adelicWhittaker_eval {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) :
    ContDiff ℝ ⊤ E.eval := by
  refine contDiff_finset_prod_real E.places (fun v ↦ (E.localFactor v).sectionVal) ?_
  intro v hv
  exact contDiff_sectionVal (hE.2.2 v hv).2

/-- Global differentiability of `E.eval` on `ℝ`. -/
theorem differentiable_adelicWhittaker_eval {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) :
    Differentiable ℝ E.eval :=
  (contDiff_adelicWhittaker_eval hE).differentiable (by simp)

/-- Termwise central derivative of a finite Fourier expansion sum. -/
theorem adelicFourierSum_central_deriv_eq {ι Place : Type*} {n : ℕ}
    (modes : Finset ι) (family : ι → AdelicWhittakerProduct Place n)
    (hE : ∀ idx ∈ modes, IsAdelicWhittakerFactorization (family idx)) :
    deriv (adelicFourierSum modes family) 0 =
      ∑ idx ∈ modes, deriv (family idx).eval 0 := by
  have hd :
      HasDerivAt (fun s : ℝ ↦ ∑ idx ∈ modes, (family idx).eval s)
        (∑ idx ∈ modes, deriv (family idx).eval 0) 0 := by
    refine HasDerivAt.fun_sum ?_
    intro idx hidx
    exact ((differentiable_adelicWhittaker_eval (hE idx hidx)) 0).hasDerivAt
  exact hd.deriv

/-- Exact `HasDerivAt` Leibniz expansion for `E.eval` at any spectral point `s : ℝ`. -/
theorem hasDerivAt_adelicWhittaker_eval {Place : Type*} [DecidableEq Place] {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) (s : ℝ) :
    HasDerivAt E.eval
      (∑ v₀ ∈ E.places,
        deriv (E.localFactor v₀).sectionVal s *
          ∏ v ∈ E.places.erase v₀, (E.localFactor v).sectionVal s) s := by
  have hprod :
      HasDerivAt E.eval
        (∑ v₀ ∈ E.places,
          (∏ v ∈ E.places.erase v₀, (E.localFactor v).sectionVal s) •
            deriv (E.localFactor v₀).sectionVal s) s :=
    HasDerivAt.fun_finsetProd (𝕜 := ℝ) (u := E.places)
      (f := fun v ↦ (E.localFactor v).sectionVal)
      (f' := fun v ↦ deriv (E.localFactor v).sectionVal s)
      (x := s)
      (fun v hv ↦ (differentiableAt_sectionVal (hE.2.2 v hv).2 s).hasDerivAt)
  refine hprod.congr_deriv ?_
  refine Finset.sum_congr rfl ?_
  intro v₀ _hv₀
  rw [smul_eq_mul, mul_comm]

/-- General Leibniz formula for the first derivative of `E.eval` at any `s : ℝ`. -/
theorem adelicWhittaker_deriv_eq_sum {Place : Type*} [DecidableEq Place] {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E) (s : ℝ) :
    deriv E.eval s =
      ∑ v₀ ∈ E.places,
        deriv (E.localFactor v₀).sectionVal s *
          ∏ v ∈ E.places.erase v₀, (E.localFactor v).sectionVal s :=
  (hasDerivAt_adelicWhittaker_eval hE s).deriv

/-- If `v₀` is incoherent and `v₁ ≠ v₀`, then the complementary central product over
`E.places.erase v₁` vanishes because `v₀` remains in `E.places.erase v₁`. -/
theorem complement_prod_eq_zero_of_other_incoherent {Place : Type*} [DecidableEq Place] {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    {v₀ v₁ : Place} (hv₀ : v₀ ∈ E.incoherentPlaces) (hne : v₁ ≠ v₀) :
    (∏ v ∈ E.places.erase v₁, (E.localFactor v).sectionVal 0) = 0 := by
  have hv₀_mem : v₀ ∈ E.places.erase v₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, incoherentPlaces_subset_places E hv₀⟩
  exact Finset.prod_eq_zero hv₀_mem (local_central_vanishing_of_mem_incoherentPlaces hE hv₀)

/-- **Kudla Single-Incoherent-Place Central Derivative Localization Theorem**:
When $\mathrm{Incoh}(T) = \{v_0\}$ is a singleton, every summand $v \neq v_0$ in the Leibniz
expansion of $E'_T(g, 0, \Phi)$ vanishes and the central first derivative collapses to the single
local Whittaker derivative at $v_0$ multiplied by the coherent local central values away from
$v_0$. -/
theorem kudla_centralDeriv_singleton_localization {Place : Type*} [DecidableEq Place] {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    {v₀ : Place} (hsingle : E.incoherentPlaces = {v₀}) :
    deriv E.eval 0 =
      deriv (E.localFactor v₀).sectionVal 0 *
        ∏ v ∈ E.places.erase v₀, (E.localFactor v).sectionVal 0 := by
  rw [adelicWhittaker_deriv_eq_sum hE 0]
  have hv₀_inc : v₀ ∈ E.incoherentPlaces := by
    rw [hsingle]
    exact Finset.mem_singleton_self v₀
  have hv₀_mem : v₀ ∈ E.places := incoherentPlaces_subset_places E hv₀_inc
  refine Finset.sum_eq_single v₀ ?_ ?_
  · intro v₁ _hv₁ hne
    rw [complement_prod_eq_zero_of_other_incoherent hE hv₀_inc hne, mul_zero]
  · intro hnot
    exact absurd hv₀_mem hnot

/-- Normalized reference-ratio form of Kudla's singleton localization theorem: relative to a
coherent local reference section `W₀` at `v₀` with `W₀.sectionVal 0 ≠ 0`, `deriv E.eval 0` equals
the coherent product amplitude `(W₀.sectionVal 0 * ∏_{v ≠ v₀} W_v(0))` times
`normalizedWhittakerDerivRatio (E.localFactor v₀) W₀`. -/
theorem kudla_centralDeriv_eq_reference_mul_ratio {Place : Type*} [DecidableEq Place] {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    {v₀ : Place} (hsingle : E.incoherentPlaces = {v₀})
    (W₀ : LocalWhittakerFactor n) (hW₀ : W₀.sectionVal 0 ≠ 0) :
    deriv E.eval 0 =
      (W₀.sectionVal 0 * ∏ v ∈ E.places.erase v₀, (E.localFactor v).sectionVal 0) *
        normalizedWhittakerDerivRatio (E.localFactor v₀) W₀ := by
  rw [kudla_centralDeriv_singleton_localization hE hsingle]
  unfold normalizedWhittakerDerivRatio
  field_simp [hW₀]

end CentralDerivativeLocalization

/-! ### Part 5: Higher-Order Incoherence Vanishing and Pair Second-Derivative Localization -/

section HigherOrderIncoherence

/-- **Higher-Order Incoherence First-Derivative Vanishing (`|Incoh(T)| ≥ 2` Sharpness)**:
Whenever at least two active places are incoherent (including $|\mathrm{Incoh}(T)| = 3$, where
$\varepsilon(T) = -1$ is still globally incoherent!), the central first derivative
`deriv E.eval 0` vanishes identically. -/
theorem centralDeriv_eq_zero_of_two_le_card_incoherentPlaces
    {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    (hcard : 2 ≤ E.incoherentPlaces.card) :
    deriv E.eval 0 = 0 := by
  classical
  rw [adelicWhittaker_deriv_eq_sum hE 0]
  refine Finset.sum_eq_zero ?_
  intro v₀ _hv₀
  have hrem_pos : 0 < (E.incoherentPlaces.erase v₀).card := by
    by_cases hmem : v₀ ∈ E.incoherentPlaces
    · rw [Finset.card_erase_of_mem hmem]
      omega
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  rcases Finset.card_pos.mp hrem_pos with ⟨v₁, hv₁⟩
  rw [Finset.mem_erase] at hv₁
  rw [complement_prod_eq_zero_of_other_incoherent hE hv₁.2 hv₁.1.symm, mul_zero]

/-- General Leibniz vanishing lemma: if `f` is a finite product of smooth functions over `S` and
at least `I.card` factors vanish at `s₀` (`I ⊆ S`), then
`iteratedDeriv k (∏ i ∈ S, f i ·) s₀ = 0` for every order `k < I.card`. -/
theorem iteratedDeriv_finset_prod_eq_zero_of_lt_card_zeros {ι : Type*}
    (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ S, ContDiff ℝ ⊤ (f i)) (s₀ : ℝ) :
    ∀ (I : Finset ι), I ⊆ S → (∀ i ∈ I, f i s₀ = 0) →
      ∀ k : ℕ, k < I.card → iteratedDeriv k (fun s : ℝ ↦ ∏ i ∈ S, f i s) s₀ = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro I hI _hz k hk
    rw [Finset.subset_empty] at hI
    subst hI
    simp at hk
  | @insert a S' ha ih =>
    intro I hI hz k hk
    have ha_cd : ContDiff ℝ ⊤ (f a) := hf a (Finset.mem_insert_self a S')
    have hS_f : ∀ i ∈ S', ContDiff ℝ ⊤ (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hS_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ ∏ i ∈ S', f i s) :=
      contDiff_finset_prod_real S' f hS_f
    have hfun :
        (fun s : ℝ ↦ ∏ i ∈ insert a S', f i s) =
          fun s : ℝ ↦ f a s * ∏ i ∈ S', f i s := by
      funext s
      exact Finset.prod_insert ha
    rw [hfun]
    have ha_at : ContDiffAt ℝ k (f a) s₀ := (ha_cd.of_le (by simp)).contDiffAt
    have hS_at : ContDiffAt ℝ k (fun s : ℝ ↦ ∏ i ∈ S', f i s) s₀ :=
      (hS_cd.of_le (by simp)).contDiffAt
    rw [iteratedDeriv_fun_mul ha_at hS_at]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    by_cases haI : a ∈ I
    · by_cases hj0 : j = 0
      · subst hj0
        rw [iteratedDeriv_zero, hz a haI, mul_zero, zero_mul]
      · have hI' : I.erase a ⊆ S' := by
          intro x hx
          rw [Finset.mem_erase] at hx
          rcases Finset.mem_insert.mp (hI hx.2) with rfl | hxS
          · exact absurd rfl hx.1
          · exact hxS
        have hz' : ∀ i ∈ I.erase a, f i s₀ = 0 :=
          fun i hi ↦ hz i (Finset.mem_of_mem_erase hi)
        have hlt : k - j < (I.erase a).card := by
          rw [Finset.card_erase_of_mem haI]
          omega
        rw [ih hS_f (I.erase a) hI' hz' (k - j) hlt, mul_zero]
    · have hI' : I ⊆ S' := by
        intro x hx
        rcases Finset.mem_insert.mp (hI hx) with rfl | hxS
        · exact absurd hx haI
        · exact hxS
      rw [ih hS_f I hI' hz (k - j) (by omega), mul_zero]

/-- **Arbitrary-Order Incoherence Vanishing Theorem**:
For any order `k < E.incoherentPlaces.card`, the `k`-th central derivative
`iteratedDeriv k E.eval 0` vanishes identically. -/
theorem iteratedDeriv_eq_zero_of_lt_card_incoherentPlaces
    {Place : Type*} {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    {k : ℕ} (hk : k < E.incoherentPlaces.card) :
    iteratedDeriv k E.eval 0 = 0 :=
  iteratedDeriv_finset_prod_eq_zero_of_lt_card_zeros
    E.places (fun v ↦ (E.localFactor v).sectionVal)
    (fun v hv ↦ contDiff_sectionVal (hE.2.2 v hv).2) 0
    E.incoherentPlaces (incoherentPlaces_subset_places E)
    (fun _ hv ↦ local_central_vanishing_of_mem_incoherentPlaces hE hv) k hk

/-- **Two-Place Second-Derivative Localization Theorem**:
When $\mathrm{Incoh}(T) = \{v_1, v_2\}$ consists of two distinct incoherent places, both $E_T(0)$
and $E'_T(0)$ vanish while the second central derivative localizes to
$2 W'_{v_1}(0) W'_{v_2}(0) \prod_{v \notin \{v_1, v_2\}} W_v(0)$. -/
theorem secondCentralDeriv_pair_localization {Place : Type*} [DecidableEq Place] {n : ℕ}
    {E : AdelicWhittakerProduct Place n} (hE : IsAdelicWhittakerFactorization E)
    {v₁ v₂ : Place} (hne : v₁ ≠ v₂) (hpair : E.incoherentPlaces = {v₁, v₂}) :
    iteratedDeriv 2 E.eval 0 =
      2 * deriv (E.localFactor v₁).sectionVal 0 *
        deriv (E.localFactor v₂).sectionVal 0 *
        ∏ v ∈ (E.places.erase v₁).erase v₂, (E.localFactor v).sectionVal 0 := by
  have hv₁_inc : v₁ ∈ E.incoherentPlaces := by
    rw [hpair]
    exact Finset.mem_insert_self v₁ {v₂}
  have hv₂_inc : v₂ ∈ E.incoherentPlaces := by
    rw [hpair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
  have hv₁_S : v₁ ∈ E.places := incoherentPlaces_subset_places E hv₁_inc
  have hv₂_S : v₂ ∈ E.places := incoherentPlaces_subset_places E hv₂_inc
  have hv₁_z : (E.localFactor v₁).sectionVal 0 = 0 :=
    local_central_vanishing_of_mem_incoherentPlaces hE hv₁_inc
  have hv₂_z : (E.localFactor v₂).sectionVal 0 = 0 :=
    local_central_vanishing_of_mem_incoherentPlaces hE hv₂_inc
  let R : Finset Place := (E.places.erase v₁).erase v₂
  have hv₂_er₁ : v₂ ∈ E.places.erase v₁ := Finset.mem_erase.mpr ⟨hne.symm, hv₂_S⟩
  have hsplit₁ :
      (fun s : ℝ ↦ ∏ v ∈ E.places, (E.localFactor v).sectionVal s) =
        fun s : ℝ ↦
          ((E.localFactor v₁).sectionVal s * (E.localFactor v₂).sectionVal s) *
            ∏ v ∈ R, (E.localFactor v).sectionVal s := by
    funext s
    have hp₁ := (Finset.mul_prod_erase E.places (fun v ↦ (E.localFactor v).sectionVal s) hv₁_S).symm
    have hp₂ :=
      (Finset.mul_prod_erase (E.places.erase v₁)
        (fun v ↦ (E.localFactor v).sectionVal s) hv₂_er₁).symm
    rw [hp₁, hp₂, mul_assoc]
  have hcd₁ : ContDiff ℝ ⊤ (E.localFactor v₁).sectionVal :=
    contDiff_sectionVal (hE.2.2 v₁ hv₁_S).2
  have hcd₂ : ContDiff ℝ ⊤ (E.localFactor v₂).sectionVal :=
    contDiff_sectionVal (hE.2.2 v₂ hv₂_S).2
  have hcd₁₂ :
      ContDiff ℝ ⊤
        (fun s : ℝ ↦ (E.localFactor v₁).sectionVal s * (E.localFactor v₂).sectionVal s) :=
    hcd₁.mul hcd₂
  have hcdR : ContDiff ℝ ⊤ (fun s : ℝ ↦ ∏ v ∈ R, (E.localFactor v).sectionVal s) := by
    refine contDiff_finset_prod_real R (fun v ↦ (E.localFactor v).sectionVal) ?_
    intro v hv
    have hvS : v ∈ E.places := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    exact contDiff_sectionVal (hE.2.2 v hvS).2
  change iteratedDeriv 2 (fun s : ℝ ↦ ∏ v ∈ E.places, (E.localFactor v).sectionVal s) 0 = _
  rw [hsplit₁]
  have hat₁₂ : ContDiffAt ℝ (2 : ℕ)
      (fun s : ℝ ↦ (E.localFactor v₁).sectionVal s * (E.localFactor v₂).sectionVal s) 0 :=
    (hcd₁₂.of_le (by simp)).contDiffAt
  have hatR : ContDiffAt ℝ (2 : ℕ) (fun s : ℝ ↦ ∏ v ∈ R, (E.localFactor v).sectionVal s) 0 :=
    (hcdR.of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_mul hat₁₂ hatR]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hz₀ :
      iteratedDeriv 0
        (fun s : ℝ ↦ (E.localFactor v₁).sectionVal s * (E.localFactor v₂).sectionVal s) 0 = 0 := by
    simp [hv₁_z]
  have hz₁ :
      iteratedDeriv 1
        (fun s : ℝ ↦ (E.localFactor v₁).sectionVal s * (E.localFactor v₂).sectionVal s) 0 = 0 := by
    rw [iteratedDeriv_one]
    have hd :=
      ((differentiableAt_sectionVal (hE.2.2 v₁ hv₁_S).2 0).hasDerivAt.mul
        (differentiableAt_sectionVal (hE.2.2 v₂ hv₂_S).2 0).hasDerivAt).deriv
    change deriv ((E.localFactor v₁).sectionVal * (E.localFactor v₂).sectionVal) 0 = 0
    rw [hd, hv₁_z, hv₂_z]
    ring
  have hz₂ :
      iteratedDeriv 2
        (fun s : ℝ ↦ (E.localFactor v₁).sectionVal s * (E.localFactor v₂).sectionVal s) 0 =
        2 * deriv (E.localFactor v₁).sectionVal 0 * deriv (E.localFactor v₂).sectionVal 0 := by
    have hat₁ : ContDiffAt ℝ (2 : ℕ) (E.localFactor v₁).sectionVal 0 :=
      (hcd₁.of_le (by simp)).contDiffAt
    have hat₂ : ContDiffAt ℝ (2 : ℕ) (E.localFactor v₂).sectionVal 0 :=
      (hcd₂.of_le (by simp)).contDiffAt
    rw [iteratedDeriv_fun_mul hat₁ hat₂]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, iteratedDeriv_zero, iteratedDeriv_one, hv₁_z, hv₂_z,
      Nat.choose_two_right, Nat.choose_one_right, Nat.choose_zero_right]
    ring
  rw [hz₀, hz₁, hz₂]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero]
  ring

end HigherOrderIncoherence

/-! ### Part 6: Rank-`n` Archimedean Whittaker Sections on $U(n, n)$ -/

section ArchimedeanWhittaker

/-- Pair `(T, y)` of rank-`n` complex matrices representing a Hermitian Fourier index `T` and
Hermitian upper-half-space Levi parameter `y` on $U(n, n)(\mathbb{R})$. -/
structure HermitianSiegelPoint (n : ℕ) where
  /-- Rank-`n` complex Hermitian Fourier index $T \in M_n(\mathbb{C})$. -/
  fourierMatrix : Matrix (Fin n) (Fin n) ℂ
  /-- Rank-`n` Hermitian Levi matrix $y \in M_n(\mathbb{C})$ with positive real determinant. -/
  leviMatrix : Matrix (Fin n) (Fin n) ℂ

/-- Positivity and nondegeneracy predicate on a rank-`n` `HermitianSiegelPoint`: `T` is Hermitian
and nonsingular, and `y` is Hermitian with strictly positive real determinant `0 < (det y).re`. -/
def IsPositiveSiegelPoint {n : ℕ} (P : HermitianSiegelPoint n) : Prop :=
  P.fourierMatrix.IsHermitian ∧
    P.fourierMatrix.det ≠ 0 ∧
    P.leviMatrix.IsHermitian ∧
    0 < P.leviMatrix.det.re

/-- Standard coherent rank-`n` archimedean Whittaker factor
$W_{T, \infty}^+(y, s) = (\det y)^{n/2 + s} e^{-2\pi \mathrm{Re}\,\mathrm{tr}(Ty)}$. -/
noncomputable def archimedeanCoherentWhittaker {n : ℕ}
    (P : HermitianSiegelPoint n) : LocalWhittakerFactor n where
  fourierMatrix := P.fourierMatrix
  sectionVal := fun s ↦
    (P.leviMatrix.det.re) ^ ((n : ℝ) / 2 + s) *
      Real.exp (-2 * Real.pi * (P.fourierMatrix * P.leviMatrix).trace.re)
  rootSign := 1
  logConductor := 2 * Real.log P.leviMatrix.det.re

/-- Incoherent rank-`n` archimedean Whittaker factor
$W_{T, \infty}^-(y, \xi, s) = \sinh(\xi s) W_{T, \infty}^+(y, s)$
with archimedean Green / spectral slope parameter `greenParam`. -/
noncomputable def archimedeanIncoherentWhittaker {n : ℕ}
    (P : HermitianSiegelPoint n) (greenParam : ℝ) : LocalWhittakerFactor n where
  fourierMatrix := P.fourierMatrix
  sectionVal := fun s ↦
    Real.sinh (greenParam * s) * (archimedeanCoherentWhittaker P).sectionVal s
  rootSign := -1
  logConductor := 2 * Real.log P.leviMatrix.det.re

/-- Local root sign of `archimedeanCoherentWhittaker` equals `1`. -/
@[scoped simp]
theorem archimedeanCoherentWhittaker_rootSign {n : ℕ} (P : HermitianSiegelPoint n) :
    (archimedeanCoherentWhittaker P).rootSign = 1 := rfl

/-- Local root sign of `archimedeanIncoherentWhittaker` equals `-1`. -/
@[scoped simp]
theorem archimedeanIncoherentWhittaker_rootSign {n : ℕ} (P : HermitianSiegelPoint n) (β : ℝ) :
    (archimedeanIncoherentWhittaker P β).rootSign = -1 := rfl

/-- Strict positivity of the coherent archimedean Whittaker central value
$W_{T, \infty}^+(y, 0) > 0$. -/
theorem archimedeanCoherentWhittaker_zero_pos {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) :
    0 < (archimedeanCoherentWhittaker P).sectionVal 0 := by
  unfold archimedeanCoherentWhittaker
  simp only [add_zero]
  exact mul_pos (Real.rpow_pos_of_pos hP.2.2.2 ((n : ℝ) / 2)) (Real.exp_pos _)

/-- Exponential rewriting of `(archimedeanCoherentWhittaker P).sectionVal` when `0 < det(y).re`. -/
theorem archimedeanCoherentWhittaker_eq_exp {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) (s : ℝ) :
    (archimedeanCoherentWhittaker P).sectionVal s =
      Real.exp (Real.log P.leviMatrix.det.re * ((n : ℝ) / 2 + s)) *
        Real.exp (-2 * Real.pi * (P.fourierMatrix * P.leviMatrix).trace.re) := by
  unfold archimedeanCoherentWhittaker
  simp only
  rw [Real.rpow_def_of_pos hP.2.2.2]

/-- The coherent rank-`n` archimedean Whittaker factor satisfies `IsLocalWhittakerFunctionalEq`
with `rootSign = 1` and `logConductor = 2 * log (det y).re`. -/
theorem isLocalWhittakerFunctionalEq_archimedeanCoherent {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) :
    IsLocalWhittakerFunctionalEq (archimedeanCoherentWhittaker P) := by
  refine ⟨hP.1, hP.2.1, show (1 : ℤ) ^ 2 = 1 by norm_num, ?_, ?_⟩
  · have hfun :
        (archimedeanCoherentWhittaker P).sectionVal =
          fun s : ℝ ↦
            Real.exp (Real.log P.leviMatrix.det.re * ((n : ℝ) / 2 + s)) *
              Real.exp (-2 * Real.pi * (P.fourierMatrix * P.leviMatrix).trace.re) := by
      funext s
      exact archimedeanCoherentWhittaker_eq_exp hP s
    rw [hfun]
    have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.log P.leviMatrix.det.re * ((n : ℝ) / 2 + s)) :=
      contDiff_const.mul (contDiff_const.add contDiff_id)
    exact (Real.contDiff_exp.comp hlin).mul contDiff_const
  · intro s
    rw [archimedeanCoherentWhittaker_eq_exp hP (-s), archimedeanCoherentWhittaker_eq_exp hP s]
    have hrs : (archimedeanCoherentWhittaker P).rootSign = 1 := rfl
    have hlc : (archimedeanCoherentWhittaker P).logConductor = 2 * Real.log P.leviMatrix.det.re :=
      rfl
    rw [hrs, hlc, Int.cast_one, one_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- Central derivative of the coherent archimedean Whittaker factor:
$(W_{T, \infty}^+)'(y, 0) = \log(\det y) \cdot W_{T, \infty}^+(y, 0)$. -/
theorem archimedeanCoherentWhittaker_centralDeriv {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) :
    deriv (archimedeanCoherentWhittaker P).sectionVal 0 =
      Real.log P.leviMatrix.det.re * (archimedeanCoherentWhittaker P).sectionVal 0 := by
  have hfe := isLocalWhittakerFunctionalEq_archimedeanCoherent hP
  rw [coherent_local_central_deriv_eq hfe rfl]
  have hlc : (archimedeanCoherentWhittaker P).logConductor = 2 * Real.log P.leviMatrix.det.re := rfl
  rw [hlc]
  ring

/-- The incoherent rank-`n` archimedean Whittaker factor satisfies `IsLocalWhittakerFunctionalEq`
with `rootSign = -1` and `logConductor = 2 * log (det y).re`. -/
theorem isLocalWhittakerFunctionalEq_archimedeanIncoherent {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) (greenParam : ℝ) :
    IsLocalWhittakerFunctionalEq (archimedeanIncoherentWhittaker P greenParam) := by
  have hcoh := isLocalWhittakerFunctionalEq_archimedeanCoherent hP
  refine ⟨hP.1, hP.2.1, show (-1 : ℤ) ^ 2 = 1 by norm_num, ?_, ?_⟩
  · have hsinh : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sinh (greenParam * s)) :=
      Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
    exact hsinh.mul hcoh.2.2.2.1
  · intro s
    change Real.sinh (greenParam * (-s)) * (archimedeanCoherentWhittaker P).sectionVal (-s) =
      ((-1 : ℤ) : ℝ) * Real.exp (-(2 * Real.log P.leviMatrix.det.re) * s) *
        (Real.sinh (greenParam * s) * (archimedeanCoherentWhittaker P).sectionVal s)
    have hcs := sectionVal_neg_eq hcoh s
    have hrs : (archimedeanCoherentWhittaker P).rootSign = 1 := rfl
    have hlc : (archimedeanCoherentWhittaker P).logConductor = 2 * Real.log P.leviMatrix.det.re :=
      rfl
    rw [hrs, hlc, Int.cast_one, one_mul] at hcs
    have hneg_arg : greenParam * (-s) = -(greenParam * s) := by ring
    rw [hneg_arg, Real.sinh_neg, hcs, Int.cast_neg, Int.cast_one]
    ring

/-- Central vanishing $W_{T, \infty}^-(y, \xi, 0) = 0$ of the incoherent archimedean Whittaker
section. -/
theorem archimedeanIncoherentWhittaker_central_vanishing {n : ℕ}
    (P : HermitianSiegelPoint n) (greenParam : ℝ) :
    (archimedeanIncoherentWhittaker P greenParam).sectionVal 0 = 0 := by
  unfold archimedeanIncoherentWhittaker
  simp

/-- Central first derivative of the incoherent archimedean Whittaker section:
$(W_{T, \infty}^-)'(y, \xi, 0) = \xi \cdot W_{T, \infty}^+(y, 0)$. -/
theorem archimedeanIncoherentWhittaker_centralDeriv {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) (greenParam : ℝ) :
    deriv (archimedeanIncoherentWhittaker P greenParam).sectionVal 0 =
      greenParam * (archimedeanCoherentWhittaker P).sectionVal 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ greenParam * s) greenParam 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul greenParam
  have hsinh :
      HasDerivAt (fun s : ℝ ↦ Real.sinh (greenParam * s))
        (Real.cosh (greenParam * 0) * greenParam) 0 :=
    hlin.sinh
  have hcoh_d :
      HasDerivAt (archimedeanCoherentWhittaker P).sectionVal
        (deriv (archimedeanCoherentWhittaker P).sectionVal 0) 0 :=
    (differentiableAt_sectionVal (isLocalWhittakerFunctionalEq_archimedeanCoherent hP) 0).hasDerivAt
  have hprod :
      HasDerivAt (archimedeanIncoherentWhittaker P greenParam).sectionVal
        (Real.cosh (greenParam * 0) * greenParam *
            (archimedeanCoherentWhittaker P).sectionVal 0 +
          Real.sinh (greenParam * 0) *
            deriv (archimedeanCoherentWhittaker P).sectionVal 0) 0 :=
    hsinh.mul hcoh_d
  rw [hprod.deriv]
  simp

/-- The normalized central derivative ratio of `archimedeanIncoherentWhittaker P greenParam`
relative to `archimedeanCoherentWhittaker P` recovers `greenParam` exactly in every rank `n`. -/
theorem normalizedWhittakerDerivRatio_archimedean {n : ℕ} {P : HermitianSiegelPoint n}
    (hP : IsPositiveSiegelPoint P) (greenParam : ℝ) :
    normalizedWhittakerDerivRatio
      (archimedeanIncoherentWhittaker P greenParam)
      (archimedeanCoherentWhittaker P) = greenParam := by
  unfold normalizedWhittakerDerivRatio
  rw [archimedeanIncoherentWhittaker_centralDeriv hP greenParam]
  have hpos := ne_of_gt (archimedeanCoherentWhittaker_zero_pos hP)
  exact mul_div_cancel_right₀ greenParam hpos

end ArchimedeanWhittaker

/-! ### Part 7: Concrete Higher-Rank (`n = 2` and `n = 3`) Complex Hermitian Ground Producers -/

section HigherRankGroundProducers

/-- Explicit rank-`2` complex Hermitian Fourier matrix
$T_2 = \begin{pmatrix} 2 & i \\ -i & 2 \end{pmatrix} \in M_2(\mathbb{C})$ of determinant $3$. -/
def rankTwoFourierMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 2 else Complex.I
    else
      if j = 0 then -Complex.I else 2

/-- Explicit rank-`2` positive definite diagonal Levi matrix
$y_2 = \mathrm{diag}(2, 1) \in M_2(\mathbb{C})$ of determinant $2$. -/
def rankTwoLeviMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 2 else 0
    else
      if j = 0 then 0 else 1

/-- Explicit rank-`3` complex Hermitian Fourier matrix
$T_3 = \begin{pmatrix} 3 & i & 0 \\ -i & 2 & 0 \\ 0 & 0 & 4 \end{pmatrix} \in M_3(\mathbb{C})$
of determinant $20$. -/
def rankThreeFourierMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 3 else if j = 1 then Complex.I else 0
    else if i = 1 then
      if j = 0 then -Complex.I else if j = 1 then 2 else 0
    else
      if j = 2 then 4 else 0

/-- Explicit rank-`3` positive definite diagonal Levi matrix
$y_3 = \mathrm{diag}(1, 2, 3) \in M_3(\mathbb{C})$ of determinant $6$. -/
def rankThreeLeviMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else 0
    else if i = 1 then
      if j = 1 then 2 else 0
    else
      if j = 2 then 3 else 0

/-- `rankTwoFourierMatrix` is complex Hermitian ($T_2^* = T_2$). -/
theorem rankTwoFourierMatrix_isHermitian : rankTwoFourierMatrix.IsHermitian := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [rankTwoFourierMatrix]

/-- `rankTwoFourierMatrix` has determinant $3 \neq 0$. -/
theorem rankTwoFourierMatrix_det : rankTwoFourierMatrix.det = 3 := by
  rw [Matrix.det_fin_two]
  simp [rankTwoFourierMatrix]
  norm_num

/-- `rankTwoLeviMatrix` is Hermitian with determinant $2$. -/
theorem rankTwoLeviMatrix_isHermitian_and_det :
    rankTwoLeviMatrix.IsHermitian ∧ rankTwoLeviMatrix.det = 2 := by
  constructor
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [rankTwoLeviMatrix]
  · rw [Matrix.det_fin_two]
    simp [rankTwoLeviMatrix]

/-- `rankThreeFourierMatrix` is complex Hermitian ($T_3^* = T_3$). -/
theorem rankThreeFourierMatrix_isHermitian : rankThreeFourierMatrix.IsHermitian := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [rankThreeFourierMatrix]

/-- `rankThreeFourierMatrix` has determinant $20 \neq 0$. -/
theorem rankThreeFourierMatrix_det : rankThreeFourierMatrix.det = 20 := by
  rw [Matrix.det_fin_three]
  simp [rankThreeFourierMatrix]
  norm_num

/-- `rankThreeLeviMatrix` is Hermitian with determinant $6$. -/
theorem rankThreeLeviMatrix_isHermitian_and_det :
    rankThreeLeviMatrix.IsHermitian ∧ rankThreeLeviMatrix.det = 6 := by
  constructor
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [rankThreeLeviMatrix]
  · rw [Matrix.det_fin_three]
    simp [rankThreeLeviMatrix]
    norm_num

/-- Closed rank-`2` ground `HermitianSiegelPoint` on $U(2, 2)$. -/
def rankTwoSiegelPoint : HermitianSiegelPoint 2 where
  fourierMatrix := rankTwoFourierMatrix
  leviMatrix := rankTwoLeviMatrix

/-- Closed rank-`3` ground `HermitianSiegelPoint` on $U(3, 3)$. -/
def rankThreeSiegelPoint : HermitianSiegelPoint 3 where
  fourierMatrix := rankThreeFourierMatrix
  leviMatrix := rankThreeLeviMatrix

/-- `rankTwoSiegelPoint` satisfies `IsPositiveSiegelPoint`. -/
theorem isPositiveSiegelPoint_rankTwo : IsPositiveSiegelPoint rankTwoSiegelPoint := by
  refine ⟨rankTwoFourierMatrix_isHermitian, ?_, rankTwoLeviMatrix_isHermitian_and_det.1, ?_⟩
  · simp [rankTwoSiegelPoint, rankTwoFourierMatrix_det]
  · simp [rankTwoSiegelPoint, rankTwoLeviMatrix_isHermitian_and_det.2]

/-- `rankThreeSiegelPoint` satisfies `IsPositiveSiegelPoint`. -/
theorem isPositiveSiegelPoint_rankThree : IsPositiveSiegelPoint rankThreeSiegelPoint := by
  refine ⟨rankThreeFourierMatrix_isHermitian, ?_, rankThreeLeviMatrix_isHermitian_and_det.1, ?_⟩
  · simp [rankThreeSiegelPoint, rankThreeFourierMatrix_det]
  · simp [rankThreeSiegelPoint, rankThreeLeviMatrix_isHermitian_and_det.2]

/-- Closed rank-`2` coherent `LocalWhittakerFactor` producer. -/
noncomputable def rankTwoCoherentFactor : LocalWhittakerFactor 2 :=
  archimedeanCoherentWhittaker rankTwoSiegelPoint

/-- Closed rank-`3` coherent `LocalWhittakerFactor` producer. -/
noncomputable def rankThreeCoherentFactor : LocalWhittakerFactor 3 :=
  archimedeanCoherentWhittaker rankThreeSiegelPoint

/-- Closed rank-`2` incoherent `LocalWhittakerFactor` (with Green slope `3`). -/
noncomputable def rankTwoIncoherentFactor : LocalWhittakerFactor 2 :=
  archimedeanIncoherentWhittaker rankTwoSiegelPoint 3

/-- Closed rank-`3` incoherent `LocalWhittakerFactor` (with Green slope `5`). -/
noncomputable def rankThreeIncoherentFactor : LocalWhittakerFactor 3 :=
  archimedeanIncoherentWhittaker rankThreeSiegelPoint 5

/-- Satisfaction of `IsLocalWhittakerFunctionalEq` for both rank-`2` local factors. -/
theorem isLocalWhittakerFunctionalEq_rankTwo_factors :
    IsLocalWhittakerFunctionalEq rankTwoCoherentFactor ∧
      IsLocalWhittakerFunctionalEq rankTwoIncoherentFactor :=
  ⟨isLocalWhittakerFunctionalEq_archimedeanCoherent isPositiveSiegelPoint_rankTwo,
    isLocalWhittakerFunctionalEq_archimedeanIncoherent isPositiveSiegelPoint_rankTwo 3⟩

/-- Satisfaction of `IsLocalWhittakerFunctionalEq` for both rank-`3` local factors. -/
theorem isLocalWhittakerFunctionalEq_rankThree_factors :
    IsLocalWhittakerFunctionalEq rankThreeCoherentFactor ∧
      IsLocalWhittakerFunctionalEq rankThreeIncoherentFactor :=
  ⟨isLocalWhittakerFunctionalEq_archimedeanCoherent isPositiveSiegelPoint_rankThree,
    isLocalWhittakerFunctionalEq_archimedeanIncoherent isPositiveSiegelPoint_rankThree 5⟩

/-- Closed rank-`2` globally incoherent `AdelicWhittakerProduct` over `Fin 2` with singleton
incoherent locus `{0}`. -/
noncomputable def rankTwoIncoherentAdelicProduct : AdelicWhittakerProduct (Fin 2) 2 where
  places := Finset.univ
  fourierMatrix := rankTwoFourierMatrix
  localFactor := fun p ↦ if p = 0 then rankTwoIncoherentFactor else rankTwoCoherentFactor

/-- Closed rank-`3` globally incoherent `AdelicWhittakerProduct` over `Fin 3` with singleton
incoherent locus `{0}`. -/
noncomputable def rankThreeIncoherentAdelicProduct : AdelicWhittakerProduct (Fin 3) 3 where
  places := Finset.univ
  fourierMatrix := rankThreeFourierMatrix
  localFactor := fun p ↦ if p = 0 then rankThreeIncoherentFactor else rankThreeCoherentFactor

/-- Closed rank-`2` globally coherent `AdelicWhittakerProduct` over `Fin 2` (`Incoh = ∅`). -/
noncomputable def rankTwoCoherentAdelicProduct : AdelicWhittakerProduct (Fin 2) 2 where
  places := Finset.univ
  fourierMatrix := rankTwoFourierMatrix
  localFactor := fun _ ↦ rankTwoCoherentFactor

/-- Closed rank-`3` globally coherent `AdelicWhittakerProduct` over `Fin 3` (`Incoh = ∅`). -/
noncomputable def rankThreeCoherentAdelicProduct : AdelicWhittakerProduct (Fin 3) 3 where
  places := Finset.univ
  fourierMatrix := rankThreeFourierMatrix
  localFactor := fun _ ↦ rankThreeCoherentFactor

/-- Closed rank-`2` triple-incoherent `AdelicWhittakerProduct` over `Fin 3` (`|Incoh| = 3`,
globally incoherent yet having vanishing central first and second derivatives). -/
noncomputable def rankTwoTripleIncoherentProduct : AdelicWhittakerProduct (Fin 3) 2 where
  places := Finset.univ
  fourierMatrix := rankTwoFourierMatrix
  localFactor := fun _ ↦ rankTwoIncoherentFactor

/-- `rankTwoIncoherentAdelicProduct` is globally incoherent with singleton `incoherentPlaces = {0}`,
central vanishing `eval 0 = 0`, and exact positive central derivative
`deriv eval 0 = 3 * rankTwoCoherentFactor.sectionVal 0 ^ 2 > 0`. -/
theorem rankTwoIncoherentAdelicProduct_properties :
    IsGloballyIncoherent rankTwoIncoherentAdelicProduct ∧
      rankTwoIncoherentAdelicProduct.incoherentPlaces = {0} ∧
      rankTwoIncoherentAdelicProduct.eval 0 = 0 ∧
      deriv rankTwoIncoherentAdelicProduct.eval 0 =
        3 * rankTwoCoherentFactor.sectionVal 0 ^ 2 ∧
      0 < deriv rankTwoIncoherentAdelicProduct.eval 0 := by
  have hfac : IsAdelicWhittakerFactorization rankTwoIncoherentAdelicProduct := by
    refine ⟨rankTwoFourierMatrix_isHermitian, ?_, fun v _hv ↦ ?_⟩
    · simp [rankTwoIncoherentAdelicProduct, rankTwoFourierMatrix_det]
    · fin_cases v
      · exact ⟨rfl, isLocalWhittakerFunctionalEq_rankTwo_factors.2⟩
      · exact ⟨rfl, isLocalWhittakerFunctionalEq_rankTwo_factors.1⟩
  have hsingle : rankTwoIncoherentAdelicProduct.incoherentPlaces = {0} := by
    ext v
    rw [mem_incoherentPlaces_iff, Finset.mem_singleton]
    by_cases hv : v = 0
    · subst hv
      simp [rankTwoIncoherentAdelicProduct, rankTwoIncoherentFactor,
        archimedeanIncoherentWhittaker]
    · simp [rankTwoIncoherentAdelicProduct, hv, rankTwoCoherentFactor,
        archimedeanCoherentWhittaker]
  have hinc : IsGloballyIncoherent rankTwoIncoherentAdelicProduct := by
    rw [isGloballyIncoherent_iff_odd_card_incoherentPlaces hfac, hsingle]
    simp
  have hderiv_eq : deriv rankTwoIncoherentAdelicProduct.eval 0 =
      3 * rankTwoCoherentFactor.sectionVal 0 ^ 2 := by
    rw [kudla_centralDeriv_singleton_localization hfac hsingle]
    have hd₀ : deriv rankTwoIncoherentFactor.sectionVal 0 =
        3 * rankTwoCoherentFactor.sectionVal 0 :=
      archimedeanIncoherentWhittaker_centralDeriv isPositiveSiegelPoint_rankTwo 3
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp only [rankTwoIncoherentAdelicProduct, ↓reduceIte, herase, Finset.prod_singleton,
      show (1 : Fin 2) ≠ 0 by decide, hd₀]
    ring
  have hpos := archimedeanCoherentWhittaker_zero_pos isPositiveSiegelPoint_rankTwo
  have hderiv_pos : 0 < deriv rankTwoIncoherentAdelicProduct.eval 0 := by
    rw [hderiv_eq]
    exact mul_pos (by norm_num) (pow_pos hpos 2)
  exact ⟨hinc, hsingle, global_central_vanishing_of_functional_eq hinc, hderiv_eq, hderiv_pos⟩

/-- `rankThreeIncoherentAdelicProduct` is globally incoherent with singleton
`incoherentPlaces = {0}`, central vanishing `eval 0 = 0`, and exact positive central derivative
`deriv eval 0 = 5 * rankThreeCoherentFactor.sectionVal 0 ^ 3 > 0`. -/
theorem rankThreeIncoherentAdelicProduct_properties :
    IsGloballyIncoherent rankThreeIncoherentAdelicProduct ∧
      rankThreeIncoherentAdelicProduct.incoherentPlaces = {0} ∧
      rankThreeIncoherentAdelicProduct.eval 0 = 0 ∧
      deriv rankThreeIncoherentAdelicProduct.eval 0 =
        5 * rankThreeCoherentFactor.sectionVal 0 ^ 3 ∧
      0 < deriv rankThreeIncoherentAdelicProduct.eval 0 := by
  have hfac : IsAdelicWhittakerFactorization rankThreeIncoherentAdelicProduct := by
    refine ⟨rankThreeFourierMatrix_isHermitian, ?_, fun v _hv ↦ ?_⟩
    · simp [rankThreeIncoherentAdelicProduct, rankThreeFourierMatrix_det]
    · fin_cases v
      · exact ⟨rfl, isLocalWhittakerFunctionalEq_rankThree_factors.2⟩
      · exact ⟨rfl, isLocalWhittakerFunctionalEq_rankThree_factors.1⟩
      · exact ⟨rfl, isLocalWhittakerFunctionalEq_rankThree_factors.1⟩
  have hsingle : rankThreeIncoherentAdelicProduct.incoherentPlaces = {0} := by
    ext v
    rw [mem_incoherentPlaces_iff, Finset.mem_singleton]
    by_cases hv : v = 0
    · subst hv
      simp [rankThreeIncoherentAdelicProduct, rankThreeIncoherentFactor,
        archimedeanIncoherentWhittaker]
    · simp [rankThreeIncoherentAdelicProduct, hv, rankThreeCoherentFactor,
        archimedeanCoherentWhittaker]
  have hinc : IsGloballyIncoherent rankThreeIncoherentAdelicProduct := by
    rw [isGloballyIncoherent_iff_odd_card_incoherentPlaces hfac, hsingle]
    simp
  have hderiv_eq : deriv rankThreeIncoherentAdelicProduct.eval 0 =
      5 * rankThreeCoherentFactor.sectionVal 0 ^ 3 := by
    rw [kudla_centralDeriv_singleton_localization hfac hsingle]
    have hd₀ : deriv rankThreeIncoherentFactor.sectionVal 0 =
        5 * rankThreeCoherentFactor.sectionVal 0 :=
      archimedeanIncoherentWhittaker_centralDeriv isPositiveSiegelPoint_rankThree 5
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have hprod_eq :
        (∏ v ∈ ({1, 2} : Finset (Fin 3)),
          (rankThreeIncoherentAdelicProduct.localFactor v).sectionVal 0) =
        rankThreeCoherentFactor.sectionVal 0 ^ 2 := by
      rw [Finset.prod_pair (by decide)]
      simp only [rankThreeIncoherentAdelicProduct, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      ring
    rw [show rankThreeIncoherentAdelicProduct.places = Finset.univ from rfl, herase, hprod_eq]
    simp only [rankThreeIncoherentAdelicProduct, ↓reduceIte, hd₀]
    ring
  have hpos : 0 < rankThreeCoherentFactor.sectionVal 0 :=
    archimedeanCoherentWhittaker_zero_pos isPositiveSiegelPoint_rankThree
  have hderiv_pos : 0 < deriv rankThreeIncoherentAdelicProduct.eval 0 := by
    rw [hderiv_eq]
    exact mul_pos (by norm_num) (pow_pos hpos 3)
  exact ⟨hinc, hsingle, global_central_vanishing_of_functional_eq hinc, hderiv_eq, hderiv_pos⟩

/-- Both `rankTwoCoherentAdelicProduct` and `rankThreeCoherentAdelicProduct` satisfy
`IsGloballyCoherent` and have strictly positive central values `0 < eval 0`, proving that central
vanishing fails without incoherence. -/
theorem higherRank_coherentAdelicProducts_nonvanishing :
    IsGloballyCoherent rankTwoCoherentAdelicProduct ∧
      0 < rankTwoCoherentAdelicProduct.eval 0 ∧
      IsGloballyCoherent rankThreeCoherentAdelicProduct ∧
      0 < rankThreeCoherentAdelicProduct.eval 0 := by
  have hfac₂ : IsAdelicWhittakerFactorization rankTwoCoherentAdelicProduct := by
    refine ⟨rankTwoFourierMatrix_isHermitian, ?_, ?_⟩
    · simp [rankTwoCoherentAdelicProduct, rankTwoFourierMatrix_det]
    · intro _v _hv
      exact ⟨rfl, isLocalWhittakerFunctionalEq_rankTwo_factors.1⟩
  have hcoh₂ : IsGloballyCoherent rankTwoCoherentAdelicProduct := by
    refine ⟨hfac₂, ?_⟩
    simp [AdelicWhittakerProduct.globalRootSign, rankTwoCoherentAdelicProduct,
      rankTwoCoherentFactor, archimedeanCoherentWhittaker]
  have hpos₂ : 0 < rankTwoCoherentAdelicProduct.eval 0 :=
    Finset.prod_pos fun _ _ ↦ archimedeanCoherentWhittaker_zero_pos isPositiveSiegelPoint_rankTwo
  have hfac₃ : IsAdelicWhittakerFactorization rankThreeCoherentAdelicProduct := by
    refine ⟨rankThreeFourierMatrix_isHermitian, ?_, ?_⟩
    · simp [rankThreeCoherentAdelicProduct, rankThreeFourierMatrix_det]
    · intro _v _hv
      exact ⟨rfl, isLocalWhittakerFunctionalEq_rankThree_factors.1⟩
  have hcoh₃ : IsGloballyCoherent rankThreeCoherentAdelicProduct := by
    refine ⟨hfac₃, ?_⟩
    simp [AdelicWhittakerProduct.globalRootSign, rankThreeCoherentAdelicProduct,
      rankThreeCoherentFactor, archimedeanCoherentWhittaker]
  have hpos₃ : 0 < rankThreeCoherentAdelicProduct.eval 0 :=
    Finset.prod_pos fun _ _ ↦ archimedeanCoherentWhittaker_zero_pos isPositiveSiegelPoint_rankThree
  exact ⟨hcoh₂, hpos₂, hcoh₃, hpos₃⟩

/-- Standalone rank-`2` ground witness for `IsGloballyIncoherent`. -/
theorem isGloballyIncoherent_rankTwo : IsGloballyIncoherent rankTwoIncoherentAdelicProduct :=
  rankTwoIncoherentAdelicProduct_properties.1

/-- Standalone rank-`3` ground witness for `IsGloballyIncoherent`. -/
theorem isGloballyIncoherent_rankThree : IsGloballyIncoherent rankThreeIncoherentAdelicProduct :=
  rankThreeIncoherentAdelicProduct_properties.1

/-- Standalone rank-`2` ground witness for `IsAdelicWhittakerFactorization`. -/
theorem isAdelicWhittakerFactorization_rankTwo :
    IsAdelicWhittakerFactorization rankTwoIncoherentAdelicProduct :=
  rankTwoIncoherentAdelicProduct_properties.1.1

/-- Standalone rank-`3` ground witness for `IsAdelicWhittakerFactorization`. -/
theorem isAdelicWhittakerFactorization_rankThree :
    IsAdelicWhittakerFactorization rankThreeIncoherentAdelicProduct :=
  rankThreeIncoherentAdelicProduct_properties.1.1

/-- Standalone rank-`2` ground witness for `IsGloballyCoherent`. -/
theorem isGloballyCoherent_rankTwo : IsGloballyCoherent rankTwoCoherentAdelicProduct :=
  higherRank_coherentAdelicProducts_nonvanishing.1

/-- Standalone rank-`3` ground witness for `IsGloballyCoherent`. -/
theorem isGloballyCoherent_rankThree : IsGloballyCoherent rankThreeCoherentAdelicProduct :=
  higherRank_coherentAdelicProducts_nonvanishing.2.2.1

/-- Sharpness of singleton incoherence: `rankTwoTripleIncoherentProduct` is globally incoherent
($\varepsilon(T) = (-1)^3 = -1$), yet both its central first derivative and central second
derivative vanish identically because $|\mathrm{Incoh}(T)| = 3 \ge 2$. -/
theorem rankTwoTripleIncoherentProduct_sharpness :
    IsGloballyIncoherent rankTwoTripleIncoherentProduct ∧
      rankTwoTripleIncoherentProduct.incoherentPlaces.card = 3 ∧
      deriv rankTwoTripleIncoherentProduct.eval 0 = 0 ∧
      iteratedDeriv 2 rankTwoTripleIncoherentProduct.eval 0 = 0 := by
  have hfac : IsAdelicWhittakerFactorization rankTwoTripleIncoherentProduct := by
    refine ⟨rankTwoFourierMatrix_isHermitian, ?_, ?_⟩
    · simp [rankTwoTripleIncoherentProduct, rankTwoFourierMatrix_det]
    · intro _v _hv
      exact ⟨rfl, isLocalWhittakerFunctionalEq_rankTwo_factors.2⟩
  have hcard : rankTwoTripleIncoherentProduct.incoherentPlaces.card = 3 := by
    have hall : rankTwoTripleIncoherentProduct.incoherentPlaces = Finset.univ := by
      ext v
      simp [AdelicWhittakerProduct.incoherentPlaces, rankTwoTripleIncoherentProduct,
        rankTwoIncoherentFactor, archimedeanIncoherentWhittaker]
    rw [hall]
    simp
  have hinc : IsGloballyIncoherent rankTwoTripleIncoherentProduct := by
    rw [isGloballyIncoherent_iff_odd_card_incoherentPlaces hfac, hcard]
    decide
  have hd₁ : deriv rankTwoTripleIncoherentProduct.eval 0 = 0 :=
    centralDeriv_eq_zero_of_two_le_card_incoherentPlaces hfac (by omega)
  have hd₂ : iteratedDeriv 2 rankTwoTripleIncoherentProduct.eval 0 = 0 :=
    iteratedDeriv_eq_zero_of_lt_card_incoherentPlaces hfac (by omega)
  exact ⟨hinc, hcard, hd₁, hd₂⟩

end HigherRankGroundProducers

end AlgebraicGeometry.Arakelov
