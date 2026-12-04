module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import PaperLib.NumberTheory.UnitaryShimura.ZeroLocusLattice
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Oscillator Representations, Hermitian Moment Twists, and Convergent Unitary Theta Integrals

Schrödinger-model oscillator representations, Hermitian moment-matrix character twists, global
theta kernels, rational automorphic invariance, and Weil-range ($m > 2n$) orbital-integral
convergence for unitary dual pairs $(\mathrm{U}(V), \mathrm{U}(W)) \simeq
(\mathrm{U}(V), \mathrm{U}(n, n))$ over quadratic extensions $K/\mathbb{Q}$.

## Main declarations

* `UnitaryShimura.HermitianSpace.unitarySubgroup`, `UnitaryShimura.unitaryTupleAction`,
  `UnitaryShimura.conjTransposeBy`, `UnitaryShimura.momentMatrix`,
  `UnitaryShimura.diagMomentMatrix`, `UnitaryShimura.tupleMulMat`,
  `UnitaryShimura.momentTracePairing`, `UnitaryShimura.HermitianSpace.skewHermitianForm`,
  `UnitaryShimura.conjTransposeBy_diagMomentMatrix`,
  `UnitaryShimura.momentMatrix_unitaryTupleAction`,
  `UnitaryShimura.diagMomentMatrix_unitaryTupleAction`,
  `UnitaryShimura.momentMatrix_tupleMulMat`, `UnitaryShimura.diagMomentMatrix_tupleMulMat`,
  `UnitaryShimura.conj_trace_mul_diagMomentMatrix`, `UnitaryShimura.momentTracePairing_add`,
  `UnitaryShimura.momentTracePairing_unitaryTupleAction`,
  `UnitaryShimura.momentTracePairing_tupleMulMat`,
  `UnitaryShimura.HermitianSpace.skewHermitianForm_skew`,
  `UnitaryShimura.HermitianSpace.unitarySubgroup_preserves_skewHermitianForm`:
  unitary automorphism subgroups, Hermitian moment matrices $T_H(x)$, $\mathrm{GL}_n(K)$ Levi
  covariance, rational trace pairings, and $\sigma$-skew-Hermitian dual forms.
* `UnitaryShimura.weilMomentPhase`, `UnitaryShimura.weilUnitaryCLM`,
  `UnitaryShimura.weilUnipotentCLM`, `UnitaryShimura.weilLeviCLM`,
  `UnitaryShimura.weilFourierCLM`, `UnitaryShimura.weilFourierInvCLM`,
  `UnitaryShimura.hasTemperateGrowth_weilMomentPhase`,
  `UnitaryShimura.weilUnitaryCLM_one`, `UnitaryShimura.weilUnitaryCLM_mul`,
  `UnitaryShimura.weilUnipotentCLM_zero`, `UnitaryShimura.weilUnipotentCLM_add`,
  `UnitaryShimura.weilUnipotentCLM_neg_comp`,
  `UnitaryShimura.integral_inner_weilUnitaryCLM`, `UnitaryShimura.integral_norm_sq_weilUnitaryCLM`,
  `UnitaryShimura.integral_inner_weilUnipotentCLM`,
  `UnitaryShimura.integral_norm_sq_weilUnipotentCLM`,
  `UnitaryShimura.integral_inner_weilLeviCLM`, `UnitaryShimura.integral_norm_sq_weilLeviCLM`,
  `UnitaryShimura.integral_inner_weilFourierCLM`, `UnitaryShimura.integral_norm_sq_weilFourierCLM`,
  `UnitaryShimura.weilFourierInvCLM_comp_weilFourierCLM`,
  `UnitaryShimura.weilFourierCLM_comp_weilFourierInvCLM`,
  `UnitaryShimura.weilUnitaryCLM_conj_weilUnipotentCLM`,
  `UnitaryShimura.weilUnitaryCLM_comm_weilUnipotentCLM`,
  `UnitaryShimura.weilLeviCLM_comp_weilUnipotentCLM`,
  `UnitaryShimura.weilLeviCLM_mul_cocycle`, `UnitaryShimura.weilFourierCLM_comp_weilUnitaryCLM`,
  `UnitaryShimura.weilFourierInvCLM_gaussian_pi`:
  Schrödinger-model operators on $\mathcal{S}(E, \mathbb{C})$, Plancherel $L^2$-unitarity, Siegel
  parabolic cocycle laws, dual-pair commutativity, and fixed Gaussian test vector.
* `UnitaryShimura.IsDualPairRep`, `UnitaryShimura.dualPairThetaKernel`,
  `UnitaryShimura.intLatticeVec`, `UnitaryShimura.schwartzLatticeEval`,
  `UnitaryShimura.schwartzEuclideanUnipotentRep`, `UnitaryShimura.schwartzEuclideanUnitaryRep`,
  `UnitaryShimura.isDualPairRep_schwartzEuclidean`, `UnitaryShimura.unitaryTupleEquiv`,
  `UnitaryShimura.finsuppPhaseTwist`, `UnitaryShimura.finsuppEval`,
  `UnitaryShimura.finsuppHermitianUnipotentRep`, `UnitaryShimura.finsuppHermitianUnitaryRep`,
  `UnitaryShimura.isDualPairRep_finsuppHermitian`,
  `UnitaryShimura.isDualPairRep_quadNeg3Sig21`, `UnitaryShimura.isDualPairRep_quadNeg3Sig11`,
  `UnitaryShimura.dualPairThetaKernel_add`, `UnitaryShimura.dualPairThetaKernel_smul`,
  `UnitaryShimura.dualPairThetaKernel_mul_actG`, `UnitaryShimura.dualPairThetaKernel_mul_actH`,
  `UnitaryShimura.dualPairThetaKernel_ratH_invariant`,
  `UnitaryShimura.dualPairThetaKernel_unipotent_invariant`,
  `UnitaryShimura.dualPairThetaKernel_levi_invariant`,
  `UnitaryShimura.dualPairThetaKernel_poisson_invariant`:
  dual-pair oscillator representations on Mathlib `Representation`, ground realizations over
  $\mathbb{R}^d$, general Hermitian spaces, and $\mathbb{Q}(\sqrt{-3})$, theta kernels, and
  rational automorphic invariance.
* `UnitaryShimura.boundaryGrowthExp`, `UnitaryShimura.boundaryIntegrandExp`,
  `UnitaryShimura.InWeilRange`, `UnitaryShimura.thetaIntegral`,
  `UnitaryShimura.orbitalTermIntegral`, `UnitaryShimura.integrableOn_boundaryMajorant_iff`,
  `UnitaryShimura.forall_boundary_integrableOn_iff`,
  `UnitaryShimura.inWeilRange_iff_forall_witt_integrableOn`,
  `UnitaryShimura.integral_boundaryMajorant_eq`,
  `UnitaryShimura.thetaIntegral_eq_tsum_orbitalTermIntegral`,
  `UnitaryShimura.norm_thetaIntegral_le_tsum`, `UnitaryShimura.thetaIntegral_ratG_invariant`,
  `UnitaryShimura.thetaIntegral_actH_invariant`:
  Weil convergence range $2n < m$, Siegel-domain boundary integrability characterization, and
  termwise orbital interchange.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped ComplexInnerProductSpace ContDiff FourierTransform Matrix Real SchwartzMap Topology

namespace UnitaryShimura

/-! ### 1. Unitary Isometry Subgroups, Skew-Hermitian Duals, and Hermitian Moment Matrices -/

section TupleMatAction

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Left matrix action $(A \star x)_i = \sum_k A_{i k} x_k$ of $\mathrm{Mat}_n(K)$ on $V^n$. -/
def tupleMulMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → V) : Fin n → V :=
  fun i ↦ ∑ k : Fin n, A i k • x k

@[scoped simp]
theorem tupleMulMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → V) (i : Fin n) :
    tupleMulMat A x i = ∑ k : Fin n, A i k • x k :=
  rfl

end TupleMatAction

section MomentCalculus

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The unitary automorphism subgroup $\mathrm{U}(H) \le \mathrm{Aut}_K(V)$ of $K$-linear
equivalences preserving the Hermitian form `H.form`. -/
def HermitianSpace.unitarySubgroup (H : HermitianSpace K σ V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {u : V ≃ₗ[K] V | ∀ v w : V, H.form (u v) (u w) = H.form v w}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := fun {u₁ u₂} hu₁ hu₂ v w ↦ by
    change H.form (u₁ (u₂ v)) (u₁ (u₂ w)) = H.form v w
    rw [hu₁ (u₂ v) (u₂ w), hu₂ v w]
  inv_mem' := fun {u} hu v w ↦ by
    change H.form (u.symm v) (u.symm w) = H.form v w
    have h1 := hu (u.symm v) (u.symm w)
    rw [u.apply_symm_apply, u.apply_symm_apply] at h1
    exact h1.symm

@[scoped simp]
theorem HermitianSpace.mem_unitarySubgroup_iff (H : HermitianSpace K σ V) {u : V ≃ₗ[K] V} :
    u ∈ H.unitarySubgroup ↔ ∀ v w : V, H.form (u v) (u w) = H.form v w :=
  Iff.rfl

/-- Diagonal action of a unitary transformation $u \in \mathrm{U}(H)$ on $n$-tuples $x \in V^n$. -/
def unitaryTupleAction (H : HermitianSpace K σ V) {n : ℕ}
    (u : H.unitarySubgroup) (x : Fin n → V) : Fin n → V :=
  fun i ↦ u.1 (x i)

@[scoped simp]
theorem unitaryTupleAction_apply (H : HermitianSpace K σ V) {n : ℕ}
    (u : H.unitarySubgroup) (x : Fin n → V) (i : Fin n) :
    unitaryTupleAction H u x i = u.1 (x i) :=
  rfl

/-- The $\sigma$-conjugate transpose $(A^{*,\sigma})_{j i} = \sigma(A_{i j})$ over $K$. -/
def conjTransposeBy (σ : K ≃ₐ[ℚ] K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin n) (Fin m) K :=
  Aᵀ.map σ

@[scoped simp]
theorem conjTransposeBy_apply (σ : K ≃ₐ[ℚ] K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (i : Fin n) (j : Fin m) :
    conjTransposeBy σ A i j = σ (A j i) :=
  rfl

/-- The sesquilinear $n \times n$ moment matrix $M_H(x, y)_{i j} = h(x_i, y_j)$ on $V^n$. -/
def momentMatrix (H : HermitianSpace K σ V) {n : ℕ}
    (x y : Fin n → V) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ H.form (x i) (y j)

@[scoped simp]
theorem momentMatrix_apply (H : HermitianSpace K σ V) {n : ℕ}
    (x y : Fin n → V) (i j : Fin n) :
    momentMatrix H x y i j = H.form (x i) (y j) :=
  rfl

/-- The Hermitian moment matrix $T_H(x)_{i j} = h(x_i, x_j)$ of a tuple $x \in V^n$. -/
def diagMomentMatrix (H : HermitianSpace K σ V) {n : ℕ}
    (x : Fin n → V) : Matrix (Fin n) (Fin n) K :=
  momentMatrix H x x

@[scoped simp]
theorem diagMomentMatrix_apply (H : HermitianSpace K σ V) {n : ℕ}
    (x : Fin n → V) (i j : Fin n) :
    diagMomentMatrix H x i j = H.form (x i) (x j) :=
  rfl

/-- The rational moment trace pairing
$\tau_{H, B}(x) = \mathrm{Tr}_{K/\mathbb{Q}}(\mathrm{tr}(B \, T_H(x))) \in \mathbb{Q}$. -/
def momentTracePairing (H : HermitianSpace K σ V) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (x : Fin n → V) : ℚ :=
  Algebra.trace ℚ K (Matrix.trace (B * diagMomentMatrix H x))

@[scoped simp]
theorem momentTracePairing_apply (H : HermitianSpace K σ V) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (x : Fin n → V) :
    momentTracePairing H B x = Algebra.trace ℚ K (Matrix.trace (B * diagMomentMatrix H x)) :=
  rfl

/-- The $\delta$-scaled sesquilinear form $w_\delta(v, w) = \delta \, h(v, w)$, which is
$\sigma$-skew-Hermitian when $\sigma(\delta) = -\delta$. -/
def HermitianSpace.skewHermitianForm (H : HermitianSpace K σ V) (δ : K) (v w : V) : K :=
  δ * H.form v w

@[scoped simp]
theorem HermitianSpace.skewHermitianForm_apply (H : HermitianSpace K σ V) (δ : K) (v w : V) :
    H.skewHermitianForm δ v w = δ * H.form v w :=
  rfl

/-- For involutive $\sigma$, the diagonal moment matrix $T_H(x)$ is $\sigma$-Hermitian:
$T_H(x)^{*,\sigma} = T_H(x)$. -/
theorem conjTransposeBy_diagMomentMatrix (H : HermitianSpace K σ V)
    (hσ : Function.Involutive σ) {n : ℕ} (x : Fin n → V) :
    conjTransposeBy σ (diagMomentMatrix H x) = diagMomentMatrix H x := by
  ext i j
  rw [conjTransposeBy_apply, diagMomentMatrix_apply, diagMomentMatrix_apply,
    H.symm (x i) (x j), hσ]

/-- Diagonal $\mathrm{U}(H)$-invariance of the sesquilinear moment matrix $M_H$. -/
theorem momentMatrix_unitaryTupleAction (H : HermitianSpace K σ V) {n : ℕ}
    (u : H.unitarySubgroup) (x y : Fin n → V) :
    momentMatrix H (unitaryTupleAction H u x) (unitaryTupleAction H u y) =
      momentMatrix H x y := by
  ext i j
  exact u.2 (x i) (y j)

/-- Diagonal $\mathrm{U}(H)$-invariance of the Hermitian moment matrix $T_H(x)$. -/
theorem diagMomentMatrix_unitaryTupleAction (H : HermitianSpace K σ V) {n : ℕ}
    (u : H.unitarySubgroup) (x : Fin n → V) :
    diagMomentMatrix H (unitaryTupleAction H u x) = diagMomentMatrix H x :=
  momentMatrix_unitaryTupleAction H u x x

/-- Siegel Levi matrix covariance of the sesquilinear moment matrix:
$M_H(A \star x, C \star y) = A \, M_H(x, y) \, C^{*,\sigma}$. -/
theorem momentMatrix_tupleMulMat (H : HermitianSpace K σ V) {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) K) (x y : Fin n → V) :
    momentMatrix H (tupleMulMat A x) (tupleMulMat C y) =
      A * momentMatrix H x y * conjTransposeBy σ C := by
  ext i j
  rw [momentMatrix_apply, tupleMulMat_apply, tupleMulMat_apply, map_sum]
  simp_rw [H.form_smul_right, map_sum, LinearMap.sum_apply, H.form_smul_left, Finset.mul_sum,
    Matrix.mul_apply, Finset.sum_mul, momentMatrix_apply, conjTransposeBy_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Siegel Levi matrix covariance of the Hermitian moment matrix:
$T_H(A \star x) = A \, T_H(x) \, A^{*,\sigma}$. -/
theorem diagMomentMatrix_tupleMulMat (H : HermitianSpace K σ V) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → V) :
    diagMomentMatrix H (tupleMulMat A x) =
      A * diagMomentMatrix H x * conjTransposeBy σ A :=
  momentMatrix_tupleMulMat H A A x x

/-- When $B^{*,\sigma} = B$ and $\sigma$ is involutive, $\mathrm{tr}(B \, T_H(x))$ is fixed by
$\sigma$. -/
theorem conj_trace_mul_diagMomentMatrix (H : HermitianSpace K σ V)
    (hσ : Function.Involutive σ) {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : conjTransposeBy σ B = B) (x : Fin n → V) :
    σ (Matrix.trace (B * diagMomentMatrix H x)) =
      Matrix.trace (B * diagMomentMatrix H x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul,
    diagMomentMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hBij : σ (B i j) = B j i := congrFun (congrFun hB j) i
  rw [hBij, H.symm (x i) (x j), hσ]

/-- Additivity of the rational moment trace pairing in the matrix $B$. -/
theorem momentTracePairing_add (H : HermitianSpace K σ V) {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) K) (x : Fin n → V) :
    momentTracePairing H (B₁ + B₂) x =
      momentTracePairing H B₁ x + momentTracePairing H B₂ x := by
  rw [momentTracePairing_apply, momentTracePairing_apply, momentTracePairing_apply,
    add_mul, Matrix.trace_add, map_add]

/-- Diagonal $\mathrm{U}(H)$-invariance of the rational moment trace pairing $\tau_{H, B}$. -/
theorem momentTracePairing_unitaryTupleAction (H : HermitianSpace K σ V) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (u : H.unitarySubgroup) (x : Fin n → V) :
    momentTracePairing H B (unitaryTupleAction H u x) = momentTracePairing H B x := by
  rw [momentTracePairing_apply, diagMomentMatrix_unitaryTupleAction, momentTracePairing_apply]

/-- Siegel Levi equivariance of the rational moment trace pairing:
$\tau_{H, B}(A \star x) = \tau_{H, A^{*,\sigma} B A}(x)$. -/
theorem momentTracePairing_tupleMulMat (H : HermitianSpace K σ V) {n : ℕ}
    (B A : Matrix (Fin n) (Fin n) K) (x : Fin n → V) :
    momentTracePairing H B (tupleMulMat A x) =
      momentTracePairing H (conjTransposeBy σ A * B * A) x := by
  rw [momentTracePairing_apply, momentTracePairing_apply, diagMomentMatrix_tupleMulMat]
  have htr : Matrix.trace (B * (A * diagMomentMatrix H x * conjTransposeBy σ A)) =
      Matrix.trace (conjTransposeBy σ A * B * A * diagMomentMatrix H x) := by
    rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc B,
      Matrix.trace_mul_comm (B * A * diagMomentMatrix H x) (conjTransposeBy σ A)]
    simp only [Matrix.mul_assoc]
  rw [htr]

/-- When $\sigma(\delta) = -\delta$, the scaled form $w_\delta$ is $\sigma$-skew-Hermitian. -/
theorem HermitianSpace.skewHermitianForm_skew (H : HermitianSpace K σ V) {δ : K}
    (hδ : σ δ = -δ) (v w : V) :
    H.skewHermitianForm δ w v = -σ (H.skewHermitianForm δ v w) := by
  rw [skewHermitianForm_apply, skewHermitianForm_apply, map_mul, hδ, H.symm v w, neg_mul, neg_neg]

/-- Every unitary transformation $u \in \mathrm{U}(H)$ preserves the $\delta$-scaled
skew-Hermitian form $w_\delta$. -/
theorem HermitianSpace.unitarySubgroup_preserves_skewHermitianForm
    (H : HermitianSpace K σ V) (δ : K) (u : H.unitarySubgroup) (v w : V) :
    H.skewHermitianForm δ (u.1 v) (u.1 w) = H.skewHermitianForm δ v w := by
  rw [skewHermitianForm_apply, skewHermitianForm_apply, u.2 v w]

end MomentCalculus

/-! ### 2. Schrödinger Model of the Weil Representation on Schwartz Spaces -/

section SchrodingerModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic oscillator phase $\chi_S(x) = \exp(\pi i \langle x, S x \rangle_{\mathbb{R}})$
associated to a continuous $\mathbb{R}$-linear operator $S : E \toL[\mathbb{R}] E$. -/
def weilMomentPhase (S : E →L[ℝ] E) (x : E) : ℂ :=
  Complex.exp (((Real.pi * inner ℝ x (S x) : ℝ) : ℂ) * Complex.I)

@[scoped simp]
theorem weilMomentPhase_apply (S : E →L[ℝ] E) (x : E) :
    weilMomentPhase S x = Complex.exp (((Real.pi * inner ℝ x (S x) : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- Pointwise unit norm $|\chi_S(x)| = 1$ of the quadratic oscillator phase. -/
theorem norm_weilMomentPhase (S : E →L[ℝ] E) (x : E) :
    ‖weilMomentPhase S x‖ = 1 := by
  rw [weilMomentPhase_apply, Complex.norm_exp_ofReal_mul_I]

/-- Every quadratic oscillator phase $\chi_S$ is smooth of temperate growth on $E$. -/
theorem hasTemperateGrowth_weilMomentPhase (S : E →L[ℝ] E) :
    (weilMomentPhase S).HasTemperateGrowth := by
  have hinner : (fun x : E ↦ inner ℝ x (S x)).HasTemperateGrowth :=
    ContinuousLinearMap.bilinear_hasTemperateGrowth (innerSL ℝ)
      (ContinuousLinearMap.id ℝ E).hasTemperateGrowth S.hasTemperateGrowth
  have hscaled : (fun x : E ↦ Real.pi * inner ℝ x (S x)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Real.pi).mul hinner
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hscaled

/-- Unitary geometric action $(\omega_{\mathrm{unit}}(u)\varphi)(x) = \varphi(u^{-1} x)$ on
$\mathcal{S}(E, \mathbb{C})$ for $u : E \simeq_{\ell i} E$. -/
def weilUnitaryCLM (u : E ≃ₗᵢ[ℝ] E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ u.symm.toContinuousLinearEquiv

@[scoped simp]
theorem weilUnitaryCLM_apply (u : E ≃ₗᵢ[ℝ] E) (φ : 𝓢(E, ℂ)) (x : E) :
    weilUnitaryCLM u φ x = φ (u.symm x) :=
  rfl

/-- Unipotent moment-phase twist $(\omega_{\mathrm{unip}}(S)\varphi)(x) = \chi_S(x)\varphi(x)$ on
$\mathcal{S}(E, \mathbb{C})$. -/
def weilUnipotentCLM (S : E →L[ℝ] E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (weilMomentPhase S)

@[scoped simp]
theorem weilUnipotentCLM_apply (S : E →L[ℝ] E) (φ : 𝓢(E, ℂ)) (x : E) :
    weilUnipotentCLM S φ x = weilMomentPhase S x * φ x := by
  rw [weilUnipotentCLM, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_weilMomentPhase S),
    smul_eq_mul]

/-- Siegel Levi dilation $(\omega_{\mathrm{Levi}}(d, \xi, a)\varphi)(x) =
\xi |a|^{d/2} \varphi(a x)$ on $\mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
def weilLeviCLM (d : ℕ) (ξ : ℂ) (a : ℝ) (ha : a ≠ 0) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (ξ * ((|a| ^ ((d : ℝ) / 2) : ℝ) : ℂ)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha))

@[scoped simp]
theorem weilLeviCLM_apply (d : ℕ) (ξ : ℂ) (a : ℝ) (ha : a ≠ 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    weilLeviCLM d ξ a ha φ x = ξ * ((|a| ^ ((d : ℝ) / 2) : ℝ) : ℂ) * φ (a • x) :=
  rfl

section FourierOps

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Weyl-element Fourier operator $(\omega_{\mathrm{Four}}(\gamma)\varphi)(y) =
\gamma (\mathcal{F}\varphi)(y)$ on $\mathcal{S}(E, \mathbb{C})$. -/
def weilFourierCLM (γ : ℂ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  γ • SchwartzMap.fourierTransformCLM ℂ

@[scoped simp]
theorem weilFourierCLM_apply (γ : ℂ) (φ : 𝓢(E, ℂ)) (y : E) :
    weilFourierCLM γ φ y = γ * (𝓕 φ) y :=
  rfl

/-- Inverse Weyl-element Fourier operator $(\omega_{\mathrm{Four}}^{-1}(\gamma)\varphi)(x) =
\overline{\gamma} (\mathcal{F}^{-1}\varphi)(x)$ on $\mathcal{S}(E, \mathbb{C})$. -/
def weilFourierInvCLM (γ : ℂ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  star γ •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E))) ∘L
      SchwartzMap.fourierTransformCLM ℂ)

@[scoped simp]
theorem weilFourierInvCLM_apply (γ : ℂ) (φ : 𝓢(E, ℂ)) (x : E) :
    weilFourierInvCLM γ φ x = star γ * (𝓕⁻ φ) x :=
  rfl

end FourierOps

/-- Identity law $\omega_{\mathrm{unit}}(1) = \mathrm{id}$. -/
@[scoped simp]
theorem weilUnitaryCLM_one :
    weilUnitaryCLM (1 : E ≃ₗᵢ[ℝ] E) = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  ext φ x
  rfl

/-- Left-action homomorphism law
$\omega_{\mathrm{unit}}(u_1 u_2) =
\omega_{\mathrm{unit}}(u_1) \circ \omega_{\mathrm{unit}}(u_2)$. -/
theorem weilUnitaryCLM_mul (u₁ u₂ : E ≃ₗᵢ[ℝ] E) :
    weilUnitaryCLM (u₁ * u₂) = weilUnitaryCLM u₁ ∘L weilUnitaryCLM u₂ := by
  ext φ x
  rfl

/-- Zero twist law $\omega_{\mathrm{unip}}(0) = \mathrm{id}$. -/
@[scoped simp]
theorem weilUnipotentCLM_zero :
    weilUnipotentCLM (0 : E →L[ℝ] E) = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  ext φ x
  simp [weilUnipotentCLM_apply, weilMomentPhase_apply]

/-- Additive character twist law
$\omega_{\mathrm{unip}}(S_1 + S_2) =
\omega_{\mathrm{unip}}(S_1) \circ \omega_{\mathrm{unip}}(S_2)$. -/
theorem weilUnipotentCLM_add (S₁ S₂ : E →L[ℝ] E) :
    weilUnipotentCLM (S₁ + S₂) = weilUnipotentCLM S₁ ∘L weilUnipotentCLM S₂ := by
  ext φ x
  simp only [weilUnipotentCLM_apply, ContinuousLinearMap.comp_apply, add_apply,
    inner_add_right, mul_add, weilMomentPhase_apply]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc]

/-- Inversion law $\omega_{\mathrm{unip}}(-S) \circ \omega_{\mathrm{unip}}(S) = \mathrm{id}$. -/
theorem weilUnipotentCLM_neg_comp (S : E →L[ℝ] E) :
    weilUnipotentCLM (-S) ∘L weilUnipotentCLM S = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  rw [← weilUnipotentCLM_add, neg_add_cancel, weilUnipotentCLM_zero]

/-- Mixed-model conjugation identity:
$\omega_{\mathrm{unit}}(u) \circ \omega_{\mathrm{unip}}(S) \circ \omega_{\mathrm{unit}}(u^{-1}) =
\omega_{\mathrm{unip}}(u \circ S \circ u^{-1})$. -/
theorem weilUnitaryCLM_conj_weilUnipotentCLM (u : E ≃ₗᵢ[ℝ] E) (S : E →L[ℝ] E) :
    weilUnitaryCLM u ∘L weilUnipotentCLM S ∘L weilUnitaryCLM u.symm =
      weilUnipotentCLM
        (u.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
          u.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext φ x
  simp only [ContinuousLinearMap.comp_apply, weilUnitaryCLM_apply, weilUnipotentCLM_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply, weilMomentPhase_apply]
  have hinner : inner ℝ (u.symm x) (S (u.symm x)) = inner ℝ x (u (S (u.symm x))) := by
    have h1 := u.inner_map_map (u.symm x) (S (u.symm x))
    rw [u.apply_symm_apply] at h1
    exact h1.symm
  congr 3
  exact congrArg (fun t ↦ ((Real.pi * t : ℝ) : ℂ)) hinner

/-- Dual-pair centralization: if $u$ commutes with $S$, then $\omega_{\mathrm{unit}}(u)$ and
$\omega_{\mathrm{unip}}(S)$ commute on $\mathcal{S}(E, \mathbb{C})$. -/
theorem weilUnitaryCLM_comm_weilUnipotentCLM (u : E ≃ₗᵢ[ℝ] E) (S : E →L[ℝ] E)
    (hcomm : ∀ x : E, u (S x) = S (u x)) :
    weilUnitaryCLM u ∘L weilUnipotentCLM S = weilUnipotentCLM S ∘L weilUnitaryCLM u := by
  ext φ x
  simp only [ContinuousLinearMap.comp_apply, weilUnitaryCLM_apply, weilUnipotentCLM_apply,
    weilMomentPhase_apply]
  have hinner : inner ℝ (u.symm x) (S (u.symm x)) = inner ℝ x (S x) := by
    have h1 := u.inner_map_map (u.symm x) (S (u.symm x))
    rw [u.apply_symm_apply, hcomm (u.symm x), u.apply_symm_apply] at h1
    exact h1.symm
  congr 3
  exact congrArg (fun t ↦ ((Real.pi * t : ℝ) : ℂ)) hinner

/-- Siegel parabolic semidirect relation:
$\omega_{\mathrm{Levi}}(d, \xi, a) \circ \omega_{\mathrm{unip}}(S) =
\omega_{\mathrm{unip}}(a^2 S) \circ \omega_{\mathrm{Levi}}(d, \xi, a)$. -/
theorem weilLeviCLM_comp_weilUnipotentCLM (d : ℕ) (ξ : ℂ) (a : ℝ) (ha : a ≠ 0)
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    weilLeviCLM d ξ a ha ∘L weilUnipotentCLM S =
      weilUnipotentCLM ((a ^ 2) • S) ∘L weilLeviCLM d ξ a ha := by
  ext φ x
  simp only [ContinuousLinearMap.comp_apply, weilLeviCLM_apply, weilUnipotentCLM_apply,
    weilMomentPhase_apply, map_smul, smul_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  have hsq : Real.pi * (a * (a * inner ℝ x (S x))) = Real.pi * (a ^ 2 * inner ℝ x (S x)) := by
    ring
  rw [hsq]
  ring

/-- Multiplicative Levi dilation cocycle identity on $\mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
theorem weilLeviCLM_mul_cocycle (d : ℕ) (ξ₁ ξ₂ : ℂ) {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    weilLeviCLM d ξ₁ a₁ ha₁ ∘L weilLeviCLM d ξ₂ a₂ ha₂ =
      weilLeviCLM d (ξ₁ * ξ₂) (a₂ * a₁) (mul_ne_zero ha₂ ha₁) := by
  ext φ x
  simp only [ContinuousLinearMap.comp_apply, weilLeviCLM_apply, mul_smul]
  have habs : |a₂ * a₁| ^ ((d : ℝ) / 2) =
      |a₁| ^ ((d : ℝ) / 2) * |a₂| ^ ((d : ℝ) / 2) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg a₂) (abs_nonneg a₁), mul_comm]
  rw [habs]
  push_cast
  ring

/-- For $|\xi| = 1$ and $a \neq 0$, the Siegel Levi dilation $\omega_{\mathrm{Levi}}(d, \xi, a)$
preserves the $L^2$ inner product on $\mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
theorem integral_inner_weilLeviCLM (d : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {a : ℝ} (ha : a ≠ 0)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin d), ⟪weilLeviCLM d ξ a ha φ x, weilLeviCLM d ξ a ha ψ x⟫) =
      ∫ x : EuclideanSpace ℝ (Fin d), ⟪φ x, ψ x⟫ := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hpow_sq : (|a| ^ ((d : ℝ) / 2)) * (|a| ^ ((d : ℝ) / 2)) = |a| ^ d := by
    rw [← Real.rpow_add ha_pos, add_halves, Real.rpow_natCast]
  have hξ_conj : starRingEnd ℂ ξ * ξ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ, one_pow, Complex.ofReal_one]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪weilLeviCLM d ξ a ha φ x, weilLeviCLM d ξ a ha ψ x⟫ =
        ((|a| ^ d : ℝ) : ℂ) * ⟪φ (a • x), ψ (a • x)⟫ := fun x ↦ by
    rw [weilLeviCLM_apply, weilLeviCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, map_mul, Complex.conj_ofReal]
    calc
      (ξ * ((|a| ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ψ (a • x)) *
          ((starRingEnd ℂ ξ * ((|a| ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * starRingEnd ℂ (φ (a • x)))
        = (starRingEnd ℂ ξ * ξ) *
            (((|a| ^ ((d : ℝ) / 2) * |a| ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
            (ψ (a • x) * starRingEnd ℂ (φ (a • x))) := by
            push_cast
            ring
      _ = ((|a| ^ d : ℝ) : ℂ) * (ψ (a • x) * starRingEnd ℂ (φ (a • x))) := by
            rw [hξ_conj, one_mul, hpow_sq]
  simp_rw [hpoint, integral_const_mul]
  rw [(volume : Measure (EuclideanSpace ℝ (Fin d))).integral_comp_smul
    (fun x ↦ ⟪φ x, ψ x⟫) a, finrank_euclideanSpace_fin, Complex.real_smul]
  have habs_inv : |(a ^ d)⁻¹| = (|a| ^ d)⁻¹ := by
    rw [abs_inv, abs_pow]
  have hne : ((|a| ^ d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero d ha_pos.ne')
  rw [habs_inv, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- For $|\xi| = 1$ and $a \neq 0$, $\omega_{\mathrm{Levi}}(d, \xi, a)$ is an $L^2$-norm isometry
on $\mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
theorem integral_norm_sq_weilLeviCLM (d : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {a : ℝ} (ha : a ≠ 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin d), ‖weilLeviCLM d ξ a ha φ x‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖ ^ 2 := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hpow_sq : (|a| ^ ((d : ℝ) / 2)) ^ 2 = |a| ^ d := by
    rw [sq, ← Real.rpow_add ha_pos, add_halves, Real.rpow_natCast]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖weilLeviCLM d ξ a ha φ x‖ ^ 2 = |a| ^ d * ‖φ (a • x)‖ ^ 2 := fun x ↦ by
    rw [weilLeviCLM_apply, norm_mul, norm_mul, hξ, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _), mul_pow, hpow_sq]
  simp_rw [hpt, integral_const_mul]
  rw [(volume : Measure (EuclideanSpace ℝ (Fin d))).integral_comp_smul
    (fun x ↦ ‖φ x‖ ^ 2) a, finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d ha_pos.ne'), one_mul]

section UnitaryL2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- $\omega_{\mathrm{unit}}(u)$ preserves the $L^2$ inner product on
$\mathcal{S}(E, \mathbb{C})$. -/
theorem integral_inner_weilUnitaryCLM (u : E ≃ₗᵢ[ℝ] E) (φ ψ : 𝓢(E, ℂ)) :
    (∫ x : E, ⟪weilUnitaryCLM u φ x, weilUnitaryCLM u ψ x⟫) = ∫ x : E, ⟪φ x, ψ x⟫ := by
  simpa [weilUnitaryCLM_apply] using
    u.symm.measurePreserving.integral_comp u.symm.toHomeomorph.measurableEmbedding
      (fun x : E ↦ ⟪φ x, ψ x⟫)

/-- $\omega_{\mathrm{unit}}(u)$ is an $L^2$-norm isometry on $\mathcal{S}(E, \mathbb{C})$. -/
theorem integral_norm_sq_weilUnitaryCLM (u : E ≃ₗᵢ[ℝ] E) (φ : 𝓢(E, ℂ)) :
    (∫ x : E, ‖weilUnitaryCLM u φ x‖ ^ 2) = ∫ x : E, ‖φ x‖ ^ 2 := by
  simpa [weilUnitaryCLM_apply] using
    u.symm.measurePreserving.integral_comp u.symm.toHomeomorph.measurableEmbedding
      (fun x : E ↦ ‖φ x‖ ^ 2)

/-- $\omega_{\mathrm{unip}}(S)$ preserves the $L^2$ inner product on
$\mathcal{S}(E, \mathbb{C})$. -/
theorem integral_inner_weilUnipotentCLM (S : E →L[ℝ] E) (φ ψ : 𝓢(E, ℂ)) :
    (∫ x : E, ⟪weilUnipotentCLM S φ x, weilUnipotentCLM S ψ x⟫) = ∫ x : E, ⟪φ x, ψ x⟫ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [weilUnipotentCLM_apply, weilUnipotentCLM_apply, RCLike.inner_apply, RCLike.inner_apply]
  have hunit : starRingEnd ℂ (weilMomentPhase S x) * weilMomentPhase S x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_weilMomentPhase, one_pow,
      Complex.ofReal_one]
  calc
    (weilMomentPhase S x * ψ x) * starRingEnd ℂ (weilMomentPhase S x * φ x)
      = (starRingEnd ℂ (weilMomentPhase S x) * weilMomentPhase S x) *
          (ψ x * starRingEnd ℂ (φ x)) := by
          rw [map_mul]
          ring
    _ = ψ x * starRingEnd ℂ (φ x) := by rw [hunit, one_mul]

/-- $\omega_{\mathrm{unip}}(S)$ is an $L^2$-norm isometry on $\mathcal{S}(E, \mathbb{C})$. -/
theorem integral_norm_sq_weilUnipotentCLM (S : E →L[ℝ] E) (φ : 𝓢(E, ℂ)) :
    (∫ x : E, ‖weilUnipotentCLM S φ x‖ ^ 2) = ∫ x : E, ‖φ x‖ ^ 2 := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [weilUnipotentCLM_apply, norm_mul, norm_weilMomentPhase, one_mul]

/-- For $|\gamma| = 1$, $\omega_{\mathrm{Four}}(\gamma)$ preserves the $L^2$ inner product on
$\mathcal{S}(E, \mathbb{C})$ by Plancherel's theorem. -/
theorem integral_inner_weilFourierCLM {γ : ℂ} (hγ : ‖γ‖ = 1) (φ ψ : 𝓢(E, ℂ)) :
    (∫ ξ : E, ⟪weilFourierCLM γ φ ξ, weilFourierCLM γ ψ ξ⟫) = ∫ x : E, ⟪φ x, ψ x⟫ := by
  have hγ_conj : starRingEnd ℂ γ * γ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ, one_pow, Complex.ofReal_one]
  have hpt : ∀ ξ : E,
      ⟪weilFourierCLM γ φ ξ, weilFourierCLM γ ψ ξ⟫ = ⟪𝓕 φ ξ, 𝓕 ψ ξ⟫ := fun ξ ↦ by
    rw [weilFourierCLM_apply, weilFourierCLM_apply, RCLike.inner_apply, RCLike.inner_apply]
    calc
      (γ * 𝓕 ψ ξ) * starRingEnd ℂ (γ * 𝓕 φ ξ)
        = (starRingEnd ℂ γ * γ) * (𝓕 ψ ξ * starRingEnd ℂ (𝓕 φ ξ)) := by
          rw [map_mul]
          ring
      _ = 𝓕 ψ ξ * starRingEnd ℂ (𝓕 φ ξ) := by rw [hγ_conj, one_mul]
  simp_rw [hpt]
  exact SchwartzMap.integral_inner_fourier_fourier φ ψ

/-- For $|\gamma| = 1$, $\omega_{\mathrm{Four}}(\gamma)$ is an $L^2$-norm isometry on
$\mathcal{S}(E, \mathbb{C})$. -/
theorem integral_norm_sq_weilFourierCLM {γ : ℂ} (hγ : ‖γ‖ = 1) (φ : 𝓢(E, ℂ)) :
    (∫ ξ : E, ‖weilFourierCLM γ φ ξ‖ ^ 2) = ∫ x : E, ‖φ x‖ ^ 2 := by
  have hpt : ∀ ξ : E, ‖weilFourierCLM γ φ ξ‖ ^ 2 = ‖𝓕 φ ξ‖ ^ 2 := fun ξ ↦ by
    rw [weilFourierCLM_apply, norm_mul, hγ, one_mul]
  simp_rw [hpt]
  exact SchwartzMap.integral_norm_sq_fourier φ

/-- Left Fourier inversion
$\omega_{\mathrm{Four}}^{-1}(\gamma) \circ \omega_{\mathrm{Four}}(\gamma) = \mathrm{id}$
whenever $|\gamma| = 1$. -/
theorem weilFourierInvCLM_comp_weilFourierCLM {γ : ℂ} (hγ : ‖γ‖ = 1) :
    weilFourierInvCLM (E := E) γ ∘L weilFourierCLM γ = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  have hγ_conj : star γ * γ = 1 := by
    change starRingEnd ℂ γ * γ = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ, one_pow, Complex.ofReal_one]
  ext φ x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, weilFourierInvCLM_apply]
  have hf : weilFourierCLM γ φ = γ • (𝓕 φ) := rfl
  rw [hf, FourierInvSMul.fourierInv_smul, smul_apply, smul_eq_mul, ← mul_assoc,
    hγ_conj, one_mul, FourierPair.fourierInv_fourier_eq]

/-- Right Fourier inversion
$\omega_{\mathrm{Four}}(\gamma) \circ \omega_{\mathrm{Four}}^{-1}(\gamma) = \mathrm{id}$
whenever $|\gamma| = 1$. -/
theorem weilFourierCLM_comp_weilFourierInvCLM {γ : ℂ} (hγ : ‖γ‖ = 1) :
    weilFourierCLM (E := E) γ ∘L weilFourierInvCLM γ = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  have hγ_conj : γ * star γ = 1 := by
    change γ * starRingEnd ℂ γ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ, one_pow, Complex.ofReal_one]
  ext φ x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, weilFourierCLM_apply]
  have hf : weilFourierInvCLM γ φ = star γ • (𝓕⁻ φ) := rfl
  rw [hf, FourierSMul.fourier_smul, smul_apply, smul_eq_mul, ← mul_assoc,
    hγ_conj, one_mul, FourierInvPair.fourier_fourierInv_eq]

/-- Weyl--Fourier intertwining with unitary geometric actions:
$\omega_{\mathrm{Four}}(\gamma) \circ \omega_{\mathrm{unit}}(u) =
\omega_{\mathrm{unit}}(u) \circ \omega_{\mathrm{Four}}(\gamma)$. -/
theorem weilFourierCLM_comp_weilUnitaryCLM (γ : ℂ) (u : E ≃ₗᵢ[ℝ] E) :
    weilFourierCLM γ ∘L weilUnitaryCLM u = weilUnitaryCLM u ∘L weilFourierCLM γ := by
  ext φ y
  simp only [ContinuousLinearMap.comp_apply, weilFourierCLM_apply, weilUnitaryCLM_apply]
  congr 1
  exact Real.fourier_comp_linearIsometry u.symm (φ : E → ℂ) y

/-- The normalized Gaussian $\varphi_\pi(x) = \exp(-\pi \|x\|^2) \in \mathcal{S}(E, \mathbb{C})$
is fixed by $\omega_{\mathrm{Four}}^{-1}(1)$. -/
theorem weilFourierInvCLM_gaussian_pi :
    weilFourierInvCLM (1 : ℂ)
      (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos)) =
      SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) := by
  ext x
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [weilFourierInvCLM_apply, star_one, one_mul,
    SchwartzMap.fourierInv_gaussian (by simpa using Real.pi_pos) x,
    SchwartzMap.gaussian_apply, div_self hpi0, Complex.one_cpow, one_mul]
  congr 1
  field_simp [hpi0]

end UnitaryL2

end SchrodingerModel

/-! ### 3. Dual-Pair Oscillator Representations, Theta Kernels, and Automorphic Invariance -/

section ThetaKernels

/-- Two monoid representations $\omega_G : G \to \mathrm{End}_{\mathbb{C}}(\Phi)$ and
$\omega_H : H \to \mathrm{End}_{\mathbb{C}}(\Phi)$ form a **commuting dual-pair representation**
if $[\omega_G(g), \omega_H(h)] = 0$ on $\Phi$ for all $g \in G$ and $h \in H$. -/
def IsDualPairRep {G H Φ : Type*} [Monoid G] [Monoid H] [AddCommGroup Φ] [Module ℂ Φ]
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ) : Prop :=
  ∀ (g : G) (h : H) (φ : Φ), ωG g (ωH h φ) = ωH h (ωG g φ)

@[scoped simp]
theorem isDualPairRep_iff {G H Φ : Type*} [Monoid G] [Monoid H] [AddCommGroup Φ] [Module ℂ Φ]
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ) :
    IsDualPairRep ωG ωH ↔ ∀ (g : G) (h : H) (φ : Φ), ωG g (ωH h φ) = ωH h (ωG g φ) :=
  Iff.rfl

/-- The **theta kernel** $\Theta(g, h; \varphi) =
\sum_{x \in X} \mathrm{ev}(\omega_G(g)\omega_H(h)\varphi)(x)$ of a dual-pair representation. -/
def dualPairThetaKernel {G H X Φ : Type*} [Monoid G] [Monoid H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (g : G) (h : H) (φ : Φ) : ℂ :=
  ∑' x : X, ev (ωG g (ωH h φ)) x

@[scoped simp]
theorem dualPairThetaKernel_def {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (g : G) (h : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH g h φ = ∑' x : X, ev (ωG g (ωH h φ)) x :=
  rfl

/-- Canonical embedding of the integer lattice $\mathbb{Z}^d$ into Euclidean $\mathbb{R}^d$. -/
def intLatticeVec {d : ℕ} (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (m i : ℝ)

@[scoped simp]
theorem intLatticeVec_apply {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    intLatticeVec m i = (m i : ℝ) :=
  rfl

/-- Linear evaluation of Euclidean Schwartz functions at integer lattice vectors
$\mathbb{Z}^d \subset \mathbb{R}^d$. -/
def schwartzLatticeEval (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] ((Fin d → ℤ) → ℂ) where
  toFun φ m := φ (intLatticeVec m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
theorem schwartzLatticeEval_apply (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (m : Fin d → ℤ) :
    schwartzLatticeEval d φ m = φ (intLatticeVec m) :=
  rfl

/-- Archimedean Euclidean scalar unipotent Siegel representation on
$\mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
def schwartzEuclideanUnipotentRep (d : ℕ) :
    Representation ℂ (Multiplicative ℝ) 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  toFun t :=
    (weilUnipotentCLM
      (Multiplicative.toAdd t •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).toLinearMap
  map_one' := by
    ext φ x
    simp [toAdd_one]
  map_mul' t₁ t₂ := by
    let _ : AddCommGroup (EuclideanSpace ℝ (Fin d)) := inferInstance
    let _ : AddCommGroup (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := inferInstance
    let _ : Module ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := inferInstance
    ext φ x
    rw [toAdd_mul, add_smul]
    have h := DFunLike.congr_fun
      (weilUnipotentCLM_add
        (Multiplicative.toAdd t₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
        (Multiplicative.toAdd t₂ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) φ
    exact DFunLike.congr_fun h x

/-- Archimedean Euclidean orthogonal unitary representation on
$\mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
def schwartzEuclideanUnitaryRep (d : ℕ) :
    Representation ℂ (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  toFun u := (weilUnitaryCLM u).toLinearMap
  map_one' := by
    ext φ x
    simp
  map_mul' _ _ := by
    ext φ x
    rfl

/-- Dual-pair commutativity for the archimedean Euclidean Schwartz realization. -/
theorem isDualPairRep_schwartzEuclidean (d : ℕ) :
    IsDualPairRep (schwartzEuclideanUnipotentRep d) (schwartzEuclideanUnitaryRep d) :=
  fun t u φ ↦ by
    have hcomm := weilUnitaryCLM_comm_weilUnipotentCLM u
      (Multiplicative.toAdd t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ by simp)
    exact (DFunLike.congr_fun hcomm φ).symm

/-- Bijection on $V^n$ induced by a unitary transformation $u \in \mathrm{U}(H_{\mathrm{sp}})$. -/
def unitaryTupleEquiv {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] (Hsp : HermitianSpace K σ V) {n : ℕ}
    (u : Hsp.unitarySubgroup) : (Fin n → V) ≃ (Fin n → V) where
  toFun := unitaryTupleAction Hsp u
  invFun := unitaryTupleAction Hsp u⁻¹
  left_inv x := by
    ext i
    exact u.1.symm_apply_apply (x i)
  right_inv x := by
    ext i
    exact u.1.apply_symm_apply (x i)

/-- Pointwise multiplication of a finitely supported function $\varphi : \alpha \to_0 \mathbb{C}$
by an arbitrary complex phase $\chi : \alpha \to \mathbb{C}$. -/
def finsuppPhaseTwist {α : Type*} (χ : α → ℂ) : (α →₀ ℂ) →ₗ[ℂ] (α →₀ ℂ) where
  toFun φ := Finsupp.onFinset φ.support (fun x ↦ χ x * φ x)
    (fun x hx ↦ φ.mem_support_iff.mpr (right_ne_zero_of_mul hx))
  map_add' φ₁ φ₂ := by
    ext x
    simp only [Finsupp.onFinset_apply, Finsupp.add_apply, mul_add]
  map_smul' c φ := by
    ext x
    simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[scoped simp]
theorem finsuppPhaseTwist_apply {α : Type*} (χ : α → ℂ) (φ : α →₀ ℂ) (x : α) :
    finsuppPhaseTwist χ φ x = χ x * φ x :=
  rfl

/-- Canonical $\mathbb{C}$-linear evaluation of finitely supported functions
$(\alpha \to_0 \mathbb{C}) \to (\alpha \to \mathbb{C})$. -/
def finsuppEval {α : Type*} : (α →₀ ℂ) →ₗ[ℂ] (α → ℂ) where
  toFun φ x := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
theorem finsuppEval_apply {α : Type*} (φ : α →₀ ℂ) (x : α) :
    finsuppEval φ x = φ x :=
  rfl

/-- Finitely supported Bruhat--Schwartz unipotent moment-twist representation over any
$\sigma$-Hermitian space $H_{\mathrm{sp}} = (V, h)$ and genus $n \ge 0$. -/
def finsuppHermitianUnipotentRep {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] (Hsp : HermitianSpace K σ V) (n : ℕ) :
    Representation ℂ (Multiplicative (Matrix (Fin n) (Fin n) K)) ((Fin n → V) →₀ ℂ) where
  toFun B :=
    finsuppPhaseTwist fun x ↦
      Complex.exp
        (((2 * Real.pi *
          (momentTracePairing Hsp (Multiplicative.toAdd B) x : ℝ) : ℝ) : ℂ) * Complex.I)
  map_one' := by
    refine LinearMap.ext fun φ ↦ Finsupp.ext fun x ↦ ?_
    simp [finsuppPhaseTwist_apply, toAdd_one, momentTracePairing_apply]
  map_mul' B₁ B₂ := by
    refine LinearMap.ext fun φ ↦ Finsupp.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, finsuppPhaseTwist_apply, finsuppPhaseTwist_apply,
      finsuppPhaseTwist_apply, toAdd_mul, momentTracePairing_add, Rat.cast_add]
    have hexp :
        ((2 * Real.pi * ((momentTracePairing Hsp (Multiplicative.toAdd B₁) x : ℝ) +
          (momentTracePairing Hsp (Multiplicative.toAdd B₂) x : ℝ)) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi *
            (momentTracePairing Hsp (Multiplicative.toAdd B₁) x : ℝ) : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi *
            (momentTracePairing Hsp (Multiplicative.toAdd B₂) x : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, mul_assoc]

/-- Finitely supported Bruhat--Schwartz unitary representation of $\mathrm{U}(H_{\mathrm{sp}})$
on $V^n$. -/
def finsuppHermitianUnitaryRep {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] (Hsp : HermitianSpace K σ V) (n : ℕ) :
    Representation ℂ Hsp.unitarySubgroup ((Fin n → V) →₀ ℂ) where
  toFun u := Finsupp.lmapDomain ℂ ℂ (unitaryTupleEquiv Hsp u)
  map_one' := by
    have hid : (unitaryTupleEquiv Hsp 1 : (Fin n → V) → (Fin n → V)) = id := rfl
    rw [hid, Finsupp.lmapDomain_id]
    rfl
  map_mul' u₁ u₂ := by
    have hcomp :
        (unitaryTupleEquiv Hsp (u₁ * u₂) : (Fin n → V) → (Fin n → V)) =
          (unitaryTupleEquiv Hsp u₁) ∘ (unitaryTupleEquiv Hsp u₂) := rfl
    rw [hcomp, Finsupp.lmapDomain_comp]
    rfl

/-- Dual-pair commutativity for the finitely supported Bruhat--Schwartz realization over any
$\sigma$-Hermitian space $H_{\mathrm{sp}}$. -/
theorem isDualPairRep_finsuppHermitian {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] (Hsp : HermitianSpace K σ V) (n : ℕ) :
    IsDualPairRep (finsuppHermitianUnipotentRep Hsp n) (finsuppHermitianUnitaryRep Hsp n) :=
  fun B u φ ↦ by
    refine Finsupp.ext fun x ↦ ?_
    change finsuppPhaseTwist
        (fun y ↦ Complex.exp
          (((2 * Real.pi *
            (momentTracePairing Hsp (Multiplicative.toAdd B) y : ℝ) : ℝ) : ℂ) * Complex.I))
        ((Finsupp.lmapDomain ℂ ℂ (unitaryTupleEquiv Hsp u)) φ) x =
      (Finsupp.lmapDomain ℂ ℂ (unitaryTupleEquiv Hsp u))
        (finsuppPhaseTwist
          (fun y ↦ Complex.exp
            (((2 * Real.pi *
              (momentTracePairing Hsp (Multiplicative.toAdd B) y : ℝ) : ℝ) : ℂ) * Complex.I)) φ) x
    rw [finsuppPhaseTwist_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, finsuppPhaseTwist_apply]
    have hinv : (unitaryTupleEquiv Hsp u).symm x = unitaryTupleAction Hsp u⁻¹ x := rfl
    rw [hinv, momentTracePairing_unitaryTupleAction]

/-- Concrete genus-$1$ dual-pair commutativity for `sig21Space` over $\mathbb{Q}(\sqrt{-3})$. -/
theorem isDualPairRep_quadNeg3Sig21 :
    IsDualPairRep (finsuppHermitianUnipotentRep sig21Space 1)
      (finsuppHermitianUnitaryRep sig21Space 1) :=
  isDualPairRep_finsuppHermitian sig21Space 1

/-- Concrete genus-$1$ dual-pair commutativity for `sig11Space` over $\mathbb{Q}(\sqrt{-3})$. -/
theorem isDualPairRep_quadNeg3Sig11 :
    IsDualPairRep (finsuppHermitianUnipotentRep sig11Space 1)
      (finsuppHermitianUnitaryRep sig11Space 1) :=
  isDualPairRep_finsuppHermitian sig11Space 1

/-- Additive linearity of $\Theta(g, h; \varphi)$ in $\varphi$ under summability. -/
theorem dualPairThetaKernel_add {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (g : G) (h : H) {φ₁ φ₂ : Φ}
    (h₁ : Summable (ev (ωG g (ωH h φ₁))))
    (h₂ : Summable (ev (ωG g (ωH h φ₂)))) :
    dualPairThetaKernel ev ωG ωH g h (φ₁ + φ₂) =
      dualPairThetaKernel ev ωG ωH g h φ₁ + dualPairThetaKernel ev ωG ωH g h φ₂ := by
  rw [dualPairThetaKernel_def, map_add, map_add, map_add]
  exact h₁.tsum_add h₂

/-- Complex-scalar linearity of $\Theta(g, h; \varphi)$ in $\varphi$. -/
theorem dualPairThetaKernel_smul {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (g : G) (h : H) (c : ℂ) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH g h (c • φ) = c * dualPairThetaKernel ev ωG ωH g h φ := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_smul, map_smul, map_smul]
  change (∑' x : X, c • ev (ωG g (ωH h φ)) x) = c * ∑' x : X, ev (ωG g (ωH h φ)) x
  rw [tsum_const_smul'' c, smul_eq_mul]

/-- Right $G$-equivariance $\Theta(g g', h; \varphi) = \Theta(g, h; \omega_G(g')\varphi)$ for
commuting dual-pair representations. -/
theorem dualPairThetaKernel_mul_actG {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) {ωG : Representation ℂ G Φ} {ωH : Representation ℂ H Φ}
    (hcomm : IsDualPairRep ωG ωH) (g g' : G) (h : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH (g * g') h φ =
      dualPairThetaKernel ev ωG ωH g h (ωG g' φ) := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_mul, mul_apply_eq_comp, hcomm g' h φ]

/-- Right $H$-equivariance $\Theta(g, h h'; \varphi) = \Theta(g, h; \omega_H(h')\varphi)$. -/
theorem dualPairThetaKernel_mul_actH {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (g : G) (h h' : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH g (h * h') φ =
      dualPairThetaKernel ev ωG ωH g h (ωH h' φ) := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_mul, mul_apply_eq_comp]

/-- **Rational $\mathrm{U}(V)(K)$-invariance**: if $(\omega_G, \omega_H)$ commute and $\delta \in H$
permutes $X$ via a bijection $\sigma_\delta : X \simeq X$, then
$\Theta(g, \delta h; \varphi) = \Theta(g, h; \varphi)$. -/
theorem dualPairThetaKernel_ratH_invariant {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    {ωG : Representation ℂ G Φ} {ωH : Representation ℂ H Φ} (hcomm : IsDualPairRep ωG ωH)
    (g : G) {δ : H} (σδ : X ≃ X)
    (hδ : ∀ (ψ : Φ) (x : X), ev (ωH δ ψ) x = ev ψ (σδ.symm x))
    (h : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH g (δ * h) φ = dualPairThetaKernel ev ωG ωH g h φ := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_mul, mul_apply_eq_comp,
    hcomm g δ (ωH h φ)]
  simp_rw [hδ]
  exact σδ.symm.tsum_eq (ev (ωG g (ωH h φ)))

/-- **Rational Siegel unipotent invariance**: if $\gamma \in G$ acts trivially on $X$-evaluations,
then $\Theta(\gamma g, h; \varphi) = \Theta(g, h; \varphi)$. -/
theorem dualPairThetaKernel_unipotent_invariant {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ) {γ : G}
    (hγ : ∀ (ψ : Φ) (x : X), ev (ωG γ ψ) x = ev ψ x)
    (g : G) (h : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH (γ * g) h φ = dualPairThetaKernel ev ωG ωH g h φ := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_mul, mul_apply_eq_comp]
  simp_rw [hγ]

/-- **Rational Siegel Levi invariance**: if $\gamma \in G$ permutes $X$ via a bijection
$\tau_\gamma : X \simeq X$, then $\Theta(\gamma g, h; \varphi) = \Theta(g, h; \varphi)$. -/
theorem dualPairThetaKernel_levi_invariant {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ) {γ : G}
    (τγ : X ≃ X) (hγ : ∀ (ψ : Φ) (x : X), ev (ωG γ ψ) x = ev ψ (τγ x))
    (g : G) (h : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH (γ * g) h φ = dualPairThetaKernel ev ωG ωH g h φ := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_mul, mul_apply_eq_comp]
  simp_rw [hγ]
  exact τγ.tsum_eq (ev (ωG g (ωH h φ)))

/-- **Weyl Poisson-summation invariance**: if $w \in G$ satisfies Poisson summation on $X$ at
$\omega_G(g)\omega_H(h)\varphi$, then $\Theta(w g, h; \varphi) = \Theta(g, h; \varphi)$. -/
theorem dualPairThetaKernel_poisson_invariant {G H X Φ : Type*} [Monoid G] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ) {w : G}
    (g : G) (h : H) (φ : Φ)
    (hpoiss : (∑' x : X, ev (ωG w (ωG g (ωH h φ))) x) =
      ∑' x : X, ev (ωG g (ωH h φ)) x) :
    dualPairThetaKernel ev ωG ωH (w * g) h φ = dualPairThetaKernel ev ωG ωH g h φ := by
  rw [dualPairThetaKernel_def, dualPairThetaKernel_def, map_mul, mul_apply_eq_comp, hpoiss]

end ThetaKernels

/-! ### 4. Weil Convergence Range ($m > 2n$), Boundary Majorants, and Orbital Interchange -/

section WeilRangeAndInterchange

/-- The $k$-th boundary growth exponent $\beta_{m, n}(k) = k(n + k - m) \in \mathbb{R}$. -/
def boundaryGrowthExp (m n k : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) + (k : ℝ) - (m : ℝ))

@[scoped simp]
theorem boundaryGrowthExp_def (m n k : ℕ) :
    boundaryGrowthExp m n k = (k : ℝ) * ((n : ℝ) + (k : ℝ) - (m : ℝ)) :=
  rfl

/-- The $k$-th Siegel-domain radial integrand exponent $\alpha_{m, n}(k) =
k(n + k - m) - 1 \in \mathbb{R}$. -/
def boundaryIntegrandExp (m n k : ℕ) : ℝ :=
  boundaryGrowthExp m n k - 1

@[scoped simp]
theorem boundaryIntegrandExp_def (m n k : ℕ) :
    boundaryIntegrandExp m n k = (k : ℝ) * ((n : ℝ) + (k : ℝ) - (m : ℝ)) - 1 :=
  rfl

/-- The **Weil convergence range** $2n < m$ for a unitary dual pair of Hermitian rank $m$ and
Siegel genus $n$. -/
def InWeilRange (m n : ℕ) : Prop :=
  2 * n < m

@[scoped simp]
theorem inWeilRange_iff (m n : ℕ) :
    InWeilRange m n ↔ 2 * n < m :=
  Iff.rfl

/-- Every positive Hermitian rank $m \ge 1$ lies in the genus-$0$ Weil convergence range. -/
theorem inWeilRange_zero_right {m : ℕ} (hm : 0 < m) : InWeilRange m 0 := by
  rw [inWeilRange_iff]
  omega

/-- Concrete genus-$1$ Weil convergence range witness at Hermitian rank $m = 3$
($2 \cdot 1 < 3$). -/
theorem inWeilRange_three_one : InWeilRange 3 1 := by
  rw [inWeilRange_iff]
  omega

/-- The global theta integral $I(g; \varphi, \mu_H) =
\int_H \Theta(g, h; \varphi)\,d\mu_H(h)$. -/
def thetaIntegral {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (g : G) (φ : Φ) : ℂ :=
  ∫ h : H, dualPairThetaKernel ev ωG ωH g h φ ∂μH

@[scoped simp]
theorem thetaIntegral_def {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (g : G) (φ : Φ) :
    thetaIntegral ev ωG ωH μH g φ = ∫ h : H, dualPairThetaKernel ev ωG ωH g h φ ∂μH :=
  rfl

/-- Pointwise orbital term integral $O(g; \varphi, \mu_H, x) =
\int_H \mathrm{ev}(\omega_G(g)\omega_H(h)\varphi)(x)\,d\mu_H(h)$. -/
def orbitalTermIntegral {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (g : G) (φ : Φ) (x : X) : ℂ :=
  ∫ h : H, ev (ωG g (ωH h φ)) x ∂μH

@[scoped simp]
theorem orbitalTermIntegral_def {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (g : G) (φ : Φ) (x : X) :
    orbitalTermIntegral ev ωG ωH μH g φ x = ∫ h : H, ev (ωG g (ωH h φ)) x ∂μH :=
  rfl

/-- For $k \ge 1$, the $k$-th radial boundary majorant $y \mapsto y^{\alpha_{m, n}(k)}$
is integrable on $(1, \infty)$ if and only if $n + k < m$. -/
theorem integrableOn_boundaryMajorant_iff {m n k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun y : ℝ ↦ y ^ boundaryIntegrandExp m n k) (Ioi (1 : ℝ)) ↔ n + k < m := by
  rw [integrableOn_Ioi_rpow_iff zero_lt_one, boundaryIntegrandExp_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  constructor
  · intro hlt
    have hmul : (k : ℝ) * ((n : ℝ) + (k : ℝ) - (m : ℝ)) < 0 := by linarith
    have hneg : (n : ℝ) + (k : ℝ) - (m : ℝ) < 0 := by
      by_contra hge
      have hnn : 0 ≤ (n : ℝ) + (k : ℝ) - (m : ℝ) := le_of_not_gt hge
      linarith [mul_nonneg hk_pos.le hnn]
    have hnat : ((n + k : ℕ) : ℝ) < (m : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hnat
  · intro hlt
    have hnat : ((n + k : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hlt
    have hneg : (n : ℝ) + (k : ℝ) - (m : ℝ) < 0 := by
      push_cast at hnat
      linarith
    have hmul : (k : ℝ) * ((n : ℝ) + (k : ℝ) - (m : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hk_pos hneg
    linarith

/-- Exact improper integral evaluation of the $k$-th radial boundary majorant when $n + k < m$:
$\int_1^\infty y^{\alpha_{m, n}(k)}\,dy = (k(m - n - k))^{-1}$. -/
theorem integral_boundaryMajorant_eq {m n k : ℕ} (hk : 1 ≤ k) (hconv : n + k < m) :
    (∫ y : ℝ in Ioi (1 : ℝ), y ^ boundaryIntegrandExp m n k) =
      1 / ((k : ℝ) * ((m : ℝ) - (n : ℝ) - (k : ℝ))) := by
  have hexp : boundaryIntegrandExp m n k < -1 := by
    have hint := (integrableOn_boundaryMajorant_iff hk).mpr hconv
    exact (integrableOn_Ioi_rpow_iff zero_lt_one).mp hint
  have hden : (k : ℝ) * ((n : ℝ) + (k : ℝ) - (m : ℝ)) =
      -((k : ℝ) * ((m : ℝ) - (n : ℝ) - (k : ℝ))) := by ring
  rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, boundaryIntegrandExp_def, sub_add_cancel,
    Real.one_rpow, neg_div, hden, div_neg, neg_neg]

/-- Across all boundary walls $1 \le k \le r$, integrability holds if and only if $r = 0$
(anisotropic space) or $n + r < m$. -/
theorem forall_boundary_integrableOn_iff (m n r : ℕ) :
    (∀ k : ℕ, 1 ≤ k → k ≤ r →
      IntegrableOn (fun y : ℝ ↦ y ^ boundaryIntegrandExp m n k) (Ioi (1 : ℝ))) ↔
      r = 0 ∨ n + r < m := by
  rcases eq_or_ne r 0 with rfl | hr0
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _ k hk1 hkr
      omega
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    constructor
    · intro hall
      exact Or.inr ((integrableOn_boundaryMajorant_iff hr1).mp (hall r hr1 le_rfl))
    · rintro (h0 | hlt)
      · exact (hr0 h0).elim
      · intro k hk1 hkr
        exact (integrableOn_boundaryMajorant_iff hk1).mpr (by omega)

/-- **Characterization of the Weil convergence range**: for $m \ge 2$, every admissible isotropic
boundary rank $1 \le k \le \lfloor m / 2 \rfloor$ has an integrable Siegel-domain radial majorant
on $(1, \infty)$ if and only if $2n < m$. -/
theorem inWeilRange_iff_forall_witt_integrableOn {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    InWeilRange m n ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ m / 2 →
        IntegrableOn (fun y : ℝ ↦ y ^ boundaryIntegrandExp m n k) (Ioi (1 : ℝ)) := by
  rw [inWeilRange_iff, forall_boundary_integrableOn_iff]
  omega

/-- **Termwise orbital interchange**: under absolute integrability of the norm majorant series over
a countable rational grid $X$, integration over $H$ and summation over $X$ commute:
$I(g; \varphi, \mu_H) = \sum_{x \in X} O(g; \varphi, \mu_H, x)$. -/
theorem thetaIntegral_eq_tsum_orbitalTermIntegral {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [Countable X] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (g : G) (φ : Φ)
    (hint : ∀ x : X, Integrable (fun h : H ↦ ev (ωG g (ωH h φ)) x) μH)
    (hsum : Summable fun x : X ↦ ∫ h : H, ‖ev (ωG g (ωH h φ)) x‖ ∂μH) :
    thetaIntegral ev ωG ωH μH g φ = ∑' x : X, orbitalTermIntegral ev ωG ωH μH g φ x := by
  rw [thetaIntegral_def]
  simp_rw [dualPairThetaKernel_def, orbitalTermIntegral_def]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum).symm

/-- **Majorant norm bound** for the convergent global theta integral. -/
theorem norm_thetaIntegral_le_tsum {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [Countable X] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (g : G) (φ : Φ)
    (hint : ∀ x : X, Integrable (fun h : H ↦ ev (ωG g (ωH h φ)) x) μH)
    (hsum : Summable fun x : X ↦ ∫ h : H, ‖ev (ωG g (ωH h φ)) x‖ ∂μH) :
    ‖thetaIntegral ev ωG ωH μH g φ‖ ≤
      ∑' x : X, ∫ h : H, ‖ev (ωG g (ωH h φ)) x‖ ∂μH := by
  rw [thetaIntegral_eq_tsum_orbitalTermIntegral ev ωG ωH μH g φ hint hsum]
  have hnorm_le : ∀ x : X,
      ‖orbitalTermIntegral ev ωG ωH μH g φ x‖ ≤
        ∫ h : H, ‖ev (ωG g (ωH h φ)) x‖ ∂μH := fun x ↦ by
    rw [orbitalTermIntegral_def]
    exact norm_integral_le_integral_norm _
  have hsum_orb : Summable fun x : X ↦ ‖orbitalTermIntegral ev ωG ωH μH g φ x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsum
  exact (norm_tsum_le_tsum_norm hsum_orb).trans (hsum_orb.tsum_le_tsum hnorm_le hsum)

/-- Left $\gamma$-invariance of the global theta integral from invariance of the theta kernel. -/
theorem thetaIntegral_ratG_invariant {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) {γ g : G} {φ : Φ}
    (hγ : ∀ h : H,
      dualPairThetaKernel ev ωG ωH (γ * g) h φ = dualPairThetaKernel ev ωG ωH g h φ) :
    thetaIntegral ev ωG ωH μH (γ * g) φ = thetaIntegral ev ωG ωH μH g φ := by
  rw [thetaIntegral_def, thetaIntegral_def]
  simp_rw [hγ]

/-- Right $H$-invariance of the global theta integral under a right-invariant measure $\mu_H$. -/
theorem thetaIntegral_actH_invariant {G H X Φ : Type*} [Monoid G] [Group H]
    [MeasurableSpace H] [MeasurableMul H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) [μH.IsMulRightInvariant] (g : G) (h₀ : H) (φ : Φ) :
    thetaIntegral ev ωG ωH μH g (ωH h₀ φ) = thetaIntegral ev ωG ωH μH g φ := by
  rw [thetaIntegral_def, thetaIntegral_def]
  have hshift : ∀ h : H, dualPairThetaKernel ev ωG ωH g h (ωH h₀ φ) =
      dualPairThetaKernel ev ωG ωH g (h * h₀) φ :=
    fun h ↦ (dualPairThetaKernel_mul_actH ev ωG ωH g h h₀ φ).symm
  simp_rw [hshift]
  exact integral_mul_right_eq_self (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h φ) h₀

end WeilRangeAndInterchange

end UnitaryShimura
