module

public import PaperLib.InformationTheory.MimoCapacity.Basic
public import PaperLib.InformationTheory.MimoCapacity.ComplexGaussianMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weichselberger Multi-User MIMO Channels and Optimal Transmit Eigenvectors

This module formalizes the jointly-correlated Weichselberger multi-user MIMO multiple-access
channel, establishes integrability and trace/operator-norm upper bounds for the ergodic sum-rate,
and proves the Tulino–Lozano–Verdú theorem on optimal transmit covariance eigenvectors via diagonal
sign-flip averaging.

## Main declarations

* **Weichselberger channel and ergodic rates**: `InformationTheory.WeichselbergerSample`,
  `InformationTheory.weichselbergerMeasure`, `InformationTheory.weichselbergerMeasure_def`,
  `InformationTheory.isProbabilityMeasure_weichselbergerMeasure`,
  `InformationTheory.weichselbergerMeasure_pi`, `InformationTheory.weichselbergerChannel`,
  `InformationTheory.weichselbergerChannel_def`, `InformationTheory.weichselbergerChannel_apply`,
  `InformationTheory.weichselbergerChannel_zero_Ωtilde`,
  `InformationTheory.weichselbergerChannel_zero_FR`,
  `InformationTheory.weichselbergerChannel_zero_UT`,
  `InformationTheory.weichselbergerChannel_zero_Htilde`,
  `InformationTheory.weichselbergerChannel_mul_left`, `InformationTheory.ergodicJointSumRate`,
  `InformationTheory.ergodicJointSumRate_def`, `InformationTheory.ergodicJointSumRate_zero_cov`,
  `InformationTheory.ergodicJointSumRate_zero_σsq`, `InformationTheory.ergodicIndepUserRate`,
  `InformationTheory.ergodicIndepUserRate_def`, `InformationTheory.ergodicIndepUserRate_zero_cov`,
  `InformationTheory.ergodicIndepUserRate_zero_σsq`,
  `InformationTheory.ergodicIndepUserRate_eq_sub`,
  `InformationTheory.ergodicIndepSumRate`, `InformationTheory.ergodicIndepSumRate_def`,
  `InformationTheory.ergodicIndepSumRate_zero_cov`, and
  `InformationTheory.ergodicIndepSumRate_zero_σsq`.
* **Integrability and linear trace bounds**:
  `InformationTheory.integrable_posLogDet_weichselberger`,
  `InformationTheory.ergodicJointSumRate_nonneg`, `InformationTheory.ergodicJointSumRate_le_trace`,
  `InformationTheory.ergodicJointSumRate_le_unitary`,
  `InformationTheory.ergodicJointSumRate_le_of_le_smul_one`, and
  `InformationTheory.ergodicJointSumRate_le_opNorm`.
* **Tulino–Lozano–Verdú optimal transmit eigenvectors**: `InformationTheory.tlvDiagPower`,
  `InformationTheory.tlvDiagPower_def`, `InformationTheory.tlvDiagPower_apply`,
  `InformationTheory.tlvDiagPower_zero`, `InformationTheory.tlvDiagPower_nonneg`,
  `InformationTheory.tlvOptimalCov`, `InformationTheory.tlvOptimalCov_def`,
  `InformationTheory.tlvOptimalCov_conjTranspose`, `InformationTheory.tlvOptimalCov_zero`,
  `InformationTheory.tlvOptimalCov_posSemidef`, `InformationTheory.trace_tlvOptimalCov`,
  `InformationTheory.re_trace_tlvOptimalCov`, and
  `InformationTheory.ergodicJointSumRate_le_tlvOptimalCov`.
* **Concrete `Fin 2` witness**: `InformationTheory.exists_weichselberger_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace InformationTheory

/-! ### Private Loewner order, trace, and sign-average helpers -/

private lemma posSemidef_re_trace_nonneg {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re :=
  (RCLike.nonneg_iff.mp hA.trace_nonneg).1

private lemma posSemidef_re_trace_mul_nonneg {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  set S : Matrix m m ℂ := CFC.sqrt B
  have hsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have htr : (A * B).trace = (S * A * S).trace := by
    rw [← hsq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * S) S, Matrix.mul_assoc]
  rw [htr]
  exact posSemidef_re_trace_nonneg (by simpa only [hS] using hA.mul_mul_conjTranspose_same S)

private lemma posSemidef_re_trace_mul_mono_right {m : Type*} [Fintype m]
    {A B₁ B₂ : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B₁ ≤ B₂) :
    (A * B₁).trace.re ≤ (A * B₂).trace.re := by
  have hsub := posSemidef_re_trace_mul_nonneg hA (Matrix.le_iff.mp hB)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hsub
  linarith

private lemma posSemidef_re_trace_mul_le {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ A.trace.re * B.trace.re := by
  classical
  let U : Matrix m m ℂ := hB.isHermitian.eigenvectorUnitary
  let lam : m → ℝ := hB.isHermitian.eigenvalues
  let D : Matrix m m ℂ := Matrix.diagonal (RCLike.ofReal ∘ lam)
  have hU_mem : U ∈ Matrix.unitaryGroup m ℂ := hB.isHermitian.eigenvectorUnitary.2
  have hspec : B = U * D * star U := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have htr_eq : (A * B).trace = ((star U * A * U) * D).trace := by
    rw [hspec, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (star U)]
    simp only [Matrix.mul_assoc]
  have hUAU : (star U * A * U).PosSemidef := by
    simpa only [Matrix.star_eq_conjTranspose] using hA.conjTranspose_mul_mul_same U
  have hB_tr : B.trace.re = ∑ j, lam j := by
    simpa [lam] using congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
  have hA_tr : (star U * A * U).trace.re = A.trace.re := congrArg Complex.re <| by
    rw [Matrix.trace_mul_comm (star U * A) U, ← Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hU_mem, Matrix.one_mul]
  have hsum_re : (A * B).trace.re = ∑ j, ((star U * A * U) j j).re * lam j := by
    rw [htr_eq, show ((star U * A * U) * D).trace = ∑ j, (star U * A * U) j j * (lam j : ℂ) from by
      simp [Matrix.trace, D], Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  rw [hsum_re, ← hA_tr]
  calc ∑ j, ((star U * A * U) j j).re * lam j
      ≤ ∑ j, ((star U * A * U) j j).re * B.trace.re :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (hB_tr ▸ Finset.single_le_sum (fun i _ ↦ hB.eigenvalues_nonneg i) (Finset.mem_univ j))
          (RCLike.nonneg_iff.mp (by simpa using hUAU.diag_nonneg (i := j))).1
    _ = (star U * A * U).trace.re * B.trace.re := by
        rw [← Finset.sum_mul]
        simp [Matrix.trace, Complex.re_sum]

open scoped Matrix.Norms.L2Operator in
private lemma posSemidef_le_smul_one_norm {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    A ≤ (‖A‖ : ℂ) • (1 : Matrix m m ℂ) := by
  simpa [Algebra.algebraMap_eq_smul_one] using hA.isHermitian.isSelfAdjoint.le_algebraMap_norm_self

private lemma sign_bool_sum (m : ℕ) (a b : Fin m) :
    ∑ ε : Fin m → Bool,
        (if ε a then (1 : ℂ) else -1) * (if ε b then (1 : ℂ) else -1) =
      if a = b then (2 ^ m : ℂ) else 0 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun ε ↦ (ε 0, fun i ↦ ε i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun ε ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have hsum :
        ∑ ε : Fin (m + 1) → Bool,
            (if ε a then (1 : ℂ) else -1) * (if ε b then (1 : ℂ) else -1) =
          ∑ p : Bool × (Fin m → Bool),
            (if Fin.cons (α := fun _ ↦ Bool) p.1 p.2 a then (1 : ℂ) else -1) *
              (if Fin.cons (α := fun _ ↦ Bool) p.1 p.2 b then (1 : ℂ) else -1) :=
      Fintype.sum_equiv e _ _ fun ε ↦ by
        have hε : Fin.cons (α := fun _ ↦ Bool) (ε 0) (fun i ↦ ε i.succ) = ε :=
          funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        change (if ε a then (1 : ℂ) else -1) * (if ε b then (1 : ℂ) else -1) =
          (if Fin.cons (α := fun _ ↦ Bool) (ε 0) (fun i ↦ ε i.succ) a then (1 : ℂ) else -1) *
            (if Fin.cons (α := fun _ ↦ Bool) (ε 0) (fun i ↦ ε i.succ) b then (1 : ℂ) else -1)
        rw [hε]
    rw [hsum, Fintype.sum_prod_type]
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          Fintype.card_fin, pow_succ', two_mul]
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ← Finset.sum_mul]
        simp [Fin.ext_iff]
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hsplit :
            (∑ x : Bool, ∑ y : Fin m → Bool,
              (if y i then (1 : ℂ) else -1) * (if x then (1 : ℂ) else -1)) =
            (∑ x : Bool, (if x then (1 : ℂ) else -1)) *
              (∑ y : Fin m → Bool, (if y i then (1 : ℂ) else -1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
        rw [hsplit]
        simp
      | succ j =>
        simp only [Fin.cons_succ]
        have hsplit :
            (∑ _x : Bool, ∑ y : Fin m → Bool,
              (if y i then (1 : ℂ) else -1) * (if y j then (1 : ℂ) else -1)) =
            (∑ _x : Bool, (1 : ℂ)) *
              (∑ y : Fin m → Bool,
                (if y i then (1 : ℂ) else -1) * (if y j then (1 : ℂ) else -1)) := by
          simp [Finset.mul_sum]
        rw [hsplit, ih i j]
        simp [pow_succ']

/-! ### 1. Weichselberger channel, sample space, and ergodic sum-rates -/

/-- Sample space of `K` independent `N × n_k` complex Gaussian channel matrices for a `K`-user
Weichselberger MIMO multiple-access channel. -/
abbrev WeichselbergerSample (K N : ℕ) (n : Fin K → ℕ) : Type :=
  ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℂ

/-- Product probability measure on `WeichselbergerSample K N n` with independent standard proper
complex Gaussian matrix factors across users. -/
def weichselbergerMeasure (K N : ℕ) (n : Fin K → ℕ) : Measure (WeichselbergerSample K N n) :=
  Measure.pi fun k ↦ ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))

/-- Definitional unfolding lemma for `InformationTheory.weichselbergerMeasure`. -/
theorem weichselbergerMeasure_def (K N : ℕ) (n : Fin K → ℕ) :
    weichselbergerMeasure K N n =
      Measure.pi fun k ↦
        ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)) := rfl

instance isProbabilityMeasure_weichselbergerMeasure (K N : ℕ) (n : Fin K → ℕ) :
    IsProbabilityMeasure (weichselbergerMeasure K N n) := by
  rw [weichselbergerMeasure_def]
  infer_instance

/-- Cylinder-set evaluation of `InformationTheory.weichselbergerMeasure` as a product of user
channel matrix measures. -/
@[simp]
theorem weichselbergerMeasure_pi (K N : ℕ) (n : Fin K → ℕ)
    (s : ∀ k : Fin K, Set (Matrix (Fin N) (Fin (n k)) ℂ)) :
    weichselbergerMeasure K N n (Set.pi Set.univ s) =
      ∏ k : Fin K,
        ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)) (s k) := by
  rw [weichselbergerMeasure_def, Measure.pi_pi]

/-- Jointly-correlated Weichselberger MIMO channel matrix `FR * (Ωtilde ⊙ Htilde) * UTᴴ`. -/
def weichselbergerChannel {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (UT : Matrix (Fin nk) (Fin nk) ℂ) (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (Htilde : Matrix (Fin N) (Fin nk) ℂ) : Matrix (Fin L) (Fin nk) ℂ :=
  FR * (Matrix.of fun i j ↦ (Ωtilde i j : ℂ) * Htilde i j) * UTᴴ

/-- Definitional unfolding lemma for `InformationTheory.weichselbergerChannel`. -/
theorem weichselbergerChannel_def {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (UT : Matrix (Fin nk) (Fin nk) ℂ) (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (Htilde : Matrix (Fin N) (Fin nk) ℂ) :
    weichselbergerChannel FR UT Ωtilde Htilde =
      FR * (Matrix.of fun i j ↦ (Ωtilde i j : ℂ) * Htilde i j) * UTᴴ := rfl

/-- Entrywise expansion of `InformationTheory.weichselbergerChannel`. -/
@[simp]
theorem weichselbergerChannel_apply {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (UT : Matrix (Fin nk) (Fin nk) ℂ) (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (Htilde : Matrix (Fin N) (Fin nk) ℂ) (l : Fin L) (j : Fin nk) :
    weichselbergerChannel FR UT Ωtilde Htilde l j =
      ∑ i : Fin N, ∑ m : Fin nk,
        FR l i * ((Ωtilde i m : ℂ) * Htilde i m) * star (UT j m) := by
  simp only [weichselbergerChannel_def, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Vanishing of `InformationTheory.weichselbergerChannel` when the coupling matrix `Ωtilde` is
zero. -/
@[simp]
theorem weichselbergerChannel_zero_Ωtilde {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (UT : Matrix (Fin nk) (Fin nk) ℂ) (Htilde : Matrix (Fin N) (Fin nk) ℂ) :
    weichselbergerChannel FR UT 0 Htilde = 0 := by
  have h0 : (Matrix.of fun (_ : Fin N) (_ : Fin nk) ↦ (0 : ℂ)) = 0 := rfl
  simp [weichselbergerChannel_def, h0]

/-- Vanishing of `InformationTheory.weichselbergerChannel` when the receive basis `FR` is zero. -/
@[simp]
theorem weichselbergerChannel_zero_FR {L N nk : ℕ}
    (UT : Matrix (Fin nk) (Fin nk) ℂ) (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (Htilde : Matrix (Fin N) (Fin nk) ℂ) :
    weichselbergerChannel (0 : Matrix (Fin L) (Fin N) ℂ) UT Ωtilde Htilde = 0 := by
  simp [weichselbergerChannel_def]

/-- Vanishing of `InformationTheory.weichselbergerChannel` when the transmit basis `UT` is zero. -/
@[simp]
theorem weichselbergerChannel_zero_UT {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : Matrix (Fin N) (Fin nk) ℝ) (Htilde : Matrix (Fin N) (Fin nk) ℂ) :
    weichselbergerChannel FR 0 Ωtilde Htilde = 0 := by
  simp [weichselbergerChannel_def]

/-- Vanishing of `InformationTheory.weichselbergerChannel` when the Gaussian matrix `Htilde` is
zero. -/
@[simp]
theorem weichselbergerChannel_zero_Htilde {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (UT : Matrix (Fin nk) (Fin nk) ℂ) (Ωtilde : Matrix (Fin N) (Fin nk) ℝ) :
    weichselbergerChannel FR UT Ωtilde 0 = 0 := by
  have h0 : (Matrix.of fun (_ : Fin N) (_ : Fin nk) ↦ (0 : ℂ)) = 0 := rfl
  simp [weichselbergerChannel_def, h0]

/-- Left multiplication associativity for `InformationTheory.weichselbergerChannel`. -/
theorem weichselbergerChannel_mul_left {M L N nk : ℕ} (A : Matrix (Fin M) (Fin L) ℂ)
    (FR : Matrix (Fin L) (Fin N) ℂ) (UT : Matrix (Fin nk) (Fin nk) ℂ)
    (Ωtilde : Matrix (Fin N) (Fin nk) ℝ) (Htilde : Matrix (Fin N) (Fin nk) ℂ) :
    A * weichselbergerChannel FR UT Ωtilde Htilde =
      weichselbergerChannel (A * FR) UT Ωtilde Htilde := by
  simp only [weichselbergerChannel_def, Matrix.mul_assoc]

/-- Joint-decoding ergodic sum-rate of a `K`-user Weichselberger MIMO multiple-access channel at
noise variance `σsq` and transmit covariances `Q k`. -/
def ergodicJointSumRate {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) : ℝ :=
  ∫ sample : WeichselbergerSample K N n,
    Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
      weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ)
    ∂weichselbergerMeasure K N n

/-- Definitional unfolding lemma for `InformationTheory.ergodicJointSumRate`. -/
theorem ergodicJointSumRate_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ergodicJointSumRate FR UT Ωtilde σsq Q =
      ∫ sample : WeichselbergerSample K N n,
        Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
          weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
            (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ)
        ∂weichselbergerMeasure K N n := rfl

/-- Vanishing of `InformationTheory.ergodicJointSumRate` at zero transmit covariances. -/
@[simp]
theorem ergodicJointSumRate_zero_cov {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) :
    ergodicJointSumRate FR UT Ωtilde σsq 0 = 0 := by simp [ergodicJointSumRate_def]

/-- Vanishing of `InformationTheory.ergodicJointSumRate` at degenerate `σsq = 0`. -/
@[simp]
theorem ergodicJointSumRate_zero_σsq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ergodicJointSumRate FR UT Ωtilde 0 Q = 0 := by simp [ergodicJointSumRate_def]

/-- Single-user ergodic rate under independent decoding (treating interference as noise). -/
def ergodicIndepUserRate {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) : ℝ :=
  ergodicJointSumRate FR UT Ωtilde σsq Q -
    ergodicJointSumRate FR UT Ωtilde σsq (Function.update Q k 0)

/-- Definitional unfolding lemma for `InformationTheory.ergodicIndepUserRate`. -/
theorem ergodicIndepUserRate_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) :
    ergodicIndepUserRate FR UT Ωtilde σsq Q k =
      ergodicJointSumRate FR UT Ωtilde σsq Q -
        ergodicJointSumRate FR UT Ωtilde σsq (Function.update Q k 0) := rfl

/-- Vanishing of `InformationTheory.ergodicIndepUserRate` at zero transmit covariances. -/
@[simp]
theorem ergodicIndepUserRate_zero_cov {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) (k : Fin K) :
    ergodicIndepUserRate FR UT Ωtilde σsq 0 k = 0 := by
  have hupd : Function.update (0 : ∀ k', Matrix (Fin (n k')) (Fin (n k')) ℂ) k 0 = 0 := by
    ext k' i j; by_cases hk : k' = k <;> simp [hk]
  simp [ergodicIndepUserRate_def, hupd]

/-- Vanishing of `InformationTheory.ergodicIndepUserRate` at degenerate `σsq = 0`. -/
@[simp]
theorem ergodicIndepUserRate_zero_σsq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) :
    ergodicIndepUserRate FR UT Ωtilde 0 Q k = 0 := by simp [ergodicIndepUserRate_def]

/-- Total ergodic sum-rate under independent decoding across all `K` users. -/
def ergodicIndepSumRate {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) : ℝ :=
  ∑ k : Fin K, ergodicIndepUserRate FR UT Ωtilde σsq Q k

/-- Definitional unfolding lemma for `InformationTheory.ergodicIndepSumRate`. -/
theorem ergodicIndepSumRate_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ergodicIndepSumRate FR UT Ωtilde σsq Q =
      ∑ k : Fin K, ergodicIndepUserRate FR UT Ωtilde σsq Q k := rfl

/-- Vanishing of `InformationTheory.ergodicIndepSumRate` at zero transmit covariances. -/
@[simp]
theorem ergodicIndepSumRate_zero_cov {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) :
    ergodicIndepSumRate FR UT Ωtilde σsq 0 = 0 := by simp [ergodicIndepSumRate_def]

/-- Vanishing of `InformationTheory.ergodicIndepSumRate` at degenerate `σsq = 0`. -/
@[simp]
theorem ergodicIndepSumRate_zero_σsq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ergodicIndepSumRate FR UT Ωtilde 0 Q = 0 := by simp [ergodicIndepSumRate_def]

/-- Rewriting `ergodicIndepUserRate` by expressing the `Function.update Q k 0` interference term
as a sum over `k' ∈ Finset.univ.erase k`. -/
theorem ergodicIndepUserRate_eq_sub {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) :
    ergodicIndepUserRate FR UT Ωtilde σsq Q k =
      ergodicJointSumRate FR UT Ωtilde σsq Q -
        ∫ sample : WeichselbergerSample K N n,
          Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k' ∈ Finset.univ.erase k,
            weichselbergerChannel (FR k') (UT k') (Ωtilde k') (sample k') * Q k' *
              (weichselbergerChannel (FR k') (UT k') (Ωtilde k') (sample k'))ᴴ)
          ∂weichselbergerMeasure K N n := by
  rw [ergodicIndepUserRate_def, ergodicJointSumRate_def, ergodicJointSumRate_def, sub_right_inj]
  refine integral_congr_ae (ae_of_all _ fun sample ↦ ?_)
  refine congrArg Matrix.posLogDet (congrArg ((σsq⁻¹ : ℂ) • ·) ?_)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k' hk' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]

/-! ### 2. Integrability and linear trace upper bounds -/

private lemma measurable_posLogDet (L : ℕ) :
    Measurable (Matrix.posLogDet : Matrix (Fin L) (Fin L) ℂ → ℝ) := by
  rw [show (Matrix.posLogDet : Matrix (Fin L) (Fin L) ℂ → ℝ) =
      fun M ↦ Real.log (1 + M).det.re from funext Matrix.posLogDet_def]
  refine Real.measurable_log.comp (Complex.continuous_re.measurable.comp ?_)
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact (Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_const.add Matrix.measurable_apply).const_smul _

private lemma weichselberger_received_posSemidef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (sample : WeichselbergerSample K N n) :
    ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
      weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).PosSemidef := by
  rw [← Complex.ofReal_inv]
  exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    (hQ k).mul_mul_conjTranspose_same _).smul (RCLike.ofReal_nonneg.2 (inv_pos.mpr hσ).le)

private lemma re_trace_weichselberger_term_eq {L N nk : ℕ}
    (FRk : Matrix (Fin L) (Fin N) ℂ) (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Ωtildek : Matrix (Fin N) (Fin nk) ℝ) (Qk : Matrix (Fin nk) (Fin nk) ℂ)
    (Htildek : Matrix (Fin N) (Fin nk) ℂ) :
    (weichselbergerChannel FRk UTk Ωtildek Htildek * Qk *
        (weichselbergerChannel FRk UTk Ωtildek Htildek)ᴴ).trace.re =
      (((Matrix.of fun i j ↦ (Ωtildek i j : ℂ) * Htildek i j)ᴴ * (FRkᴴ * FRk) *
          (Matrix.of fun i j ↦ (Ωtildek i j : ℂ) * Htildek i j)) *
        (UTkᴴ * Qk * UTk)).trace.re := by
  set G : Matrix (Fin N) (Fin nk) ℂ := Matrix.of fun i j ↦ (Ωtildek i j : ℂ) * Htildek i j
  have h1 : weichselbergerChannel FRk UTk Ωtildek Htildek * Qk *
      (weichselbergerChannel FRk UTk Ωtildek Htildek)ᴴ =
      FRk * G * (UTkᴴ * Qk * UTk) * Gᴴ * FRkᴴ := by
    simp only [weichselbergerChannel_def, G, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1]
  congr 1
  rw [Matrix.trace_mul_comm _ FRkᴴ, ← Matrix.mul_assoc _ _ Gᴴ, Matrix.trace_mul_comm _ Gᴴ]
  simp only [Matrix.mul_assoc]

private lemma re_trace_hadamard_gram {N nk : ℕ}
    (Ωtildek : Matrix (Fin N) (Fin nk) ℝ) (Htildek : Matrix (Fin N) (Fin nk) ℂ) :
    ((Matrix.of fun i j ↦ (Ωtildek i j : ℂ) * Htildek i j) *
        (Matrix.of fun i j ↦ (Ωtildek i j : ℂ) * Htildek i j)ᴴ).trace.re =
      ∑ i : Fin N, ∑ j : Fin nk, (Ωtildek i j) ^ 2 * ‖Htildek i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hmul : ((Ωtildek i j : ℂ) * Htildek i j) *
      ((starRingEnd ℂ) (Htildek i j) * (Ωtildek i j : ℂ)) =
      (((Ωtildek i j) ^ 2 : ℝ) : ℂ) * (Htildek i j * (starRingEnd ℂ) (Htildek i j)) := by
    push_cast; ring
  rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma re_trace_weichselberger_term_le {L N nk : ℕ}
    (FRk : Matrix (Fin L) (Fin N) ℂ) (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Ωtildek : Matrix (Fin N) (Fin nk) ℝ) {Qk : Matrix (Fin nk) (Fin nk) ℂ}
    (hQk : Qk.PosSemidef) (Htildek : Matrix (Fin N) (Fin nk) ℂ) :
    (weichselbergerChannel FRk UTk Ωtildek Htildek * Qk *
        (weichselbergerChannel FRk UTk Ωtildek Htildek)ᴴ).trace.re ≤
      (UTkᴴ * Qk * UTk).trace.re * (∑ l : Fin L, ∑ i : Fin N, ‖FRk l i‖ ^ 2) *
        (∑ i : Fin N, ∑ j : Fin nk, (Ωtildek i j) ^ 2 * ‖Htildek i j‖ ^ 2) := by
  set G : Matrix (Fin N) (Fin nk) ℂ := Matrix.of fun i j ↦ (Ωtildek i j : ℂ) * Htildek i j
  rw [re_trace_weichselberger_term_eq]
  have hQtilde : (UTkᴴ * Qk * UTk).PosSemidef := hQk.conjTranspose_mul_mul_same UTk
  have hFR : (FRkᴴ * FRk).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self FRk
  have h1 := posSemidef_re_trace_mul_le (hFR.conjTranspose_mul_mul_same G) hQtilde
  have hA_tr : (Gᴴ * (FRkᴴ * FRk) * G).trace.re = ((FRkᴴ * FRk) * (G * Gᴴ)).trace.re :=
    congrArg Complex.re <| by
      rw [Matrix.trace_mul_comm _ G, ← Matrix.mul_assoc, Matrix.trace_mul_comm (G * Gᴴ)]
  have h2 := posSemidef_re_trace_mul_le hFR (Matrix.posSemidef_self_mul_conjTranspose G)
  have hFR_val : (FRkᴴ * FRk).trace.re = ∑ l : Fin L, ∑ i : Fin N, ‖FRk l i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  calc ((Gᴴ * (FRkᴴ * FRk) * G) * (UTkᴴ * Qk * UTk)).trace.re
      ≤ (Gᴴ * (FRkᴴ * FRk) * G).trace.re * (UTkᴴ * Qk * UTk).trace.re := h1
    _ = ((FRkᴴ * FRk) * (G * Gᴴ)).trace.re * (UTkᴴ * Qk * UTk).trace.re := by rw [hA_tr]
    _ ≤ ((FRkᴴ * FRk).trace.re * (G * Gᴴ).trace.re) * (UTkᴴ * Qk * UTk).trace.re :=
        mul_le_mul_of_nonneg_right h2 (posSemidef_re_trace_nonneg hQtilde)
    _ = (UTkᴴ * Qk * UTk).trace.re * (∑ l : Fin L, ∑ i : Fin N, ‖FRk l i‖ ^ 2) *
          (∑ i : Fin N, ∑ j : Fin nk, (Ωtildek i j) ^ 2 * ‖Htildek i j‖ ^ 2) := by
        rw [hFR_val, re_trace_hadamard_gram]; ring

private lemma integrable_and_integral_sample_entry_norm_sq {K N : ℕ} {n : Fin K → ℕ}
    (k : Fin K) (i : Fin N) (j : Fin (n k)) :
    Integrable (fun sample : WeichselbergerSample K N n ↦ ‖sample k i j‖ ^ 2)
      (weichselbergerMeasure K N n) ∧
    ∫ sample : WeichselbergerSample K N n, ‖sample k i j‖ ^ 2
      ∂weichselbergerMeasure K N n = 1 := by
  have hlaw := ProbabilityTheory.hasLaw_col_standardComplexGaussianMatrixMeasure
    (Fin N) (Fin (n k)) j
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Pi.single i (1 : ℂ))
  have hint_vec : Integrable (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ E *ᵥ z).re)
      (ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) :=
    (ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector E).re
  have heq (z : Fin N → ℂ) : (star z ⬝ᵥ E *ᵥ z).re = ‖z i‖ ^ 2 := by
    have hdot : star z ⬝ᵥ E *ᵥ z = star (z i) * z i := by
      simp [E, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [hdot, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [heq] at hint_vec
  have hint_mat : Integrable (fun H : Matrix (Fin N) (Fin (n k)) ℂ ↦ ‖H i j‖ ^ 2)
      (ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) :=
    hlaw.integrable_comp hint_vec
  have hint_val : ∫ H : Matrix (Fin N) (Fin (n k)) ℂ, ‖H i j‖ ^ 2
      ∂ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)) = 1 := by
    have h1 := hlaw.integral_comp hint_vec.aestronglyMeasurable
    rw [show (∫ H : Matrix (Fin N) (Fin (n k)) ℂ, ‖H i j‖ ^ 2
      ∂ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) =
      ∫ z : Fin N → ℂ, ‖z i‖ ^ 2
        ∂ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N) from h1]
    simp_rw [← heq]
    have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm
      (ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector E)
    simp only [Complex.reCLM_apply] at hre
    rw [hre, ProbabilityTheory.integral_dotProduct_mulVec_standardComplexGaussianVector E]
    simp [E, Matrix.trace_diagonal]
  have hmp : MeasurePreserving (fun sample : WeichselbergerSample K N n ↦ sample k)
      (weichselbergerMeasure K N n)
      (ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) :=
    measurePreserving_eval
      (fun k' ↦ ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k'))) k
  have hmeas : Measurable (fun H : Matrix (Fin N) (Fin (n k)) ℂ ↦ ‖H i j‖ ^ 2) :=
    (continuous_norm.measurable.comp (Matrix.measurable_apply (i := i) (j := j))).pow_const 2
  exact ⟨hmp.integrable_comp_of_integrable hint_mat,
    (hmp.hasLaw.integral_comp hmeas.aestronglyMeasurable).trans hint_val⟩

private lemma integral_weighted_entry_norm_sq {K N : ℕ} {n : Fin K → ℕ}
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ) (k : Fin K) :
    Integrable (fun sample : WeichselbergerSample K N n ↦
      ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2)
      (weichselbergerMeasure K N n) ∧
    ∫ sample : WeichselbergerSample K N n,
      (∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2)
      ∂weichselbergerMeasure K N n =
      ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 := by
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_and_integral_sample_entry_norm_sq k i j).1.const_mul _, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_and_integral_sample_entry_norm_sq k i j).1.const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_and_integral_sample_entry_norm_sq k i j).1.const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (integrable_and_integral_sample_entry_norm_sq k i j).2, mul_one]

private lemma measurable_weichselbergerChannel_apply {K L N : ℕ} {n : Fin K → ℕ} (k : Fin K)
    (FRk : Matrix (Fin L) (Fin N) ℂ) (UTk : Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtildek : Matrix (Fin N) (Fin (n k)) ℝ) (a : Fin L) (b : Fin (n k)) :
    Measurable (fun sample : WeichselbergerSample K N n ↦
      weichselbergerChannel FRk UTk Ωtildek (sample k) a b) := by
  simp only [weichselbergerChannel_def, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.mul measurable_const ?_
  exact measurable_const.mul
    ((Matrix.measurable_apply (i := y) (j := x)).comp (measurable_pi_apply k))

private lemma measurable_posLogDet_weichselberger {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    Measurable (fun sample : WeichselbergerSample K N n ↦
      Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
        weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ)) := by
  refine (measurable_posLogDet L).comp (Measurable.const_smul ?_ (σsq⁻¹ : ℂ))
  rw [Matrix.measurable_iff]
  intro a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.mul ?_ ?_
  · exact Finset.measurable_sum Finset.univ fun y _ ↦
      (measurable_weichselbergerChannel_apply k (FR k) (UT k) (Ωtilde k) a y).mul measurable_const
  · exact continuous_star.measurable.comp
      (measurable_weichselbergerChannel_apply k (FR k) (UT k) (Ωtilde k) b x)

private lemma re_invReal_mul_complex (r : ℝ) (z : ℂ) :
    ((r⁻¹ : ℂ) * z).re = r⁻¹ * z.re := by
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-- Integrability of the log-determinant observable under `weichselbergerMeasure` for positive
noise variance `σsq` and positive-semidefinite transmit covariances `Q k`. -/
theorem integrable_posLogDet_weichselberger {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    Integrable (fun sample : WeichselbergerSample K N n ↦
      Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
        weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ))
      (weichselbergerMeasure K N n) := by
  have hg_int : Integrable (fun sample : WeichselbergerSample K N n ↦
      σsq⁻¹ * ∑ k : Fin K,
        ((UT k)ᴴ * Q k * UT k).trace.re * (∑ l : Fin L, ∑ i : Fin N, ‖FR k l i‖ ^ 2) *
          (∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2))
      (weichselbergerMeasure K N n) :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (integral_weighted_entry_norm_sq Ωtilde k).1.const_mul _).const_mul σsq⁻¹
  refine hg_int.mono' (measurable_posLogDet_weichselberger FR UT Ωtilde σsq Q).aestronglyMeasurable
    (ae_of_all _ fun sample ↦ ?_)
  have hpsd := weichselberger_received_posSemidef FR UT Ωtilde hσ hQ sample
  have hle_tr := hpsd.posLogDet_le_re_trace
  rw [Matrix.trace_smul, smul_eq_mul, re_invReal_mul_complex,
    Matrix.trace_sum, Complex.re_sum] at hle_tr
  rw [Real.norm_of_nonneg hpsd.posLogDet_nonneg]
  exact hle_tr.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    re_trace_weichselberger_term_le (FR k) (UT k) (Ωtilde k) (hQ k) (sample k)) (inv_pos.mpr hσ).le)

/-- Nonnegativity of the joint-decoding ergodic sum-rate for positive noise variance `σsq` and
positive-semidefinite transmit covariances `Q k`. -/
theorem ergodicJointSumRate_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    0 ≤ ergodicJointSumRate FR UT Ωtilde σsq Q := by
  rw [ergodicJointSumRate_def]
  exact integral_nonneg fun sample ↦
    (weichselberger_received_posSemidef FR UT Ωtilde hσ hQ sample).posLogDet_nonneg

private lemma ergodicJointSumRate_le_of_term_bound {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (c : Fin K → ℝ)
    (hc : ∀ (sample : WeichselbergerSample K N n) (k : Fin K),
      (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).trace.re ≤
      c k * ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2) :
    ergodicJointSumRate FR UT Ωtilde σsq Q ≤
      σsq⁻¹ * ∑ k : Fin K, c k * ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 := by
  have hg_int : Integrable (fun sample : WeichselbergerSample K N n ↦
      σsq⁻¹ * ∑ k : Fin K, c k * ∑ i : Fin N, ∑ j : Fin (n k),
        (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2)
      (weichselbergerMeasure K N n) :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (integral_weighted_entry_norm_sq Ωtilde k).1.const_mul _).const_mul σsq⁻¹
  have hpoint : ∀ sample : WeichselbergerSample K N n, Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
      weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ) ≤
      σsq⁻¹ * ∑ k : Fin K, c k * ∑ i : Fin N, ∑ j : Fin (n k),
        (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2 := fun sample ↦ by
    have hle_tr :=
      (weichselberger_received_posSemidef FR UT Ωtilde hσ hQ sample).posLogDet_le_re_trace
    rw [Matrix.trace_smul, smul_eq_mul, re_invReal_mul_complex,
      Matrix.trace_sum, Complex.re_sum] at hle_tr
    exact hle_tr.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ hc sample k) (inv_pos.mpr hσ).le)
  refine (integral_mono (integrable_posLogDet_weichselberger FR UT Ωtilde hσ hQ)
    hg_int hpoint).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
    (integral_weighted_entry_norm_sq Ωtilde k).1.const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, (integral_weighted_entry_norm_sq Ωtilde k).2]

private lemma re_trace_unitary_conj {nk : ℕ} {U : Matrix (Fin nk) (Fin nk) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin nk) ℂ) (Q : Matrix (Fin nk) (Fin nk) ℂ) :
    (Uᴴ * Q * U).trace.re = Q.trace.re := congrArg Complex.re <| by
  calc (Uᴴ * Q * U).trace
      = (U * (Uᴴ * Q)).trace := Matrix.trace_mul_comm (Uᴴ * Q) U
    _ = ((U * Uᴴ) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = Q.trace := by
      rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, Matrix.one_mul]

/-- General linear trace upper bound on the joint-decoding ergodic sum-rate in terms of
`(Q k).trace.re` and the squared Frobenius norms of `FR k`. -/
theorem ergodicJointSumRate_le_trace {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    ergodicJointSumRate FR UT Ωtilde σsq Q ≤
      σsq⁻¹ * ∑ k : Fin K,
        (Q k).trace.re * (∑ l : Fin L, ∑ i : Fin N, ‖FR k l i‖ ^ 2) *
          (∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2) := by
  refine ergodicJointSumRate_le_of_term_bound FR UT Ωtilde hσ hQ
    (fun k ↦ (Q k).trace.re * (∑ l : Fin L, ∑ i : Fin N, ‖FR k l i‖ ^ 2)) fun sample k ↦ ?_
  simpa [re_trace_unitary_conj (hUT k) (Q k)] using
    re_trace_weichselberger_term_le (FR k) (UT k) (Ωtilde k) (hQ k) (sample k)

/-- Linear trace upper bound when the receive eigenbases `UR k` are unitary:
`ergodicJointSumRate ≤ σsq⁻¹ * ∑ k, (Q k).trace.re * ∑ i, ∑ j, (Ωtilde k i j) ^ 2`. -/
theorem ergodicJointSumRate_le_unitary {K N : ℕ} {n : Fin K → ℕ}
    (UR : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hUR : ∀ k, UR k ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    ergodicJointSumRate UR UT Ωtilde σsq Q ≤
      σsq⁻¹ * ∑ k : Fin K,
        (Q k).trace.re * ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 := by
  refine ergodicJointSumRate_le_of_term_bound UR UT Ωtilde hσ hQ
    (fun k ↦ (Q k).trace.re) fun sample k ↦ ?_
  rw [re_trace_weichselberger_term_eq]
  have hUR1 : (UR k)ᴴ * UR k = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (hUR k)
  rw [hUR1, Matrix.mul_one]
  set G : Matrix (Fin N) (Fin (n k)) ℂ := Matrix.of fun i j ↦ (Ωtilde k i j : ℂ) * sample k i j
  have hmul := posSemidef_re_trace_mul_le (Matrix.posSemidef_conjTranspose_mul_self G)
    ((hQ k).conjTranspose_mul_mul_same (UT k))
  have hGG_tr : (Gᴴ * G).trace.re =
      ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2 := by
    rw [Matrix.trace_mul_comm Gᴴ G, re_trace_hadamard_gram]
  rwa [hGG_tr, re_trace_unitary_conj (hUT k) (Q k), mul_comm] at hmul

private lemma re_trace_le_of_le_smul_one {nk : ℕ} {Q : Matrix (Fin nk) (Fin nk) ℂ}
    {c : ℝ} (hc : Q ≤ (c : ℂ) • (1 : Matrix (Fin nk) (Fin nk) ℂ)) :
    Q.trace.re ≤ (nk : ℝ) * c := by
  have h1 := posSemidef_re_trace_mul_mono_right Matrix.PosSemidef.one hc
  rwa [Matrix.one_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Fintype.card_fin, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, mul_comm c] at h1

/-- Upper bound on the joint-decoding ergodic sum-rate when each transmit covariance satisfies
`Q k ≤ (C_Q : ℂ) • 1`. -/
theorem ergodicJointSumRate_le_of_le_smul_one {K N : ℕ} {n : Fin K → ℕ}
    (UR : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hUR : ∀ k, UR k ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {C_Q : ℝ} (hCQ : ∀ k, Q k ≤ (C_Q : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) :
    ergodicJointSumRate UR UT Ωtilde σsq Q ≤
      σsq⁻¹ * ∑ k : Fin K,
        (n k : ℝ) * C_Q * ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 := by
  refine (ergodicJointSumRate_le_unitary UR UT Ωtilde hσ hUR hUT hQ).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (re_trace_le_of_le_smul_one (hCQ k))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    (inv_pos.mpr hσ).le

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm upper bound on the joint-decoding ergodic sum-rate via `‖Q k‖`. -/
theorem ergodicJointSumRate_le_opNorm {K N : ℕ} {n : Fin K → ℕ}
    (UR : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hUR : ∀ k, UR k ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    ergodicJointSumRate UR UT Ωtilde σsq Q ≤
      σsq⁻¹ * ∑ k : Fin K,
        (n k : ℝ) * ‖Q k‖ * ∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 := by
  refine (ergodicJointSumRate_le_unitary UR UT Ωtilde hσ hUR hUT hQ).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (re_trace_le_of_le_smul_one (posSemidef_le_smul_one_norm (hQ k)))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    (inv_pos.mpr hσ).le

/-! ### 3. Tulino–Lozano–Verdú optimal transmit eigenvectors -/

/-- Diagonal power profile extracted from `UTkᴴ * Qk * UTk` for Tulino–Lozano–Verdú eigenvector
alignment. -/
def tlvDiagPower {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Qk : Matrix (Fin nk) (Fin nk) ℂ) : Fin nk → ℝ :=
  fun j ↦ ((UTkᴴ * Qk * UTk) j j).re

/-- Definitional unfolding lemma for `InformationTheory.tlvDiagPower`. -/
theorem tlvDiagPower_def {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Qk : Matrix (Fin nk) (Fin nk) ℂ) :
    tlvDiagPower UTk Qk = fun j ↦ ((UTkᴴ * Qk * UTk) j j).re := rfl

/-- Entrywise evaluation of `InformationTheory.tlvDiagPower`. -/
@[simp]
theorem tlvDiagPower_apply {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Qk : Matrix (Fin nk) (Fin nk) ℂ) (j : Fin nk) :
    tlvDiagPower UTk Qk j = ((UTkᴴ * Qk * UTk) j j).re := rfl

/-- Vanishing of `InformationTheory.tlvDiagPower` at zero transmit covariance. -/
@[simp]
theorem tlvDiagPower_zero {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ) :
    tlvDiagPower UTk 0 = 0 := by ext j; simp

/-- Tulino–Lozano–Verdú eigenvector-aligned transmit covariance matrix
`UTk * diagonal (tlvDiagPower UTk Qk) * UTkᴴ`. -/
def tlvOptimalCov {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Qk : Matrix (Fin nk) (Fin nk) ℂ) : Matrix (Fin nk) (Fin nk) ℂ :=
  UTk * Matrix.diagonal (fun j ↦ (tlvDiagPower UTk Qk j : ℂ)) * UTkᴴ

/-- Definitional unfolding lemma for `InformationTheory.tlvOptimalCov`. -/
theorem tlvOptimalCov_def {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Qk : Matrix (Fin nk) (Fin nk) ℂ) :
    tlvOptimalCov UTk Qk =
      UTk * Matrix.diagonal (fun j ↦ (tlvDiagPower UTk Qk j : ℂ)) * UTkᴴ := rfl

/-- Hermiticity of `InformationTheory.tlvOptimalCov`. -/
@[simp]
theorem tlvOptimalCov_conjTranspose {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    (Qk : Matrix (Fin nk) (Fin nk) ℂ) :
    (tlvOptimalCov UTk Qk)ᴴ = tlvOptimalCov UTk Qk := by
  rw [tlvOptimalCov_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Vanishing of `InformationTheory.tlvOptimalCov` at zero transmit covariance. -/
@[simp]
theorem tlvOptimalCov_zero {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ) :
    tlvOptimalCov UTk 0 = 0 := by simp [tlvOptimalCov_def]

/-- Nonnegativity of `InformationTheory.tlvDiagPower` for positive-semidefinite `Qk`. -/
theorem tlvDiagPower_nonneg {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    {Qk : Matrix (Fin nk) (Fin nk) ℂ} (hQk : Qk.PosSemidef) (j : Fin nk) :
    0 ≤ tlvDiagPower UTk Qk j :=
  (RCLike.nonneg_iff.mp
    (by simpa using (hQk.conjTranspose_mul_mul_same UTk).diag_nonneg (i := j))).1

/-- `InformationTheory.tlvOptimalCov` preserves positive semidefiniteness. -/
theorem tlvOptimalCov_posSemidef {nk : ℕ} (UTk : Matrix (Fin nk) (Fin nk) ℂ)
    {Qk : Matrix (Fin nk) (Fin nk) ℂ} (hQk : Qk.PosSemidef) :
    (tlvOptimalCov UTk Qk).PosSemidef := by
  rw [tlvOptimalCov_def]
  exact (Matrix.PosSemidef.diagonal fun j ↦
    RCLike.ofReal_nonneg.2 (tlvDiagPower_nonneg UTk hQk j)).mul_mul_conjTranspose_same UTk

/-- Trace preservation `(tlvOptimalCov UTk Qk).trace = Qk.trace` for unitary `UTk`. -/
theorem trace_tlvOptimalCov {nk : ℕ} {UTk : Matrix (Fin nk) (Fin nk) ℂ}
    (hUTk : UTk ∈ Matrix.unitaryGroup (Fin nk) ℂ)
    {Qk : Matrix (Fin nk) (Fin nk) ℂ} (hQk : Qk.PosSemidef) :
    (tlvOptimalCov UTk Qk).trace = Qk.trace := by
  have hpsd : (UTkᴴ * Qk * UTk).PosSemidef := hQk.conjTranspose_mul_mul_same UTk
  have hdiag_re (j : Fin nk) : ((tlvDiagPower UTk Qk j : ℝ) : ℂ) = (UTkᴴ * Qk * UTk) j j := by
    rw [tlvDiagPower_def, ← Complex.conj_eq_iff_re, ← Complex.star_def]
    simpa using congrFun (congrFun hpsd.isHermitian.eq j) j
  rw [tlvOptimalCov_def]
  calc (UTk * Matrix.diagonal (fun j ↦ (tlvDiagPower UTk Qk j : ℂ)) * UTkᴴ).trace
      = (UTkᴴ * UTk * Matrix.diagonal (fun j ↦ (tlvDiagPower UTk Qk j : ℂ))).trace := by
          rw [Matrix.trace_mul_comm _ UTkᴴ, Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun j ↦ (tlvDiagPower UTk Qk j : ℂ))).trace := by
          rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hUTk, Matrix.one_mul]
    _ = (UTkᴴ * Qk * UTk).trace := by
          rw [Matrix.trace_diagonal]; simp only [hdiag_re]; rfl
    _ = Qk.trace := by
          rw [Matrix.trace_mul_comm (UTkᴴ * Qk) UTk, ← Matrix.mul_assoc,
            ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hUTk, Matrix.one_mul]

/-- Real-trace preservation `(tlvOptimalCov UTk Qk).trace.re = Qk.trace.re` for unitary `UTk`. -/
theorem re_trace_tlvOptimalCov {nk : ℕ} {UTk : Matrix (Fin nk) (Fin nk) ℂ}
    (hUTk : UTk ∈ Matrix.unitaryGroup (Fin nk) ℂ)
    {Qk : Matrix (Fin nk) (Fin nk) ℂ} (hQk : Qk.PosSemidef) :
    (tlvOptimalCov UTk Qk).trace.re = Qk.trace.re :=
  congrArg Complex.re (trace_tlvOptimalCov hUTk hQk)

private def signDiagMat (nk : ℕ) (ε : Fin nk → Bool) : Matrix (Fin nk) (Fin nk) ℂ :=
  Matrix.diagonal fun j ↦ if ε j then 1 else -1

private lemma signDiagMat_conjTranspose (nk : ℕ) (ε : Fin nk → Bool) :
    (signDiagMat nk ε)ᴴ = signDiagMat nk ε := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases h : ε i <;> simp [signDiagMat, h]
  · simp [signDiagMat, hij, Ne.symm hij]

private lemma sum_bool_inv_two_pow (m : ℕ) :
    ∑ _ε : Fin m → Bool, (2 : ℝ)⁻¹ ^ m = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero m two_ne_zero)

private lemma posSemidef_update {K : ℕ} {n : Fin K → ℕ}
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (k₀ : Fin K) {Q₀ : Matrix (Fin (n k₀)) (Fin (n k₀)) ℂ} (hQ₀ : Q₀.PosSemidef) :
    ∀ k, (Function.update Q k₀ Q₀ k).PosSemidef := fun k ↦ by
  by_cases hk : k = k₀
  · subst hk; simpa using hQ₀
  · simpa [hk] using hQ k

private lemma sum_signDiagMat_conj {nk : ℕ}
    {M : Matrix (Fin nk) (Fin nk) ℂ} (hM : M.IsHermitian) :
    ∑ ε : Fin nk → Bool,
        (((2 : ℝ)⁻¹ ^ nk : ℝ) : ℂ) • (signDiagMat nk ε * M * signDiagMat nk ε) =
      Matrix.diagonal fun j ↦ ((M j j).re : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, signDiagMat,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hfactor :
      (∑ ε : Fin nk → Bool,
        (((2 : ℝ)⁻¹ ^ nk : ℝ) : ℂ) *
          ((if ε a then (1 : ℂ) else -1) * M a b * (if ε b then (1 : ℂ) else -1))) =
      (((2 : ℝ)⁻¹ ^ nk : ℝ) : ℂ) * M a b *
        ∑ ε : Fin nk → Bool,
          (if ε a then (1 : ℂ) else -1) * (if ε b then (1 : ℂ) else -1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε _ ↦ by ring
  rw [hfactor, sign_bool_sum nk a b]
  by_cases hab : a = b
  · subst hab
    have hpow : (((2 : ℝ)⁻¹ ^ nk : ℝ) : ℂ) * (2 ^ nk : ℂ) = 1 := by
      push_cast; rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    have haa : ((M a a).re : ℂ) = M a a := by
      rw [← Complex.conj_eq_iff_re, ← Complex.star_def]
      simpa using congrFun (congrFun hM.eq a) a
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    rw [mul_assoc, mul_comm (M a a) _, ← mul_assoc, hpow, one_mul, haa]
  · simp [hab]

private def flipSampleCoord {K N : ℕ} {n : Fin K → ℕ} (k₀ : Fin K) (ε : Fin (n k₀) → Bool)
    (k : Fin K) : Matrix (Fin N) (Fin (n k)) ℂ → Matrix (Fin N) (Fin (n k)) ℂ :=
  if h : k = k₀ then
    fun H ↦ Eq.rec (motive := fun k' _ ↦ Matrix (Fin N) (Fin (n k')) ℂ)
      ((Eq.rec (motive := fun k' _ ↦ Matrix (Fin N) (Fin (n k')) ℂ) H h) *
        signDiagMat (n k₀) ε) h.symm
  else id

private lemma flipSampleCoord_apply_eq {K N : ℕ} {n : Fin K → ℕ} (k₀ : Fin K)
    (ε : Fin (n k₀) → Bool) (sample : WeichselbergerSample K N n) :
    (fun k ↦ flipSampleCoord k₀ ε k (sample k)) =
      Function.update sample k₀ (sample k₀ * signDiagMat (n k₀) ε) := by
  ext k i j
  by_cases hk : k = k₀
  · subst hk; simp [flipSampleCoord]
  · simp [flipSampleCoord, hk]

private lemma measurePreserving_flipSample {K N : ℕ} {n : Fin K → ℕ} (k₀ : Fin K)
    (ε : Fin (n k₀) → Bool) :
    MeasurePreserving
      (fun sample : WeichselbergerSample K N n ↦
        Function.update sample k₀ (sample k₀ * signDiagMat (n k₀) ε))
      (weichselbergerMeasure K N n) (weichselbergerMeasure K N n) := by
  have hfun :
      (fun sample : WeichselbergerSample K N n ↦
        Function.update sample k₀ (sample k₀ * signDiagMat (n k₀) ε)) =
      (fun sample k ↦ flipSampleCoord k₀ ε k (sample k)) :=
    funext fun sample ↦ (flipSampleCoord_apply_eq k₀ ε sample).symm
  rw [hfun, weichselbergerMeasure_def]
  refine MeasureTheory.measurePreserving_pi
    (fun k ↦ ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)))
    (fun k ↦ ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)))
    fun k ↦ ?_
  by_cases hk : k = k₀
  · subst hk
    rw [show flipSampleCoord (N := N) k ε k = fun H ↦ H * signDiagMat (n k) ε from
      funext fun H ↦ by simp [flipSampleCoord]]
    have hmeas : Measurable (fun H : Matrix (Fin N) (Fin (n k)) ℂ ↦
        H * signDiagMat (n k) ε) := Matrix.measurable_iff.2 fun i j ↦ by
      simp only [signDiagMat, Matrix.mul_diagonal]
      exact (Matrix.measurable_apply (i := i) (j := j)).mul_const _
    exact ⟨hmeas, ProbabilityTheory.map_mul_diagonal_standardComplexGaussianMatrixMeasure (Fin N)
      fun j ↦ by by_cases h : ε j <;> simp [h]⟩
  · rw [show flipSampleCoord (N := N) k₀ ε k = id from
      funext fun H ↦ by simp [flipSampleCoord, hk]]
    exact MeasurePreserving.id _

private def flippedReceivedMat {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k₀ : Fin K) (sample : WeichselbergerSample K N n) (ε : Fin (n k₀) → Bool) :
    Matrix (Fin L) (Fin L) ℂ :=
  let s' := Function.update sample k₀ (sample k₀ * signDiagMat (n k₀) ε)
  (σsq⁻¹ : ℂ) • ∑ k : Fin K,
    weichselbergerChannel (FR k) (UT k) (Ωtilde k) (s' k) * Q k *
      (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (s' k))ᴴ

private lemma sum_flippedReceivedMat_eq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    (hQ : ∀ k, (Q k).PosSemidef) (k₀ : Fin K) (sample : WeichselbergerSample K N n) :
    ∑ ε : Fin (n k₀) → Bool,
        (((2 : ℝ)⁻¹ ^ (n k₀) : ℝ) : ℂ) •
          flippedReceivedMat FR UT Ωtilde σsq Q k₀ sample ε =
      (σsq⁻¹ : ℂ) • ∑ k : Fin K,
        weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) *
          Function.update Q k₀ (tlvOptimalCov (UT k₀) (Q k₀)) k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ := by
  have hw_sum : ∑ _ε : Fin (n k₀) → Bool, (2 : ℝ)⁻¹ ^ (n k₀) = 1 :=
    sum_bool_inv_two_pow (n k₀)
  have hswap :
      (∑ ε : Fin (n k₀) → Bool,
        (((2 : ℝ)⁻¹ ^ (n k₀) : ℝ) : ℂ) •
          flippedReceivedMat FR UT Ωtilde σsq Q k₀ sample ε) =
      (σsq⁻¹ : ℂ) • ∑ k : Fin K, ∑ ε : Fin (n k₀) → Bool,
        (((2 : ℝ)⁻¹ ^ (n k₀) : ℝ) : ℂ) • (
          weichselbergerChannel (FR k) (UT k) (Ωtilde k)
            (Function.update sample k₀ (sample k₀ * signDiagMat (n k₀) ε) k) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k)
            (Function.update sample k₀ (sample k₀ * signDiagMat (n k₀) ε) k))ᴴ) := by
    simp only [flippedReceivedMat, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ε _ ↦ smul_comm _ _ _
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = k₀
  · subst hk
    simp only [Function.update_self]
    set G : Matrix (Fin N) (Fin (n k)) ℂ :=
      Matrix.of fun i j ↦ (Ωtilde k i j : ℂ) * sample k i j
    have hterm (ε : Fin (n k) → Bool) :
        weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k * signDiagMat (n k) ε) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k)
            (sample k * signDiagMat (n k) ε))ᴴ =
        (FR k * G) * (signDiagMat (n k) ε * ((UT k)ᴴ * Q k * UT k) * signDiagMat (n k) ε) *
          (FR k * G)ᴴ := by
      have hG : (Matrix.of fun i j ↦ (Ωtilde k i j : ℂ) * (sample k * signDiagMat (n k) ε) i j) =
          G * signDiagMat (n k) ε := by
        ext i j; simp [G, signDiagMat, Matrix.mul_diagonal]
      simp only [weichselbergerChannel_def, hG, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, signDiagMat_conjTranspose, Matrix.mul_assoc]
    simp_rw [hterm]
    have hpull :
        (∑ ε : Fin (n k) → Bool, (((2 : ℝ)⁻¹ ^ (n k) : ℝ) : ℂ) • ((FR k * G) *
          (signDiagMat (n k) ε * ((UT k)ᴴ * Q k * UT k) * signDiagMat (n k) ε) * (FR k * G)ᴴ)) =
        (FR k * G) * (∑ ε : Fin (n k) → Bool, (((2 : ℝ)⁻¹ ^ (n k) : ℝ) : ℂ) •
          (signDiagMat (n k) ε * ((UT k)ᴴ * Q k * UT k) * signDiagMat (n k) ε)) *
          (FR k * G)ᴴ := by
      symm
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rw [hpull, sum_signDiagMat_conj ((hQ k).conjTranspose_mul_mul_same (UT k)).isHermitian]
    have hUT1 : (UT k)ᴴ * UT k = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem (hUT k)
    simp only [weichselbergerChannel_def, tlvOptimalCov_def, tlvDiagPower_def,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    set D := Matrix.diagonal (fun j ↦ ((((UT k)ᴴ * Q k * UT k) j j).re : ℂ))
    calc (FR k * G) * D * (Gᴴ * (FR k)ᴴ)
        = (FR k * G) * ((UT k)ᴴ * UT k) * D * ((UT k)ᴴ * UT k) * (Gᴴ * (FR k)ᴴ) := by
          rw [hUT1, Matrix.mul_one, Matrix.mul_one]
      _ = FR k * G * (UT k)ᴴ * ((UT k * D) * (UT k)ᴴ) * (UT k * (Gᴴ * (FR k)ᴴ)) := by
          simp only [Matrix.mul_assoc]
  · simp only [Function.update_of_ne hk]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_smul]

private lemma integrable_posLogDet_flippedReceivedMat {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (k₀ : Fin K) (ε : Fin (n k₀) → Bool) :
    Integrable (fun sample : WeichselbergerSample K N n ↦
      Matrix.posLogDet (flippedReceivedMat FR UT Ωtilde σsq Q k₀ sample ε))
      (weichselbergerMeasure K N n) := by
  simp only [flippedReceivedMat]
  exact (measurePreserving_flipSample k₀ ε).integrable_comp_of_integrable
    (integrable_posLogDet_weichselberger FR UT Ωtilde hσ hQ)

private lemma integral_posLogDet_flippedReceivedMat {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k₀ : Fin K) (ε : Fin (n k₀) → Bool) :
    ∫ sample : WeichselbergerSample K N n,
        Matrix.posLogDet (flippedReceivedMat FR UT Ωtilde σsq Q k₀ sample ε)
        ∂weichselbergerMeasure K N n =
      ergodicJointSumRate FR UT Ωtilde σsq Q := by
  simp only [flippedReceivedMat, ergodicJointSumRate_def]
  exact (measurePreserving_flipSample k₀ ε).hasLaw.integral_comp
    (measurable_posLogDet_weichselberger FR UT Ωtilde σsq Q).aestronglyMeasurable

private lemma ergodicJointSumRate_le_update_tlvOptimalCov {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (k₀ : Fin K) :
    ergodicJointSumRate FR UT Ωtilde σsq Q ≤
      ergodicJointSumRate FR UT Ωtilde σsq
        (Function.update Q k₀ (tlvOptimalCov (UT k₀) (Q k₀))) := by
  have hw_sum : ∑ _ε : Fin (n k₀) → Bool, (2 : ℝ)⁻¹ ^ (n k₀) = 1 :=
    sum_bool_inv_two_pow (n k₀)
  have havg_sample (sample : WeichselbergerSample K N n) :=
    sum_flippedReceivedMat_eq FR UT Ωtilde σsq Q hUT hQ k₀ sample
  have hint_eps := integrable_posLogDet_flippedReceivedMat FR UT Ωtilde hσ hQ k₀
  have hint_sum :=
    integrable_finsetSum Finset.univ fun ε _ ↦ (hint_eps ε).const_mul ((2 : ℝ)⁻¹ ^ (n k₀))
  have havg_rate :
      ergodicJointSumRate FR UT Ωtilde σsq Q =
        ∫ sample, (∑ ε : Fin (n k₀) → Bool, (2 : ℝ)⁻¹ ^ (n k₀) *
            Matrix.posLogDet (flippedReceivedMat FR UT Ωtilde σsq Q k₀ sample ε))
          ∂weichselbergerMeasure K N n := by
    rw [integral_finsetSum Finset.univ fun ε _ ↦ (hint_eps ε).const_mul _]
    simp_rw [integral_const_mul, integral_posLogDet_flippedReceivedMat, ← Finset.sum_mul,
      hw_sum, one_mul]
  have hint_rhs :
      Integrable (fun sample ↦ Matrix.posLogDet (∑ ε : Fin (n k₀) → Bool,
          (((2 : ℝ)⁻¹ ^ (n k₀) : ℝ) : ℂ) •
            flippedReceivedMat FR UT Ωtilde σsq Q k₀ sample ε))
        (weichselbergerMeasure K N n) := by
    simp_rw [havg_sample]
    exact integrable_posLogDet_weichselberger FR UT Ωtilde hσ
      (posSemidef_update hQ k₀ (tlvOptimalCov_posSemidef (UT k₀) (hQ k₀)))
  rw [havg_rate, ergodicJointSumRate_def]
  refine (integral_mono hint_sum hint_rhs fun sample ↦ Matrix.posLogDet_finset_avg_le
    Finset.univ (fun _ _ ↦ by positivity) hw_sum
    fun ε _ ↦ weichselberger_received_posSemidef FR UT Ωtilde hσ hQ _).trans_eq ?_
  simp_rw [havg_sample]

/-- **Tulino–Lozano–Verdú optimal transmit eigenvector theorem**: replacing each user's transmit
covariance `Q k` by `tlvOptimalCov (UT k) (Q k)` (aligned with the right singular eigenbasis
`UT k`) preserves trace and never decreases the joint-decoding ergodic sum-rate. -/
theorem ergodicJointSumRate_le_tlvOptimalCov {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    ergodicJointSumRate FR UT Ωtilde σsq Q ≤
      ergodicJointSumRate FR UT Ωtilde σsq (fun k ↦ tlvOptimalCov (UT k) (Q k)) := by
  let Qstep : ℕ → ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun m k ↦
    if k.val < m then tlvOptimalCov (UT k) (Q k) else Q k
  have hQstep_psd (m : ℕ) (k : Fin K) : (Qstep m k).PosSemidef := by
    dsimp only [Qstep]
    split_ifs
    · exact tlvOptimalCov_posSemidef (UT k) (hQ k)
    · exact hQ k
  have hmono : ∀ m : ℕ, m ≤ K →
      ergodicJointSumRate FR UT Ωtilde σsq (Qstep 0) ≤
        ergodicJointSumRate FR UT Ωtilde σsq (Qstep m) := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      let k₀ : Fin K := ⟨m, hm⟩
      have hupd : Qstep (m + 1) =
          Function.update (Qstep m) k₀ (tlvOptimalCov (UT k₀) (Qstep m k₀)) := by
        ext k i j
        by_cases hk : k = k₀
        · subst hk; simp [Qstep, k₀]
        · have hne : k.val ≠ m := fun hv ↦ hk (Fin.ext hv)
          simp [Qstep, hk, Nat.le_iff_lt_or_eq, hne]
      exact (ih (Nat.le_of_succ_le hm)).trans
        (hupd ▸ ergodicJointSumRate_le_update_tlvOptimalCov FR UT Ωtilde hσ hUT (hQstep_psd m) k₀)
  have h0 : Qstep 0 = Q := by ext k i j; simp [Qstep]
  have hK : Qstep K = fun k ↦ tlvOptimalCov (UT k) (Q k) := by ext k i j; simp [Qstep, k.isLt]
  simpa only [h0, hK] using hmono K le_rfl

/-! ### 4. Concrete `Fin 2` witness -/

/-- **Concrete `Fin 2` Weichselberger witness**: verifies `weichselbergerChannel`, `tlvDiagPower`,
`tlvOptimalCov`, `re_trace_tlvOptimalCov`, and `ergodicJointSumRate_le_tlvOptimalCov` on a two-user
`2 × 2` channel with a non-diagonal complex Hermitian transmit covariance. -/
theorem exists_weichselberger_witness :
    Nontrivial (Fin 2) ∧
      let FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
        if k = 0 then Matrix.of ![![1, 0], ![0, 2]] else 1
      let UT0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3 / 5, 4 / 5], ![4 / 5, -3 / 5]]
      let UT : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then UT0 else 1
      let Ω0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
      let Ωtilde : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then Ω0 else 1
      let H0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![-Complex.I, 1]]
      let Q0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      let Q : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then Q0 else 1
      (∀ k, UT k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        (∀ k, (Q k).PosSemidef) ∧
        weichselbergerChannel (FR 0) UT0 Ω0 H0 =
          Matrix.of ![![(3 + 8 * Complex.I) / 5, (4 - 6 * Complex.I) / 5],
            ![(32 - 18 * Complex.I) / 5, (-24 - 24 * Complex.I) / 5]] ∧
        tlvDiagPower UT0 Q0 = ![34 / 25, 41 / 25] ∧
        tlvOptimalCov UT0 Q0 = Matrix.of ![![962 / 625, -84 / 625], ![-84 / 625, 913 / 625]] ∧
        (tlvOptimalCov UT0 Q0).PosSemidef ∧
        (tlvOptimalCov UT0 Q0).trace.re = Q0.trace.re ∧
        Q0.trace.re = 3 ∧
        ergodicJointSumRate FR UT Ωtilde 1 Q ≤
          ergodicJointSumRate FR UT Ωtilde 1 (fun k ↦ tlvOptimalCov (UT k) (Q k)) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    if k = 0 then Matrix.of ![![1, 0], ![0, 2]] else 1
  set UT0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3 / 5, 4 / 5], ![4 / 5, -3 / 5]]
  set UT : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then UT0 else 1
  set Ω0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
  set Ωtilde : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then Ω0 else 1
  set H0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![-Complex.I, 1]]
  set Q0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  set Q : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then Q0 else 1
  have hUT0 : UT0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UT0, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, map_ofNat] <;> norm_num
  have hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦ by
    fin_cases k
    · exact hUT0
    · simp [UT]
  have hQ0 : Q0.PosSemidef := by
    set B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, 0]]
    have hQ0_eq : Q0 = B * Bᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q0, B, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
    exact hQ0_eq ▸ Matrix.posSemidef_self_mul_conjTranspose B
  have hQ : ∀ k, (Q k).PosSemidef := fun k ↦ by
    fin_cases k
    · exact hQ0
    · simpa [Q] using Matrix.PosSemidef.one
  have hchan :
      weichselbergerChannel (FR 0) UT0 Ω0 H0 =
        Matrix.of ![![(3 + 8 * Complex.I) / 5, (4 - 6 * Complex.I) / 5],
          ![(32 - 18 * Complex.I) / 5, (-24 - 24 * Complex.I) / 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FR, UT0, Ω0, H0, Fin.sum_univ_two, Complex.ext_iff, map_ofNat] <;> norm_num
  have hdiag : tlvDiagPower UT0 Q0 = ![34 / 25, 41 / 25] := by
    ext j; fin_cases j <;>
      simp [UT0, Q0, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hcov :
      tlvOptimalCov UT0 Q0 = Matrix.of ![![962 / 625, -84 / 625], ![-84 / 625, 913 / 625]] := by
    rw [tlvOptimalCov_def, hdiag]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UT0, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        Complex.ext_iff, map_ofNat] <;> norm_num
  exact ⟨hUT, hQ, hchan, hdiag, hcov, tlvOptimalCov_posSemidef UT0 hQ0,
    re_trace_tlvOptimalCov hUT0 hQ0, by simp [Q0, Matrix.trace, Fin.sum_univ_two]; norm_num,
    ergodicJointSumRate_le_tlvOptimalCov FR UT Ωtilde zero_lt_one hUT hQ⟩

end InformationTheory
