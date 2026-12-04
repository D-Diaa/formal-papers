module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.WittVector.Basic

import Mathlib.Tactic.Ring

/-!
# Logarithmic Serre–Tate Derivations, Gauss–Manin Flatness, and Kodaira–Spencer Compression

This module develops the differential and linear-algebraic foundations of Katz's logarithmic
Serre–Tate differential operators $\theta_a = (1 + T_a)\,\partial / \partial T_a$ on formal
moduli of ordinary abelian varieties, the split Gauss–Manin connection relative to the
Frobenius-invariant horizontal unit-root submodule, the Kodaira–Spencer isomorphism on the
universal symmetric deformation space `Sym2 (Fin g)`, Katz's weight-$k$
unit-root compression theorem, and the deformed-splitting Ramanujan–Serre connection shift
(N. M. Katz 1978, Ch. II–III, §2.1–2.4, E. Eischen 2014, §2–3, and E. de Shalit and
E. Goren 2016).

## Main declarations

- **Logarithmic Serre–Tate derivations and coordinate changes**:
  `ModularForm.mvPartialDeriv`, `ModularForm.serreTateDeriv`, `ModularForm.serreTateSingleDeriv`,
  `ModularForm.coeff_serreTateDeriv`, `ModularForm.serreTateDeriv_one_add_X_pow`,
  `ModularForm.oneAddXUnit`, `ModularForm.serreTateDeriv_oneAddXUnit_zpow`,
  `ModularForm.serreTateDeriv_comm`, `ModularForm.serreTateDeriv_lie_eq_zero`,
  `ModularForm.qExpansionShiftAlgHom`, `ModularForm.mvQDeriv`,
  `ModularForm.serreTateDeriv_qExpansionShiftAlgHom`,
  `ModularForm.qExpansionSingleShiftAlgHom`, `ModularForm.polyQDeriv`,
  `ModularForm.serreTateSingleDeriv_qExpansionSingleShiftAlgHom`,
  `ModularForm.expSubOne`, `ModularForm.derivative_subst_expSubOne_eq_serreTateSingleDeriv`,
  `ModularForm.iterate_derivative_subst_expSubOne`.
- **Split Gauss–Manin connection and Kodaira–Spencer isomorphism**:
  `ModularForm.serreTateMatrixDeriv`, `ModularForm.gaussManinTheta`,
  `ModularForm.gaussManinTheta_smul`, `ModularForm.gaussManinTheta_unitRootBasis`,
  `ModularForm.gaussManinTheta_curvature`, `ModularForm.gaussManinTheta_comm_iff`,
  `ModularForm.kodairaSpencerMap`, `ModularForm.kodairaSpencerForm`,
  `ModularForm.kodairaSpencerForm_symm_iff`, `ModularForm.symmMatrixSubmodule`,
  `ModularForm.universalSerreTateKS`, `ModularForm.kodairaSpencerUniversalEquiv`,
  `ModularForm.serreTateTangentSpan`, `ModularForm.kodairaSpencerTangentEquiv`,
  `ModularForm.kodairaSpencerTangentEquiv_apply`, `ModularForm.card_sym2_fin`.
- **Weight-$k$ unit-root compression and Ramanujan–Serre splitting shift**:
  `ModularForm.unitRootTensorDeg`, `ModularForm.hodgeUnitRootBidegree`,
  `ModularForm.hodgeBasisTensor`, `ModularForm.hodgeTensorIncl`,
  `ModularForm.gaussManinTensorTheta`, `ModularForm.unitRootCompress`,
  `ModularForm.unitRootCompress_gaussManinTensorTheta`,
  `ModularForm.unitRootCompress_gaussManin_eq_serreTateDeriv`,
  `ModularForm.unitRootCompress_iterate_gaussManin_eq_iterate_serreTateDeriv`,
  `ModularForm.deformedSplittingProj`, `ModularForm.deformedUnitRootCompressOne`,
  `ModularForm.deformedUnitRootCompress`, `ModularForm.deformedUnitRootCompress_eq_add_shift`,
  `ModularForm.deformedUnitRootCompress_const_eq_add_weight_shift`,
  `ModularForm.sum_deformedUnitRootCompress_eq_trace_shift`.
- **Witt-vector / integral instantiations and sharpness counterexamples**:
  `ModularForm.wittEllipticSerreTate_nondegenerate`,
  `ModularForm.wittAbelianSurfaceSerreTate_nondegenerate`,
  `ModularForm.intEllipticSerreTate_nondegenerate`,
  `ModularForm.intAbelianSurfaceSerreTate_nondegenerate`,
  `ModularForm.nonIntegrableKS`, `ModularForm.gaussManinTheta_comm_ne_of_nonintegrable`,
  `ModularForm.pderiv_one_add_X_ne_self`, `ModularForm.pderiv_one_add_X_sq_ne_two_smul`,
  `ModularForm.deformedUnitRootCompress_one_universalSerreTateKS_eq`,
  `ModularForm.deformedUnitRootCompress_ne_serreTateDeriv`.
-/

namespace ModularForm

@[expose] public section

open Matrix

/-! ### 1. Coordinate and Logarithmic Serre–Tate Derivations -/

section SerreTateDerivations

variable {σ R : Type*} [CommRing R]

/-- Coordinate partial $R$-derivation $\partial / \partial T_a$ on `MvPowerSeries σ R`. -/
noncomputable def mvPartialDeriv (a : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) := MvPowerSeries.pderiv a

/-- Pointwise unfolding of `ModularForm.mvPartialDeriv`. -/
@[scoped simp]
theorem mvPartialDeriv_apply (a : σ) (f : MvPowerSeries σ R) :
    mvPartialDeriv a f = MvPowerSeries.pderiv a f := rfl

/-- Multi-index coefficient formula for `ModularForm.mvPartialDeriv`. -/
theorem coeff_mvPartialDeriv (a : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (mvPartialDeriv a f) =
      ((n a + 1 : ℕ) : R) * MvPowerSeries.coeff (n + Finsupp.single a 1) f := by
  rw [mvPartialDeriv_apply, MvPowerSeries.coeff_pderiv, Nat.cast_add, Nat.cast_one, mul_comm]

/-- Pairwise commutativity of coordinate partial derivations on `MvPowerSeries σ R`. -/
theorem mvPartialDeriv_comm (a b : σ) (f : MvPowerSeries σ R) :
    mvPartialDeriv a (mvPartialDeriv b f) = mvPartialDeriv b (mvPartialDeriv a f) := by
  classical
  obtain rfl | hab := eq_or_ne a b
  · rfl
  · ext n
    rw [coeff_mvPartialDeriv, coeff_mvPartialDeriv, coeff_mvPartialDeriv, coeff_mvPartialDeriv]
    have hba : (Finsupp.single a 1 : σ →₀ ℕ) b = 0 := by
      rw [Finsupp.single_apply, ite_eq_right hab]
    have hab' : (Finsupp.single b 1 : σ →₀ ℕ) a = 0 := by
      rw [Finsupp.single_apply, ite_eq_right hab.symm]
    rw [Finsupp.add_apply, Finsupp.add_apply, hba, hab', add_zero, add_zero, add_right_comm]
    ring

/-- Katz's logarithmic Serre–Tate derivation $\theta_a = (1 + T_a)\,\partial / \partial T_a$. -/
noncomputable def serreTateDeriv (a : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  (1 + MvPowerSeries.X a : MvPowerSeries σ R) • MvPowerSeries.pderiv a

/-- Pointwise unfolding of `ModularForm.serreTateDeriv`. -/
@[scoped simp]
theorem serreTateDeriv_apply (a : σ) (f : MvPowerSeries σ R) :
    serreTateDeriv a f = (1 + MvPowerSeries.X a) * MvPowerSeries.pderiv a f := by
  rw [serreTateDeriv, smul_apply, smul_eq_mul]

/-- Univariate logarithmic Serre–Tate derivation $\theta = (1 + T)\,d / dT$ on `PowerSeries R`. -/
noncomputable def serreTateSingleDeriv : Derivation R (PowerSeries R) (PowerSeries R) :=
  (1 + PowerSeries.X : PowerSeries R) • PowerSeries.derivative

/-- Pointwise unfolding of `ModularForm.serreTateSingleDeriv`. -/
@[scoped simp]
theorem serreTateSingleDeriv_apply (f : PowerSeries R) :
    serreTateSingleDeriv f = (1 + PowerSeries.X) * PowerSeries.derivative f := by
  rw [serreTateSingleDeriv, smul_apply, smul_eq_mul]

/-- Action of `ModularForm.serreTateDeriv` on constant power series `MvPowerSeries.C r`. -/
theorem serreTateDeriv_C (a : σ) (r : R) : serreTateDeriv a (MvPowerSeries.C r) = 0 := by simp

/-- Action of `ModularForm.serreTateDeriv` on `1`. -/
theorem serreTateDeriv_one (a : σ) : serreTateDeriv a (1 : MvPowerSeries σ R) = 0 := by simp

/-- Action of `ModularForm.serreTateDeriv` on the matching coordinate `MvPowerSeries.X a`. -/
theorem serreTateDeriv_X_self (a : σ) :
    serreTateDeriv a (MvPowerSeries.X a : MvPowerSeries σ R) = 1 + MvPowerSeries.X a := by simp

/-- Action of `ModularForm.serreTateDeriv` on a distinct coordinate `MvPowerSeries.X b`. -/
theorem serreTateDeriv_X_of_ne {a b : σ} (h : b ≠ a) :
    serreTateDeriv a (MvPowerSeries.X b : MvPowerSeries σ R) = 0 := by
  simp [MvPowerSeries.pderiv_X_of_ne h]

/-- Kronecker-delta action of `ModularForm.serreTateDeriv` on `MvPowerSeries.X b`. -/
theorem serreTateDeriv_X [DecidableEq σ] (a b : σ) :
    serreTateDeriv a (MvPowerSeries.X b : MvPowerSeries σ R) =
      if b = a then 1 + MvPowerSeries.X a else 0 := by
  obtain rfl | h := eq_or_ne b a
  · rw [ite_eq_left rfl, serreTateDeriv_X_self]
  · rw [ite_eq_right h, serreTateDeriv_X_of_ne h]

/-- Action of `ModularForm.serreTateDeriv` on the shifted torus coordinate `1 + X a`. -/
theorem serreTateDeriv_one_add_X_self (a : σ) :
    serreTateDeriv a (1 + MvPowerSeries.X a : MvPowerSeries σ R) = 1 + MvPowerSeries.X a := by
  rw [map_add, serreTateDeriv_one, zero_add, serreTateDeriv_X_self]

/-- Action of `ModularForm.serreTateSingleDeriv` on constants `PowerSeries.C r`. -/
theorem serreTateSingleDeriv_C (r : R) : serreTateSingleDeriv (PowerSeries.C r) = 0 := by simp

/-- Action of `ModularForm.serreTateSingleDeriv` on `PowerSeries.X`. -/
theorem serreTateSingleDeriv_X :
    serreTateSingleDeriv (PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by simp

/-- Explicit multi-index coefficient formula for `ModularForm.serreTateDeriv`. -/
theorem coeff_serreTateDeriv (a : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (serreTateDeriv a f) =
      (n a : R) * MvPowerSeries.coeff n f +
        ((n a + 1 : ℕ) : R) * MvPowerSeries.coeff (n + Finsupp.single a 1) f := by
  classical
  rw [serreTateDeriv_apply, add_mul, one_mul, map_add, add_comm]
  congr 1
  · rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases hna : n a = 0
    · have hle : ¬ Finsupp.single a 1 ≤ n := fun h ↦ by
        have ha : (1 : ℕ) ≤ n a := by simpa using h a
        omega
      rw [ite_eq_right hle, hna, Nat.cast_zero, zero_mul]
    · have hle : Finsupp.single a 1 ≤ n := fun b ↦ by
        obtain rfl | hb := eq_or_ne b a
        · simpa using Nat.one_le_iff_ne_zero.mpr hna
        · simp [hb.symm]
      rw [ite_eq_left hle, one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle]
      have hsub : (((n - Finsupp.single a 1 : σ →₀ ℕ) a : ℕ) : R) + 1 = (n a : R) := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hna), Nat.cast_one, sub_add_cancel]
      rw [hsub, mul_comm]
  · rw [MvPowerSeries.coeff_pderiv, Nat.cast_add, Nat.cast_one, mul_comm]

/-- Univariate coefficient formula for `ModularForm.serreTateSingleDeriv`. -/
theorem coeff_serreTateSingleDeriv (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (serreTateSingleDeriv f) =
      (n : R) * PowerSeries.coeff n f + ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f := by
  rw [serreTateSingleDeriv_apply, add_mul, one_mul, map_add, add_comm]
  congr 1
  · cases n with
    | zero => rw [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  · rw [PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

/-- Eigenfunction law of `ModularForm.serreTateDeriv` on positive characters $(1 + T_a)^m$. -/
theorem serreTateDeriv_one_add_X_pow (a : σ) (m : ℕ) :
    serreTateDeriv a ((1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ m) =
      (m : R) • (1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ m := by
  induction m with
  | zero => rw [pow_zero, serreTateDeriv_one, Nat.cast_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, (serreTateDeriv a).leibniz, ih, serreTateDeriv_one_add_X_self,
      smul_eq_mul, smul_eq_mul, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- The formal torus coordinate $1 + T_a$ packaged as a unit of `MvPowerSeries σ R`. -/
noncomputable def oneAddXUnit (a : σ) : (MvPowerSeries σ R)ˣ where
  val := 1 + MvPowerSeries.X a
  inv := MvPowerSeries.invOfUnit (1 + MvPowerSeries.X a) 1
  val_inv := MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.X a) 1 (by simp)
  inv_val := MvPowerSeries.invOfUnit_mul (1 + MvPowerSeries.X a) 1 (by simp)

/-- Coercion of `ModularForm.oneAddXUnit` to `MvPowerSeries σ R`. -/
@[scoped simp]
theorem coe_oneAddXUnit (a : σ) :
    ((oneAddXUnit a : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) = 1 + MvPowerSeries.X a := rfl

/-- Action of `ModularForm.serreTateDeriv` on the inverse unit $(1 + T_a)^{-1}$. -/
theorem serreTateDeriv_oneAddXUnit_inv (a : σ) :
    serreTateDeriv a (((oneAddXUnit a)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) =
      -(((oneAddXUnit a)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) := by
  have hmul : (((oneAddXUnit a)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) *
      (1 + MvPowerSeries.X a) = 1 := (oneAddXUnit a).inv_val
  have hinv := (serreTateDeriv a).leibniz_of_mul_eq_one hmul
  rw [serreTateDeriv_one_add_X_self, smul_eq_mul] at hinv
  rw [hinv, neg_mul, sq, mul_assoc, hmul, mul_one]

/-- Eigenfunction law of `ModularForm.serreTateDeriv` on integer powers $(1 + T_a)^z$. -/
theorem serreTateDeriv_oneAddXUnit_zpow (a : σ) (z : ℤ) :
    serreTateDeriv a (((oneAddXUnit a ^ z : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) =
      (z : R) • (((oneAddXUnit a ^ z : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) := by
  cases z with
  | ofNat m =>
    change serreTateDeriv a (((oneAddXUnit a ^ m : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) =
      ((m : ℤ) : R) • (((oneAddXUnit a ^ m : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R))
    rw [Units.val_pow_eq_pow_val, coe_oneAddXUnit, Int.cast_natCast, serreTateDeriv_one_add_X_pow]
  | negSucc m =>
    let uinv : MvPowerSeries σ R := ((oneAddXUnit a)⁻¹ : (MvPowerSeries σ R)ˣ)
    have hneg : ∀ n : ℕ, serreTateDeriv a (uinv ^ n) = (-(n : R)) • (uinv ^ n) := fun n ↦ by
      induction n with
      | zero => rw [pow_zero, serreTateDeriv_one, Nat.cast_zero, neg_zero, zero_smul]
      | succ n ih =>
        rw [pow_succ, (serreTateDeriv a).leibniz, ih, serreTateDeriv_oneAddXUnit_inv,
          smul_eq_mul, smul_eq_mul, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul]
        simp only [Nat.cast_add, Nat.cast_one, map_neg, map_add, map_one]
        ring
    change serreTateDeriv a
        ((((oneAddXUnit a)⁻¹ ^ (m + 1) : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) =
      (Int.negSucc m : R) •
        ((((oneAddXUnit a)⁻¹ ^ (m + 1) : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R))
    rw [Units.val_pow_eq_pow_val, hneg (m + 1), Int.cast_negSucc, Nat.cast_add, Nat.cast_one]

/-- Pairwise commutativity of logarithmic Serre–Tate derivations $\theta_a$ and $\theta_b$. -/
theorem serreTateDeriv_comm (a b : σ) (f : MvPowerSeries σ R) :
    serreTateDeriv a (serreTateDeriv b f) = serreTateDeriv b (serreTateDeriv a f) := by
  obtain rfl | hab := eq_or_ne a b
  · rfl
  · have hpa : MvPowerSeries.pderiv a (1 + MvPowerSeries.X b : MvPowerSeries σ R) = 0 := by
      rw [map_add, MvPowerSeries.pderiv_one, MvPowerSeries.pderiv_X_of_ne hab.symm, add_zero]
    have hpb : MvPowerSeries.pderiv b (1 + MvPowerSeries.X a : MvPowerSeries σ R) = 0 := by
      rw [map_add, MvPowerSeries.pderiv_one, MvPowerSeries.pderiv_X_of_ne hab, add_zero]
    have hcomm : MvPowerSeries.pderiv a (MvPowerSeries.pderiv b f) =
        MvPowerSeries.pderiv b (MvPowerSeries.pderiv a f) := mvPartialDeriv_comm a b f
    rw [serreTateDeriv_apply, serreTateDeriv_apply, serreTateDeriv_apply, serreTateDeriv_apply,
      (MvPowerSeries.pderiv a).leibniz, (MvPowerSeries.pderiv b).leibniz, hpa, hpb,
      smul_zero, add_zero, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, hcomm]
    ring

/-- Vanishing of the Lie commutator bracket `⁅serreTateDeriv a, serreTateDeriv b⁆ = 0`. -/
theorem serreTateDeriv_lie_eq_zero (a b : σ) :
    ⁅serreTateDeriv (R := R) a, serreTateDeriv (R := R) b⁆ = 0 := by
  ext f
  rw [Derivation.commutator_apply, serreTateDeriv_comm, sub_self]
  rfl

/-! ### 2. Coordinate-Change Intertwining ($q_a = 1 + T_a$ and $T = e^t - 1$) -/

/-- Multivariate $q$-expansion shift homomorphism $q_b \mapsto 1 + T_b$. -/
noncomputable def qExpansionShiftAlgHom : MvPolynomial σ R →ₐ[R] MvPowerSeries σ R :=
  MvPolynomial.aeval (fun b ↦ (1 + MvPowerSeries.X b : MvPowerSeries σ R))

/-- Evaluation of `ModularForm.qExpansionShiftAlgHom` on coordinate generators `X b`. -/
@[scoped simp]
theorem qExpansionShiftAlgHom_X (b : σ) :
    qExpansionShiftAlgHom (MvPolynomial.X b : MvPolynomial σ R) = 1 + MvPowerSeries.X b := by
  simp [qExpansionShiftAlgHom]

/-- Algebraic logarithmic derivation $q_a\,\partial / \partial q_a$ on `MvPolynomial σ R`. -/
noncomputable def mvQDeriv (a : σ) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (MvPolynomial.X a : MvPolynomial σ R) • MvPolynomial.pderiv a

/-- Pointwise unfolding of `ModularForm.mvQDeriv`. -/
@[scoped simp]
theorem mvQDeriv_apply (a : σ) (P : MvPolynomial σ R) :
    mvQDeriv a P = MvPolynomial.X a * MvPolynomial.pderiv a P := by
  rw [mvQDeriv, smul_apply, smul_eq_mul]

/-- Intertwining of $q_a\,\partial / \partial q_a$ and $\theta_a$ via $q_b \mapsto 1 + T_b$. -/
theorem serreTateDeriv_qExpansionShiftAlgHom (a : σ) (P : MvPolynomial σ R) :
    serreTateDeriv a (qExpansionShiftAlgHom P) = qExpansionShiftAlgHom (mvQDeriv a P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp [qExpansionShiftAlgHom]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P b ih =>
    have hleib : mvQDeriv a (P * MvPolynomial.X b) =
        MvPolynomial.X a * MvPolynomial.pderiv a P * MvPolynomial.X b +
          MvPolynomial.X a * P * MvPolynomial.pderiv a (MvPolynomial.X b) := by
      rw [mvQDeriv_apply, MvPolynomial.pderiv_mul]
      ring
    rw [map_mul, qExpansionShiftAlgHom_X, (serreTateDeriv a).leibniz, ih, hleib, mvQDeriv_apply]
    simp only [map_add, map_mul, qExpansionShiftAlgHom_X, smul_eq_mul]
    obtain rfl | hba := eq_or_ne b a
    · rw [serreTateDeriv_one, serreTateDeriv_X_self, MvPolynomial.pderiv_X_self, map_one]
      ring
    · rw [serreTateDeriv_one, serreTateDeriv_X_of_ne hba, MvPolynomial.pderiv_X_of_ne hba,
        map_zero]
      ring

/-- Univariate $q$-expansion shift homomorphism $q \mapsto 1 + T$. -/
noncomputable def qExpansionSingleShiftAlgHom : Polynomial R →ₐ[R] PowerSeries R :=
  Polynomial.aeval (1 + PowerSeries.X : PowerSeries R)

/-- Evaluation of `ModularForm.qExpansionSingleShiftAlgHom` on `Polynomial.X`. -/
@[scoped simp]
theorem qExpansionSingleShiftAlgHom_X :
    qExpansionSingleShiftAlgHom (Polynomial.X : Polynomial R) = 1 + PowerSeries.X := by
  simp [qExpansionSingleShiftAlgHom]

/-- Univariate algebraic logarithmic derivation $q\,d / dq$ on `Polynomial R`. -/
noncomputable def polyQDeriv : Derivation R (Polynomial R) (Polynomial R) :=
  (Polynomial.X : Polynomial R) • Polynomial.derivative'

/-- Pointwise unfolding of `ModularForm.polyQDeriv`. -/
@[scoped simp]
theorem polyQDeriv_apply (P : Polynomial R) :
    polyQDeriv P = Polynomial.X * Polynomial.derivative P := by
  rw [polyQDeriv, smul_apply, smul_eq_mul]
  rfl

/-- Univariate intertwining $(1 + T)\,d/dT \leftrightarrow q\,d/dq$ under $q \mapsto 1 + T$. -/
theorem serreTateSingleDeriv_qExpansionSingleShiftAlgHom (P : Polynomial R) :
    serreTateSingleDeriv (qExpansionSingleShiftAlgHom P) =
      qExpansionSingleShiftAlgHom (polyQDeriv P) := by
  rw [qExpansionSingleShiftAlgHom, Derivation.map_aeval, polyQDeriv_apply, map_mul,
    Polynomial.aeval_X, smul_eq_mul]
  have h1 : serreTateSingleDeriv (1 + PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by
    rw [map_add, serreTateSingleDeriv_apply, PowerSeries.derivative_one, mul_zero, zero_add,
      serreTateSingleDeriv_X]
  rw [h1, mul_comm]

end SerreTateDerivations

section ExponentialParameter

variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable (R) in
/-- Formal exponential parameter $e^t - 1 = \sum_{n \ge 1} t^n / n!$ over a $\mathbb{Q}$-algebra. -/
noncomputable def expSubOne : PowerSeries R := PowerSeries.exp R - 1

/-- Vanishing constant term of `ModularForm.expSubOne`. -/
@[scoped simp]
theorem constantCoeff_expSubOne : PowerSeries.constantCoeff (expSubOne R) = 0 := by
  simp [expSubOne]

/-- Positive-degree Taylor coefficients $\mathrm{coeff}_{n+1}(e^t - 1) = 1 / (n + 1)!$. -/
theorem coeff_expSubOne_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) (expSubOne R) = algebraMap ℚ R (1 / (n + 1).factorial) := by
  rw [expSubOne, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), sub_zero]

/-- Formal substitutability of `ModularForm.expSubOne`. -/
theorem hasSubst_expSubOne : PowerSeries.HasSubst (expSubOne R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_expSubOne

/-- Differential equation $\frac{d}{dt}(e^t - 1) = 1 + (e^t - 1)$ for `ModularForm.expSubOne`. -/
theorem derivative_expSubOne : PowerSeries.derivative (expSubOne R) = 1 + expSubOne R := by
  rw [expSubOne, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero,
    add_sub_cancel]

/-- Exponential Serre–Tate canonical parameter identity intertwining $\theta$ with $d/dt$. -/
theorem derivative_subst_expSubOne_eq_serreTateSingleDeriv (f : PowerSeries R) :
    PowerSeries.derivative (f.subst (expSubOne R)) =
      (serreTateSingleDeriv f).subst (expSubOne R) := by
  have hs : PowerSeries.HasSubst (expSubOne R) := hasSubst_expSubOne
  rw [PowerSeries.derivative_subst hs, derivative_expSubOne, serreTateSingleDeriv_apply,
    ← PowerSeries.coe_substAlgHom (R := R) hs, map_mul, map_add, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, mul_comm]

/-- Iterated exponential intertwining $\frac{d^k}{dt^k}(f(e^t - 1)) = (\theta^k f)(e^t - 1)$. -/
theorem iterate_derivative_subst_expSubOne (k : ℕ) (f : PowerSeries R) :
    (PowerSeries.derivative^[k]) (f.subst (expSubOne R)) =
      ((serreTateSingleDeriv^[k]) f).subst (expSubOne R) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      derivative_subst_expSubOne_eq_serreTateSingleDeriv, ih]

end ExponentialParameter

/-! ### 3. Split Gauss–Manin Connection and Maurer–Cartan Flatness -/

section GaussManinConnection

variable {σ R : Type*} [CommRing R] {g : ℕ}

/-- Entrywise action of `ModularForm.serreTateDeriv` on matrices over `MvPowerSeries σ R`. -/
noncomputable def serreTateMatrixDeriv {m n : Type*} (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) : Matrix m n (MvPowerSeries σ R) :=
  M.map (serreTateDeriv a)

/-- Entrywise unfolding of `ModularForm.serreTateMatrixDeriv`. -/
@[scoped simp]
theorem serreTateMatrixDeriv_apply {m n : Type*} (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) (i : m) (j : n) :
    serreTateMatrixDeriv a M i j = serreTateDeriv a (M i j) := rfl

/-- Symmetry preservation of `ModularForm.serreTateMatrixDeriv`. -/
theorem serreTateMatrixDeriv_isSymm {n : Type*} (a : σ)
    {M : Matrix n n (MvPowerSeries σ R)} (hM : M.IsSymm) :
    (serreTateMatrixDeriv a M).IsSymm := hM.map (serreTateDeriv a)

/-- Split Gauss–Manin connection $\nabla_{\theta_a}$ on $H^1_{\mathrm{dR}} = H^{1,0} \oplus U$. -/
noncomputable def gaussManinTheta (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) :
    (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R) :=
  (fun i ↦ serreTateDeriv a (x.1 i),
   fun j ↦ serreTateDeriv a (x.2 j) + ∑ i : Fin g, x.1 i * K a i j)

/-- Hodge ($H^{1,0}$) coordinate of `ModularForm.gaussManinTheta`. -/
@[scoped simp]
theorem gaussManinTheta_fst (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) (i : Fin g) :
    (gaussManinTheta K a x).1 i = serreTateDeriv a (x.1 i) := rfl

/-- Unit-root ($U$) coordinate of `ModularForm.gaussManinTheta`. -/
@[scoped simp]
theorem gaussManinTheta_snd (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) (j : Fin g) :
    (gaussManinTheta K a x).2 j = serreTateDeriv a (x.2 j) + ∑ i : Fin g, x.1 i * K a i j := rfl

/-- `ModularForm.gaussManinTheta` maps `0` to `0`. -/
theorem gaussManinTheta_zero (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) :
    gaussManinTheta K a 0 = 0 := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Additivity of `ModularForm.gaussManinTheta`. -/
theorem gaussManinTheta_add (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (x y : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) :
    gaussManinTheta K a (x + y) = gaussManinTheta K a x + gaussManinTheta K a y := by
  refine Prod.ext (funext fun i ↦ by simp [map_add]) (funext fun j ↦ ?_)
  simp only [gaussManinTheta_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
    add_mul, Finset.sum_add_distrib]
  ring

/-- Leibniz connection rule for `ModularForm.gaussManinTheta`. -/
theorem gaussManinTheta_smul (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) :
    gaussManinTheta K a (f • x) = serreTateDeriv a f • x + f • gaussManinTheta K a x := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [gaussManinTheta_fst, Prod.smul_fst, Prod.fst_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, (serreTateDeriv a).leibniz]
    ring
  · simp only [gaussManinTheta_snd, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, (serreTateDeriv a).leibniz]
    have hsum : ∑ l : Fin g, f * x.1 l * K a l j = f * ∑ l : Fin g, x.1 l * K a l j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    ring

/-- Stability of the Frobenius-invariant unit-root submodule $U = \{0\} \times S^g$. -/
theorem gaussManinTheta_unitRoot (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (w : Fin g → MvPowerSeries σ R) :
    gaussManinTheta K a (0, w) = (0, fun j ↦ serreTateDeriv a (w j)) :=
  Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Horizontality of the constant unit-root basis vectors $u_j = (0, e_j)$. -/
theorem gaussManinTheta_unitRootBasis
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) (j : Fin g) :
    gaussManinTheta K a (0, Pi.single j 1) = 0 := by
  rw [gaussManinTheta_unitRoot]
  refine Prod.ext rfl (funext fun l ↦ ?_)
  obtain rfl | hlj := eq_or_ne l j
  · simp
  · simp [Pi.single_eq_of_ne hlj]

/-- Action of `ModularForm.gaussManinTheta` on canonical Hodge basis vectors $(e_i, 0)$. -/
theorem gaussManinTheta_hodgeBasis
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) (i : Fin g) :
    gaussManinTheta K a (Pi.single i 1, 0) = (0, fun j ↦ K a i j) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun j ↦ ?_)
  · obtain rfl | hli := eq_or_ne l i
    · simp
    · simp [Pi.single_eq_of_ne hli]
  · simp only [gaussManinTheta_snd, Pi.zero_apply, map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · exact fun b _ hbi ↦ by simp [Pi.single_eq_of_ne hbi]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Explicit curvature commutator formula for `ModularForm.gaussManinTheta`. -/
theorem gaussManinTheta_curvature (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a b : σ)
    (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) :
    gaussManinTheta K a (gaussManinTheta K b x) - gaussManinTheta K b (gaussManinTheta K a x) =
      (0, fun j ↦
        ∑ i : Fin g, x.1 i * (serreTateDeriv a (K b i j) - serreTateDeriv b (K a i j))) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun l ↦ ?_)
  · simp only [Prod.fst_sub, Pi.sub_apply, gaussManinTheta_fst, Pi.zero_apply]
    rw [serreTateDeriv_comm, sub_self]
  · simp only [Prod.snd_sub, Pi.sub_apply, gaussManinTheta_snd, gaussManinTheta_fst,
      map_add, map_sum]
    have ha : ∑ i : Fin g, (serreTateDeriv a) (x.1 i * K b i l) =
        ∑ i : Fin g, (x.1 i * serreTateDeriv a (K b i l) + serreTateDeriv a (x.1 i) * K b i l) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(serreTateDeriv a).leibniz, smul_eq_mul, smul_eq_mul]
        ring
    have hb : ∑ i : Fin g, (serreTateDeriv b) (x.1 i * K a i l) =
        ∑ i : Fin g, (x.1 i * serreTateDeriv b (K a i l) + serreTateDeriv b (x.1 i) * K a i l) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(serreTateDeriv b).leibniz, smul_eq_mul, smul_eq_mul]
        ring
    have hdiff : ∑ i : Fin g, x.1 i * (serreTateDeriv a (K b i l) - serreTateDeriv b (K a i l)) =
        (∑ i : Fin g, x.1 i * serreTateDeriv a (K b i l)) -
          ∑ i : Fin g, x.1 i * serreTateDeriv b (K a i l) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [ha, hb, hdiff, Finset.sum_add_distrib, Finset.sum_add_distrib,
      serreTateDeriv_comm a b (x.2 l)]
    ring

/-- Flatness equivalence: $\nabla_{\theta_a}$ and $\nabla_{\theta_b}$ commute iff
$\theta_a(K_b) = \theta_b(K_a)$. -/
theorem gaussManinTheta_comm_iff
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a b : σ) :
    (∀ x, gaussManinTheta K a (gaussManinTheta K b x) =
      gaussManinTheta K b (gaussManinTheta K a x)) ↔
      serreTateMatrixDeriv a (K b) = serreTateMatrixDeriv b (K a) := by
  constructor
  · intro hcomm
    refine Matrix.ext fun i j ↦ ?_
    have hx := congrArg (fun p ↦ p.2 j) (sub_eq_zero.mpr (hcomm (Pi.single i 1, 0)))
    rw [gaussManinTheta_curvature] at hx
    simp only [Prod.snd_zero, Pi.zero_apply] at hx
    rw [Finset.sum_eq_single i] at hx
    · simp only [Pi.single_eq_same, one_mul] at hx
      exact sub_eq_zero.mp hx
    · exact fun l _ hli ↦ by simp [Pi.single_eq_of_ne hli]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  · intro hint x
    apply sub_eq_zero.mp
    rw [gaussManinTheta_curvature]
    refine Prod.ext rfl (funext fun l ↦ ?_)
    change (∑ i : Fin g, x.1 i * (serreTateDeriv a (K b i l) - serreTateDeriv b (K a i l))) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij := congrArg (fun M ↦ M i l) hint
    simp only [serreTateMatrixDeriv_apply] at hij
    rw [hij, sub_self, mul_zero]

end GaussManinConnection

/-! ### 4. Kodaira–Spencer Map, Bilinear Pairing, and Universal $\mathrm{Sym}^2$ Isomorphism -/

section KodairaSpencer

variable {σ R : Type*} [CommRing R] {g : ℕ}

/-- Kodaira–Spencer $S$-linear map $H^{1,0} \to H^1_{\mathrm{dR}} / H^{1,0} \simeq U$. -/
noncomputable def kodairaSpencerMap
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) :
    (Fin g → MvPowerSeries σ R) →ₗ[MvPowerSeries σ R] (Fin g → MvPowerSeries σ R) where
  toFun v j := ∑ i : Fin g, v i * K a i j
  map_add' v₁ v₂ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise evaluation of `ModularForm.kodairaSpencerMap`. -/
@[scoped simp]
theorem kodairaSpencerMap_apply (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (v : Fin g → MvPowerSeries σ R) (j : Fin g) :
    kodairaSpencerMap K a v j = ∑ i : Fin g, v i * K a i j := rfl

/-- Factorization of `ModularForm.kodairaSpencerMap` via `ModularForm.gaussManinTheta`. -/
theorem kodairaSpencerMap_eq_snd_gaussManinTheta
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (v : Fin g → MvPowerSeries σ R) :
    kodairaSpencerMap K a v = (gaussManinTheta K a (v, 0)).2 := funext fun _ ↦ by simp

/-- $S$-bilinear Kodaira–Spencer form $(v, w) \mapsto \sum_{i, j} v_i\,K_a(i, j)\,w_j$. -/
noncomputable def kodairaSpencerForm
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) :
    LinearMap.BilinForm (MvPowerSeries σ R) (Fin g → MvPowerSeries σ R) where
  toFun v :=
    { toFun := fun w ↦ ∑ j : Fin g, kodairaSpencerMap K a v j * w j
      map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' v₁ v₂ := LinearMap.ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := LinearMap.ext fun w ↦ by
    change (∑ j : Fin g, kodairaSpencerMap K a (c • v) j * w j) =
      c * ∑ j : Fin g, kodairaSpencerMap K a v j * w j
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit double-sum expansion of `ModularForm.kodairaSpencerForm`. -/
@[scoped simp]
theorem kodairaSpencerForm_apply (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (v w : Fin g → MvPowerSeries σ R) :
    kodairaSpencerForm K a v w = ∑ j : Fin g, (∑ i : Fin g, v i * K a i j) * w j := rfl

/-- Symmetry of `ModularForm.kodairaSpencerForm` holds if and only if `(K a).IsSymm`. -/
theorem kodairaSpencerForm_symm_iff
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) :
    (∀ v w, kodairaSpencerForm K a v w = kodairaSpencerForm K a w v) ↔ (K a).IsSymm := by
  have heval : ∀ u v : Fin g,
      kodairaSpencerForm K a (Pi.single u 1) (Pi.single v 1) = K a u v := fun u v ↦ by
    rw [kodairaSpencerForm_apply, Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp
      · exact fun l _ hlu ↦ by simp [Pi.single_eq_of_ne hlu]
      · exact fun hu ↦ (hu (Finset.mem_univ u)).elim
    · exact fun l _ hlv ↦ by simp [Pi.single_eq_of_ne hlv]
    · exact fun hv ↦ (hv (Finset.mem_univ v)).elim
  constructor
  · intro hsym
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    rw [← heval j i, ← heval i j]
    exact hsym (Pi.single j 1) (Pi.single i 1)
  · intro hK v w
    simp only [kodairaSpencerForm_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hK.apply j i]
    ring

/-- $S$-linear tangent-derivation map sending $\xi : \sigma \to S$ to $\sum_a \xi_a\,\theta_a$. -/
noncomputable def serreTateTangentSpan [Fintype σ] :
    (σ → MvPowerSeries σ R) →ₗ[MvPowerSeries σ R]
      Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toFun ξ := ∑ a : σ, ξ a • serreTateDeriv a
  map_add' ξ₁ ξ₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by simp [Finset.smul_sum, smul_smul]

/-- Evaluation of `ModularForm.serreTateTangentSpan` on coordinate generators `X b`. -/
@[scoped simp]
theorem serreTateTangentSpan_apply_X [Fintype σ] (ξ : σ → MvPowerSeries σ R) (b : σ) :
    serreTateTangentSpan ξ (MvPowerSeries.X b) = ξ b * (1 + MvPowerSeries.X b) := by
  classical
  change (∑ a : σ, ξ a • serreTateDeriv a) (MvPowerSeries.X b) = ξ b * (1 + MvPowerSeries.X b)
  have hsum : (∑ a : σ, ξ a • serreTateDeriv a) (MvPowerSeries.X b) =
      ∑ a : σ, ξ a * serreTateDeriv a (MvPowerSeries.X b) := by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, Finset.sum_eq_single b]
  · rw [serreTateDeriv_X_self]
  · exact fun a _ hab ↦ by rw [serreTateDeriv_X_of_ne hab.symm, mul_zero]
  · exact fun hb ↦ (hb (Finset.mem_univ b)).elim

/-- Injectivity of `ModularForm.serreTateTangentSpan` over any commutative ring $R$. -/
theorem serreTateTangentSpan_injective [Fintype σ] :
    Function.Injective (serreTateTangentSpan (R := R) (σ := σ)) := by
  intro ξ₁ ξ₂ heq
  funext b
  have hb := congrArg (fun D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) ↦
    D (MvPowerSeries.X b)) heq
  rw [serreTateTangentSpan_apply_X, serreTateTangentSpan_apply_X] at hb
  let uinv : MvPowerSeries σ R := ((oneAddXUnit b)⁻¹ : (MvPowerSeries σ R)ˣ)
  have hmul : ξ₁ b * (1 + MvPowerSeries.X b) * uinv = ξ₂ b * (1 + MvPowerSeries.X b) * uinv :=
    congrArg (· * uinv) hb
  have hval : (1 + MvPowerSeries.X b) * uinv = 1 := (oneAddXUnit b).val_inv
  rw [mul_assoc, mul_assoc, hval, mul_one, mul_one] at hmul
  exact hmul

end KodairaSpencer

section UniversalKodairaSpencer

variable {R : Type*} [CommRing R]

variable (R) in
/-- The $S$-submodule of symmetric $g \times g$ matrices over `MvPowerSeries σ R`. -/
def symmMatrixSubmodule (σ : Type*) (g : ℕ) :
    Submodule (MvPowerSeries σ R) (Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) :=
  ⟨⟨⟨{M | M.IsSymm}, fun hA hB ↦ hA.add hB⟩, Matrix.isSymm_zero⟩, fun c _ hA ↦ hA.smul c⟩

/-- Membership characterization for `ModularForm.symmMatrixSubmodule`. -/
@[scoped simp]
theorem mem_symmMatrixSubmodule_iff {σ : Type*} {g : ℕ}
    (M : Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) :
    M ∈ symmMatrixSubmodule R σ g ↔ M.IsSymm := Iff.rfl

variable (R) in
/-- Canonical Kodaira–Spencer matrix family on `Sym2 (Fin g)`. -/
noncomputable def universalSerreTateKS (g : ℕ) (a : Sym2 (Fin g)) :
    Matrix (Fin g) (Fin g) (MvPowerSeries (Sym2 (Fin g)) R) :=
  Matrix.of fun i j ↦ if s(i, j) = a then 1 else 0

/-- Entrywise unfolding of `ModularForm.universalSerreTateKS`. -/
@[scoped simp]
theorem universalSerreTateKS_apply (g : ℕ) (a : Sym2 (Fin g)) (i j : Fin g) :
    universalSerreTateKS R g a i j = if s(i, j) = a then 1 else 0 := rfl

/-- Symmetry of every universal Serre–Tate Kodaira–Spencer matrix. -/
theorem universalSerreTateKS_isSymm (g : ℕ) (a : Sym2 (Fin g)) :
    (universalSerreTateKS R g a).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [universalSerreTateKS_apply, Sym2.eq_swap]

/-- Vanishing of $\theta_a(K^{\mathrm{univ}}_b)$ in the logarithmic Serre–Tate frame. -/
theorem serreTateMatrixDeriv_universalSerreTateKS_eq_zero (g : ℕ) (a b : Sym2 (Fin g)) :
    serreTateMatrixDeriv a (universalSerreTateKS R g b) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [serreTateMatrixDeriv_apply, universalSerreTateKS_apply, Matrix.zero_apply]
  by_cases hij : s(i, j) = b
  · rw [ite_eq_left hij, serreTateDeriv_one]
  · rw [ite_eq_right hij, map_zero]

/-- Flatness of the universal Serre–Tate Gauss–Manin connection on `Sym2 (Fin g)`. -/
theorem gaussManinTheta_universalSerreTateKS_comm (g : ℕ) (a b : Sym2 (Fin g))
    (x : (Fin g → MvPowerSeries (Sym2 (Fin g)) R) ×
      (Fin g → MvPowerSeries (Sym2 (Fin g)) R)) :
    gaussManinTheta (universalSerreTateKS R g) a
        (gaussManinTheta (universalSerreTateKS R g) b x) =
      gaussManinTheta (universalSerreTateKS R g) b
        (gaussManinTheta (universalSerreTateKS R g) a x) := by
  refine (gaussManinTheta_comm_iff (universalSerreTateKS R g) a b).mpr ?_ x
  rw [serreTateMatrixDeriv_universalSerreTateKS_eq_zero,
    serreTateMatrixDeriv_universalSerreTateKS_eq_zero]

private lemma sum_universalSerreTateKS_apply (g : ℕ)
    (ξ : Sym2 (Fin g) → MvPowerSeries (Sym2 (Fin g)) R) (i j : Fin g) :
    (∑ a : Sym2 (Fin g), ξ a • universalSerreTateKS R g a) i j = ξ s(i, j) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, universalSerreTateKS_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s(i, j)]
  · simp
  · exact fun b _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]
  · exact fun hmem ↦ (hmem (Finset.mem_univ s(i, j))).elim

variable (R) in
/-- Kodaira–Spencer $S$-linear isomorphism between Serre–Tate tangent coordinates
`Sym2 (Fin g) → S` and symmetric $g \times g$ matrices over $S$. -/
noncomputable def kodairaSpencerUniversalEquiv (g : ℕ) :
    (Sym2 (Fin g) → MvPowerSeries (Sym2 (Fin g)) R) ≃ₗ[MvPowerSeries (Sym2 (Fin g)) R]
      symmMatrixSubmodule R (Sym2 (Fin g)) g where
  toFun ξ :=
    ⟨∑ a : Sym2 (Fin g), ξ a • universalSerreTateKS R g a,
     Submodule.sum_mem _ fun a _ ↦ (universalSerreTateKS_isSymm g a).smul (ξ a)⟩
  map_add' ξ₁ ξ₂ := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp [Finset.smul_sum, mul_smul]
  invFun M := Sym2.lift ⟨fun i j ↦ M.1 i j, fun i j ↦ M.2.apply j i⟩
  left_inv ξ := funext fun a ↦ Sym2.inductionOn a fun _ _ ↦ by simp
  right_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp

/-- Entrywise evaluation of `ModularForm.kodairaSpencerUniversalEquiv`. -/
@[scoped simp]
theorem kodairaSpencerUniversalEquiv_apply_coe (g : ℕ)
    (ξ : Sym2 (Fin g) → MvPowerSeries (Sym2 (Fin g)) R) (i j : Fin g) :
    (kodairaSpencerUniversalEquiv R g ξ).1 i j = ξ s(i, j) :=
  sum_universalSerreTateKS_apply g ξ i j

variable (R) in
/-- Kodaira–Spencer $S$-linear isomorphism from the $S$-span of
`{serreTateDeriv a}` on `Sym2 (Fin g)` onto symmetric $g \times g$ matrices. -/
noncomputable def kodairaSpencerTangentEquiv (g : ℕ) :
    LinearMap.range (serreTateTangentSpan (R := R) (σ := Sym2 (Fin g))) ≃ₗ[
      MvPowerSeries (Sym2 (Fin g)) R]
      symmMatrixSubmodule R (Sym2 (Fin g)) g :=
  (LinearEquiv.ofInjective
    (serreTateTangentSpan (R := R) (σ := Sym2 (Fin g)))
    serreTateTangentSpan_injective).symm.trans (kodairaSpencerUniversalEquiv R g)

/-- Evaluation of `ModularForm.kodairaSpencerTangentEquiv` on spanned derivations. -/
theorem kodairaSpencerTangentEquiv_apply (g : ℕ)
    (ξ : Sym2 (Fin g) → MvPowerSeries (Sym2 (Fin g)) R) :
    kodairaSpencerTangentEquiv R g ⟨serreTateTangentSpan ξ, ⟨ξ, rfl⟩⟩ =
      kodairaSpencerUniversalEquiv R g ξ := by
  let e := LinearEquiv.ofInjective
    (serreTateTangentSpan (R := R) (σ := Sym2 (Fin g))) serreTateTangentSpan_injective
  have he : (⟨serreTateTangentSpan ξ, ⟨ξ, rfl⟩⟩ :
      LinearMap.range (serreTateTangentSpan (R := R) (σ := Sym2 (Fin g)))) = e ξ :=
    Subtype.ext rfl
  rw [kodairaSpencerTangentEquiv, LinearEquiv.trans_apply, he, e.symm_apply_apply]

/-- Dimension $\binom{g + 1}{2}$ of the universal Serre–Tate parameter index set `Sym2 (Fin g)`. -/
theorem card_sym2_fin (g : ℕ) : Fintype.card (Sym2 (Fin g)) = Nat.choose (g + 1) 2 := by
  rw [Sym2.card, Fintype.card_fin]

end UniversalKodairaSpencer

/-! ### 5. Katz's Weight-$k$ Unit-Root Compression and Deformed Ramanujan–Serre $E_2$-Shift -/

section TensorProjections

variable {σ R : Type*} {g k : ℕ}

/-- Unit-root tensor degree $r \in \{0, \dots, k\}$ of `idx : Fin k → Fin g ⊕ Fin g`. -/
def unitRootTensorDeg (idx : Fin k → Fin g ⊕ Fin g) : ℕ :=
  (Finset.univ.filter fun m : Fin k ↦ (idx m).isRight).card

/-- Bound $\mathrm{unitRootTensorDeg}(\mathrm{idx}) \le k$ on `Fin k → Fin g ⊕ Fin g`. -/
theorem unitRootTensorDeg_le (idx : Fin k → Fin g ⊕ Fin g) : unitRootTensorDeg idx ≤ k := by
  simpa [unitRootTensorDeg] using
    Finset.card_le_univ (Finset.univ.filter fun m : Fin k ↦ (idx m).isRight)

/-- Katz's unit-root compression projection $(H^1_{\mathrm{dR}})^{\otimes k} \twoheadrightarrow
(H^{1,0})^{\otimes k}$ modulo the horizontal unit-root submodule $U$ ($u_j \mapsto 0$). -/
def unitRootCompress (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R)
    (i : Fin k → Fin g) : MvPowerSeries σ R := T (fun m ↦ Sum.inl (i m))

/-- Pointwise evaluation of `ModularForm.unitRootCompress`. -/
@[scoped simp]
theorem unitRootCompress_apply (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R)
    (i : Fin k → Fin g) : unitRootCompress T i = T (fun m ↦ Sum.inl (i m)) := rfl

end TensorProjections

section UnitRootCompression

variable {σ R : Type*} [CommRing R] {g k : ℕ}

/-- Projection onto the $(H^{1,0})^{\otimes (k - r)} \otimes U^{\otimes r}$ bidegree component. -/
noncomputable def hodgeUnitRootBidegree (k r : ℕ)
    (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R)
    (idx : Fin k → Fin g ⊕ Fin g) : MvPowerSeries σ R :=
  if unitRootTensorDeg idx = r then T idx else 0

/-- Pointwise evaluation of `ModularForm.hodgeUnitRootBidegree`. -/
@[scoped simp]
theorem hodgeUnitRootBidegree_apply (k r : ℕ)
    (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R) (idx : Fin k → Fin g ⊕ Fin g) :
    hodgeUnitRootBidegree k r T idx = if unitRootTensorDeg idx = r then T idx else 0 := rfl

/-- Direct-sum Hodge–unit-root bidegree decomposition of $(H^1_{\mathrm{dR}})^{\otimes k}$. -/
theorem sum_hodgeUnitRootBidegree (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R) :
    ∑ r ∈ Finset.range (k + 1), hodgeUnitRootBidegree k r T = T := by
  funext idx
  rw [Finset.sum_apply, Finset.sum_eq_single (unitRootTensorDeg idx)]
  · simp [hodgeUnitRootBidegree]
  · exact fun _ _ hne ↦ ite_eq_right hne.symm
  · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (unitRootTensorDeg_le idx)))).elim

/-- Canonical pure-Hodge basis tensor in $(H^1_{\mathrm{dR}})^{\otimes k}$. -/
noncomputable def hodgeBasisTensor (i : Fin k → Fin g) :
    (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R := Pi.single (fun m ↦ Sum.inl (i m)) 1

/-- Inclusion $(H^{1,0})^{\otimes k} \hookrightarrow (H^1_{\mathrm{dR}})^{\otimes k}$ of pure
Hodge weight-$k$ sections. -/
noncomputable def hodgeTensorIncl (α : (Fin k → Fin g) → MvPowerSeries σ R) :
    (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R := ∑ i : Fin k → Fin g, α i • hodgeBasisTensor i

/-- $k$-fold tensor Gauss–Manin connection operator $\nabla_{\theta_a}^{\otimes k}$. -/
noncomputable def gaussManinTensorTheta
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R)
    (idx : Fin k → Fin g ⊕ Fin g) : MvPowerSeries σ R :=
  serreTateDeriv a (T idx) + ∑ m : Fin k,
    Sum.elim (fun _ ↦ 0) (fun j ↦ ∑ i : Fin g, T (Function.update idx m (Sum.inl i)) * K a i j)
      (idx m)

/-- Pointwise unfolding of `ModularForm.gaussManinTensorTheta`. -/
@[scoped simp]
theorem gaussManinTensorTheta_apply (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R) (idx : Fin k → Fin g ⊕ Fin g) :
    gaussManinTensorTheta K a T idx = serreTateDeriv a (T idx) + ∑ m : Fin k,
      Sum.elim (fun _ ↦ 0) (fun j ↦ ∑ i : Fin g, T (Function.update idx m (Sum.inl i)) * K a i j)
        (idx m) := rfl

/-- `ModularForm.unitRootCompress` is a left inverse to `ModularForm.hodgeTensorIncl`. -/
theorem unitRootCompress_hodgeTensorIncl (α : (Fin k → Fin g) → MvPowerSeries σ R)
    (i : Fin k → Fin g) : unitRootCompress (hodgeTensorIncl α) i = α i := by
  simp only [unitRootCompress_apply, hodgeTensorIncl, Finset.sum_apply, Pi.smul_apply,
    hodgeBasisTensor, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    have hne : (fun m ↦ (Sum.inl (i m) : Fin g ⊕ Fin g)) ≠ fun m ↦ Sum.inl (l m) := fun heq ↦
      hli (funext fun m ↦ Sum.inl.inj (congrFun heq m).symm)
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Evaluation of `ModularForm.unitRootCompress` on `f • hodgeBasisTensor i`. -/
theorem unitRootCompress_smul_hodgeBasisTensor (f : MvPowerSeries σ R) (i l : Fin k → Fin g) :
    unitRootCompress (f • hodgeBasisTensor (R := R) (σ := σ) i) l = if l = i then f else 0 := by
  simp only [unitRootCompress_apply, Pi.smul_apply, hodgeBasisTensor, smul_eq_mul]
  obtain rfl | hli := eq_or_ne l i
  · simp
  · have hne : (fun m ↦ (Sum.inl (l m) : Fin g ⊕ Fin g)) ≠ fun m ↦ Sum.inl (i m) := fun heq ↦
      hli (funext fun m ↦ Sum.inl.inj (congrFun heq m))
    rw [ite_eq_right hli, Pi.single_eq_of_ne hne, mul_zero]

/-- Horizontality intertwining of `ModularForm.unitRootCompress` on arbitrary tensors. -/
theorem unitRootCompress_gaussManinTensorTheta
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R) (i : Fin k → Fin g) :
    unitRootCompress (gaussManinTensorTheta K a T) i = serreTateDeriv a (unitRootCompress T i) := by
  rw [unitRootCompress_apply, gaussManinTensorTheta_apply, unitRootCompress_apply]
  simp

/-- **Katz's Unit-Root Compression Theorem** (Katz 1978, Theorem 2.3.4 / (2.3.5)). -/
theorem unitRootCompress_gaussManin_eq_serreTateDeriv
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) (i : Fin k → Fin g) :
    unitRootCompress (gaussManinTensorTheta K a (f • hodgeBasisTensor i)) =
      Pi.single i (serreTateDeriv a f) := by
  funext l
  rw [unitRootCompress_gaussManinTensorTheta, unitRootCompress_smul_hodgeBasisTensor]
  obtain rfl | hli := eq_or_ne l i
  · simp
  · rw [ite_eq_right hli, Pi.single_eq_of_ne hli, map_zero]

/-- Iterated unit-root compression across all $n \in \mathbb{N}$. -/
theorem unitRootCompress_iterate_gaussManin_eq_iterate_serreTateDeriv
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (n : ℕ) (f : MvPowerSeries σ R) (i : Fin k → Fin g) :
    unitRootCompress ((gaussManinTensorTheta K a)^[n] (f • hodgeBasisTensor i)) i =
      ((serreTateDeriv a)^[n]) f := by
  have hinter : ∀ (m : ℕ) (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R),
      unitRootCompress ((gaussManinTensorTheta K a)^[m] T) i =
        ((serreTateDeriv a)^[m]) (unitRootCompress T i) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro T
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        unitRootCompress_gaussManinTensorTheta, ih]
  rw [hinter n, unitRootCompress_smul_hodgeBasisTensor, ite_eq_left rfl]

/-- Griffiths-transversality bidegree-$(k - 1, 1)$ connection term before unit-root compression. -/
theorem gaussManinTensorTheta_bidegree_one_hodgeBasis
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) (idxH : Fin k → Fin g) (m₀ : Fin k) (j : Fin g) :
    gaussManinTensorTheta K a (f • hodgeBasisTensor idxH)
        (Function.update (fun m ↦ Sum.inl (idxH m)) m₀ (Sum.inr j)) =
      f * K a (idxH m₀) j := by
  let idx₀ : Fin k → Fin g ⊕ Fin g := Function.update (fun m ↦ Sum.inl (idxH m)) m₀ (Sum.inr j)
  change gaussManinTensorTheta K a (f • hodgeBasisTensor idxH) idx₀ = f * K a (idxH m₀) j
  have hne₀ : idx₀ ≠ fun m ↦ Sum.inl (idxH m) := fun heq ↦ by
    have hm₀ := congrFun heq m₀
    simp [idx₀] at hm₀
  have hT₀ : (f • hodgeBasisTensor (R := R) (σ := σ) idxH) idx₀ = 0 := by
    simp [hodgeBasisTensor, Pi.single_eq_of_ne hne₀]
  rw [gaussManinTensorTheta_apply, hT₀, map_zero, zero_add, Finset.sum_eq_single m₀]
  · have hm₀ : idx₀ m₀ = Sum.inr j := by simp [idx₀]
    rw [hm₀, Sum.elim_inr, Finset.sum_eq_single (idxH m₀)]
    · have hupd : Function.update idx₀ m₀ (Sum.inl (idxH m₀)) = fun m ↦ Sum.inl (idxH m) :=
        funext fun m ↦ by
          obtain rfl | hm := eq_or_ne m m₀
          · simp
          · simp [idx₀, hm]
      rw [hupd]
      simp [hodgeBasisTensor]
    · intro i' _ hi'
      have hne' : Function.update idx₀ m₀ (Sum.inl i') ≠ fun m ↦ Sum.inl (idxH m) := fun heq ↦ by
        have hm := congrFun heq m₀
        simp only [Function.update_self] at hm
        exact hi' (Sum.inl.inj hm)
      simp [hodgeBasisTensor, Pi.single_eq_of_ne hne']
    · exact fun him ↦ (him (Finset.mem_univ (idxH m₀))).elim
  · intro m _ hmm₀
    have hm : idx₀ m = Sum.inl (idxH m) := by simp [idx₀, hmm₀]
    rw [hm]
    rfl
  · exact fun hm₀ ↦ (hm₀ (Finset.mem_univ m₀)).elim

/-! ### 6. Deformed Splitting and the Ramanujan–Serre $E_2$-Shift Formula -/

/-- Deformed Hodge splitting projection $(v, w) \mapsto v + E w$. -/
noncomputable def deformedSplittingProj (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) :
    Fin g → MvPowerSeries σ R := x.1 + E.mulVec x.2

/-- Pointwise evaluation of `ModularForm.deformedSplittingProj`. -/
@[scoped simp]
theorem deformedSplittingProj_apply (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (x : (Fin g → MvPowerSeries σ R) × (Fin g → MvPowerSeries σ R)) (i : Fin g) :
    deformedSplittingProj E x i = x.1 i + ∑ j : Fin g, E i j * x.2 j := rfl

/-- Weight-$1$ compressed Gauss–Manin operator under a deformed splitting `E`. -/
noncomputable def deformedUnitRootCompressOne (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (v : Fin g → MvPowerSeries σ R) : Fin g → MvPowerSeries σ R :=
  deformedSplittingProj E (gaussManinTheta K a (v, 0))

/-- Weight-$1$ Ramanujan–Serre shift formula shifting $\theta_a v$ by $(E K_a^{\mathsf{T}}) v$. -/
theorem deformedUnitRootCompressOne_eq_add_shift
    (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (v : Fin g → MvPowerSeries σ R) (i : Fin g) :
    deformedUnitRootCompressOne E K a v i =
      serreTateDeriv a (v i) + ((E * (K a)ᵀ).mulVec v) i := by
  simp only [deformedUnitRootCompressOne, deformedSplittingProj_apply, gaussManinTheta_fst,
    gaussManinTheta_snd, Pi.zero_apply, map_zero, zero_add, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- $k$-fold tensor projection $(H^1_{\mathrm{dR}})^{\otimes k} \to (H^{1,0})^{\otimes k}$
induced by a deformed splitting $(v, w) \mapsto v + E w$. -/
noncomputable def deformedUnitRootCompress (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R)
    (l : Fin k → Fin g) : MvPowerSeries σ R :=
  ∑ idx : Fin k → Fin g ⊕ Fin g, T idx * ∏ m : Fin k,
    Sum.elim (fun i ↦ if i = l m then (1 : MvPowerSeries σ R) else 0) (fun j ↦ E (l m) j) (idx m)

/-- At $E = 0$, `ModularForm.deformedUnitRootCompress` reduces to `ModularForm.unitRootCompress`. -/
@[scoped simp]
theorem deformedUnitRootCompress_zero (T : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R) :
    deformedUnitRootCompress (0 : Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) T =
      unitRootCompress T := by
  funext l
  simp only [deformedUnitRootCompress, Matrix.zero_apply, unitRootCompress_apply]
  rw [Finset.sum_eq_single (fun m ↦ Sum.inl (l m))]
  · simp
  · intro idx _ hne
    have hex : ∃ m : Fin k, idx m ≠ Sum.inl (l m) := by
      by_contra hall
      rw [not_exists] at hall
      exact hne (funext fun m ↦ not_not.mp (hall m))
    rcases hex with ⟨m₀, hm₀⟩
    have hprod : (∏ m : Fin k, Sum.elim (fun i ↦ if i = l m then (1 : MvPowerSeries σ R) else 0)
        (fun _ ↦ (0 : MvPowerSeries σ R)) (idx m)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
      cases hidx : idx m₀ with
      | inl i =>
        have hi : i ≠ l m₀ := fun h ↦ hm₀ (hidx.trans (congrArg Sum.inl h))
        simp [hi]
      | inr _ => rfl
    rw [hprod, mul_zero]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- **Weight-$k$ Deformed-Splitting / Ramanujan–Serre Shift Theorem**. -/
theorem deformedUnitRootCompress_eq_add_shift
    (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) (idxH : Fin k → Fin g) :
    deformedUnitRootCompress E
        (gaussManinTensorTheta K a (f • hodgeBasisTensor idxH)) idxH =
      serreTateDeriv a f + (∑ m : Fin k, (K a * Eᵀ) (idxH m) (idxH m)) * f := by
  let w : (Fin k → Fin g ⊕ Fin g) → MvPowerSeries σ R := fun idx ↦ ∏ m : Fin k,
    Sum.elim (fun i' ↦ if i' = idxH m then (1 : MvPowerSeries σ R) else 0)
      (fun j ↦ E (idxH m) j) (idx m)
  change (∑ idx : Fin k → Fin g ⊕ Fin g,
      gaussManinTensorTheta K a (f • hodgeBasisTensor idxH) idx * w idx) =
    serreTateDeriv a f + (∑ m : Fin k, (K a * Eᵀ) (idxH m) (idxH m)) * f
  simp only [gaussManinTensorTheta_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (fun m ↦ Sum.inl (idxH m))]
    · have hw : w (fun m ↦ Sum.inl (idxH m)) = 1 := by simp [w]
      have hT : (f • hodgeBasisTensor (R := R) (σ := σ) idxH) (fun m ↦ Sum.inl (idxH m)) = f := by
        simp [hodgeBasisTensor]
      rw [hw, hT, mul_one]
    · intro idx _ hne
      have hT : (f • hodgeBasisTensor (R := R) (σ := σ) idxH) idx = 0 := by
        simp [hodgeBasisTensor, Pi.single_eq_of_ne hne]
      rw [hT, map_zero, zero_mul]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · rw [Finset.sum_mul]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
    let emb : Fin g → (Fin k → Fin g ⊕ Fin g) :=
      fun j ↦ Function.update (fun m ↦ Sum.inl (idxH m)) m₀ (Sum.inr j)
    have hinj : Set.InjOn emb ↑(Finset.univ : Finset (Fin g)) := fun j₁ _ j₂ _ h ↦ by
      have hm := congrFun h m₀
      simp only [emb, Function.update_self] at hm
      exact Sum.inr.inj hm
    have hsub :
        (∑ idx : Fin k → Fin g ⊕ Fin g,
          Sum.elim (fun _ ↦ (0 : MvPowerSeries σ R))
            (fun j ↦ ∑ i' : Fin g,
              (f • hodgeBasisTensor idxH) (Function.update idx m₀ (Sum.inl i')) * K a i' j)
            (idx m₀) * w idx) =
        ∑ idx ∈ Finset.univ.image emb,
          Sum.elim (fun _ ↦ (0 : MvPowerSeries σ R))
            (fun j ↦ ∑ i' : Fin g,
              (f • hodgeBasisTensor idxH) (Function.update idx m₀ (Sum.inl i')) * K a i' j)
            (idx m₀) * w idx := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
      cases hidx : idx m₀ with
      | inl _ => simp
      | inr j =>
        simp only [Sum.elim_inr]
        have hall : ∀ i' : Fin g,
            (f • hodgeBasisTensor (R := R) (σ := σ) idxH)
              (Function.update idx m₀ (Sum.inl i')) = 0 := fun i' ↦ by
          have hne : Function.update idx m₀ (Sum.inl i') ≠ fun m ↦ Sum.inl (idxH m) := fun heq ↦ by
            apply hnot
            rw [Finset.mem_image]
            refine ⟨j, Finset.mem_univ j, funext fun m ↦ ?_⟩
            obtain rfl | hm := eq_or_ne m m₀
            · simp [emb, hidx]
            · have hm' := congrFun heq m
              simp only [Function.update_of_ne hm] at hm'
              simp [emb, Function.update_of_ne hm, hm']
          simp [hodgeBasisTensor, Pi.single_eq_of_ne hne]
        simp [hall]
    rw [hsub, Finset.sum_image hinj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : gaussManinTensorTheta K a (f • hodgeBasisTensor idxH) (emb j) =
        f * K a (idxH m₀) j := gaussManinTensorTheta_bidegree_one_hodgeBasis K a f idxH m₀ j
    have hemb0 : (f • hodgeBasisTensor (R := R) (σ := σ) idxH) (emb j) = 0 := by
      have hne : emb j ≠ fun m ↦ Sum.inl (idxH m) := fun heq ↦ by
        have hm := congrFun heq m₀
        simp [emb] at hm
      simp [hodgeBasisTensor, Pi.single_eq_of_ne hne]
    rw [gaussManinTensorTheta_apply, hemb0, map_zero, zero_add, Finset.sum_eq_single m₀] at hgj
    · have hw : w (emb j) = E (idxH m₀) j := by
        simp only [w]
        rw [Finset.prod_eq_single m₀]
        · simp [emb]
        · exact fun m _ hmm₀ ↦ by simp [emb, Function.update_of_ne hmm₀]
        · exact fun hm ↦ (hm (Finset.mem_univ m₀)).elim
      rw [hgj, hw]
      ring
    · intro m _ hmm₀
      have hm : emb j m = Sum.inl (idxH m) := by simp [emb, Function.update_of_ne hmm₀]
      rw [hm]
      rfl
    · exact fun hm ↦ (hm (Finset.mem_univ m₀)).elim

/-- Scalar-weight-$k$ Ramanujan–Serre shift on diagonal Hodge powers. -/
theorem deformedUnitRootCompress_const_eq_add_weight_shift
    (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) (i₀ : Fin g) :
    deformedUnitRootCompress E
        (gaussManinTensorTheta K a (f • hodgeBasisTensor (fun _ : Fin k ↦ i₀)))
        (fun _ : Fin k ↦ i₀) =
      serreTateDeriv a f + (k : MvPowerSeries σ R) * (K a * Eᵀ) i₀ i₀ * f := by
  rw [deformedUnitRootCompress_eq_add_shift]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Trace-weight-$k$ Ramanujan–Serre shift summed across all $g$ canonical Hodge directions. -/
theorem sum_deformedUnitRootCompress_eq_trace_shift
    (E : Matrix (Fin g) (Fin g) (MvPowerSeries σ R))
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) :
    (∑ i₀ : Fin g,
      deformedUnitRootCompress E
        (gaussManinTensorTheta K a (f • hodgeBasisTensor (fun _ : Fin k ↦ i₀)))
        (fun _ : Fin k ↦ i₀)) =
      (g : MvPowerSeries σ R) * serreTateDeriv a f +
        (k : MvPowerSeries σ R) * Matrix.trace (K a * Eᵀ) * f := by
  have hterm := deformedUnitRootCompress_const_eq_add_weight_shift (k := k) E K a f
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Matrix.trace, Matrix.diag_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]

end UnitRootCompression

/-! ### 7. Ground Instantiations over Witt Vectors `WittVector p (ZMod p)` and `ℤ` -/

section ConcreteInstantiations

private lemma universalSerreTate_nondeg_aux (R : Type*) [CommRing R] [Nontrivial R]
    {g k : ℕ} (a : Sym2 (Fin g)) (f : MvPowerSeries (Sym2 (Fin g)) R) (idxH : Fin k → Fin g) :
    universalSerreTateKS R g a ≠ 0 ∧
      serreTateDeriv a (1 + MvPowerSeries.X a : MvPowerSeries (Sym2 (Fin g)) R) ≠ 0 ∧
      unitRootCompress
        (gaussManinTensorTheta (universalSerreTateKS R g) a (f • hodgeBasisTensor idxH)) idxH =
        serreTateDeriv a f := by
  refine ⟨?_, ?_, ?_⟩
  · refine Sym2.inductionOn a fun u v hzero ↦ ?_
    have huv := congrArg (fun M ↦ M u v) hzero
    simp only [universalSerreTateKS_apply, ↓reduceIte, Matrix.zero_apply] at huv
    exact one_ne_zero huv
  · rw [serreTateDeriv_one_add_X_self]
    intro hzero
    have hc := congrArg MvPowerSeries.constantCoeff hzero
    simp at hc
  · rw [unitRootCompress_gaussManin_eq_serreTateDeriv, Pi.single_eq_same]

/-- Concrete elliptic-curve ($g = 1$) universal Serre–Tate instantiation over
`WittVector p (ZMod p)`. -/
theorem wittEllipticSerreTate_nondegenerate (p k : ℕ) [Fact p.Prime]
    (f : MvPowerSeries (Sym2 (Fin 1)) (WittVector p (ZMod p))) :
    Fintype.card (Sym2 (Fin 1)) = 1 ∧
      universalSerreTateKS (WittVector p (ZMod p)) 1 s(0, 0) ≠ 0 ∧
      serreTateDeriv (s(0, 0) : Sym2 (Fin 1))
        (1 + MvPowerSeries.X s(0, 0) :
          MvPowerSeries (Sym2 (Fin 1)) (WittVector p (ZMod p))) ≠ 0 ∧
      unitRootCompress
        (gaussManinTensorTheta (universalSerreTateKS (WittVector p (ZMod p)) 1) s(0, 0)
          (f • hodgeBasisTensor (fun _ : Fin k ↦ (0 : Fin 1))))
        (fun _ : Fin k ↦ (0 : Fin 1)) = serreTateDeriv s(0, 0) f := by
  refine ⟨?_, universalSerreTate_nondeg_aux (WittVector p (ZMod p)) s(0, 0) f _⟩
  rw [card_sym2_fin]
  decide

/-- Concrete abelian-surface ($g = 2$) universal Serre–Tate instantiation over
`WittVector p (ZMod p)` of rank $3$. -/
theorem wittAbelianSurfaceSerreTate_nondegenerate (p k : ℕ) [Fact p.Prime]
    (a : Sym2 (Fin 2)) (f : MvPowerSeries (Sym2 (Fin 2)) (WittVector p (ZMod p)))
    (idxH : Fin k → Fin 2) :
    Fintype.card (Sym2 (Fin 2)) = 3 ∧
      universalSerreTateKS (WittVector p (ZMod p)) 2 a ≠ 0 ∧
      universalSerreTateKS (WittVector p (ZMod p)) 2 s(0, 1) 1 0 = 1 ∧
      serreTateDeriv a
        (1 + MvPowerSeries.X a :
          MvPowerSeries (Sym2 (Fin 2)) (WittVector p (ZMod p))) ≠ 0 ∧
      unitRootCompress
        (gaussManinTensorTheta (universalSerreTateKS (WittVector p (ZMod p)) 2) a
          (f • hodgeBasisTensor idxH)) idxH = serreTateDeriv a f := by
  rcases universalSerreTate_nondeg_aux (WittVector p (ZMod p)) a f idxH with ⟨h1, h2, h3⟩
  refine ⟨?_, h1, ?_, h2, h3⟩
  · rw [card_sym2_fin]
    decide
  · rw [universalSerreTateKS_apply, Sym2.eq_swap, ite_eq_left rfl]

/-- Concrete elliptic-curve ($g = 1$) universal Serre–Tate instantiation over `ℤ`. -/
theorem intEllipticSerreTate_nondegenerate (k : ℕ)
    (f : MvPowerSeries (Sym2 (Fin 1)) ℤ) :
    Fintype.card (Sym2 (Fin 1)) = 1 ∧
      universalSerreTateKS ℤ 1 s(0, 0) ≠ 0 ∧
      serreTateDeriv (s(0, 0) : Sym2 (Fin 1))
        (1 + MvPowerSeries.X s(0, 0) : MvPowerSeries (Sym2 (Fin 1)) ℤ) ≠ 0 ∧
      unitRootCompress
        (gaussManinTensorTheta (universalSerreTateKS ℤ 1) s(0, 0)
          (f • hodgeBasisTensor (fun _ : Fin k ↦ (0 : Fin 1))))
        (fun _ : Fin k ↦ (0 : Fin 1)) = serreTateDeriv s(0, 0) f := by
  refine ⟨?_, universalSerreTate_nondeg_aux ℤ s(0, 0) f _⟩
  rw [card_sym2_fin]
  decide

/-- Concrete abelian-surface ($g = 2$) universal Serre–Tate instantiation over `ℤ` of rank $3$. -/
theorem intAbelianSurfaceSerreTate_nondegenerate (k : ℕ)
    (a : Sym2 (Fin 2)) (f : MvPowerSeries (Sym2 (Fin 2)) ℤ) (idxH : Fin k → Fin 2) :
    Fintype.card (Sym2 (Fin 2)) = 3 ∧
      universalSerreTateKS ℤ 2 a ≠ 0 ∧
      universalSerreTateKS ℤ 2 s(0, 1) 1 0 = 1 ∧
      serreTateDeriv a (1 + MvPowerSeries.X a : MvPowerSeries (Sym2 (Fin 2)) ℤ) ≠ 0 ∧
      unitRootCompress
        (gaussManinTensorTheta (universalSerreTateKS ℤ 2) a
          (f • hodgeBasisTensor idxH)) idxH = serreTateDeriv a f := by
  rcases universalSerreTate_nondeg_aux ℤ a f idxH with ⟨h1, h2, h3⟩
  refine ⟨?_, h1, ?_, h2, h3⟩
  · rw [card_sym2_fin]
    decide
  · rw [universalSerreTateKS_apply, Sym2.eq_swap, ite_eq_left rfl]

end ConcreteInstantiations

/-! ### 8. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Symmetric but non-integrable $1 \times 1$ connection matrix family on `Fin 2`. -/
noncomputable def nonIntegrableKS (R : Type*) [CommRing R] (a : Fin 2) :
    Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin 2) R) :=
  if a = 0 then 0 else Matrix.of fun _ _ ↦ MvPowerSeries.X (0 : Fin 2)

/-- Sharpness of Maurer–Cartan integrability: `ModularForm.nonIntegrableKS` is symmetric in
every direction, yet $\theta_0(K_1)_{0, 0} = 1 + T_0$, $\theta_1(K_0) = 0$,
$\theta_0(K_1) \neq \theta_1(K_0)$, and `gaussManinTheta` fails to commute. -/
theorem gaussManinTheta_comm_ne_of_nonintegrable (R : Type*) [CommRing R] [Nontrivial R] :
    (∀ a : Fin 2, (nonIntegrableKS R a).IsSymm) ∧
      serreTateMatrixDeriv (0 : Fin 2) (nonIntegrableKS R 1) 0 0 =
        1 + MvPowerSeries.X (0 : Fin 2) ∧
      serreTateMatrixDeriv (1 : Fin 2) (nonIntegrableKS R 0) = 0 ∧
      serreTateMatrixDeriv (0 : Fin 2) (nonIntegrableKS R 1) ≠
        serreTateMatrixDeriv (1 : Fin 2) (nonIntegrableKS R 0) ∧
      gaussManinTheta (nonIntegrableKS R) 0
          (gaussManinTheta (nonIntegrableKS R) 1 (fun _ ↦ 1, 0)) ≠
        gaussManinTheta (nonIntegrableKS R) 1
          (gaussManinTheta (nonIntegrableKS R) 0 (fun _ ↦ 1, 0)) := by
  have hsym : ∀ a : Fin 2, (nonIntegrableKS R a).IsSymm := fun a ↦
    Matrix.IsSymm.ext fun i j ↦ by rw [Subsingleton.elim i j]
  have h10 : serreTateMatrixDeriv (0 : Fin 2) (nonIntegrableKS R 1) 0 0 =
      1 + MvPowerSeries.X (0 : Fin 2) := by
    rw [serreTateMatrixDeriv_apply, show nonIntegrableKS R 1 0 0 = MvPowerSeries.X 0 by
      simp [nonIntegrableKS], serreTateDeriv_X_self]
  have h01 : serreTateMatrixDeriv (1 : Fin 2) (nonIntegrableKS R 0) = 0 :=
    Matrix.ext fun _ _ ↦ by simp [nonIntegrableKS]
  have hne_curv : serreTateDeriv (0 : Fin 2) (nonIntegrableKS R 1 0 0) -
      serreTateDeriv (1 : Fin 2) (nonIntegrableKS R 0 0 0) ≠ 0 := by
    rw [← serreTateMatrixDeriv_apply, ← serreTateMatrixDeriv_apply, h10, h01, Matrix.zero_apply,
      sub_zero]
    intro heq
    have hc := congrArg MvPowerSeries.constantCoeff heq
    simp at hc
  refine ⟨hsym, h10, h01, fun heq ↦ ?_, fun hcomm ↦ ?_⟩
  · have h00 := congrArg (fun M ↦ M 0 0) heq
    simp only [serreTateMatrixDeriv_apply] at h00
    exact hne_curv (sub_eq_zero.mpr h00)
  · have hdiff := congrArg (fun p ↦ p.2 0) (sub_eq_zero.mpr hcomm)
    rw [gaussManinTheta_curvature] at hdiff
    simp only [Prod.snd_zero, Pi.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul] at hdiff
    exact hne_curv hdiff

/-- Sharpness of $(1 + T_a)$ at $m = 1$: $\partial_a(1 + T_a) \neq 1 + T_a$ over nontrivial $R$. -/
theorem pderiv_one_add_X_ne_self {σ R : Type*} [CommRing R] [Nontrivial R] (a : σ) :
    MvPowerSeries.pderiv a (1 + MvPowerSeries.X a : MvPowerSeries σ R) ≠
      1 + MvPowerSeries.X a := by
  classical
  rw [map_add, MvPowerSeries.pderiv_one, MvPowerSeries.pderiv_X_self, zero_add]
  intro heq
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single a 1)) heq
  rw [MvPowerSeries.coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
    map_add, MvPowerSeries.coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
    zero_add, MvPowerSeries.coeff_index_single_self_X] at hc
  exact zero_ne_one hc

/-- Sharpness of $(1 + T_a)$ at $m = 2$: $\partial_a((1 + T_a)^2) \neq 2(1 + T_a)^2$ in char $0$. -/
theorem pderiv_one_add_X_sq_ne_two_smul {σ R : Type*} [CommRing R] [CharZero R] (a : σ) :
    MvPowerSeries.pderiv a ((1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ 2) ≠
      (2 : R) • (1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ 2 := by
  classical
  intro heq
  have hleft : MvPowerSeries.pderiv a ((1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ 2) =
      2 + 2 * MvPowerSeries.X a := by
    simp only [sq, Derivation.leibniz, map_add, MvPowerSeries.pderiv_one,
      MvPowerSeries.pderiv_X_self, smul_eq_mul]
    ring
  have hright : (2 : R) • (1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ 2 =
      2 + 4 * MvPowerSeries.X a + 2 * MvPowerSeries.X a ^ 2 := by
    rw [MvPowerSeries.smul_eq_C_mul, ← Nat.cast_ofNat, map_natCast, Nat.cast_ofNat]
    ring
  rw [hleft, hright] at heq
  have hdiff : (2 : MvPowerSeries σ R) * MvPowerSeries.X a + 2 * MvPowerSeries.X a ^ 2 = 0 := by
    calc (2 : MvPowerSeries σ R) * MvPowerSeries.X a + 2 * MvPowerSeries.X a ^ 2
      _ = (2 + 4 * MvPowerSeries.X a + 2 * MvPowerSeries.X a ^ 2) -
            (2 + 2 * MvPowerSeries.X a) := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single a 1)) hdiff
  have hC2 : (2 : MvPowerSeries σ R) = MvPowerSeries.C (2 : R) := by
    rw [← Nat.cast_ofNat, ← map_natCast MvPowerSeries.C 2, Nat.cast_ofNat]
  rw [map_add, MvPowerSeries.coeff_zero, hC2, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_self_X, mul_one] at hc
  have hsq0 : MvPowerSeries.coeff (Finsupp.single a 1)
      ((MvPowerSeries.X a : MvPowerSeries σ R) ^ 2) = 0 := by
    rw [MvPowerSeries.coeff_X_pow]
    refine ite_eq_right fun h12 ↦ ?_
    have ha := congrArg (fun d : σ →₀ ℕ ↦ d a) h12
    simp at ha
  rw [hsq0, mul_zero, add_zero] at hc
  exact two_ne_zero hc

/-- Evaluation of the identity-shifted splitting compression $E = 1$ at genus $g + 1$ and weight
$k + 1$ on $f = 1$, producing the constant connection anomaly $k + 1$. -/
theorem deformedUnitRootCompress_one_universalSerreTateKS_eq
    (R : Type*) [CommRing R] (g k : ℕ) :
    deformedUnitRootCompress
        (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) (MvPowerSeries (Sym2 (Fin (g + 1))) R))
        (gaussManinTensorTheta (universalSerreTateKS R (g + 1)) s(0, 0)
          ((1 : MvPowerSeries (Sym2 (Fin (g + 1))) R) •
            hodgeBasisTensor (fun _ : Fin (k + 1) ↦ (0 : Fin (g + 1)))))
        (fun _ : Fin (k + 1) ↦ (0 : Fin (g + 1))) =
      ((k + 1 : ℕ) : MvPowerSeries (Sym2 (Fin (g + 1))) R) := by
  rw [deformedUnitRootCompress_const_eq_add_weight_shift, Matrix.transpose_one, Matrix.mul_one,
    universalSerreTateKS_apply, ite_eq_left rfl, mul_one, mul_one, serreTateDeriv_one, zero_add]

/-- Sharpness of unit-root horizontality ($E = 0$): at weight $k + 1$ and genus $g + 1$ in
characteristic zero, $E = 1$ yields a non-zero connection anomaly on $f = 1$. -/
theorem deformedUnitRootCompress_ne_serreTateDeriv
    (R : Type*) [CommRing R] [CharZero R] (g k : ℕ) :
    deformedUnitRootCompress
        (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) (MvPowerSeries (Sym2 (Fin (g + 1))) R))
        (gaussManinTensorTheta (universalSerreTateKS R (g + 1)) s(0, 0)
          ((1 : MvPowerSeries (Sym2 (Fin (g + 1))) R) •
            hodgeBasisTensor (fun _ : Fin (k + 1) ↦ (0 : Fin (g + 1)))))
        (fun _ : Fin (k + 1) ↦ (0 : Fin (g + 1))) ≠
      serreTateDeriv (s(0, 0) : Sym2 (Fin (g + 1)))
        (1 : MvPowerSeries (Sym2 (Fin (g + 1))) R) := by
  rw [deformedUnitRootCompress_one_universalSerreTateKS_eq, serreTateDeriv_one]
  intro heq
  have hc := congrArg MvPowerSeries.constantCoeff heq
  rw [map_natCast, map_zero] at hc
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) hc

end SharpnessCounterexamples

end

end ModularForm
